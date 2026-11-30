/-
Copyright (c) 2026 Raphael Douglas Giles. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Douglas Giles
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Skyscraper
public import Mathlib.Topology.Sheaves.Flasque
public import Mathlib.Topology.Sheaves.Points

/-!
# The skyscraper sheaf of modules at a point of a topological space

Let `Y` be a topological space, `p : Y` a point and `R` a sheaf of rings on `Y`. We specialise
the skyscraper sheaf of modules at a point of a site
(`CategoryTheory.GrothendieckTopology.Point.skyscraperSheafOfModulesFunctor`) to the point
`Opens.pointGrothendieckTopology p` of the site attached to `Y`.

## Main definitions and results

* `skyscraperSheaf_isFlasque`: the skyscraper sheaf of abelian groups at `p` is flasque.
* `pointPresheafFiberToStalk`: the canonical map from the fiber of `R` at the point
  `Opens.pointGrothendieckTopology p` to the stalk `R.presheaf.stalk p`.
* `skyscraperSheafOfModules`: the skyscraper sheaf at `p` attached to a module `M` over the
  stalk of `R` at `p`, as a sheaf of modules over `R`. Its underlying sheaf of abelian groups is
  flasque.
-/

@[expose] public section

open Opposite CategoryTheory Limits

open CategoryTheory.GrothendieckTopology

attribute [local implicit_reducible] Opens.pointGrothendieckTopology

universe u

variable {Y : TopCat.{u}} (p : Y)

instance skyscraperSheaf_isFlasque (A : Ab.{u}) :
    TopCat.Presheaf.IsFlasque
      ((Opens.pointGrothendieckTopology p).skyscraperSheaf A).obj where
  epi {U V} i := by
    by_cases hp : p ∈ V.unop
    · have hsec : Limits.Pi.map' (fun _ => (⟨⟨hp⟩⟩ :
            (Opens.pointGrothendieckTopology p).fiber.obj V.unop)) (fun _ => 𝟙 A) ≫
          ((Opens.pointGrothendieckTopology p).skyscraperPresheaf A).map i = 𝟙 _ := by
        rw [Point.skyscraperPresheafFunctor_obj_map, Limits.Pi.map'_comp_map']
        refine (Limits.Pi.map'_eq (funext fun x =>
          Subsingleton.elim (α := (Opens.pointGrothendieckTopology p).fiber.obj V.unop) _ _)
          ?_).trans Limits.Pi.map'_id_id
        intro b
        simp
      exact CategoryTheory.SplitEpi.epi ⟨_, hsec⟩
    · have hterm : Limits.IsTerminal
          (((Opens.pointGrothendieckTopology p).skyscraperPresheaf A).obj V) :=
        Limits.IsTerminal.ofUniqueHom
          (fun Z => Limits.Pi.lift (fun x => absurd x.down.down hp))
          (fun Z m => Limits.Pi.hom_ext _ _ (fun x => absurd x.down.down hp))
      have hzero : Limits.IsZero
          ((((Opens.pointGrothendieckTopology p).skyscraperSheaf A).obj).obj V) := by
        rw [Point.skyscraperSheafFunctor_obj_obj]
        exact (Limits.isZero_zero _).of_iso (hterm.uniqueUpToIso (Limits.isZero_zero _).isTerminal)
      constructor
      intro Z g h _
      exact hzero.eq_of_src g h

variable (R : TopCat.Sheaf RingCat.{u} Y)

/--
Canonical map from the topos theoretic fiber
`CategoryTheory.GrothendieckTopology.Point.presheafFiber` to `TopCat.Presheaf.stalk`.
-/
noncomputable def pointPresheafFiberToStalk :
    (Opens.pointGrothendieckTopology p).presheafFiber.obj R.presheaf ⟶ R.presheaf.stalk p :=
  (Opens.pointGrothendieckTopology p).presheafFiberDesc
    (fun U x => R.presheaf.germ U p x.down.down)
    (by intro U V f x; exact R.presheaf.germ_res f p x.down.down)

@[reassoc (attr := simp)]
lemma toPresheafFiber_pointPresheafFiberToStalk (U : TopologicalSpace.Opens Y) (hp : p ∈ U) :
    (Opens.pointGrothendieckTopology p).toPresheafFiber U ⟨⟨hp⟩⟩ R.presheaf ≫
      pointPresheafFiberToStalk p R = R.presheaf.germ U p hp :=
  (Opens.pointGrothendieckTopology p).toPresheafFiber_presheafFiberDesc _ _ U ⟨⟨hp⟩⟩

variable (M : Type u) [AddCommGroup M] [Module (R.presheaf.stalk p) M]

noncomputable instance pointSheafFiberModule :
    Module ((Opens.pointGrothendieckTopology p).sheafFiber.obj R).carrier M :=
  Module.compHom M (pointPresheafFiberToStalk p R).hom

/--
The (topological) skyscraper sheaf as a sheaf of modules.
-/
noncomputable def skyscraperSheafOfModules : SheafOfModules.{u} R :=
  ((Opens.pointGrothendieckTopology p).skyscraperSheafOfModulesFunctor R).obj
    (ModuleCat.of _ M)

lemma toSheaf_obj_skyscraperSheafOfModules :
    (SheafOfModules.toSheaf _).obj (skyscraperSheafOfModules p R M) =
      (Opens.pointGrothendieckTopology p).skyscraperSheaf (AddCommGrpCat.of M) := rfl

instance : TopCat.Sheaf.IsFlasque
    ((SheafOfModules.toSheaf _).obj (skyscraperSheafOfModules p R M)) :=
  inferInstanceAs (TopCat.Presheaf.IsFlasque
    ((Opens.pointGrothendieckTopology p).skyscraperSheaf (AddCommGrpCat.of M)).obj)
