import Canon.ClassicalLanglands.StackLineBundle
import Canon.Lemmas.AlgebraicGeometry.PullbackComparison

/-!
# Coherence of modules on a stack

The comparison map of an identity is the identity, and line bundles pull back along maps of stacks
to line bundles.

## Main results

* `AlgebraicGeometry.StackModule.map_id`.
* `AlgebraicGeometry.StackModule.IsLineBundle.pullback_coherent`.
-/

noncomputable section

universe u v v' w w'

open CategoryTheory Limits

namespace AlgebraicGeometry.StackModule

open Scheme.Modules hiding pullback

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over B} (L : StackModule π)

/-- Equal arrows have the same comparison map. -/
theorem map_congr {a b : Y} {f g : a ⟶ b} (h : f = g) :
    L.map f = (pullbackCongr (show (π.map f).left = (π.map g).left by rw [h])).hom.app (L.obj b) ≫
      L.map g := by
  subst h
  simp -implicitDefEqProofs [pullbackCongr]

/-- The comparison maps of two arrows compose to that of an arrow equal to their composite. -/
theorem map_map_eq {a b c : Y} {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c} (e : f ≫ g = h) :
    (Scheme.Modules.pullback (π.map f).left).map (L.map g) ≫ L.map f =
      ((pullbackComp (π.map f).left (π.map g).left).hom ≫
        (pullbackCongr (show (π.map f).left ≫ (π.map g).left = (π.map h).left by
          rw [← e, π.map_comp]; rfl)).hom).app (L.obj c) ≫ L.map h := by
  subst e
  rw [NatTrans.comp_app, Category.assoc]
  exact (L.map_comp f g).trans
    (congrArg (fun t => (pullbackComp _ _).hom.app _ ≫ t ≫ L.map (f ≫ g))
      (eq_of_heq (Scheme.Modules.heq_pullbackCongr _ rfl HEq.rfl _ _)))

/-- The comparison map of an identity is the identity. -/
theorem map_id (a : Y) :
    L.map (𝟙 a) =
      (pullbackCongr (show (π.map (𝟙 a)).left = 𝟙 _ by simp)).hom.app (L.obj a) ≫
        (pullbackId (π.obj a).left).hom.app (L.obj a) := by
  have h := map_map_eq L (Category.comp_id (𝟙 a))
  rw [NatTrans.comp_app, Category.assoc] at h
  exact FurtherNotions.PullbackCoherence.eq_pullbackId _ _ _ h

/-- The comparison map of a composite in terms of those of the two arrows. -/
theorem map_comp_eq {a b c : Y} (f : a ⟶ b) (g : b ⟶ c) :
    L.map (f ≫ g) =
      (pullbackCongr
          (show (π.map (f ≫ g)).left = (π.map f).left ≫ (π.map g).left by simp)).hom.app (L.obj c) ≫
        (pullbackComp (π.map f).left (π.map g).left).inv.app (L.obj c) ≫
          (Scheme.Modules.pullback (π.map f).left).map (L.map g) ≫ L.map f := by
  rw [L.map_comp]
  simp -implicitDefEqProofs [pullbackCongr]

variable {Z : Type w'} [Category.{v'} Z]

variable {L} in
/-- The inverse image of a line bundle is a line bundle. -/
theorem IsLineBundle.pullback_coherent (hL : L.IsLineBundle) (F : Z ⥤ Y) :
    (L.pullback F).IsLineBundle where
  isLocallyFree _ := hL.isLocallyFree _

end AlgebraicGeometry.StackModule

end
