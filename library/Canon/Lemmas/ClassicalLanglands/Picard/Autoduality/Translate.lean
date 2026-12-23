import Canon.ClassicalLanglands.Picard.LineBundle
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

/-!
# Bundles invariant under translation by the values of a morphism

Let `f : X ⟶ J` be a morphism to a commutative group scheme and `L` a line bundle on `J × T`,
trivial along the origin and with `L(j + f y, t) ≅ L(j, t)` on `X × J × T`. Then, one summand at a
time, the inverse image of `L` along any finite sum of values of `f` is trivial.

## Main results

* `AlgebraicGeometry.nonempty_pullback_prod_iso_unit`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
open scoped MonObj

namespace AlgebraicGeometry

open Scheme.Modules

variable {B : Scheme.{u}} {X J T : Over B}

/-- A line bundle trivial on the target is trivial on the source. -/
theorem nonempty_pullback_iso_unit_of_comp {Y Z W : Over B} (g : W ⟶ Y) (h : Y ⟶ Z)
    {L : Z.left.Modules}
    (hL : Nonempty ((Scheme.Modules.pullback h.left).obj L ≅
      SheafOfModules.unit Y.left.ringCatSheaf)) :
    Nonempty ((Scheme.Modules.pullback (g ≫ h).left).obj L ≅
      SheafOfModules.unit W.left.ringCatSheaf) := by
  obtain ⟨e⟩ := hL
  exact ⟨(Scheme.Modules.pullbackComp g.left h.left).symm.app L ≪≫
    (Scheme.Modules.pullback g.left).mapIso e ≪≫ pullbackUnitIso g.left⟩

variable [GrpObj J] [IsCommMonObj J] (f : X ⟶ J)

variable (T) in
/-- The translation `(y, j, t) ↦ (f y + j, t)`. -/
noncomputable abbrev translateBy : X ⊗ (J ⊗ T) ⟶ J ⊗ T :=
  lift ((fst _ _ ≫ f) * (snd _ _ ≫ fst _ _)) (snd _ _ ≫ snd _ _)

/-- A bundle invariant under translation by the values of `f` and trivial at the origin is
trivial along every finite sum of values of `f`. -/
theorem nonempty_pullback_prod_iso_unit {L : (J ⊗ T).left.Modules}
    (h0 : Nonempty ((Scheme.Modules.pullback (lift (toUnit T ≫ η[J]) (𝟙 T)).left).obj L ≅
      SheafOfModules.unit T.left.ringCatSheaf))
    (hm : Nonempty ((Scheme.Modules.pullback (translateBy T f).left).obj L ≅
      (Scheme.Modules.pullback (snd X (J ⊗ T)).left).obj L))
    {W : Over B} {κ : Type*} (s : Finset κ) (a : κ → (W ⟶ X)) :
    Nonempty ((Scheme.Modules.pullback ((∏ i ∈ s, a i ≫ f) ▷ T).left).obj L ≅
      SheafOfModules.unit (W ⊗ T).left.ringCatSheaf) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, show ((1 : W ⟶ J) ▷ T) = snd W T ≫ lift (toUnit T ≫ η[J]) (𝟙 T) by
      apply CartesianMonoidalCategory.hom_ext <;> simp [Hom.one_def]]
    exact nonempty_pullback_iso_unit_of_comp _ _ h0
  | insert j s hj ih =>
    obtain ⟨e⟩ := hm
    obtain ⟨d⟩ := ih
    let g : W ⟶ J := ∏ i ∈ s, a i ≫ f
    let α : W ⊗ T ⟶ X ⊗ (J ⊗ T) := lift (fst _ _ ≫ a j) (g ▷ T)
    have hα : α ≫ translateBy T f = ((a j ≫ f) * g) ▷ T := by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [α, translateBy, comp_mul, Category.assoc]
    have hsnd : α.left ≫ (snd X (J ⊗ T)).left = (g ▷ T).left :=
      congrArg CommaMorphism.left (lift_snd (fst W T ≫ a j) (g ▷ T))
    let e₁ := (Scheme.Modules.pullbackComp α.left (translateBy T f).left).symm.app L
    let e₂ := (Scheme.Modules.pullbackComp α.left (snd X (J ⊗ T)).left).app L
    let e₃ := (Scheme.Modules.pullbackCongr hsnd).app L
    rw [Finset.prod_insert hj, ← hα]
    exact ⟨e₁ ≪≫ (Scheme.Modules.pullback α.left).mapIso e ≪≫ e₂ ≪≫ e₃ ≪≫ d⟩

end AlgebraicGeometry
