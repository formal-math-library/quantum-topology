/-
The projections of pairwise measurements along curves are orthogonal projections.
-/
import Canon.Anyon.MeasurementOnly.Layout
import Canon.Lemmas.Anyon.MeasurementOnly.BraidMor

/-!
# Projections along curves

* `Anyon.dagger_curveProj`, `Anyon.curveProj_comp_self`: in a unitary braided category the
  projection of a pairwise measurement along any curve is self-adjoint and idempotent.
* `Anyon.dagger_segmentProj`, `Anyon.segmentProj_comp_self`: the same along segments.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory
open Braid (BraidGroup)

namespace Anyon

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]

/-- The standard projection is idempotent. -/
theorem adjacentProj_comp_self (c : SimpleClass C) : ∀ (i : ℕ) (l : List C), i + 1 < l.length →
    adjacentProj c i l ≫ adjacentProj c i l = adjacentProj c i l
  | 0, a :: b :: l, _ => by
    dsimp only [adjacentProj, chargeTensor]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
      chargeProj_comp_self]
  | 0, [_], h | 0, [], h | _ + 1, [], h => absurd h (by simp)
  | i + 1, a :: l, h => by
    dsimp only [adjacentProj, chargeTensor]
    simp only [← MonoidalCategory.whiskerLeft_comp,
      adjacentProj_comp_self c i l (by simp at h; omega)]

/-- The standard projection is self-adjoint. -/
theorem dagger_adjacentProj (c : SimpleClass C) : ∀ (i : ℕ) (l : List C),
    dagger (adjacentProj c i l) = adjacentProj c i l
  | 0, a :: b :: l => by
    change dagger ((α_ a b (chargeTensor l)).inv ≫ chargeProj c (a ⊗ b) ▷ chargeTensor l ≫
        (α_ a b (chargeTensor l)).hom) = (α_ a b (chargeTensor l)).inv ≫
      chargeProj c (a ⊗ b) ▷ chargeTensor l ≫ (α_ a b (chargeTensor l)).hom
    simp only [dagger_comp, IsUnitaryFusion.dagger_associator,
      IsUnitaryFusion.dagger_associator_inv, IsUnitaryFusion.dagger_whiskerRight,
      dagger_chargeProj, Category.assoc]
  | 0, [] => map_zero _
  | 0, [_] => map_zero _
  | i + 1, a :: l => by
    change dagger (a ◁ adjacentProj c i l) = a ◁ adjacentProj c i l
    simp only [IsUnitaryFusion.dagger_whiskerLeft, dagger_adjacentProj c i l]
  | _ + 1, [] => map_zero _

variable [BraidedCategory C]

/-- The projection along a curve is idempotent. -/
theorem curveProj_comp_self {N : ℕ} (c : SimpleClass C) (γ : PairCurve N) (x : Fin N → C) :
    curveProj c γ x ≫ curveProj c γ x = curveProj c γ x := by
  simp only [curveProj, Category.assoc]
  rw [reassoc_of% braidMor_comp_inv γ.1 _ x (fun _ => rfl) (fun i => by simp [map_inv]),
    reassoc_of% adjacentProj_comp_self c γ.2.val _ (by have := γ.2.isLt; simp; omega)]

/-- The projection along a segment is idempotent. -/
theorem segmentProj_comp_self {N : ℕ} (c : SimpleClass C) (x : Fin N → C) (i j : Fin N) :
    segmentProj c x i j ≫ segmentProj c x i j = segmentProj c x i j := by
  unfold segmentProj
  split
  · exact Limits.zero_comp
  · exact curveProj_comp_self _ _ _

variable [IsUnitaryBraidedFusion C]

/-- In a unitary braided category the projections along all curves are self-adjoint. -/
theorem dagger_curveProj {N : ℕ} (c : SimpleClass C) (γ : PairCurve N) (x : Fin N → C) :
    dagger (curveProj c γ x) = curveProj c γ x := by
  have h := dagger_braidMor γ.1 (fun i => x (Braid.BraidGroup.toPerm N γ.1 i)) x (fun _ => rfl)
    (fun i => by simp [map_inv])
  rw [curveProj, dagger_comp, dagger_comp, dagger_adjacentProj, h, ← h, dagger_dagger,
    Category.assoc]

/-- In a unitary braided category the projections along all segments are self-adjoint. -/
theorem dagger_segmentProj {N : ℕ} (c : SimpleClass C) (x : Fin N → C) (i j : Fin N) :
    dagger (segmentProj c x i j) = segmentProj c x i j := by
  unfold segmentProj
  split
  · exact map_zero _
  · exact dagger_curveProj _ _ _

end Anyon
