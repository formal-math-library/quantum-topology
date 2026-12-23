/-
The two summands of an interior sum of closed four-manifolds may be exchanged.
-/
import Canon.Bordism.StablyDiffeomorphic
import Canon.Lemmas.Bordism.StableInvariance.Sum

/-!
# Exchanging the summands of an interior sum

## Main results

* `BordismB.IsSumData.swap`: the sum data read from the other summand.
-/

open Set Metric Module
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

variable {o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4))
    (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4))))}
  {S W W' : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3)}
  {i₁ : EuclideanSpace ℝ (Fin 4) → W.carrier} {i₂ : EuclideanSpace ℝ (Fin 4) → S.carrier}
  {j₁ : W.carrier → W'.carrier} {j₂ : S.carrier → W'.carrier}

/-- Sum data read from the other summand: the balls change sign together. -/
theorem IsSumData.swap (hd : IsSumData o S W W' i₁ i₂ j₁ j₂) :
    IsSumData (-o) W S W' i₂ i₁ j₂ j₁ where
  left := hd.right
  left_inj := hd.right_inj
  right := hd.left
  right_inj := hd.left_inj
  preserves v := by
    rw [← Manifold.Orientation.neg_ofModel]
    exact Manifold.Orientation.preservesAt_neg_left_iff.2 (hd.reverses v)
  reverses v := by
    rw [← Manifold.Orientation.neg_ofModel]
    exact Manifold.Orientation.preservesAt_neg_neg_iff.2 (hd.preserves v)
  smooth₁ := hd.smooth₂
  injOn₁ := hd.injOn₂
  smooth₂ := hd.smooth₁
  injOn₂ := hd.injOn₁
  preserves₁ := hd.preserves₂
  preserves₂ := hd.preserves₁
  cover := by rw [union_comm]; exact hd.cover
  inter := by
    have hinv : ∀ v : EuclideanSpace ℝ (Fin 4), v ≠ 0 →
        EuclideanGeometry.inversion 0 1 v ≠ 0 := fun v hv e =>
      hv ((EuclideanGeometry.inversion_eq_center one_ne_zero).1 e)
    rw [inter_comm, hd.inter]
    ext z
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, hinv v hv, rfl⟩, (hd.glue v hv).symm⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      refine ⟨_, ⟨_, hinv v hv, rfl⟩, ?_⟩
      rw [hd.glue _ (hinv v hv), EuclideanGeometry.inversion_inversion _ one_ne_zero]
  glue x hx := by
    have hinv : EuclideanGeometry.inversion (0 : EuclideanSpace ℝ (Fin 4)) 1 x ≠ 0 := fun e =>
      hx ((EuclideanGeometry.inversion_eq_center one_ne_zero).1 e)
    rw [hd.glue _ hinv, EuclideanGeometry.inversion_inversion _ one_ne_zero]
  map_inEnd a := a.elim
  map_outEnd a := a.elim

end BordismB
