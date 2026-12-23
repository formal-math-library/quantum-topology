/-
The signs of flow lines are `1` or `-1`.
-/
import Canon.Geometry.Manifold.MorseTheory.ZPath
import Mathlib.LinearAlgebra.Determinant

/-!
# The signs of flow lines

An `i/i`-intersection has the sign `1` or `-1`, for the normal frames on it form a frame of the
total space together with the field. So each flow line has the sign `1` or `-1`.
-/

open Set Bundle
open scoped Manifold

namespace ComplementaryLemmas.ZPath

/-- A frame of an oriented space is positive or negative. -/
theorem sign_frame {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ} [NeZero n]
    (o : Orientation ℝ V (Fin n)) {v : Fin n → V} (hv : LinearIndependent ℝ v)
    (hn : n = Module.finrank ℝ V) :
    (SignType.sign (o.someVector v) : ℤ) = 1 ∨ (SignType.sign (o.someVector v) : ℤ) = -1 := by
  have h := (o.someVector.map_basis_ne_zero_iff (basisOfLinearIndependentOfCardEqFinrank hv
    ((Fintype.card_fin n).trans hn))).2 o.someVector_ne_zero
  rw [coe_basisOfLinearIndependentOfCardEqFinrank] at h
  rcases h.lt_or_gt with h | h
  · exact .inr (by rw [sign_neg h]; rfl)
  · exact .inl (by rw [sign_pos h]; rfl)

variable {B F : Type*} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F] {E : B → Type*}
  [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  {f : TotalSpace F E → ℝ} {ξ : TotalSpace F E → F} {α : PathSegment B}

/-- An `i/i`-intersection has the sign `1` or `-1`. -/
theorem sign_iiCoorientation {t : ℝ} {w : F} {p q : Set (TotalSpace F E)} {k i : ℕ}
    {ωD : (ℝ × F) [⋀^Fin k]→ₗ[ℝ] ℝ} {ωA : (ℝ × F) [⋀^Fin i]→ₗ[ℝ] ℝ}
    (c : IICoorientation ξ α t w p q ωD ωA)
    (o : Orientation ℝ (ℝ × F) (Fin (Module.finrank ℝ (ℝ × F)))) :
    c.sign o = 1 ∨ c.sign o = -1 := by
  have : NeZero (Module.finrank ℝ (ℝ × F)) := ⟨c.finrank_eq ▸ Nat.succ_ne_zero _⟩
  refine sign_frame o (((linearIndependent_equiv' finAddFlip (funext fun j ↦ ?_)).1
    c.linearIndependent).comp _ (Fin.cast_injective _)) rfl
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) j <;> simp

/-- A flow line has the sign `1` or `-1`. -/
theorem sign_flowLine (d : IISignData f ξ α) {σ : PathSegment (TotalSpace F E)}
    (hσ : σ.IsFlowLine ξ) : d.sign σ = 1 ∨ d.sign σ = -1 := by
  by_cases h : ∀ T ∈ Icc σ.lo σ.hi, ∀ t w p q i, IsIIPoint f ξ α t w p q i →
      σ.toFun T ≠ pullbackChart α.toFun t (t, w)
  · exact .inl (d.sign_eq_one σ hσ h)
  · push Not at h
    obtain ⟨T, hT, t, w, p, q, i, hz, e⟩ := h
    rw [d.sign_eq σ hσ T hT t w p q i hz e]
    exact sign_iiCoorientation _ _

end ComplementaryLemmas.ZPath
