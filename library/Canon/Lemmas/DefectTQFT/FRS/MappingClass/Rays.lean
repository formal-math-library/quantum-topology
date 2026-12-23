/-
Diffeomorphisms that carry directions to directions.
-/
import Canon.Lemmas.Manifold.FamilyInverse

/-!
# Directions at points of manifolds

Inverses and composites of diffeomorphisms that carry given directions at points to given
directions do so too.  A family of diffeomorphisms that rests near the boundary has a smooth family
of inverses.

## Main results

* `Manifold.exists_mfderiv_symm_eq_smul`, `Manifold.exists_mfderiv_trans_eq_smul`.
* `Manifold.contMDiff_symm_family`.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace H Y] {Z : Type*} [TopologicalSpace Z] [ChartedSpace H Z]

/-- The inverse of a diffeomorphism carries directions back. -/
theorem exists_mfderiv_symm_eq_smul (φ : X ≃ₘ^∞⟮I, I⟯ Y) {p : X} {q : Y} (hpq : φ p = q) {u v : E}
    (h : ∃ c > (0 : ℝ), (mfderiv I I φ p u : E) = c • v) :
    ∃ c > (0 : ℝ), (mfderiv I I φ.symm q v : E) = c • u := by
  subst hpq
  obtain ⟨c, hc, h⟩ := h
  have h1 : (mfderiv I I φ.symm (φ p) (mfderiv I I φ p u) : E) = u := by
    have h2 := mfderiv_comp_apply p (φ.symm.mdifferentiable (by simp) (φ p))
      (φ.mdifferentiable (by simp) p) u
    rw [← h2, show φ.symm ∘ φ = id from funext φ.symm_apply_apply, mfderiv_id]
    rfl
  refine ⟨c⁻¹, inv_pos.2 hc, ?_⟩
  rw [(inv_smul_smul₀ hc.ne' v).symm.trans (congrArg (c⁻¹ • ·) h.symm)]
  exact ((mfderiv I I φ.symm (φ p)).map_smul c⁻¹ _).trans (congrArg (c⁻¹ • ·) h1)

/-- Diffeomorphisms one after the other carry directions. -/
theorem exists_mfderiv_trans_eq_smul (φ : X ≃ₘ^∞⟮I, I⟯ Y) (ψ : Y ≃ₘ^∞⟮I, I⟯ Z) {p : X} {q : Y}
    (hpq : φ p = q) {u v w : E} (h : ∃ c > (0 : ℝ), (mfderiv I I φ p u : E) = c • v)
    (h' : ∃ c > (0 : ℝ), (mfderiv I I ψ q v : E) = c • w) :
    ∃ c > (0 : ℝ), (mfderiv I I (φ.trans ψ) p u : E) = c • w := by
  subst hpq
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨d, hd, h'⟩ := h'
  refine ⟨c * d, mul_pos hc hd, ?_⟩
  refine (mfderiv_comp_apply p (ψ.mdifferentiable (by simp) (φ p))
    (φ.mdifferentiable (by simp) p) u).trans ?_
  rw [mul_smul, ← h']
  exact (congrArg (mfderiv I I ψ (φ p)) h).trans ((mfderiv I I ψ (φ p)).map_smul c v)

/-- **A family that rests near the boundary has smooth inverses.** -/
theorem contMDiff_symm_family [FiniteDimensional ℝ E] [IsManifold I ∞ X] [T2Space X]
    {ψ : ℝ → X ≃ₘ^∞⟮I, I⟯ X}
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun q : ℝ × X => ψ q.1 q.2)
    (hb : ∀ x ∈ I.boundary X, ∀ᶠ y in 𝓝 x, ∀ t, ψ t y = y) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun q : ℝ × X => (ψ q.1).symm q.2 := by
  rintro ⟨t, y⟩
  rcases I.isInteriorPoint_or_isBoundaryPoint ((ψ t).symm y) with hy | hy
  · exact contMDiffAt_symm_family hψ hy
  · have hy' : (ψ t).symm y = y := by
      conv_rhs => rw [← (ψ t).apply_symm_apply y, (hb _ hy).self_of_nhds t]
    rw [hy'] at hy
    refine (contMDiff_snd (I := 𝓘(ℝ, ℝ)) (J := I) (t, y)).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_snd.tendsto (t, y)).eventually (hb y hy)] with q hq
    conv_lhs => rw [← hq q.1]
    exact (ψ q.1).symm_apply_apply q.2

end Manifold

end
