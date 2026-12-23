/-
Sequences of holomorphic currents are thick curves near each point.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.Monotone
import Canon.Lemmas.EmbeddedContact.WeightedCurve.CurrentsInBoxes
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Smoothing

/-!
# Sequences of currents as thick curves

## Main results

* `EmbeddedContact.isThickAt_of_isTiledCurrent`: near each point a sequence of holomorphic currents
  with bounded action, moved in any way in the direction of the line, is a sequence of thick curves.
-/

open scoped Manifold ContDiff Topology
open Complex Filter Metric MeasureTheory Set FarFloer.Taubes

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {X : M → ℝ × Space →L[ℝ] ℝ × Space}
  {α' : ℕ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X' : ℕ → M → ℝ × Space →L[ℝ] ℝ × Space} {p m : Set M →₀ ℕ} {N : ℕ → ℕ}
  {d : ∀ n, Fin (N n) → ℕ} {A : ∀ n, Fin (N n) → Set ℂ} {φ : ∀ n, Fin (N n) → ℂ → ℝ × M}
  {Z : ℕ → Set (ℝ × M)} {c : ℕ → (ℂ → ℝ × M) → ℤ} {L : ℝ}

/-- **Sequences of currents** with bounded action are sequences of thick curves near each point. -/
theorem isThickAt_of_isTiledCurrent (hα : Manifold.IsSmoothForm (𝓡 3) α)
    (hX : IsTamedStructure α X) (hX' : ∀ n, IsTamedStructure (α' n) (X' n))
    (hlim : TendstoStructure α X α' X')
    (ht : ∀ n, IsTiledCurrent (d n) (A n) (φ n) (α' n) (X' n) p m (Z n) (c n))
    (hL : ∀ n, action (α' n) p ≤ L) (a : ℕ → ℝ) (x : ℝ × M) : IsThickAt X Z c a x := by
  obtain ⟨Φ, J, hΦ, hx, hJ0, hJ⟩ := hX.toIsInvariantStructure.exists_isBox_apply_zero_eq x
  obtain ⟨K, J', h1, h2⟩ := exists_isBoxCurve hα hX hX' hlim ht hL hΦ hJ
  obtain ⟨C, hC, h3⟩ := exists_isThickCurve K
  have h12 : ball (0 : ℂ × ℂ) 1 ⊆ ball 0 2 := ball_subset_ball one_le_two
  let ε (n : ℕ) : ℝ := (C + n)⁻¹
  have hε (n : ℕ) : 0 < ε n := by positivity
  have hεC (n : ℕ) : ε n ≤ C⁻¹ := inv_anti₀ hC (by simp)
  have h4 : ∀ᶠ n in atTop, ∃ τ, IsNearlyStandard (J' n) (max K C) (ball 0 1) ∧
      IsThickCurve (J' n) (max K C) (ε n) (ball 0 1)
        {p | ∃ q ∈ {q | raise (a n) (Φ q) ∈ Z n}, dist p q < ε n} τ ∧
      ∫ p in ball 0 1, ‖τ p‖ ≤ max K C ∧
      ∀ D : ℂ → ℂ × ℂ, ContDiff ℝ ∞ D → MapsTo D (closedBall 0 1) (ball 0 1) →
        (∀ z, ‖z‖ = 1 → ∀ q ∈ {q | raise (a n) (Φ q) ∈ Z n}, ε n ≤ dist (D z) q) →
          ∫ z in ball 0 1, τ (D z) ![fderiv ℝ D z 1, fderiv ℝ D z I] =
            c n (raise (a n) ∘ Φ ∘ D) := by
    filter_upwards [h2] with n ⟨h4, _, h5⟩
    obtain ⟨τ, h6, h7, h8⟩ := h3 _ _ _ _ _ _ _ h4 (h5 (a n)) (ε n) (hε n) (hεC n)
    exact ⟨τ, (h4.mono h12).of_le (le_max_left _ _), h6.of_le (hε n) (le_max_right _ _),
      h7.trans (le_max_right _ _), h8⟩
  obtain ⟨τ, h5⟩ := h4.choice
  refine ⟨max K C, ε, Φ, J, J', fun n => {p | ∃ q ∈ {q | raise (a n) (Φ q) ∈ Z n}, dist p q < ε n},
    τ, hΦ.mono (ball_subset_ball (by norm_num)), hx, hJ0, hε, ?_, h1.mono h12, ?_⟩
  · exact (tendsto_atTop_add_const_left _ C tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  · filter_upwards [h5] with n ⟨h6, h7, h8, h9⟩
    refine ⟨h6, fun p _ hp => ⟨p, hp, by simpa using hε n⟩, h7, h8, fun D hD hDU D' _ hDD hDZ => ?_⟩
    rw [h9 D hD hDU fun z hz q hq => not_lt.1 fun h => hDZ z hz ⟨q, hq, h⟩]
    exact congrArg _ ((ht n).isDiscCount.eq_of_eqOn _ _ fun z hz => congrArg (raise (a n)) (hDD hz))

end EmbeddedContact
