/-
The zeros of the equations on long necks are the glued approximate zeros.
-/
import Canon.Lemmas.Analysis.LongNeck.QuadraticZero
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The zeros on a long neck

For every length `n` of a neck let quadratic equations be given with finitely many approximate
zeros `x n i`, one for every tuple `i` of zeros on the pieces: the residuals tend to zero, the
derivatives there are inverted with a bound independent of `n`, distinct approximate zeros stay
apart, and (compactness) every zero comes close to one of them.  Then for long necks the zeros are
in bijection with the tuples and each tends to its approximation, so a sum over the zeros of a
weight which is constant near each approximate zero, as the sign of a non-degenerate zero is, is
the sum over the tuples.

## Main results

* `LongNeck.eventually_exists_zeros`: the bijection.
* `LongNeck.eventually_finsum_zeros_eq`: the weighted count.
-/

open Filter Topology

namespace LongNeck

variable {α ι : Type*} [Finite ι] {l : Filter α} {E F : α → Type*}
  [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℝ (E n)] [∀ n, CompleteSpace (E n)]
  [∀ n, NormedAddCommGroup (F n)] [∀ n, NormedSpace ℝ (F n)]
  {Φ : ∀ n, E n → F n} {x : ∀ n, ι → E n} {a : ∀ n, ι → F n}
  {L : ∀ n, ι → E n ≃L[ℝ] F n} {B : ∀ n, E n →L[ℝ] E n →L[ℝ] F n} {c b δ : ℝ}

/-- **The zeros on a long neck are in bijection with the glued approximate zeros.** -/
theorem eventually_exists_zeros
    (hΦ : ∀ n i y, Φ n (x n i + y) = a n i + L n i y + B n y y) (hc : 0 ≤ c) (hb : 0 ≤ b)
    (hδ : 0 < δ) (hL : ∀ n i w, ‖(L n i).symm w‖ ≤ c * ‖w‖)
    (hB : ∀ n y z, ‖B n y z‖ ≤ b * ‖y‖ * ‖z‖)
    (ha : ∀ i, Tendsto (fun n => ‖a n i‖) l (𝓝 0))
    (hsep : ∀ᶠ n in l, ∀ i j, i ≠ j → δ ≤ ‖x n i - x n j‖)
    (hclose : ∀ r > 0, ∀ᶠ n in l, ∀ z, Φ n z = 0 → ∃ i, ‖z - x n i‖ ≤ r) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in l, ∃ e : ι ≃ {z // Φ n z = 0}, ∀ i, ‖(e i : E n) - x n i‖ ≤ r := by
  set ρ := min (min r (δ / 3)) (1 / (4 * (c * b) + 1)) with hρdef
  have hρ : 0 < ρ := lt_min (lt_min hr (by positivity)) (by positivity)
  have hρsmall : 4 * (c * b * ρ) ≤ 1 := by
    have h1 : ρ ≤ 1 / (4 * (c * b) + 1) := min_le_right _ _
    have h2 : ρ * (4 * (c * b) + 1) ≤ 1 := (le_div_iff₀ (by positivity)).1 h1
    nlinarith
  have hsmall : ∀ᶠ n in l, ∀ i, 2 * (c * ‖a n i‖) ≤ ρ := eventually_all.2 fun i => by
    have h : Tendsto (fun n => 2 * (c * ‖a n i‖)) l (𝓝 0) := by
      simpa using ((ha i).const_mul c).const_mul 2
    exact h.eventually (ge_mem_nhds hρ)
  filter_upwards [hsmall, hsep, hclose ρ hρ] with n hn hs hcl
  choose y hy hy0 huniq using fun i =>
    existsUnique_zero_of_quadratic (a n i) (L n i) (B n) hc hρ.le (hL n i) (hB n) hb hρsmall (hn i)
  have hzero : ∀ i, Φ n (x n i + y i) = 0 := fun i => by rw [hΦ]; exact hy0 i
  refine ⟨Equiv.ofBijective (fun i => ⟨x n i + y i, hzero i⟩) ⟨fun i j hij => ?_, fun z => ?_⟩,
    fun i => ?_⟩
  · by_contra hne
    have h1 : x n i - x n j = y j - y i := by
      have h := congrArg Subtype.val hij
      simp only at h
      rw [sub_eq_sub_iff_add_eq_add, h, add_comm]
    have h2 := hs i j hne
    have h3 : ‖x n i - x n j‖ ≤ ρ + ρ := by
      rw [h1]
      exact (norm_sub_le _ _).trans (add_le_add ((hy j).trans (hn j)) ((hy i).trans (hn i)))
    have h4 : ρ ≤ δ / 3 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  · obtain ⟨i, hi⟩ := hcl z.1 z.2
    refine ⟨i, Subtype.ext ?_⟩
    have h := huniq i (z.1 - x n i) hi (by
      rw [← hΦ, add_sub_cancel]
      exact z.2)
    show x n i + y i = z.1
    rw [← h, add_sub_cancel]
  · show ‖x n i + y i - x n i‖ ≤ r
    rw [add_sub_cancel_left]
    exact ((hy i).trans (hn i)).trans ((min_le_left _ _).trans (min_le_left _ _))

/-- **The weighted count on a long neck**: if the weight is `σ i` near the `i`-th approximate
zero, the sum over the zeros is the sum of the `σ i`. -/
theorem eventually_finsum_zeros_eq
    (hΦ : ∀ n i y, Φ n (x n i + y) = a n i + L n i y + B n y y) (hc : 0 ≤ c) (hb : 0 ≤ b)
    (hδ : 0 < δ) (hL : ∀ n i w, ‖(L n i).symm w‖ ≤ c * ‖w‖)
    (hB : ∀ n y z, ‖B n y z‖ ≤ b * ‖y‖ * ‖z‖)
    (ha : ∀ i, Tendsto (fun n => ‖a n i‖) l (𝓝 0))
    (hsep : ∀ᶠ n in l, ∀ i j, i ≠ j → δ ≤ ‖x n i - x n j‖)
    (hclose : ∀ r > 0, ∀ᶠ n in l, ∀ z, Φ n z = 0 → ∃ i, ‖z - x n i‖ ≤ r)
    {M : Type*} [AddCommMonoid M] (w : ∀ n, E n → M) (σ : ι → M) {r : ℝ} (hr : 0 < r)
    (hw : ∀ᶠ n in l, ∀ i z, Φ n z = 0 → ‖z - x n i‖ ≤ r → w n z = σ i) :
    ∀ᶠ n in l, {z | Φ n z = 0}.Finite ∧ ∑ᶠ z : {z // Φ n z = 0}, w n z = ∑ᶠ i, σ i := by
  filter_upwards [eventually_exists_zeros hΦ hc hb hδ hL hB ha hsep hclose hr, hw]
    with n ⟨e, he⟩ hwn
  refine ⟨Set.finite_coe_iff.1 (Finite.of_equiv ι e), ?_⟩
  rw [← finsum_comp_equiv e]
  exact finsum_congr fun i => hwn i (e i) (e i).2 (he i)

end LongNeck
