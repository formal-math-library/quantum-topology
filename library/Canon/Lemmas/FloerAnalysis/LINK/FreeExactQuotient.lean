/-
A glued function with few preimages of the centres is the quotient of its poles.
-/
import Canon.Lemmas.FloerAnalysis.LINK.FreeShape

/-!
# Exactness of the glued function

For small `τ > 0` and poles near given points of the quadrant, a function that is free up to the
sign of the point over `∓ 1`, takes each large value at most once per pole, no small one, and
values near the two centres at most `c` times together, is the quotient of the shape of the discs
and starts at the point at which it ends.

## Main results

* `FloerAnalysis.Link.exists_eq_innerQuotient`: the identity.
-/

open Complex Filter Topology Set Bornology

noncomputable section

namespace FloerAnalysis.Link

/-- The preimages of values near a centre are those of the function with its sign. -/
theorem eventually_preimage_mul_le {s k k' : ℂ} (hs : s ≠ 0) (hk : s * k = k') {G : ℂ → ℂ}
    {T : Set ℂ} {n : ℕ}
    (h : ∀ᶠ w in 𝓝 k, {z ∈ T | G z = w}.Finite ∧ {z ∈ T | G z = w}.ncard ≤ n) :
    ∀ᶠ w in 𝓝 k', {z ∈ T | s * G z = w}.Finite ∧ {z ∈ T | s * G z = w}.ncard ≤ n := by
  have ht : Tendsto (fun w => s⁻¹ * w) (𝓝 k') (𝓝 k) :=
    (continuous_const.mul continuous_id).tendsto' _ _ (by simp [← hk, inv_mul_cancel_left₀ hs])
  filter_upwards [ht.eventually h] with w hw
  simpa [← eq_inv_mul_iff_mul_eq₀ hs] using hw

/-- **The identity.** -/
theorem exists_eq_innerQuotient {c : ℕ} {p : Fin c → ℂ} (hp : Function.Injective p)
    (hq : ∀ i, p i ∈ quadrant) (a : Bool) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ᶠ q in 𝓝 p, ∀ (G : ℂ → ℂ) (nA nB : ℕ),
      IsFreeFunction (if a then -τ else τ) (Finset.univ.image q) (fun z => innerSign a * G z) →
      nA + nB ≤ c →
      (∀ᶠ w in cobounded ℂ,
        {z ∈ quadrant \ ↑(Finset.univ.image q) | innerSign a * G z = w}.Finite ∧
          {z ∈ quadrant \ ↑(Finset.univ.image q) | innerSign a * G z = w}.ncard ≤ c) →
      (∀ᶠ w in 𝓝 (0 : ℂ), {z ∈ quadrant \ ↑(Finset.univ.image q) | innerSign a * G z = w} = ∅) →
      (∀ᶠ w in 𝓝 (-I / (τ : ℂ)), {z ∈ quadrant \ ↑(Finset.univ.image q) | G z = w}.Finite ∧
        {z ∈ quadrant \ ↑(Finset.univ.image q) | G z = w}.ncard ≤ nA) →
      (∀ᶠ w in 𝓝 ((τ : ℂ) * I), {z ∈ quadrant \ ↑(Finset.univ.image q) | G z = w}.Finite ∧
        {z ∈ quadrant \ ↑(Finset.univ.image q) | G z = w}.ncard ≤ nB) →
      G 0 = innerSign a ∧ ∃ x : Fin (2 * c) → ℝ,
        (∀ z ∈ closedQuadrant,
          freePoly (innerWeight a τ) x z = 0 ↔ z ∈ Finset.univ.image q) ∧
        EqOn G (innerQuotient a τ x) (closedQuadrant \ ↑(Finset.univ.image q)) := by
  obtain ⟨X, -, -, hX⟩ := exists_freeQuotient hp hq
  rw [nhds_prod_eq] at hX
  have hs : innerSign a ≠ 0 := by cases a <;> simp [innerSign]
  have hss : innerSign a * innerSign a = 1 := by cases a <;> simp [innerSign]
  have ht : Tendsto (fun τ : ℝ => if a then -τ else τ) (𝓝[>] 0) (𝓝 0) := by
    cases a
    · exact nhdsWithin_le_nhds
    · exact ((continuous_neg (G := ℝ)).tendsto' 0 0 neg_zero).mono_left nhdsWithin_le_nhds
  filter_upwards [ht.eventually hX.curry, self_mem_nhdsWithin] with τ hτ' (hτ : 0 < τ)
  filter_upwards [hτ'] with q hq'
  intro G nA nB hG hsum hI h0 hA hB
  obtain ⟨-, -, hzero, huniq⟩ := hq'
  have hγ : (1 : ℂ) - ((if a then -τ else τ : ℝ) : ℂ) * I = innerWeight a τ := by
    cases a <;> simp [innerWeight, sub_eq_add_neg]
  rw [hγ] at hzero huniq
  have hτ0 : (if a then -τ else τ : ℝ) ≠ 0 := by cases a <;> simp [hτ.ne']
  have hA' := eventually_preimage_mul_le (k' := -I / ((if a then -τ else τ : ℝ) : ℂ)) hs
    (by cases a <;> simp [innerSign]; ring) hA
  have hB' := eventually_preimage_mul_le (k' := ((if a then -τ else τ : ℝ) : ℂ) * I) hs
    (by cases a <;> simp [innerSign]) hB
  obtain ⟨h1, heq⟩ := huniq hτ0 (fun z => innerSign a * G z) c 0 nA nB hG (by omega) hI
    (h0.mono fun w hw => by rw [hw]; simp) hA' hB'
  refine ⟨by rw [← one_mul (G 0), ← hss, mul_assoc, h1, mul_one], _, hzero, fun z hz => ?_⟩
  rw [innerQuotient_eq, ← heq hz, ← mul_assoc, hss, one_mul]

end FloerAnalysis.Link

end
