/-
A field of linear maps carrying one value of a family of complex structures to all the others.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Transport of complex structures

Let `I(z)` be a smooth family of linear maps of square `-1` on a compact set `K` that is
star-shaped at `0`.  For nearby values `J`, `J'` the map `(1 - J' J) / 2` is invertible and
carries `J` to `J'`, so the product of these maps along a fine subdivision of the segment from
`0` to `z` is a smooth field `Θ(z)` of invertible maps with `Θ(z) I(0) = I(z) Θ(z)`.  On the
strip the time is first clamped, and the field becomes independent of `t` near both ends.

## Main results

* `FloerAnalysis.IndexBridge.exists_intertwiner`: the field on a star-shaped compact set.
* `FloerAnalysis.IndexBridge.exists_static_intertwiner`: the field on the strip times a ball.
-/

open Set Metric
open scoped ContDiff Topology

noncomputable section

namespace FloerAnalysis.IndexBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The step `(1 - J' J) / 2` from `J` to `J'`. -/
def stepMap (J' J : E →L[ℝ] E) : E →L[ℝ] E :=
  (2⁻¹ : ℝ) • (1 - J' * J)

/-- The step carries `J` to `J'`. -/
theorem stepMap_mul {J' J : E →L[ℝ] E} (hJ' : J' * J' = -1) (hJ : J * J = -1) :
    stepMap J' J * J = J' * stepMap J' J := by
  rw [stepMap, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, mul_assoc, hJ,
    ← mul_assoc, hJ', mul_neg, mul_one, neg_mul, one_mul]
  abel_nf

/-- The step between close structures is invertible. -/
theorem isUnit_stepMap [CompleteSpace E] {J' J : E →L[ℝ] E} (hJ : J * J = -1)
    (h : ‖(J' - J) * J‖ < 2) : IsUnit (stepMap J' J) := by
  have he : stepMap J' J = 1 - (2⁻¹ : ℝ) • ((J' - J) * J) := by
    rw [stepMap, sub_mul, hJ]
    module
  rw [he]
  refine isUnit_one_sub_of_norm_lt_one ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
  linarith

/-- **Transport.** On a compact set star-shaped at `0`, a smooth family of maps of square `-1`
is the image of its value at `0` under a smooth field of invertible maps. -/
theorem exists_intertwiner [CompleteSpace E] {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {K : Set Z} (hK : IsCompact K) (hstar : ∀ z ∈ K, ∀ r ∈ Icc (0 : ℝ) 1, r • z ∈ K)
    {I : Z → E →L[ℝ] E} (hI : ContDiffOn ℝ ∞ I K) (hI2 : ∀ z ∈ K, I z * I z = -1) :
    ∃ Θ : Z → E →L[ℝ] E, ContDiffOn ℝ ∞ Θ K ∧ ∀ z ∈ K, IsUnit (Θ z) ∧ Θ z * I 0 = I z * Θ z := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hI.continuousOn
  obtain ⟨B, hB⟩ := hK.isBounded.exists_norm_le
  obtain ⟨δ, hδ, hδI⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hI.continuousOn) (1 / (|M| + 1)) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (B / δ)
  have hk : ∀ k : ℕ, k ≤ N → ∃ P : Z → E →L[ℝ] E, ContDiffOn ℝ ∞ P K ∧
      ∀ z ∈ K, IsUnit (P z) ∧ P z * I 0 = I (((k : ℝ) / N) • z) * P z := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨fun _ => 1, contDiffOn_const, fun z hz => by simp⟩
    | succ k ih =>
      intro hkN
      obtain ⟨P, hP, hPK⟩ := ih (by omega)
      have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      have hmem : ∀ j : ℕ, j ≤ N → ∀ z ∈ K, ((j : ℝ) / N) • z ∈ K := fun j hj z hz =>
        hstar z hz _ ⟨by positivity, (div_le_one hN0).2 (by exact_mod_cast hj)⟩
      have hsc : ∀ j : ℕ, j ≤ N → ContDiffOn ℝ ∞ (fun z => I (((j : ℝ) / N) • z)) K := fun j hj =>
        hI.comp (contDiff_id.const_smul _).contDiffOn (hmem j hj)
      refine ⟨fun z => stepMap (I ((((k + 1 : ℕ) : ℝ) / N) • z)) (I (((k : ℝ) / N) • z)) * P z,
        ((contDiffOn_const.sub ((hsc _ hkN).clm_comp (hsc k (by omega)))).const_smul _).clm_comp hP,
        fun z hz => ?_⟩
      have hb := hI2 _ (hmem k (by omega) z hz)
      have ha := hI2 _ (hmem (k + 1) hkN z hz)
      have hclose : dist ((((k + 1 : ℕ) : ℝ) / N) • z) (((k : ℝ) / N) • z) < δ := by
        rw [dist_eq_norm, ← sub_smul, norm_smul,
          show ((k + 1 : ℕ) : ℝ) / N - (k : ℝ) / N = 1 / N by push_cast; ring, norm_div, norm_one,
          Real.norm_natCast, div_mul_eq_mul_div, one_mul, div_lt_iff₀ hN0]
        calc ‖z‖ ≤ B := hB z hz
          _ = B / δ * δ := by field_simp
          _ < N * δ := by gcongr
          _ = δ * N := mul_comm _ _
      have hlt := hδI _ (hmem _ hkN z hz) _ (hmem k (by omega) z hz) hclose
      rw [dist_eq_norm] at hlt
      have hu : IsUnit (stepMap (I ((((k + 1 : ℕ) : ℝ) / N) • z)) (I (((k : ℝ) / N) • z))) := by
        refine isUnit_stepMap hb ((norm_mul_le _ _).trans_lt ?_)
        have hMb : ‖I (((k : ℝ) / N) • z)‖ ≤ |M| + 1 :=
          (hM _ (hmem k (by omega) z hz)).trans (by linarith [le_abs_self M])
        calc _ ≤ 1 / (|M| + 1) * (|M| + 1) :=
              mul_le_mul hlt.le hMb (norm_nonneg _) (by positivity)
          _ = 1 := by field_simp
          _ < 2 := one_lt_two
      refine ⟨hu.mul (hPK z hz).1, ?_⟩
      rw [mul_assoc, (hPK z hz).2, ← mul_assoc, stepMap_mul ha hb, mul_assoc]
  obtain ⟨P, hP, hPK⟩ := hk N le_rfl
  refine ⟨P, hP, fun z hz => ⟨(hPK z hz).1, (hPK z hz).2.trans ?_⟩⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN0
  · have hz0 : z = 0 := by
      rw [← norm_le_zero_iff]
      refine (hB z hz).trans ?_
      rw [Nat.cast_zero, div_lt_iff₀ hδ, zero_mul] at hN
      exact hN.le
    simp [hz0]
  · rw [div_self (by exact_mod_cast hN0.ne'), one_smul]

/-- A smooth map of the line that is the identity on `[-a, a]`, constant beyond `±(a + 1)` and
does not bring a point from outside `[-a, a]` into it. -/
theorem exists_clamp {a : ℝ} (ha : 0 ≤ a) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ t, |χ t| ≤ a + 1) ∧ (∀ t, |t| ≤ a → χ t = t) ∧
      (∀ t, a < t → a < χ t) ∧ (∀ t, t < -a → χ t < -a) ∧
      (∀ t, a + 1 ≤ t → χ t = a + 1) ∧ ∀ t, t ≤ -(a + 1) → χ t = -(a + 1) := by
  set σ := Real.smoothTransition
  set χ : ℝ → ℝ := fun t => t + (a + 1 - t) * σ (t - a) + (-(a + 1) - t) * σ (-t - a) with hχ
  have hs : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  have hp : ∀ t, a < t → χ t = t + (a + 1 - t) * σ (t - a) := fun t ht => by
    simp [hχ, σ, Real.smoothTransition.zero_of_nonpos (show -t - a ≤ 0 by linarith)]
  have hm : ∀ t, t < -a → χ t = t + (-(a + 1) - t) * σ (-t - a) := fun t ht => by
    simp [hχ, σ, Real.smoothTransition.zero_of_nonpos (show t - a ≤ 0 by linarith)]
  have hmid : ∀ t, |t| ≤ a → χ t = t := fun t ht => by
    rw [abs_le] at ht
    simp [hχ, σ, Real.smoothTransition.zero_of_nonpos (show t - a ≤ 0 by linarith),
      Real.smoothTransition.zero_of_nonpos (show -t - a ≤ 0 by linarith)]
  have hbp : ∀ t, a < t → a < χ t ∧ χ t ≤ a + 1 ∧ (a + 1 ≤ t → χ t = a + 1) := fun t ht => by
    rw [hp t ht]
    have h0 : 0 ≤ σ (t - a) := Real.smoothTransition.nonneg _
    have h1 : σ (t - a) ≤ 1 := Real.smoothTransition.le_one _
    by_cases ht' : a + 1 ≤ t
    · have : σ (t - a) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      rw [this]
      exact ⟨by linarith, by linarith, fun _ => by ring⟩
    · exact ⟨by nlinarith, by nlinarith, fun h => absurd h ht'⟩
  have hbm : ∀ t, t < -a → χ t < -a ∧ -(a + 1) ≤ χ t ∧ (t ≤ -(a + 1) → χ t = -(a + 1)) := by
    intro t ht
    rw [hm t ht]
    have h0 : 0 ≤ σ (-t - a) := Real.smoothTransition.nonneg _
    have h1 : σ (-t - a) ≤ 1 := Real.smoothTransition.le_one _
    by_cases ht' : t ≤ -(a + 1)
    · have : σ (-t - a) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      rw [this]
      exact ⟨by linarith, by linarith, fun _ => by ring⟩
    · exact ⟨by nlinarith, by nlinarith, fun h => absurd h ht'⟩
  refine ⟨χ, ?_, fun t => abs_le.2 ?_, hmid, fun t ht => (hbp t ht).1, fun t ht => (hbm t ht).1,
    fun t ht => (hbp t (by linarith)).2.2 ht, fun t ht => (hbm t (by linarith)).2.2 ht⟩
  · exact (contDiff_id.add ((contDiff_const.sub contDiff_id).mul
      (hs.comp (contDiff_id.sub contDiff_const)))).add
      ((contDiff_const.sub contDiff_id).mul (hs.comp (contDiff_id.neg.sub contDiff_const)))
  · rcases lt_or_ge a t with h | h
    · obtain ⟨h1, h2, -⟩ := hbp t h
      exact ⟨by linarith, h2⟩
    rcases lt_or_ge t (-a) with h' | h'
    · obtain ⟨h1, h2, -⟩ := hbm t h'
      exact ⟨h2, by linarith⟩
    · rw [hmid t (abs_le.2 ⟨h', h⟩)]
      constructor <;> linarith

/-- **Transport on the strip.** For a smooth family of maps of square `-1` on the strip times a
closed ball that does not depend on `t` beyond `R`, a smooth field of invertible maps carrying
the value at `0` to all values, independent of `t` beyond `R + 1`. -/
theorem exists_static_intertwiner [FiniteDimensional ℝ E] {R r : ℝ} (hR : 0 ≤ R)
    {I : (ℝ × ℝ) × E → E →L[ℝ] E}
    (hI : ContDiffOn ℝ ∞ I ((Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ closedBall 0 r))
    (hI2 : ∀ q ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ closedBall (0 : E) r, I q * I q = -1)
    (hp : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v ∈ closedBall (0 : E) r, ∀ t t', R < t → R < t' →
      I ((s, t), v) = I ((s, t'), v))
    (hm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v ∈ closedBall (0 : E) r, ∀ t t', t < -R → t' < -R →
      I ((s, t), v) = I ((s, t'), v)) :
    ∃ Θ : (ℝ × ℝ) × E → E →L[ℝ] E,
      ContDiffOn ℝ ∞ Θ ((Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ closedBall 0 r) ∧
      (∀ q ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ closedBall (0 : E) r,
        IsUnit (Θ q) ∧ Θ q * I ((0, 0), 0) = I q * Θ q) ∧
      (∀ s v t, R + 1 ≤ t → Θ ((s, t), v) = Θ ((s, R + 1), v)) ∧
      ∀ s v t, t ≤ -(R + 1) → Θ ((s, t), v) = Θ ((s, -(R + 1)), v) := by
  have := FiniteDimensional.complete ℝ E
  set K : Set ((ℝ × ℝ) × E) := (Icc (0 : ℝ) 1 ×ˢ Icc (-(R + 1)) (R + 1)) ×ˢ closedBall 0 r
  have hK : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall _ _)
  have hsub : K ⊆ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ closedBall 0 r :=
    prod_mono (prod_mono le_rfl (subset_univ _)) le_rfl
  have hstar : ∀ z ∈ K, ∀ c ∈ Icc (0 : ℝ) 1, c • z ∈ K := by
    rintro z ⟨⟨⟨hs0, hs1⟩, ht0, ht1⟩, hv⟩ c ⟨hc0, hc1⟩
    rw [mem_closedBall_zero_iff] at hv
    refine ⟨⟨⟨mul_nonneg hc0 hs0, mul_le_one₀ hc1 hs0 hs1⟩, ?_, ?_⟩, ?_⟩
    · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      nlinarith
    · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      nlinarith
    · rw [mem_closedBall_zero_iff, Prod.smul_snd, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
      exact (mul_le_of_le_one_left (norm_nonneg _) hc1).trans hv
  obtain ⟨Θ₀, hΘs, hΘ⟩ := exists_intertwiner hK hstar (hI.mono hsub) fun z hz => hI2 z (hsub hz)
  obtain ⟨χ, hχ, hχb, hχid, hχp, hχm, hχtop, hχbot⟩ := exists_clamp hR
  set π : (ℝ × ℝ) × E → (ℝ × ℝ) × E := fun q => ((q.1.1, χ q.1.2), q.2)
  have hπ : ∀ q ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ closedBall (0 : E) r, π q ∈ K :=
    fun q hq => ⟨⟨hq.1.1, abs_le.1 (hχb _)⟩, hq.2⟩
  refine ⟨fun q => Θ₀ (π q), ?_, fun q hq => ⟨(hΘ _ (hπ q hq)).1, ?_⟩,
    fun s v t ht => ?_, fun s v t ht => ?_⟩
  · exact hΘs.comp (((contDiff_fst.fst).prodMk (hχ.comp contDiff_fst.snd)).prodMk
      contDiff_snd).contDiffOn hπ
  · have h := (hΘ _ (hπ q hq)).2
    obtain ⟨⟨s, t⟩, v⟩ := q
    obtain ⟨⟨hs, -⟩, hv⟩ := hq
    have hπq : I ((s, χ t), v) = I ((s, t), v) := by
      rcases lt_or_ge R t with h1 | h1
      · exact hp s hs v hv _ _ (hχp t h1) h1
      rcases lt_or_ge t (-R) with h2 | h2
      · exact hm s hs v hv _ _ (hχm t h2) h2
      · rw [hχid t (abs_le.2 ⟨h2, h1⟩)]
    simp only [π] at h ⊢
    rw [← hπq]
    exact h
  · simp only [π, hχtop t ht, hχtop (R + 1) le_rfl]
  · simp only [π, hχbot t ht, hχbot _ le_rfl]

end FloerAnalysis.IndexBridge
