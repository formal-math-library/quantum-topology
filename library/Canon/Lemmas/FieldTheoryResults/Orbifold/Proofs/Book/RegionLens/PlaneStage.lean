/-
One smooth move of the apex of a fan.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.PlaneFan
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Model.Slit
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# One smooth move of an apex

An apex moves along a smooth path over a fan.  Over a bounded open set of points, heights and
parameters the piecewise linear moves are rounded by radii with small Lipschitz constants: the
rounded moves are smooth there with positive Jacobian, injective below the apex, take every slice
of the set onto the same points as the piecewise linear ones and equal them off the set and on
the prescribed flat places; where the apex has not moved they are the identity.

## Main results

* `FieldTheoryResults.Orbifold.Fan.exists_smoothMove`: the rounded moves.
-/

open Set Filter Topology Function
open scoped ContDiff NNReal

noncomputable section

namespace FieldTheoryResults.Orbifold.Fan

variable {T : ℂ} {v : ℕ → ℂ} {m : ℕ}

/-- Two increasing functions with the values at the ends in common, equal off a set, have the
same values on the set. -/
theorem exists_mem_of_eq_off {ψ φ : ℝ → ℝ} {a b : ℝ} {A : Set ℝ} (ha : a < 0) (hb : 0 < b)
    (hψ : StrictMonoOn ψ (Icc a b)) (hφ : ContinuousOn φ (Icc a b)) (h0 : (0 : ℝ) ∈ A)
    (hea : ψ a = φ a) (heb : ψ b = φ b) (he : ∀ τ ∈ Icc a b, τ ∉ A → ψ τ = φ τ) :
    ∃ τ ∈ A, φ τ = ψ 0 := by
  have hmem : (0 : ℝ) ∈ Icc a b := ⟨ha.le, hb.le⟩
  have hlo := hψ (left_mem_Icc.2 (ha.trans hb).le) hmem ha
  have hhi := hψ hmem (right_mem_Icc.2 (ha.trans hb).le) hb
  rw [hea] at hlo
  rw [heb] at hhi
  obtain ⟨τ, hτ, e⟩ := intermediate_value_Ioo (ha.trans hb).le hφ
    (show ψ 0 ∈ Ioo (φ a) (φ b) from ⟨hlo, hhi⟩)
  refine ⟨τ, ?_, e⟩
  by_contra hA
  have hτ' := Ioo_subset_Icc_self hτ
  have := hψ.injOn hτ' hmem ((he τ hτ' hA).trans e)
  exact hA (this ▸ h0)

/-- A bounded open part of a line through the origin has ends outside. -/
theorem exists_line_ends {A : Set ℝ} (hA : IsOpen A) (h0 : (0 : ℝ) ∈ A)
    (hb : Bornology.IsBounded A) :
    ∃ a b, a < 0 ∧ 0 < b ∧ a ∉ A ∧ b ∉ A ∧ a ∈ closure A ∧ b ∈ closure A := by
  have hne : A.Nonempty := ⟨0, h0⟩
  have hbb := hb.bddBelow
  have hba := hb.bddAbove
  have hinf : sInf A ∉ A := fun h => by
    obtain ⟨ε, hε, hε'⟩ := Metric.isOpen_iff.1 hA _ h
    have hm : sInf A - ε / 2 ∈ A := hε' (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos] <;> linarith)
    linarith [csInf_le hbb hm]
  have hsup : sSup A ∉ A := fun h => by
    obtain ⟨ε, hε, hε'⟩ := Metric.isOpen_iff.1 hA _ h
    have hm : sSup A + ε / 2 ∈ A := hε' (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg] <;> linarith)
    linarith [le_csSup hba hm]
  exact ⟨sInf A, sSup A, (csInf_le hbb h0).lt_of_ne fun e => hinf (by rwa [e]),
    (le_csSup hba h0).lt_of_ne fun e => hsup (by rwa [← e]), hinf, hsup,
    csInf_mem_closure hne hbb, csSup_mem_closure hne hba⟩

/-- The determinant of a map that adds a multiple of `Δ`. -/
theorem det_id_add (μ : ℂ →L[ℝ] ℝ) (Δ : ℂ) :
    (ContinuousLinearMap.id ℝ ℂ + μ.smulRight Δ).det = 1 + μ Δ := by
  rw [DefectTQFT.SurgeryHQFT.OpenBook.Model.det_eq]
  have e : μ Δ = Δ.re * μ 1 + Δ.im * μ Complex.I := by
    conv_lhs => rw [← Complex.re_add_im Δ]
    rw [map_add, ← Complex.real_smul, map_smul,
      show (Δ.re : ℂ) = Δ.re • (1 : ℂ) by simp, map_smul]
    simp
  rw [e]
  simp
  ring

variable (T v m) in
/-- The margin of the rates to the apex `T'`. -/
def margin (T' : ℂ) : ℝ :=
  min 1 ((Finset.range (m + 2)).inf' (Finset.nonempty_range_iff.2 (Nat.succ_ne_zero _))
    fun k => 1 + pieceSlope T v m k (T' - T))

theorem IsFan.margin_pos (hF : IsFan T v m) {T' : ℂ} (hF' : IsFan T' v m) :
    0 < margin T v m T' :=
  lt_min one_pos ((Finset.lt_inf'_iff _).2 fun _ hk =>
    hF.one_add_pieceSlope_pos hF' (by simpa [Nat.lt_succ_iff] using hk))

theorem margin_le (T' : ℂ) :
    margin T v m T' ≤ 1 ∧ ∀ k ≤ m + 1, margin T v m T' - 1 ≤ pieceSlope T v m k (T' - T) := by
  refine ⟨min_le_left _ _, fun k hk => ?_⟩
  have := Finset.inf'_le (fun k => 1 + pieceSlope T v m k (T' - T))
    (Finset.mem_range.2 (show k < m + 2 by omega))
  have hm : margin T v m T' ≤ 1 + pieceSlope T v m k (T' - T) := (min_le_right _ _).trans this
  linarith

theorem continuous_margin : Continuous (margin T v m) := by
  unfold margin
  refine continuous_const.min (Continuous.finset_inf'_apply _ fun k _ => ?_)
  unfold pieceSlope
  fun_prop

/-- The move is continuous in everything. -/
theorem continuous_move {E : Type*} [TopologicalSpace E] {ρ σ : E → ℝ} {w T' : E → ℂ}
    (hρ : Continuous ρ) (hσ : Continuous σ) (hw : Continuous w) (hT' : Continuous T') :
    Continuous fun y => move T v m (T' y) (ρ y) (σ y) (w y) :=
  hw.add ((continuous_softPos.comp (hσ.prodMk (continuous_hat.comp (hρ.prodMk hw)))).smul
    (hT'.sub continuous_const))

/-- A smooth function supported by a bounded open set, Lipschitz. -/
theorem exists_support_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} (hs : IsOpen s) (hb : Bornology.IsBounded s) :
    ∃ (f : E → ℝ) (K : ℝ≥0), f.support = s ∧ ContDiff ℝ ∞ f ∧ LipschitzWith K f ∧
      ∀ x, f x ∈ Icc (0 : ℝ) 1 := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨f, hsupp, hf, hran⟩ := hs.exists_contDiff_support_eq (n := (⊤ : ℕ∞))
  have hc : HasCompactSupport f := by
    rw [HasCompactSupport, tsupport, hsupp]
    exact hb.isCompact_closure
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hf (by simp)
  exact ⟨f, K, hsupp, hf, hK, fun x => hran (mem_range_self x)⟩

/-- **The rounded moves of an apex along a path.** -/
theorem IsFan.exists_smoothMove (hF : IsFan T v m) {T' : ℝ → ℂ} (hT' : ContDiff ℝ ∞ T')
    {J : Set ℝ} (hJ : IsCompact J) (hF' : ∀ s ∈ J, IsFan (T' s) v m) {U : Set (ℂ × ℝ × ℝ)}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUT : ∀ q ∈ U, q.1.im < T.im) {C : Set ℂ}
    (hC : IsClosed C) (hCk : ∀ w ∈ C, (∀ j ≤ m, side T v j w ≠ 0) ∧ hat T v m 0 w ≠ 0)
    {D : Set (ℂ × ℝ)} (hD : IsCompact D) (hDk : ∀ r ∈ D, hat T v m 0 r.1 < 0) :
    ∃ G : ℂ × ℝ × ℝ → ℂ, Continuous G ∧
      (∀ q, q ∉ U ∨ q.1 ∈ C ∨ (q.1, q.2.2) ∈ D → G q = move T v m (T' q.2.2) 0 0 q.1) ∧
      (∀ q, T' q.2.2 = T → G q = q.1) ∧
      ContDiffOn ℝ ∞ G U ∧
      ∀ s ∈ J, ∀ z,
        InjOn (fun w => G (w, z, s)) {w | w.im ≤ T.im} ∧
        (fun w => G (w, z, s)) '' {w | (w, z, s) ∈ U} =
          move T v m (T' s) 0 0 '' {w | (w, z, s) ∈ U} ∧
        ∀ w, (w, z, s) ∈ U → 0 < (fderiv ℝ (fun w => G (w, z, s)) w).det := by
  set E := ∑ j ∈ Finset.range (m + 1), |jump T v m j| with hE
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hDc : IsClosed D := hD.isClosed
  -- the two supports
  have hUρ : IsOpen (U ∩ {q | q.1 ∉ C}) :=
    hU.inter (hC.isOpen_compl.preimage continuous_fst)
  have hUσ : IsOpen (U ∩ {q | q.1 ∉ C ∧ (q.1, q.2.2) ∉ D}) :=
    hU.inter ((hC.isOpen_compl.preimage continuous_fst).inter
      (hDc.isOpen_compl.preimage (by fun_prop)))
  obtain ⟨f, K, hfs, hf, hfK, hf01⟩ :=
    exists_support_lipschitz hUρ (hUb.subset inter_subset_left)
  obtain ⟨f', K', hfs', hf', hfK', -⟩ :=
    exists_support_lipschitz hUσ (hUb.subset inter_subset_left)
  -- uniform margins
  obtain ⟨c, hc0, hc⟩ : ∃ c, 0 < c ∧ ∀ s ∈ J, c ≤ margin T v m (T' s) := by
    rcases J.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, fun s hs => hs.elim⟩
    · obtain ⟨s₀, hs₀, hmin⟩ := hJ.exists_isMinOn hne
        (continuous_margin.comp hT'.continuous).continuousOn
      exact ⟨_, hF.margin_pos (hF' s₀ hs₀), fun s hs => hmin hs⟩
  obtain ⟨Δ₀, hΔ₀⟩ := hJ.exists_bound_of_continuousOn
    (hT'.continuous.sub continuous_const).continuousOn (f := fun s => T' s - T)
  obtain ⟨η, hη, hηD⟩ : ∃ η, 0 < η ∧ ∀ r ∈ D, hat T v m 0 r.1 ≤ -η := by
    rcases D.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, fun r hr => hr.elim⟩
    · obtain ⟨r₀, hr₀, hmax⟩ := hD.exists_isMaxOn hne
        (continuous_hat.comp (continuous_const.prodMk continuous_fst)).continuousOn
        (f := fun r : ℂ × ℝ => hat T v m 0 r.1)
      exact ⟨_, neg_pos.2 (hDk r₀ hr₀), fun r hr => by rw [neg_neg]; exact hmax hr⟩
  obtain ⟨ε, hε, hεL, hεη⟩ : ∃ ε, 0 < ε ∧
      (E + 1) * (ε * ((K : ℝ) + K' + 1) * (|Δ₀| + 1)) < c ∧ E * ε < η := by
    set P := (E + 1) * (((K : ℝ) + K' + 1) * (|Δ₀| + 1))
    have hP : 0 < P := by positivity
    refine ⟨min (c / (2 * P)) (η / (2 * (E + 1))), by positivity, ?_, ?_⟩
    · calc (E + 1) * (min (c / (2 * P)) (η / (2 * (E + 1))) * ((K : ℝ) + K' + 1) * (|Δ₀| + 1))
          = min (c / (2 * P)) (η / (2 * (E + 1))) * P := by simp only [P]; ring
        _ ≤ c / (2 * P) * P := mul_le_mul_of_nonneg_right (min_le_left _ _) hP.le
        _ < c := by field_simp; norm_num
    · calc E * min (c / (2 * P)) (η / (2 * (E + 1))) ≤ (E + 1) * (η / (2 * (E + 1))) :=
            mul_le_mul (by linarith) (min_le_right _ _) (by positivity) (by positivity)
        _ < η := by field_simp; norm_num
  set ρ : ℂ × ℝ × ℝ → ℝ := fun q => ε * f q with hρ
  set σ : ℂ × ℝ × ℝ → ℝ := fun q => ε * f' q with hσ
  set G : ℂ × ℝ × ℝ → ℂ := fun q => move T v m (T' q.2.2) (ρ q) (σ q) q.1 with hG
  have hf0 : ∀ q, q ∉ U ∩ {q | q.1 ∉ C} → f q = 0 := fun q hq => by
    rw [← notMem_support, hfs]
    exact hq
  have hf0' : ∀ q, q ∉ U ∩ {q | q.1 ∉ C ∧ (q.1, q.2.2) ∉ D} → f' q = 0 := fun q hq => by
    rw [← notMem_support, hfs']
    exact hq
  have hneg : ∀ q : ℂ × ℝ × ℝ, (q.1, q.2.2) ∈ D → hat T v m (ρ q) q.1 < 0 := fun q hq => by
    have h := (abs_le.1 (abs_hat_radius_le (T := T) (v := v) (m := m) (ρ q) 0 q.1)).2
    have hb : |ρ q - 0| / 2 ≤ ε := by
      rw [sub_zero, abs_of_nonneg (mul_nonneg hε.le (hf01 q).1)]
      linarith [mul_le_mul_of_nonneg_left (hf01 q).2 hε.le, mul_nonneg hε.le (hf01 q).1]
    linarith [hηD _ hq, mul_le_mul_of_nonneg_left hb hE0]
  have hflat : ∀ q, q ∉ U ∨ q.1 ∈ C ∨ (q.1, q.2.2) ∈ D →
      G q = move T v m (T' q.2.2) 0 0 q.1 := fun q hq => by
    have hs0 : σ q = 0 := by
      simp only [hσ, hf0' q fun h => hq.elim (fun h' => h' h.1)
        fun h' => h'.elim h.2.1 h.2.2, mul_zero]
    by_cases hr : q ∈ U ∩ {q | q.1 ∉ C}
    · have hqD : (q.1, q.2.2) ∈ D :=
        (hq.resolve_left fun h => h hr.1).resolve_left fun h => hr.2 h
      simp only [hG, move, hs0, softPos_zero, max_eq_left (hneg q hqD).le,
        max_eq_left (hDk _ hqD).le]
    · simp only [hG, hs0, hρ, hf0 q hr, mul_zero]
  -- the moves increase along their lines
  have hline : ∀ s ∈ J, ∀ z (p : ℂ) (t : ℝ), 0 ≤ t → p.im ≤ T.im →
      (p + t • (T' s - T)).im ≤ T.im →
      (c - (E + 1) * (ε * ((K : ℝ) + K' + 1) * (|Δ₀| + 1))) * t ≤
        t + softPos (σ (p + t • (T' s - T), z, s))
            (hat T v m (ρ (p + t • (T' s - T), z, s)) (p + t • (T' s - T))) -
          softPos (σ (p, z, s)) (hat T v m (ρ (p, z, s)) p) := by
    intro s hs z p t ht hp hq
    set Δ := T' s - T
    have hbound : ∀ {g : ℂ × ℝ × ℝ → ℝ} {L : ℝ≥0}, LipschitzWith L g → (L : ℝ) ≤ K + K' + 1 →
        |ε * g (p, z, s) - ε * g (p + t • Δ, z, s)| ≤
          ε * ((K : ℝ) + K' + 1) * (|Δ₀| + 1) * t := by
      intro g L hg hL
      rw [← mul_sub, abs_mul, abs_of_pos hε, mul_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hε.le
      have hd : dist (p, z, s) (p + t • Δ, z, s) ≤ (|Δ₀| + 1) * t := by
        rw [dist_prod_same_right, dist_self_add_right, norm_smul, Real.norm_of_nonneg ht,
          mul_comm]
        exact mul_le_mul_of_nonneg_right
          ((hΔ₀ s hs).trans (by linarith [le_abs_self Δ₀])) ht
      calc |g (p, z, s) - g (p + t • Δ, z, s)| ≤ L * dist (p, z, s) (p + t • Δ, z, s) :=
            hg.dist_le_mul _ _
        _ ≤ ((K : ℝ) + K' + 1) * ((|Δ₀| + 1) * t) :=
            mul_le_mul hL hd dist_nonneg (by positivity)
    refine le_trans ?_ (hF.le_move_line (c := margin T v m (T' s))
      (L := ε * ((K : ℝ) + K' + 1) * (|Δ₀| + 1)) (margin_le _).1 (margin_le _).2 ht hp hq
      (hbound hfK (by linarith [K'.coe_nonneg])) (hbound hfK' (by linarith [K.coe_nonneg])))
    exact mul_le_mul_of_nonneg_right (sub_le_sub_right (hc s hs) _) ht
  have hc' : 0 < c - (E + 1) * (ε * ((K : ℝ) + K' + 1) * (|Δ₀| + 1)) := sub_pos.2 hεL
  have hsm : ∀ q ∈ U, ContDiffAt ℝ ∞ G q := fun q hq => by
    refine contDiffAt_move (contDiffAt_const.mul hf.contDiffAt)
      (contDiffAt_const.mul hf'.contDiffAt) contDiffAt_fst
      (hT'.contDiffAt.comp q (by fun_prop)) ?_ ?_
    · by_cases hqC : q.1 ∈ C
      · exact Or.inr (hCk _ hqC).1
      · refine Or.inl (mul_ne_zero hε.ne' ?_)
        rw [← mem_support, hfs]
        exact ⟨hq, hqC⟩
    · by_cases hqC : q.1 ∈ C
      · right
        simp only [hρ, hf0 q fun h => h.2 hqC, mul_zero]
        exact (hCk _ hqC).2
      by_cases hqD : (q.1, q.2.2) ∈ D
      · exact Or.inr (hneg q hqD).ne
      · refine Or.inl (mul_ne_zero hε.ne' ?_)
        rw [← mem_support, hfs']
        exact ⟨hq, hqC, hqD⟩
  refine ⟨G, continuous_move (continuous_const.mul hf.continuous)
      (continuous_const.mul hf'.continuous) continuous_fst (hT'.continuous.comp (by fun_prop)),
    hflat, fun q hq => by simp [hG, move, hq], fun q hq => (hsm q hq).contDiffWithinAt,
    fun s hs z => ?_⟩
  set Δ := T' s - T with hΔ
  set u : ℂ → ℝ := fun w => softPos (σ (w, z, s)) (hat T v m (ρ (w, z, s)) w) with hu
  have hGu : ∀ w, G (w, z, s) = w + u w • Δ := fun w => rfl
  refine ⟨fun p hp q hq e => ?_, ?_, fun w hw => ?_⟩
  · -- injective
    simp only [hGu] at e
    rcases le_total (u q) (u p) with h | h
    · have eq : q = p + (u p - u q) • Δ := by rw [sub_smul]; linear_combination (norm := module) -e
      have h' := hline s hs z p (u p - u q) (sub_nonneg.2 h) hp (eq ▸ hq)
      rw [← eq] at h'
      have : u p - u q = 0 := by nlinarith
      rw [eq, this, zero_smul, add_zero]
    · have eq : p = q + (u q - u p) • Δ := by rw [sub_smul]; linear_combination (norm := module) e
      have h' := hline s hs z q (u q - u p) (sub_nonneg.2 h) hq (eq ▸ hp)
      rw [← eq] at h'
      have : u q - u p = 0 := by nlinarith
      rw [eq, this, zero_smul, add_zero]
  · -- the image of a slice
    rcases eq_or_ne Δ 0 with hΔ0 | hΔ0
    · refine image_congr fun w _ => ?_
      show w + _ • Δ = w + _ • (T' s - T)
      rw [← hΔ, hΔ0, smul_zero, smul_zero]
    set u₀ : ℂ → ℝ := fun w => softPos 0 (hat T v m 0 w) with hu₀
    have hFu : ∀ w, move T v m (T' s) 0 0 w = w + u₀ w • Δ := fun w => rfl
    have huc : Continuous u := continuous_softPos.comp
      (((continuous_const.mul hf'.continuous).comp (by fun_prop)).prodMk
        (continuous_hat.comp (((continuous_const.mul hf.continuous).comp (by fun_prop)).prodMk
          continuous_id)))
    have hu₀c : Continuous u₀ :=
      continuous_softPos.comp (continuous_const.prodMk
        (continuous_hat.comp (continuous_const.prodMk continuous_id)))
    have hoff : ∀ w, (w, z, s) ∉ U → u w = u₀ w := fun w hw => by
      have := hflat (w, z, s) (Or.inl hw)
      rw [hGu, hFu] at this
      exact smul_left_injective ℝ hΔ0 (add_left_cancel this)
    -- every line of the displacement meets both images in the same points
    have main : ∀ w, (w, z, s) ∈ U →
        (∃ w', (w', z, s) ∈ U ∧ w' + u₀ w' • Δ = w + u w • Δ) ∧
          ∃ w', (w', z, s) ∈ U ∧ w' + u w' • Δ = w + u₀ w • Δ := by
      intro w hw
      set A : Set ℝ := {τ | (w + τ • Δ, z, s) ∈ U}
      have hA : IsOpen A := hU.preimage (by fun_prop)
      have h0 : (0 : ℝ) ∈ A := by simpa [A] using hw
      have hAb : Bornology.IsBounded A := by
        obtain ⟨R, hR⟩ := hUb.subset_closedBall 0
        refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := (R + ‖w‖) / ‖Δ‖)).subset
          fun τ hτ => ?_
        have h1 := hR hτ
        rw [mem_closedBall_zero_iff] at h1 ⊢
        have h2 : ‖w + τ • Δ‖ ≤ R := (norm_fst_le (w + τ • Δ, z, s)).trans h1
        rw [le_div_iff₀ (norm_pos_iff.2 hΔ0), ← norm_smul]
        calc ‖τ • Δ‖ = ‖w + τ • Δ - w‖ := by rw [add_sub_cancel_left]
          _ ≤ ‖w + τ • Δ‖ + ‖w‖ := norm_sub_le _ _
          _ ≤ R + ‖w‖ := by linarith
      obtain ⟨a, b, ha, hb, haA, hbA, hac, hbc⟩ := exists_line_ends hA h0 hAb
      have hcl : closure A ⊆ {τ | (w + τ • Δ).im ≤ T.im} :=
        closure_minimal (fun τ hτ => (hUT _ hτ).le) (isClosed_le (by fun_prop) continuous_const)
      have hin : ∀ τ ∈ Icc a b, (w + τ • Δ).im ≤ T.im := fun τ hτ => by
        have h1 : (w + a • Δ).im ≤ T.im := hcl hac
        have h2 : (w + b • Δ).im ≤ T.im := hcl hbc
        simp only [Complex.add_im, Complex.smul_im, smul_eq_mul] at h1 h2 ⊢
        rcases le_total 0 Δ.im with h | h <;> nlinarith [hτ.1, hτ.2]
      have hmono : ∀ g : ℂ → ℝ, (∀ p t, 0 ≤ t → p.im ≤ T.im → (p + t • Δ).im ≤ T.im →
          ∃ c₁, 0 < c₁ ∧ c₁ * t ≤ t + g (p + t • Δ) - g p) →
          StrictMonoOn (fun τ => τ + g (w + τ • Δ)) (Icc a b) := fun g hg τ hτ τ' hτ' hlt => by
        have e : w + τ • Δ + (τ' - τ) • Δ = w + τ' • Δ := by rw [sub_smul]; abel
        obtain ⟨c₁, hc₁, h⟩ := hg (w + τ • Δ) (τ' - τ) (sub_nonneg.2 hlt.le) (hin τ hτ)
          (e ▸ hin τ' hτ')
        rw [e] at h
        show τ + g (w + τ • Δ) < τ' + g (w + τ' • Δ)
        linarith [mul_pos hc₁ (sub_pos.2 hlt)]
      have hψ := hmono u fun p t ht hp hq => ⟨_, hc', hline s hs z p t ht hp hq⟩
      have hφ := hmono u₀ fun p t ht hp hq => ⟨margin T v m (T' s), hF.margin_pos (hF' s hs), by
        simpa using hF.le_move_line (L := 0) (ρ := 0) (ρ' := 0) (σ := 0) (σ' := 0)
          (margin_le _).1 (margin_le _).2 ht hp hq (by simp) (by simp)⟩
      have hψc : ContinuousOn (fun τ => τ + u (w + τ • Δ)) (Icc a b) :=
        (continuous_id.add (huc.comp (by fun_prop))).continuousOn
      have hφc : ContinuousOn (fun τ => τ + u₀ (w + τ • Δ)) (Icc a b) :=
        (continuous_id.add (hu₀c.comp (by fun_prop))).continuousOn
      have he : ∀ τ, τ ∉ A → τ + u (w + τ • Δ) = τ + u₀ (w + τ • Δ) := fun τ hτ => by
        rw [hoff _ hτ]
      constructor
      · obtain ⟨τ, hτ, e⟩ := exists_mem_of_eq_off ha hb hψ hφc h0 (he a haA) (he b hbA)
          fun τ _ => he τ
        refine ⟨w + τ • Δ, hτ, ?_⟩
        simp only [zero_smul, add_zero, zero_add] at e
        rw [add_assoc, ← add_smul, e]
      · obtain ⟨τ, hτ, e⟩ := exists_mem_of_eq_off ha hb hφ hψc h0 (he a haA).symm
          (he b hbA).symm fun τ _ h => (he τ h).symm
        refine ⟨w + τ • Δ, hτ, ?_⟩
        simp only [zero_smul, add_zero, zero_add] at e
        rw [add_assoc, ← add_smul, e]
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨w', hw', e⟩ := (main w hw).1
      exact ⟨w', hw', by rw [hFu, e, ← hGu]⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨w', hw', e⟩ := (main w hw).2
      exact ⟨w', hw', by rw [hFu, ← e]; exact hGu w'⟩
  · -- positive
    have hwT := hUT _ hw
    have hGs : ContDiffAt ℝ ∞ (fun w => G (w, z, s)) w :=
      ContDiffAt.comp (f := fun p : ℂ => (p, z, s)) w (hsm _ hw) (by fun_prop)
    rcases eq_or_ne Δ 0 with hΔ0 | hΔ0
    · have e : (fun w => G (w, z, s)) = id := funext fun p => by
        rw [hGu, hΔ0, smul_zero, add_zero, id]
      rw [e, fderiv_id, DefectTQFT.SurgeryHQFT.OpenBook.Model.det_eq]
      simp
    -- `u` is read off from the move
    have hu' : DifferentiableAt ℝ u w := by
      have hre : ∀ p, u p * (Δ.re ^ 2 + Δ.im ^ 2) =
          (G (p, z, s) - p).re * Δ.re + (G (p, z, s) - p).im * Δ.im := fun p => by
        rw [hGu, add_sub_cancel_left]
        simp
        ring
      have hN : Δ.re ^ 2 + Δ.im ^ 2 ≠ 0 := by
        have := Complex.normSq_pos.2 hΔ0
        rw [Complex.normSq_apply] at this
        nlinarith
      have e : u = fun p => ((G (p, z, s) - p).re * Δ.re + (G (p, z, s) - p).im * Δ.im) /
          (Δ.re ^ 2 + Δ.im ^ 2) := funext fun p => by rw [← hre, mul_div_cancel_right₀ _ hN]
      rw [e]
      have hd := (hGs.differentiableAt (by simp)).sub differentiableAt_fun_id
      simp only [div_eq_mul_inv]
      exact (((Complex.reCLM.differentiableAt.comp w hd).mul_const Δ.re).add
        ((Complex.imCLM.differentiableAt.comp w hd).mul_const Δ.im)).mul_const
          (Δ.re ^ 2 + Δ.im ^ 2)⁻¹
    have hfd : HasFDerivAt (fun w => G (w, z, s))
        (ContinuousLinearMap.id ℝ ℂ + (fderiv ℝ u w).smulRight Δ) w :=
      ((hasFDerivAt_id w).add (hu'.hasFDerivAt.smul_const Δ)).congr_of_eventuallyEq
        (Eventually.of_forall hGu)
    rw [hfd.fderiv, det_id_add]
    have hray : HasDerivAt (fun τ : ℝ => w + τ • Δ) Δ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Δ).const_add w
    have hψ : HasDerivAt (fun τ : ℝ => τ + u (w + τ • Δ)) (1 + fderiv ℝ u w Δ) 0 :=
      (hasDerivAt_id (0 : ℝ)).add (hu'.hasFDerivAt.comp_hasDerivAt_of_eq 0 hray (by simp))
    refine hc'.trans_le (ge_of_tendsto hψ.tendsto_slope_zero_right ?_)
    have hnear : ∀ᶠ τ : ℝ in 𝓝[>] 0, (w + τ • Δ).im ≤ T.im :=
      nhdsWithin_le_nhds (((show Continuous fun τ : ℝ => (w + τ • Δ).im by fun_prop).continuousAt
        (x := 0) |>.eventually_lt continuousAt_const (by simpa using hwT)).mono fun τ => le_of_lt)
    filter_upwards [hnear, self_mem_nhdsWithin] with τ hτ (hτ0 : 0 < τ)
    have := hline s hs z w τ hτ0.le hwT.le hτ
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
    rw [inv_mul_eq_div, le_div_iff₀ hτ0]
    simpa [hu] using this

end FieldTheoryResults.Orbifold.Fan

end
