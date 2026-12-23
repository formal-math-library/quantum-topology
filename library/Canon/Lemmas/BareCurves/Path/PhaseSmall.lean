/-
Curves in the cotangent bundle of three-space, for a small shift of the conormal of a knot.
-/
import Canon.Lemmas.BareCurves.Path.PhaseConfined

/-!
# Curves for a small shift

The zero section and the conormal of a knot meet in the knot only.  So a curve with boundary on the
zero section and on the conormal with a small shift, and with a small area, lies near the knot.

## Main result

* `BareCurves.exists_forall_mem_of_small`
-/

open Function KnotContact Manifold Metric Set SkeinCount
open FurtherProofs.OoguriVafa (partialDeriv)
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace BareCurves

/-- **For a small shift the curves lie near the knot.** -/
theorem exists_forall_mem_of_small {K : SpaceKnot} {b : ℝ → ℝ}
    {J : EndoField Phase Phase} {f : Phase → ℝ} {r R m κ : ℝ} (hK : ∀ t, ‖K 0 t‖ ≤ r)
    (hb : ContDiff ℝ ∞ b) (hb' : b.Periodic (2 * Real.pi))
    (hJ : IsSlopeFamily (fun _ => J) (fun _ => f) r R m κ) (hm : 0 < m) (hκ : 0 < κ) {U : Set Phase}
    (hU : IsOpen U) (hKU : ∀ t, (K 0 t, 0) ∈ U) (A : ℝ) : ∃ s₀ > 0, ∃ ε > 0, ∀ s ∈ Ioc 0 s₀,
      ∀ (u : BareMap ({q | q.2 = 0} ∪ knotConormal K (s • b)))
        (J' : u.carrier → EndoField Phase Phase),
        (∀ p, IsWithin phase J ε (u.toFun p) (J' p (u.toFun p)) (J (u.toFun p))) →
        u.IsHolomorphic J' → area u phase ≤ s * A → ∀ p, u.toFun p ∈ U := by
  obtain ⟨ε₁, hε₁, hε₁2, hσ⟩ := hJ.exists_forall_density_nonneg hm
  obtain ⟨c₁, hc₁, h₁⟩ := exists_forall_le_area_of_lt_norm_fst
  obtain ⟨r', hr'⟩ : ∃ r', r' = r + 1 / (4 * κ) := ⟨_, rfl⟩
  obtain ⟨R', c₂, hc₂, h₂⟩ := exists_forall_le_area_of_lt_norm_snd (K := K)
    ((norm_nonneg _).trans (hK 0)) hb hb' hJ hm hκ r'
  obtain ⟨δ, hδ, C, hC, hG⟩ := exists_forall_knotPrimitive K hb hb'
    (isCompact_closedBall (0 : Space) r')
  obtain ⟨G₀, hG₀, hG₁, hG₂⟩ := exists_zeroPrimitive
  -- points outside the neighbourhood are far from one of the threefolds
  have hp : (K 0).Periodic (2 * Real.pi) := K.periodic 0
  have hKc : IsClosed (range (K 0)) := (hp.compact_of_continuous (by positivity)
    (K.contMDiff 0).continuous).isClosed
  obtain ⟨ρ, hρ, hρS⟩ : ∃ ρ > 0, ∀ q ∈ (closedBall (0 : Space) r' ×ˢ closedBall (0 : Space) R') \ U,
      ρ ≤ max ‖q.2‖ (infDist q.1 (range (K 0))) := by
    refine (((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).diff hU).exists_forall_le'
      (continuous_snd.norm.max ((continuous_infDist_pt _).comp continuous_fst)).continuousOn
      fun q hq => ?_
    by_contra! h
    obtain ⟨h1, h2⟩ := max_le_iff.1 h
    obtain ⟨t, ht⟩ := (hKc.mem_iff_infDist_zero (range_nonempty _)).2 (h2.antisymm infDist_nonneg)
    exact hq.2 ((Prod.ext ht (norm_le_zero_iff.1 h1).symm : (K 0 t, 0) = q) ▸ hKU t)
  -- the energy in the compact part
  have hJ0 (x v) : 0 ≤ phaseForm ![v, (J x : Phase →L[ℝ] Phase) v] :=
    apply_nonneg_of_isTamed phase (hJ.isTamed 0) x v
  have hJa := (hJ.isSmoothFamily 0).isAlmostComplexStructure
  obtain ⟨M, hM, hMS⟩ : ∃ M, 0 ≤ M ∧ ∀ x ∈ closedBall (0 : Space) (r' + 1) ×ˢ
      closedBall (0 : Space) (R' + 1), ∀ v, (∀ w, |phaseForm ![v, w]| ≤
        M * √(phaseForm ![v, (J x : Phase →L[ℝ] Phase) v]) *
          √(phaseForm ![w, (J x : Phase →L[ℝ] Phase) w])) ∧
            ‖v‖ ^ 2 ≤ M * phaseForm ![v, (J x : Phase →L[ℝ] Phase) v] := by
    obtain ⟨M, hM, h⟩ := exists_forall_abs_le phase hJa (hJ.isTamed 0) (w := id) contMDiff_id
      ((isCompact_closedBall (0 : Space) (r' + 1)).prod (isCompact_closedBall (0 : Space) (R' + 1)))
    refine ⟨M, hM, fun x hx v => ⟨(h x hx).1 v, ?_⟩⟩
    have h1 := (h x hx).2 v
    rw [mfderiv_id] at h1
    exact h1
  obtain ⟨C', hC'⟩ : ∃ C', C' = 10 * M + 2 + C * (4 + |R'|) := ⟨_, rfl⟩
  obtain ⟨c₃, hc₃, h₃⟩ := exists_forall_mul_sq_le_phase Phase Phase (C := C') (hC' ▸ by positivity)
  obtain ⟨ρ', hρ'⟩ : ∃ ρ', ρ' = min (min ρ δ) 1 / 2 := ⟨_, rfl⟩
  have hρ0 : 0 < ρ' := hρ' ▸ half_pos (lt_min (lt_min hρ hδ) one_pos)
  obtain ⟨c, hc⟩ : ∃ c, c = min (min (c₁ * m / κ ^ 2) (c₂ * m)) (c₃ * ρ' ^ 2) := ⟨_, rfl⟩
  have hc0 : 0 < c := hc ▸ lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  refine ⟨min 1 (c / (|A| + 1)), lt_min one_pos (by positivity), min ε₁ (1 / (2 * (M + 1))),
    lt_min hε₁ (by positivity), fun s hs u J' hJ' hu hAu p => ?_⟩
  by_contra hpU
  have hs1 : s ≤ 1 := hs.2.trans (min_le_left _ _)
  have hAs : s * A < c := by
    have h1 := hs.2.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [le_abs_self A, hs.1]
  refine (hAu.trans_lt hAs).not_ge ?_
  have hε := lt_min hε₁ (by positivity : 0 < 1 / (2 * (M + 1)))
  have hσ' := hσ 0 ⟨le_rfl, zero_le_one⟩ _ u J'
    (fun p => isWithin_mono (hJ.isTamed 0) hε.le (min_le_left _ _) (hJ' p)) hu
  have hJ2 (q) := isWithin_mono (hJ.isTamed 0) hε.le ((min_le_left _ _).trans hε₁2) (hJ' q)
  have hεM : min ε₁ (1 / (2 * (M + 1))) * M ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hM).trans ?_
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) two_pos]
    linarith
  rw [hc]
  by_cases hp1 : r' < ‖(u.toFun p).1‖
  · have h1 := h₁ hK hJ hm hκ 0 u J' p hu hσ' hJ2 (hr' ▸ hp1)
    exact ((min_le_left _ _).trans (min_le_left _ _)).trans ((div_le_iff₀ (by positivity)).2 h1)
  by_cases hp2 : R' < ‖(u.toFun p).2‖
  · have h1 := (h₂ 0 ⟨le_rfl, zero_le_one⟩ s ⟨hs.1.le, hs1⟩ _ u J' p le_rfl hu hσ' hJ2
      (not_lt.1 hp1) hp2).1
    exact ((min_le_left _ _).trans (min_le_right _ _)).trans
      ((mul_le_mul_of_nonneg_left (hJ.le_apply 0 _) hc₂.le).trans h1)
  refine (min_le_right _ _).trans ?_
  have hp1' : (u.toFun p).1 ∈ closedBall (0 : Space) r' := mem_closedBall_zero_iff.2 (not_lt.1 hp1)
  have hp2' : (u.toFun p).2 ∈ closedBall (0 : Space) R' := mem_closedBall_zero_iff.2 (not_lt.1 hp2)
  have h2ρ : 2 * ρ' = min (min ρ δ) 1 := by
    rw [hρ']
    ring
  have hρρ : 2 * ρ' ≤ ρ := h2ρ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hρδ : 2 * ρ' ≤ δ := h2ρ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hρ1 : 2 * ρ' ≤ 1 := h2ρ.trans_le (min_le_right _ _)
  have hx1 (x : Phase) (hx : ‖x - u.toFun p‖ < 2 * ρ') : ‖x.1 - (u.toFun p).1‖ < 2 * ρ' :=
    (norm_fst_le (x - u.toFun p)).trans_lt hx
  have hx2 (x : Phase) (hx : ‖x - u.toFun p‖ < 2 * ρ') : ‖x.2 - (u.toFun p).2‖ < 2 * ρ' :=
    (norm_snd_le (x - u.toFun p)).trans_lt hx
  have hx3 (x : Phase) (hx : ‖x - u.toFun p‖ < 2 * ρ') : ‖x.1‖ ≤ r' + 1 ∧ ‖x.2‖ ≤ R' + 1 := by
    have h1 := norm_sub_norm_le x.1 (u.toFun p).1
    have h2 := norm_sub_norm_le x.2 (u.toFun p).2
    constructor <;> linarith [hx1 x hx, hx2 x hx]
  have hP (v w : Phase) : ‖v.1‖ * ‖w.2‖ ≤ ‖v‖ * ‖w‖ ∧ ‖v.2‖ * ‖w.1‖ ≤ ‖v‖ * ‖w‖ ∧
      ‖v.1‖ * ‖w.1‖ ≤ ‖v‖ * ‖w‖ :=
    ⟨mul_le_mul (norm_fst_le v) (norm_snd_le w) (norm_nonneg _) (norm_nonneg _),
      mul_le_mul (norm_snd_le v) (norm_fst_le w) (norm_nonneg _) (norm_nonneg _),
      mul_le_mul (norm_fst_le v) (norm_fst_le w) (norm_nonneg _) (norm_nonneg _)⟩
  obtain ⟨G, hG1, hG2, hG3⟩ : ∃ G : Phase → ℝ, ContDiff ℝ ∞ G ∧
      (∀ x, ‖x - u.toFun p‖ < 2 * ρ' → ∀ v w, |fderiv ℝ (fderiv ℝ G) x v w| ≤ C' * ‖v‖ * ‖w‖) ∧
        ∀ x ∈ {q | q.2 = 0} ∪ knotConormal K (s • b), ‖x - u.toFun p‖ < 2 * ρ' →
          ∀ v, fderiv ℝ G x v = ⟪x.1, v.2⟫ := by
    rcases le_max_iff.1 (hρS _ ⟨⟨hp1', hp2'⟩, hpU⟩) with h | h
    · obtain ⟨G, hG1, hG2, hG3⟩ := hG _ hp1' s ⟨hs.1.le, hs1⟩
      refine ⟨G, hG1, fun x hx v w => (hG2 x (mem_ball_iff_norm.2 ((hx1 x hx).trans_le hρδ)) v
        w).trans ?_, fun x hxL hx => hG3 x (hxL.resolve_left fun h0 => ?_)
          (mem_ball_iff_norm.2 ((hx1 x hx).trans_le hρδ))⟩
      · obtain ⟨h1, h2, h3⟩ := hP v w
        have h4 : 1 + ‖x.2‖ ≤ 2 + |R'| := by linarith [(hx3 x hx).2, le_abs_self R']
        calc _ ≤ C * (‖v‖ * ‖w‖ + ‖v‖ * ‖w‖ + (2 + |R'|) * (‖v‖ * ‖w‖)) := by gcongr
          _ = C * (4 + |R'|) * (‖v‖ * ‖w‖) := by ring
          _ ≤ C' * (‖v‖ * ‖w‖) := by
            gcongr
            rw [hC']
            linarith
          _ = _ := (mul_assoc _ _ _).symm
      · have h1 := hx2 x hx
        rw [show x.2 = 0 from h0, zero_sub, norm_neg] at h1
        linarith
    · refine ⟨G₀, hG₀, fun x hx v w => (hG₁ x v w).trans ?_,
        fun x hxL hx => hG₂ x (hxL.resolve_right ?_)⟩
      · obtain ⟨h1, h2, -⟩ := hP v w
        calc _ ≤ 2 * (‖v‖ * ‖w‖) := by linarith
          _ ≤ C' * (‖v‖ * ‖w‖) := by
            gcongr
            rw [hC']
            have : 0 ≤ C * (4 + |R'|) := by positivity
            linarith
          _ = _ := (mul_assoc _ _ _).symm
      · rintro ⟨t, ht, -⟩
        have h1 := infDist_le_dist_of_mem (x := (u.toFun p).1) (mem_range_self (f := K 0) t)
        rw [ht, dist_comm, dist_eq_norm] at h1
        linarith [hx1 x hx]
  have h1 (v : Phase) : phaseScale 1 v = v :=
    Prod.ext (one_smul ℝ v.1) (by show (1 : ℝ)⁻¹ • v.2 = v.2; rw [inv_one, one_smul])
  refine h₃ phase _ u (ball (u.toFun p) (2 * ρ')) id G 1 ρ' p one_pos hρ0 isOpen_ball
    (mem_ball_self (by positivity)) contMDiff_id.contMDiffOn (injOn_id _)
    (fun x hx => by rw [h1]; exact mem_ball_iff_norm.1 hx) ?_ hu.1 hσ'
    (fun q hq v w hv hw => ?_) hG1 (fun x hx v w => ?_)
    fun x hx hxL => hG3 x hxL (mem_ball_iff_norm.1 hx)
  · refine (congrArg IsClosed (ext fun x => ?_)).mpr
      (isClosed_closedBall (x := u.toFun p) (ε := ρ'))
    rw [mem_closedBall_iff_norm, ← h1 (x - u.toFun p)]
    exact ⟨fun h => h.2, fun h => ⟨mem_ball_iff_norm.2 ((h1 (x - u.toFun p) ▸ h).trans_lt
      (by linarith)), h⟩⟩
  · have hv' : v = J' q (u.toFun q) w := by
      rw [hv, hw]
      exact hu.2 q
    obtain ⟨h2, h3⟩ := hx3 _ (mem_ball_iff_norm.1 hq)
    have h4 := hMS (u.toFun q) ⟨mem_closedBall_zero_iff.2 h2, mem_closedBall_zero_iff.2 h3⟩
    obtain ⟨h5, h6⟩ := sq_norm_add_sq_norm_le (A := (J (u.toFun q) : Phase →L[ℝ] Phase))
      (A' := J' q (u.toFun q)) (D := .id ℝ Phase) (M := M) (N := M) (v := w)
      (DFunLike.congr_fun (hJa.comp_self (u.toFun q))) (fun v => (h4 v).1) (fun v => (h4 v).2) hM hM
      hε.le (((min_le_left _ _).trans hε₁2).trans (by norm_num)) hεM (hJ0 _) (hJ' q w)
    have h7 : areaDensity phase u q = phaseForm ![w, v] := by
      rw [areaDensity_phase, hv, hw]
      rfl
    have h8 : 0 ≤ C * (4 + |R'|) := by positivity
    have h9 : 0 ≤ phaseForm ![w, v] := hv' ▸ h5
    have h10 : ‖v‖ ^ 2 + ‖w‖ ^ 2 ≤ 10 * M * phaseForm ![w, v] := hv' ▸ h6
    rw [h1, h1, h7]
    exact ⟨h10.trans (mul_le_mul_of_nonneg_right (by linarith) h9),
      le_mul_of_one_le_left h9 (by linarith)⟩
  · rw [h1] at hx
    rw [h1, h1]
    exact hG2 x hx v w

end BareCurves
