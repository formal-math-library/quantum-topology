/-
A continuous arc on a surface is homotopic, off its ends, to the shadow of a parametrised plane.
-/
import Canon.Lemmas.Analysis.BumpTranslation
import Canon.Lemmas.Manifold.ChartExtension
import Canon.Lemmas.Topology.LogPieces
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Smooth shadows

An injective continuous arc in an open set `V` of a surface is homotopic in `V`, rel its ends and
keeping its interior off them, to the segment `[-1, 1]` of a smooth parametrisation of an open
subset of `V` by the plane.  The first end is pushed along the arc into a chart about the last
end, where the remaining piece is straightened in polar coordinates about that end.

## Main results

* `FloerAnalysis.MOV.exists_followingPushes`: diffeomorphisms follow a path in an open set.
* `FloerAnalysis.MOV.exists_smoothShadow`.
-/

noncomputable section

open Set Metric Filter Function
open scoped Manifold ContDiff Topology

namespace FloerAnalysis.MOV

variable {S : Type*} [TopologicalSpace S] [T2Space S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]

/-- The points near a point are images of it under diffeomorphisms which fix the points off a
given neighbourhood and whose inverses depend continuously on the image. -/
theorem exists_nearPushes {a : S} {W : Set S} (hW : W ∈ 𝓝 a) :
    ∃ N ∈ 𝓝 a, ∃ P : S → S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S,
      ContinuousOn (fun p : S × S => (P p.1).symm p.2) (N ×ˢ univ) ∧
        (∀ b ∈ N, P b a = b) ∧ ∀ b, ∀ x ∉ W, P b x = x := by
  set φ := extChartAt (𝓡 2) a with hφ
  have hnhds : φ.target ∩ φ.symm ⁻¹' W ∈ 𝓝 (φ a) := Filter.inter_mem
    ((isOpen_extChartAt_target a).mem_nhds (mem_extChartAt_target a))
    (extChartAt_preimage_mem_nhds hW)
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.1 hnhds
  obtain ⟨ε, T, hε, hTs, hTs', hTid, hTtr, -⟩ :=
    BumpTranslation.exists_family (φ a) (r := R / 4) (by positivity)
  set K := closedBall (φ a) (R / 2)
  have hK : K ⊆ φ.target ∩ φ.symm ⁻¹' W :=
    (closedBall_subset_ball (by linarith)).trans hball
  have hid : ∀ v y, y ∉ K → T v y = y := fun v y hy =>
    hTid v y fun h => hy (by
      rw [show 2 * (R / 4) = R / 2 by ring] at h
      exact ball_subset_closedBall h)
  have hid' : ∀ v y, y ∉ K → (T v).symm y = y := fun v y hy =>
    (T v).symm_apply_eq.2 (hid v y hy).symm
  have hmap : ∀ v y, y ∈ K → T v y ∈ K := fun v y hy => by
    by_contra h
    exact h (((T v).injective (hid v _ h)).symm ▸ hy)
  have hmap' : ∀ v y, y ∈ K → (T v).symm y ∈ K := fun v y hy => by
    by_contra h
    refine h ?_
    have := hid v _ h
    rw [(T v).apply_symm_apply] at this
    rwa [← this]
  have hG := Manifold.contMDiff_chartExtend (I := 𝓡 2) (a := a) (isCompact_closedBall _ _)
    (fun y hy => (hK hy).1) hTs hid hmap
  have hG' := Manifold.contMDiff_chartExtend (I := 𝓡 2) (a := a) (isCompact_closedBall _ _)
    (fun y hy => (hK hy).1) hTs' hid' hmap'
  let P : S → S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S := fun b =>
    { toFun := Manifold.chartExtend (𝓡 2) a K (fun y => T (φ b - φ a) y)
      invFun := Manifold.chartExtend (𝓡 2) a K (fun y => (T (φ b - φ a)).symm y)
      left_inv := Manifold.chartExtend_chartExtend (fun y hy => (hK hy).1) (hmap _)
        (fun y => (T (φ b - φ a)).symm_apply_apply y)
      right_inv := Manifold.chartExtend_chartExtend (fun y hy => (hK hy).1) (hmap' _)
        (fun y => (T (φ b - φ a)).apply_symm_apply y)
      contMDiff_toFun := hG.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := hG'.comp (contMDiff_const.prodMk contMDiff_id) }
  refine ⟨φ.source ∩ φ ⁻¹' ball (φ a) ε, ?_, P, ?_, fun b hb => ?_, fun b x hx => ?_⟩
  · exact (isOpen_extChartAt_preimage' a isOpen_ball).mem_nhds
      ⟨mem_extChartAt_source a, mem_ball_self hε⟩
  · have hv : ContinuousOn (fun p : S × S => (φ p.1 - φ a, p.2))
        ((φ.source ∩ φ ⁻¹' ball (φ a) ε) ×ˢ univ) :=
      (((continuousOn_extChartAt a).comp continuousOn_fst fun p hp => hp.1.1).sub
        continuousOn_const).prodMk continuousOn_snd
    exact hG'.continuous.comp_continuousOn hv
  · show Manifold.chartExtend (𝓡 2) a K (fun y => T (φ b - φ a) y) a = b
    rw [Manifold.chartExtend_of_mem_source (hid _) (mem_extChartAt_source a), ← hφ,
      hTtr _ (by rw [← dist_eq_norm]; exact (mem_ball.1 hb.2).le) _
        (mem_closedBall_self (by positivity)), add_sub_cancel]
    exact φ.left_inv hb.1
  · refine Manifold.chartExtend_of_notMem ?_
    rintro ⟨y, hy, rfl⟩
    exact hx (hK hy).2

/-- A continuous path in an open set is followed backwards by diffeomorphisms which depend
continuously on the time, start at the identity and fix the points off the set. -/
theorem exists_followingPushes {W : Set S} (hW : IsOpen W) {c : ℝ → S} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn c (Icc a b)) (hcW : MapsTo c (Icc a b) W) :
    ∃ Φ : ℝ → S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S,
      ContinuousOn (fun p : ℝ × S => Φ p.1 p.2) (Icc a b ×ˢ univ) ∧ (∀ x, Φ a x = x) ∧
        (∀ r ∈ Icc a b, Φ r (c r) = c a) ∧ ∀ r, ∀ x ∉ W, Φ r x = x := by
  classical
  set J : Set (ℝ × ℝ) := {q | q.1 ≤ q.2 ∧ ∃ Φ : ℝ → S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S,
    ContinuousOn (fun p : ℝ × S => Φ p.1 p.2) (Icc q.1 q.2 ×ˢ univ) ∧ (∀ x, Φ q.1 x = x) ∧
      (∀ r ∈ Icc q.1 q.2, Φ r (c r) = c q.1) ∧ ∀ r, ∀ x ∉ W, Φ r x = x}
  -- following composes
  have hglue : ∀ x y z, (x, y) ∈ J → (y, z) ∈ J → (x, z) ∈ J := by
    rintro x y z ⟨hxy, Φ, hΦc, hΦ0, hΦe, hΦW⟩ ⟨hyz, Ψ, hΨc, hΨ0, hΨe, hΨW⟩
    simp only at hxy hyz hΦc hΦ0 hΦe hΨc hΨ0 hΨe
    refine ⟨hxy.trans hyz, fun r => if r ≤ y then Φ r else (Ψ r).trans (Φ y), ?_, fun p => ?_,
      fun r hr => ?_, fun r p hp => ?_⟩
    · show ContinuousOn _ (Icc x z ×ˢ univ)
      rw [← Icc_union_Icc_eq_Icc hxy hyz, union_prod]
      refine ContinuousOn.union_of_isClosed (hΦc.congr fun p hp => ?_) ?_
        (isClosed_Icc.prod isClosed_univ) (isClosed_Icc.prod isClosed_univ)
      · simp [hp.1.2]
      · refine ((Φ y).continuous.comp_continuousOn hΨc).congr fun p hp => ?_
        rcases hp.1.1.eq_or_lt with h | h
        · simp only [← h, le_refl, if_true, comp_apply, hΨ0]
        · simp only [if_neg h.not_ge]
          rfl
    · simp [hxy, hΦ0]
    · rcases le_or_gt r y with h | h
      · simp only [if_pos h]
        exact hΦe r ⟨hr.1, h⟩
      · simp only [if_neg h.not_ge]
        show Φ y (Ψ r (c r)) = c x
        rw [hΨe r ⟨h.le, hr.2⟩, hΦe y ⟨hxy, le_rfl⟩]
    · show (if r ≤ y then Φ r else (Ψ r).trans (Φ y)) p = p
      split_ifs
      · exact hΦW r p hp
      · show Φ y (Ψ r p) = p
        rw [hΨW r p hp, hΦW y p hp]
  -- a short interval is followed
  have hlocal : ∀ x ∈ Icc a b, ∃ O : Set ℝ, IsOpen O ∧ x ∈ O ∧
      ∀ y z, y ≤ z → Icc y z ⊆ O ∩ Icc a b → (y, z) ∈ J := by
    intro x hx
    obtain ⟨N, hN, P, hPc, hPa, hPW⟩ := exists_nearPushes (hW.mem_nhds (hcW hx))
    obtain ⟨O, hO, hxO, hON⟩ :=
      mem_nhdsWithin.1 ((hc x hx).preimage_mem_nhdsWithin hN)
    refine ⟨O, hO, hxO, fun y z hyz hsub => ⟨hyz,
      fun r => (P (c r)).symm.trans (P (c y)), ?_, fun p => ?_, fun r hr => ?_,
      fun r p hp => ?_⟩⟩
    · refine (P (c y)).continuous.comp_continuousOn (hPc.comp
        (f := fun p : ℝ × S => (c p.1, p.2)) ((hc.comp continuousOn_fst fun p hp =>
          (hsub hp.1).2).prodMk continuousOn_snd) fun p hp => ⟨hON ?_, mem_univ _⟩)
      exact hsub hp.1
    · exact (P (c y)).apply_symm_apply p
    · show P (c y) ((P (c r)).symm (c r)) = c y
      have h1 : ∀ s ∈ Icc y z, P (c s) (c x) = c s := fun s hs => hPa _ (hON (hsub hs))
      conv_lhs => arg 2; arg 2; rw [← h1 r hr]
      rw [Diffeomorph.symm_apply_apply, h1 y (left_mem_Icc.2 hyz)]
    · show P (c y) ((P (c r)).symm p) = p
      have h1 : (P (c r)).symm p = p := by
        conv_lhs => rw [← hPW (c r) p hp]
        exact (P (c r)).symm_apply_apply p
      rw [h1, hPW _ p hp]
  choose! O hO hxO hOJ using hlocal
  obtain ⟨t, ht0, htm, ⟨m, hm⟩, hsub⟩ := exists_monotone_Icc_subset_open_cover_Icc hab
    (c := fun x : Icc a b => (Subtype.val : Icc a b → ℝ) ⁻¹' O x)
    (fun x => (hO x x.2).preimage continuous_subtype_val)
    fun y _ => mem_iUnion.2 ⟨y, hxO y y.2⟩
  have hn : ∀ n, (a, (t n : ℝ)) ∈ J := by
    intro n
    induction n with
    | zero =>
      rw [ht0]
      refine ⟨le_rfl, fun _ => Diffeomorph.refl (𝓡 2) S ∞, continuousOn_snd,
        fun _ => rfl, fun r hr => ?_, fun _ _ _ => rfl⟩
      rw [show r = a from le_antisymm hr.2 hr.1]
      rfl
    | succ n ih =>
      obtain ⟨x, hx⟩ := hsub n
      refine hglue _ _ _ ih (hOJ x x.2 _ _ (htm n.le_succ) fun r hr => ⟨?_,
        (t n).2.1.trans hr.1, hr.2.trans (t (n + 1)).2.2⟩)
      exact hx (show (⟨r, (t n).2.1.trans hr.1, hr.2.trans (t (n + 1)).2.2⟩ : Icc a b) ∈
        Icc (t n) (t (n + 1)) from hr)
  have := hn m
  rw [hm m le_rfl] at this
  exact this.2

/-- An injective arc in an open set of a surface is homotopic in it, rel its ends and with
interior off them, to the segment `[-1, 1]` of a parametrised plane. -/
theorem exists_smoothShadow {V : Set S} (hV : IsOpen V) {c : ℝ → S}
    (hc : ContinuousOn c (Icc (-1) 1)) (hinj : InjOn c (Icc (-1) 1))
    (hcV : MapsTo c (Icc (-1) 1) V) :
    ∃ (σ : EuclideanSpace ℝ (Fin 2) → S) (H : ℝ × ℝ → S),
      IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ σ ∧ Injective σ ∧ range σ ⊆ V ∧
        σ !₂[-1, 0] = c (-1) ∧ σ !₂[1, 0] = c 1 ∧
          ContinuousOn H (Icc (-1) 1 ×ˢ Icc 0 1) ∧ MapsTo H (Icc (-1) 1 ×ˢ Icc 0 1) V ∧
            (∀ s ∈ Icc (-1 : ℝ) 1, H (s, 0) = c s ∧ H (s, 1) = σ !₂[s, 0]) ∧
              (∀ t ∈ Icc (0 : ℝ) 1, H (-1, t) = c (-1) ∧ H (1, t) = c 1) ∧
                ∀ s ∈ Ioo (-1 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
                  H (s, t) ≠ c (-1) ∧ H (s, t) ≠ c 1 := by
  classical
  have h1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := right_mem_Icc.2 (by norm_num)
  -- a round chart about the last end
  set φ := chartAt (EuclideanSpace ℝ (Fin 2)) (c 1)
  set p₁ := φ (c 1)
  have hp₁ : c 1 ∈ φ.source := mem_chart_source _ _
  obtain ⟨ρ, hρ, hball⟩ := nhds_basis_closedBall.mem_iff.1 (Filter.inter_mem
    (φ.open_target.mem_nhds (φ.map_source hp₁)) ((φ.continuousAt_symm (φ.map_source hp₁))
      |>.preimage_mem_nhds (show V ∈ 𝓝 (φ.symm p₁) by
        rw [φ.left_inv hp₁]; exact hV.mem_nhds (hcV h1))))
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhdsWithin_iff.1 ((hc 1 h1).preimage_mem_nhdsWithin
    (Filter.inter_mem (φ.open_source.mem_nhds hp₁)
      ((φ.continuousAt hp₁).preimage_mem_nhds (ball_mem_nhds p₁ (half_pos hρ)))))
  set t₀ : ℝ := max (-1) (1 - δ / 2)
  have ht₀ : t₀ ∈ Ico (-1 : ℝ) 1 := ⟨le_max_left _ _, max_lt (by norm_num) (by linarith)⟩
  have hin : ∀ t ∈ Icc t₀ 1, c t ∈ φ.source ∧ dist (φ (c t)) p₁ < ρ / 2 := fun t ht => by
    have hd : t ∈ ball (1 : ℝ) δ := by
      rw [mem_ball, Real.dist_eq, abs_of_nonpos (by linarith [ht.2])]
      linarith [le_max_right (-1 : ℝ) (1 - δ / 2), ht.1]
    exact hδsub ⟨hd, ht₀.1.trans ht.1, ht.2⟩
  -- the time of the largest distance from the end
  have hcont : ContinuousOn (fun t => dist (φ (c t)) p₁) (Icc t₀ 1) :=
    continuous_dist.comp_continuousOn ((φ.continuousOn.comp (hc.mono (Icc_subset_Icc_left ht₀.1))
      fun t ht => (hin t ht).1).prodMk continuousOn_const)
  obtain ⟨t₁, ht₁, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 ht₀.2.le) hcont
  have hpos : ∀ t ∈ Icc t₀ 1, t < 1 → φ (c t) ≠ p₁ := fun t ht hlt h =>
    hlt.ne (hinj ⟨ht₀.1.trans ht.1, ht.2⟩ h1 (φ.injOn (hin t ht).1 hp₁ h))
  have ht₁1 : t₁ < 1 := by
    refine lt_of_le_of_ne ht₁.2 fun h => hpos t₀ (left_mem_Icc.2 ht₀.2.le) ht₀.2 ?_
    have h2 : dist (φ (c t₀)) p₁ ≤ dist (φ (c t₁)) p₁ := hmax (left_mem_Icc.2 ht₀.2.le)
    rw [h, dist_self] at h2
    exact dist_le_zero.1 h2
  have ht₁m : -1 ≤ t₁ := ht₀.1.trans ht₁.1
  -- complex coordinates in which that point is `1`
  set e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  set a : ℂ := e (φ (c t₁) - p₁) with ha
  have hna : ‖a‖ = dist (φ (c t₁)) p₁ := by rw [ha, e.norm_map, dist_eq_norm]
  have ha0 : a ≠ 0 := fun h => hpos t₁ ht₁ ht₁1 (dist_eq_zero.1 (by rw [← hna, h, norm_zero]))
  have hap : 0 < ‖a‖ := norm_pos_iff.2 ha0
  have haρ : ‖a‖ < ρ / 2 := hna ▸ (hin t₁ ht₁).2
  set pt : ℂ → EuclideanSpace ℝ (Fin 2) := fun z => p₁ + e.symm (a * z)
  have hpt : ∀ z : ℂ, ‖z‖ ≤ 1 → pt z ∈ φ.target ∧ φ.symm (pt z) ∈ V := fun z hz => hball <| by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, e.symm.norm_map, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg a) hz).trans (by linarith)
  set sp : ℝ → ℝ := fun s => t₁ + (1 - t₁) * ((s + 1) / 2)
  have hsp : ∀ s ∈ Icc (-1 : ℝ) 1, sp s ∈ Icc t₀ 1 := fun s hs => by
    simp only [sp]
    constructor <;> nlinarith [hs.1, hs.2, ht₁.1, ht₁.2]
  set ζ : ℝ → ℂ := fun s => e (φ (c (sp s)) - p₁) / a with hζ
  have hptζ : ∀ s ∈ Icc (-1 : ℝ) 1, φ.symm (pt (ζ s)) = c (sp s) := fun s hs => by
    simp only [pt, hζ, mul_div_cancel₀ _ ha0, e.symm_apply_apply, add_sub_cancel]
    exact φ.left_inv (hin _ (hsp s hs)).1
  have hζn : ∀ s ∈ Icc (-1 : ℝ) 1, ‖ζ s‖ ≤ 1 := fun s hs => by
    rw [hζ, norm_div, e.norm_map, ← dist_eq_norm, div_le_one hap, hna]
    exact hmax (hsp s hs)
  have hζc : ContinuousOn ζ (Icc (-1) 1) :=
    (e.continuous.comp_continuousOn ((φ.continuousOn.comp (hc.comp (by fun_prop)
      fun s hs => ⟨ht₀.1.trans (hsp s hs).1, (hsp s hs).2⟩) fun s hs => (hin _ (hsp s hs)).1).sub
        continuousOn_const)).div_const a
  have hsp0 : sp (-1) = t₁ := by simp [sp]
  have hζ0 : ζ (-1) = 1 := by simp only [hζ, hsp0, ← ha, div_self ha0]
  have hsp1 : sp 1 = 1 := by simp only [sp]; ring
  have hζ1 : ζ 1 = 0 := by simp [hζ, hsp1, p₁]
  have hζne : ∀ s ∈ Ico (-1 : ℝ) 1, ζ s ≠ 0 := fun s hs h => by
    refine hpos (sp s) (hsp s ⟨hs.1, hs.2.le⟩) ?_ ?_
    · simp only [sp]; nlinarith [hs.2]
    · rw [hζ, div_eq_zero_iff, or_iff_left ha0, e.map_eq_zero_iff, sub_eq_zero] at h
      exact h
  -- the angle
  obtain ⟨ℓ, hℓ, hℓe⟩ := Complex.exists_continuousOn_log_of_starConvex (A := Ico (-1 : ℝ) 1)
    (a₀ := -1) ((convex_Ico (-1 : ℝ) 1).starConvex (by norm_num)) (by norm_num)
    (hζc.mono Ico_subset_Icc_self) hζne
  set θ : ℝ → ℝ := fun s => (ℓ s).im - (ℓ (-1)).im with hθ
  have hθ1 : Complex.exp (((ℓ (-1)).im : ℂ) * Complex.I) = 1 := by
    have h := (hℓe (-1) (by norm_num)).trans hζ0
    rw [← Complex.re_add_im (ℓ (-1)), Complex.exp_add, ← Complex.ofReal_exp] at h
    have h' := congrArg norm h
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), norm_one] at h'
    rwa [h', Complex.ofReal_one, one_mul] at h
  have hpolar : ∀ s ∈ Icc (-1 : ℝ) 1,
      ζ s = (‖ζ s‖ : ℂ) * Complex.exp ((θ s : ℂ) * Complex.I) := fun s hs => by
    rcases hs.2.lt_or_eq with h | rfl
    · rw [hθ, Complex.ofReal_sub, sub_mul, Complex.exp_sub, hθ1, div_one,
        ← hℓe s ⟨hs.1, h⟩, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add,
        Complex.re_add_im]
    · simp [hζ1]
  set L : ℝ → ℝ := fun s => √2 * ((1 - s) / 2) / √(1 + ((1 - s) / 2) ^ 2) with hL
  have hL0 : ∀ s ∈ Icc (-1 : ℝ) 1, 0 ≤ L s := fun s hs => by
    have : 0 ≤ (1 - s) / 2 := by linarith [hs.2]
    positivity
  have hL1 : ∀ s ∈ Icc (-1 : ℝ) 1, L s ≤ 1 ∧ (-1 < s → L s < 1) := fun s hs => by
    set x := (1 - s) / 2 with hx
    have hx0 : 0 ≤ x := by rw [hx]; linarith [hs.2]
    have hx1 : x ≤ 1 := by rw [hx]; linarith [hs.1]
    have hd : 0 < √(1 + x ^ 2) := by positivity
    have hs2 : √2 * x = √(2 * x ^ 2) := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hx0]
    simp only [hL, ← hx, div_le_one hd, div_lt_one hd, hs2]
    refine ⟨Real.sqrt_le_sqrt (by nlinarith), fun h => Real.sqrt_lt_sqrt (by positivity) ?_⟩
    have : x < 1 := by rw [hx]; linarith
    nlinarith
  have hLc : Continuous L := by
    refine Continuous.div (by fun_prop) (by fun_prop) fun s => ?_
    positivity
  set rad : ℝ × ℝ → ℝ := fun p => (1 - p.2) * ‖ζ p.1‖ + p.2 * L p.1
  set Z : ℝ × ℝ → ℂ := fun p =>
    (rad p : ℂ) * Complex.exp ((((1 - p.2) * θ p.1 : ℝ) : ℂ) * Complex.I)
  have hQ : ∀ p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, 0 ≤ rad p ∧ rad p ≤ 1 ∧ ‖Z p‖ = rad p :=
    fun p ⟨hp, ht⟩ => by
      have h0 : 0 ≤ rad p :=
        add_nonneg (mul_nonneg (by linarith [ht.2]) (norm_nonneg _))
          (mul_nonneg ht.1 (hL0 _ hp))
      refine ⟨h0, ?_, ?_⟩
      · calc rad p ≤ (1 - p.2) * 1 + p.2 * 1 := add_le_add
              (mul_le_mul_of_nonneg_left (hζn _ hp) (by linarith [ht.2]))
              (mul_le_mul_of_nonneg_left (hL1 _ hp).1 ht.1)
          _ = 1 := by ring
      · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg h0]
  have hrad : ContinuousOn rad (Icc (-1) 1 ×ˢ Icc 0 1) :=
    ((continuousOn_const.sub continuousOn_snd).mul
      (hζc.norm.comp continuousOn_fst fun p hp => hp.1)).add
        (continuousOn_snd.mul (hLc.comp continuous_fst).continuousOn)
  have hZc : ContinuousOn Z (Icc (-1) 1 ×ˢ Icc 0 1) := fun p hp => by
    rcases hp.1.2.lt_or_eq with hlt | heq
    · have hθc : ContinuousWithinAt (fun q : ℝ × ℝ => θ q.1) (Icc (-1) 1 ×ˢ Icc 0 1) p := by
        have h : ContinuousWithinAt θ (Ico (-1) 1) p.1 :=
          ((Complex.continuous_im.comp_continuousOn hℓ).sub continuousOn_const) _ ⟨hp.1.1, hlt⟩
        refine (h.comp (t := Ico (-1) 1) (continuousWithinAt_fst (s := Icc (-1) 1 ×ˢ Icc 0 1 ∩
          {q : ℝ × ℝ | q.1 < 1})) fun q hq => ⟨hq.1.1.1, hq.2⟩).mono_of_mem_nhdsWithin ?_
        exact inter_mem_nhdsWithin _
          ((isOpen_lt continuous_fst continuous_const).mem_nhds hlt)
      exact (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt (hrad p hp)).mul
        ((Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
          ((continuousWithinAt_const.sub continuousWithinAt_snd).mul hθc)).mul
            continuousWithinAt_const).cexp
    · have h0 : rad p = 0 := by simp [rad, heq, hζ1, hL]
      have hZ0 : Z p = 0 := by simp [Z, h0]
      show Tendsto Z _ (𝓝 (Z p))
      rw [hZ0]
      refine squeeze_zero_norm' (a := rad) (eventually_of_mem self_mem_nhdsWithin fun q hq =>
        (hQ q hq).2.2.le) ?_
      simpa [ContinuousWithinAt, h0] using hrad p hp
  -- the arc is followed back to that time
  set W := V ∩ {c 1}ᶜ
  obtain ⟨Φ, hΦc, hΦ0, hΦe, hΦW⟩ := exists_followingPushes (W := W)
    (hV.inter isOpen_compl_singleton) ht₁m (hc.mono (Icc_subset_Icc_right ht₁1.le))
    fun t ht => ⟨hcV ⟨ht.1, ht.2.trans ht₁1.le⟩, fun h =>
      (ht.2.trans_lt ht₁1).ne (hinj ⟨ht.1, ht.2.trans ht₁1.le⟩ h1 h)⟩
  have hΦV : ∀ r, MapsTo (Φ r) V V := fun r x hx => by
    by_contra h
    have h' := (Φ r).injective (hΦW r (Φ r x) fun hW => h hW.1)
    exact h (by rwa [h'])
  have hΦ1 : ∀ r, Φ r (c 1) = c 1 := fun r => hΦW r _ fun h => h.2 rfl
  set Ψ := Φ t₁
  have hΨ : Ψ (c t₁) = c (-1) := hΦe t₁ ⟨ht₁m, le_rfl⟩
  -- the plane
  set k : ℂ := a / (2 * ‖a‖) with hk
  have hk0 : k ≠ 0 := div_ne_zero ha0 (by simpa using hap.ne')
  set A : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    ((e.toHomeomorph.trans (Homeomorph.subLeft (1 : ℂ))).trans (Homeomorph.mulLeft₀ k hk0)).trans
      e.symm.toHomeomorph with hAdef
  have hA : ContDiff ℝ ∞ A := e.symm.contDiff.comp (contDiff_const.mul
    (contDiff_const.sub e.contDiff))
  have hA' : ContDiff ℝ ∞ A.symm := by
    have h : ∀ y, A.symm y = e.symm (1 - k⁻¹ * e y) := fun y =>
      A.injective (by simp [hAdef, mul_inv_cancel_left₀ hk0])
    rw [show (A.symm : _ → _) = _ from funext h]
    exact e.symm.contDiff.comp (contDiff_const.sub (contDiff_const.mul e.contDiff))
  set R : ℝ := √2 * ‖a‖
  have hR : 0 < R := by positivity
  set u := OpenPartialHomeomorph.univBall p₁ R
  have huin : ∀ y, u y ∈ φ.target ∧ φ.symm (u y) ∈ V := fun y => hball <| by
    have h := u.map_source (x := y) (by simp [u])
    rw [OpenPartialHomeomorph.univBall_target p₁ hR] at h
    refine ball_subset_closedBall (ball_subset_ball ?_ h)
    have : √2 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    calc R ≤ 2 * ‖a‖ := mul_le_mul_of_nonneg_right this hap.le
      _ ≤ ρ := by linarith
  set e₀ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) S :=
    (A.toOpenPartialHomeomorph.trans u).trans φ.symm
  have he₀s : e₀.source = univ := eq_univ_of_forall fun y => by
    simp [e₀, u, (huin (A y)).1]
  let D : PartialDiffeomorph (𝓡 2) (𝓡 2) (EuclideanSpace ℝ (Fin 2)) S ∞ :=
    { toPartialEquiv := e₀.toPartialEquiv
      open_source := e₀.open_source
      open_target := e₀.open_target
      contMDiffOn_toFun := (contMDiffOn_chart_symm (I := 𝓡 2)).comp
        (OpenPartialHomeomorph.contDiff_univBall.comp hA).contMDiff.contMDiffOn
        fun y _ => (huin (A y)).1
      contMDiffOn_invFun := hA'.contMDiff.comp_contMDiffOn
        (OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn.comp
          ((contMDiffOn_chart (I := 𝓡 2)).mono fun x hx => hx.1) fun x hx => by
            have h := hx.2.1
            rwa [OpenPartialHomeomorph.univBall_target p₁ hR] at h) }
  have hloc : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ e₀ := fun y =>
    D.isLocalDiffeomorphAt _ _ _ (he₀s.symm ▸ mem_univ y : y ∈ e₀.source)
  set σ := Ψ ∘ e₀ with hσdef
  have hσL : ∀ s : ℝ, σ !₂[s, 0] = Ψ (φ.symm (pt (L s : ℂ))) := fun s => by
    have he : e !₂[s, 0] = (s : ℂ) := by
      apply Complex.ext <;> simp [e]
    have hAs : A !₂[s, 0] = e.symm (((1 - s) / 2 / ‖a‖ : ℝ) * a) := by
      show e.symm (k * (1 - e !₂[s, 0])) = _
      rw [he, hk]
      congr 1
      push_cast
      field_simp
    show Ψ (φ.symm (u (A !₂[s, 0]))) = _
    congr 2
    simp only [u, OpenPartialHomeomorph.univBall, dif_pos hR, hAs, pt, hL, R]
    show (√2 * ‖a‖) • (√(1 + ‖e.symm (((1 - s) / 2 / ‖a‖ : ℝ) * a)‖ ^ 2))⁻¹ •
      e.symm (((1 - s) / 2 / ‖a‖ : ℝ) * a) +ᵥ p₁ = _
    rw [e.symm.norm_map, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_norm,
      div_mul_cancel₀ _ hap.ne', sq_abs, vadd_eq_add, add_comm, mul_comm a, ← Complex.real_smul,
      ← Complex.real_smul, e.symm.map_smul, e.symm.map_smul, smul_smul, smul_smul]
    congr 2
    field_simp
  -- the homotopy
  set r : ℝ → ℝ := fun τ => -1 + (t₁ + 1) * (2 * τ)
  set H₁ : ℝ × ℝ → S := fun p => Φ (r p.2) (c (r p.2 + (1 - r p.2) * ((p.1 + 1) / 2)))
  set H₂ : ℝ × ℝ → S := fun p => Ψ (φ.symm (pt (Z (p.1, 2 * p.2 - 1))))
  set H : ℝ × ℝ → S := fun p => if p.2 ≤ 1 / 2 then H₁ p else H₂ p
  have hr : ∀ τ ∈ Icc (0 : ℝ) (1 / 2), r τ ∈ Icc (-1) t₁ := fun τ hτ => by
    simp only [r]
    constructor <;> nlinarith [hτ.1, hτ.2]
  have harg : ∀ p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) (1 / 2),
      r p.2 + (1 - r p.2) * ((p.1 + 1) / 2) ∈ Icc (r p.2) 1 := fun p hp => by
    have h := hr p.2 hp.2
    constructor <;> nlinarith [hp.1.1, hp.1.2, h.2, ht₁1]
  have hH₁c : ContinuousOn H₁ (Icc (-1) 1 ×ˢ Icc 0 (1 / 2)) := by
    refine hΦc.comp (f := fun p : ℝ × ℝ => (r p.2, c (r p.2 + (1 - r p.2) * ((p.1 + 1) / 2))))
      ((Continuous.continuousOn (by fun_prop)).prodMk (hc.comp (by fun_prop) fun p hp => ?_))
      fun p hp => ⟨hr p.2 hp.2, mem_univ _⟩
    exact ⟨(hr _ hp.2).1.trans (harg p hp).1, (harg p hp).2⟩
  have hZm : ∀ p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (1 / 2 : ℝ) 1,
      (p.1, 2 * p.2 - 1) ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := fun p hp =>
    ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hZn : ∀ p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (1 / 2 : ℝ) 1, ‖Z (p.1, 2 * p.2 - 1)‖ ≤ 1 :=
    fun p hp => (hQ _ (hZm p hp)).2.2.trans_le (hQ _ (hZm p hp)).2.1
  have hH₂c : ContinuousOn H₂ (Icc (-1) 1 ×ˢ Icc (1 / 2) 1) :=
    Ψ.continuous.comp_continuousOn (φ.continuousOn_symm.comp
      ((show Continuous pt by fun_prop).comp_continuousOn (hZc.comp (by fun_prop) hZm))
      fun p hp => (hpt _ (hZn p hp)).1)
  have hmeet : ∀ s ∈ Icc (-1 : ℝ) 1, H₁ (s, 1 / 2) = H₂ (s, 1 / 2) := fun s hs => by
    have hr2 : r (1 / 2) = t₁ := by simp only [r]; ring
    have hZ0 : Z (s, (0 : ℝ)) = ζ s := by
      show _ = ζ s
      rw [hpolar s hs]
      simp [Z, rad]
    show Φ (r (1 / 2)) _ = Ψ (φ.symm (pt (Z (s, 2 * (1 / 2) - 1))))
    rw [show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, hZ0, hptζ s hs, hr2]
  have hH₂ : ∀ p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (1 / 2 : ℝ) 1, H p = H₂ p := fun p hp => by
    simp only [H]
    split_ifs with h
    · have he : p = (p.1, 1 / 2) := Prod.ext rfl (le_antisymm h hp.2.1)
      rw [he]
      exact hmeet _ hp.1
    · rfl
  have hH₁ : ∀ p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) (1 / 2), H p = H₁ p := fun p hp =>
    if_pos hp.2.2
  refine ⟨σ, H, fun y => (hloc y).comp (𝓡 2) S (Ψ.isLocalDiffeomorph (e₀ y)),
    Ψ.injective.comp fun x y h => e₀.injOn (he₀s ▸ mem_univ x) (he₀s ▸ mem_univ y) h,
    range_subset_iff.2 fun y => hΦV t₁ (huin (A y)).2, ?_, ?_, ?_, ?_, fun s hs => ⟨?_, ?_⟩,
    fun t ht => ?_, fun s hs t ht => ?_⟩
  · rw [hσL, show L (-1) = 1 by norm_num [hL], Complex.ofReal_one, ← hζ0,
      hptζ _ (left_mem_Icc.2 (by norm_num)), hsp0, hΨ]
  · rw [hσL, show L 1 = 0 by simp [hL], Complex.ofReal_zero, ← hζ1, hptζ _ h1, hsp1, hΦ1]
  · rw [← Icc_union_Icc_eq_Icc (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num), prod_union]
    exact (hH₁c.congr hH₁).union_of_isClosed (hH₂c.congr hH₂)
      (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc)
  · rintro p ⟨hp, ht⟩
    rcases le_total p.2 (1 / 2) with h | h
    · rw [hH₁ p ⟨hp, ht.1, h⟩]
      exact hΦV _ (hcV ⟨(hr _ ⟨ht.1, h⟩).1.trans (harg p ⟨hp, ht.1, h⟩).1,
        (harg p ⟨hp, ht.1, h⟩).2⟩)
    · rw [hH₂ p ⟨hp, h, ht.2⟩]
      exact hΦV _ (hpt _ (hZn p ⟨hp, h, ht.2⟩)).2
  · rw [hH₁ (s, 0) ⟨hs, le_rfl, by norm_num⟩]
    show Φ (r 0) _ = c s
    rw [show r 0 = -1 by simp [r], hΦ0]
    congr 1
    ring
  · rw [hH₂ (s, 1) ⟨hs, by norm_num, le_rfl⟩, hσL]
    show Ψ (φ.symm (pt (Z (s, 2 * 1 - 1)))) = _
    norm_num [Z, rad]
  · constructor
    · rcases le_total t (1 / 2) with h | h
      · rw [hH₁ (-1, t) ⟨left_mem_Icc.2 (by norm_num), ht.1, h⟩]
        show Φ (r t) (c (r t + (1 - r t) * (((-1 : ℝ) + 1) / 2))) = _
        norm_num
        exact hΦe _ (hr t ⟨ht.1, h⟩)
      · rw [hH₂ (-1, t) ⟨left_mem_Icc.2 (by norm_num), h, ht.2⟩]
        show Ψ (φ.symm (pt (Z (-1, 2 * t - 1)))) = _
        rw [show Z (-1, 2 * t - 1) = ζ (-1) by
          rw [hζ0]; norm_num [Z, rad, hθ, hζ0, hL],
          hptζ _ (left_mem_Icc.2 (by norm_num)), hsp0, hΨ]
    · rcases le_total t (1 / 2) with h | h
      · rw [hH₁ (1, t) ⟨h1, ht.1, h⟩]
        show Φ (r t) (c (r t + (1 - r t) * (((1 : ℝ) + 1) / 2))) = _
        norm_num
        exact hΦ1 _
      · rw [hH₂ (1, t) ⟨h1, h, ht.2⟩]
        show Ψ (φ.symm (pt (Z (1, 2 * t - 1)))) = _
        rw [show Z (1, 2 * t - 1) = ζ 1 by rw [hζ1]; simp [Z, rad, hζ1, hL],
          hptζ _ h1, hsp1, hΦ1]
  · rcases le_or_gt t (1 / 2) with h | h
    · have hp : (s, t) ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) (1 / 2) :=
        ⟨Ioo_subset_Icc_self hs, ht.1, h⟩
      rw [hH₁ _ hp]
      have hrt := hr t hp.2
      have hm : r t + (1 - r t) * ((s + 1) / 2) ∈ Ioo (r t) 1 := by
        constructor <;> nlinarith [hs.1, hs.2, hrt.2, ht₁1]
      have hm' : r t + (1 - r t) * ((s + 1) / 2) ∈ Icc (-1 : ℝ) 1 :=
        ⟨hrt.1.trans hm.1.le, hm.2.le⟩
      refine ⟨fun he => hm.1.ne ?_, fun he => hm.2.ne ?_⟩
      · rw [← hΦe _ hrt] at he
        exact (hinj hm' ⟨hrt.1, hrt.2.trans ht₁1.le⟩ ((Φ (r t)).injective he)).symm
      · rw [← hΦ1 (r t)] at he
        exact hinj hm' h1 ((Φ (r t)).injective he)
    · have hp : (s, t) ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (1 / 2 : ℝ) 1 :=
        ⟨Ioo_subset_Icc_self hs, h.le, ht.2⟩
      rw [hH₂ _ hp]
      show Ψ (φ.symm (pt (Z (s, 2 * t - 1)))) ≠ c (-1) ∧
        Ψ (φ.symm (pt (Z (s, 2 * t - 1)))) ≠ c 1
      set τ := 2 * t - 1 with hτ
      have hs' : s ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self hs
      have hτ0 : 0 < τ := by rw [hτ]; linarith
      have hrad1 : 0 < rad (s, τ) ∧ rad (s, τ) < 1 := by
        have hτ1 : τ ≤ 1 := by rw [hτ]; linarith [ht.2]
        have hpos : 0 < L s := by
          have : 0 < (1 - s) / 2 := by linarith [hs.2]
          positivity
        constructor
        · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (norm_nonneg _))
            (mul_pos hτ0 hpos)
        · calc rad (s, τ) < (1 - τ) * 1 + τ * 1 := add_lt_add_of_le_of_lt
                (mul_le_mul_of_nonneg_left (hζn s hs') (by linarith))
                (mul_lt_mul_of_pos_left ((hL1 s hs').2 hs.1) hτ0)
            _ = 1 := by ring
      have hn : ‖Z (s, τ)‖ = rad (s, τ) := (hQ _ (hZm _ hp)).2.2
      have key : ∀ w : ℂ, ‖w‖ ≤ 1 → φ.symm (pt (Z (s, τ))) = φ.symm (pt w) → Z (s, τ) = w :=
        fun w hw he => by
          have h' := φ.symm.injOn (hpt _ (hZn _ hp)).1 (hpt w hw).1 he
          exact mul_left_cancel₀ ha0 (e.symm.injective (add_left_cancel h'))
      refine ⟨fun he => ?_, fun he => ?_⟩
      · rw [← hΨ, ← hsp0, ← hptζ _ (left_mem_Icc.2 (by norm_num)), hζ0] at he
        rw [key 1 norm_one.le (Ψ.injective he), norm_one] at hn
        exact hrad1.2.ne hn.symm
      · rw [← hΦ1 t₁] at he
        have h2 := Ψ.injective he
        rw [← hsp1, ← hptζ _ h1, hζ1] at h2
        rw [key 0 (by simp) h2, norm_zero] at hn
        exact hrad1.1.ne hn

end FloerAnalysis.MOV

end
