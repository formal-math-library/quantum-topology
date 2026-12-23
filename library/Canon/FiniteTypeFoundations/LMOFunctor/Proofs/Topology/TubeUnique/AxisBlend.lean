/-
Periodic homeomorphisms with a given germ along the axis.
-/
import Canon.Lemmas.Tangle.Reparam
import Canon.Other.Proofs.Lemmas.Topology.BoundedDisplacement
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Blending a germ along the axis with the identity

A periodic map `ψ` of `ℝ × ℂ` that is smooth near the axis, keeps the axis and its direction, has
positive determinant there and turns the first normal direction by a field homotopic to the
constant one agrees near the axis with a periodic homeomorphism that is the identity off a thin
neighbourhood of the axis, and over the parameters where `ψ` is the identity.  It is made of a
reparametrisation, a rotation of the discs and a blend with a logarithmic cut-off.

## Main results

* `FiniteTypeFoundations.exists_homeomorph_of_axis_germ`
-/

open Set Filter Topology Metric Function
open scoped ContDiff ComplexConjugate

noncomputable section

namespace FiniteTypeFoundations

/-- The cut-off that is `1` up to the radius `δ` and falls like the logarithm to `0` at the radius
`δ * exp N`. -/
private def logCutoff (δ N ρ : ℝ) : ℝ := max 0 (1 - (Real.log (max δ ρ) - Real.log δ) / N)

section logCutoff

variable {δ N : ℝ} (hδ : 0 < δ) (hN : 0 < N)

include hδ hN

private theorem logCutoff_mem (ρ : ℝ) : logCutoff δ N ρ ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one <| sub_le_self _ <|
    div_nonneg (sub_nonneg.2 (Real.log_le_log hδ (le_max_left _ _))) hN.le⟩

omit hδ hN in
private theorem logCutoff_of_le {ρ : ℝ} (hρ : ρ ≤ δ) : logCutoff δ N ρ = 1 := by
  simp [logCutoff, max_eq_left hρ]

private theorem logCutoff_of_ge {ρ : ℝ} (hρ : δ * Real.exp N ≤ ρ) : logCutoff δ N ρ = 0 := by
  refine max_eq_left (sub_nonpos.2 ((one_le_div hN).2 ?_))
  have h := Real.log_le_log (mul_pos hδ (Real.exp_pos N)) (hρ.trans (le_max_right δ ρ))
  rw [Real.log_mul hδ.ne' (Real.exp_pos N).ne', Real.log_exp] at h
  linarith

omit hN in
private theorem continuous_logCutoff : Continuous (logCutoff δ N) :=
  continuous_const.max (continuous_const.sub (((continuous_const.max continuous_id).log
    fun _ => (hδ.trans_le (le_max_left _ _)).ne').sub continuous_const |>.div_const N))

private theorem abs_logCutoff_sub {ρ ρ' : ℝ} (h0 : 0 ≤ ρ) (h : ρ ≤ ρ') :
    |logCutoff δ N ρ' - logCutoff δ N ρ| * ρ ≤ (ρ' - ρ) / N := by
  set a := max δ ρ
  set b := max δ ρ'
  have ha : 0 < a := hδ.trans_le (le_max_left _ _)
  have hab : a ≤ b := max_le_max le_rfl h
  have hlog : Real.log b - Real.log a ≤ (b - a) / a := by
    rw [← Real.log_div (ha.trans_le hab).ne' ha.ne', sub_div, div_self ha.ne']
    exact Real.log_le_sub_one_of_pos (div_pos (ha.trans_le hab) ha)
  have hb : b - a ≤ ρ' - ρ := by
    rcases le_total δ ρ with h1 | h1
    · simp [a, b, max_eq_right h1, max_eq_right (h1.trans h)]
    · rw [show a = δ from max_eq_left h1]
      rcases le_total δ ρ' with h2 | h2
      · rw [show b = ρ' from max_eq_right h2]; linarith
      · rw [show b = δ from max_eq_left h2]; linarith
  have hle : |logCutoff δ N ρ' - logCutoff δ N ρ| ≤ (Real.log b - Real.log a) / N := by
    rw [logCutoff, logCutoff, max_comm (0 : ℝ), max_comm (0 : ℝ)]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    have h2 : 0 ≤ (Real.log b - Real.log a) / N :=
      div_nonneg (sub_nonneg.2 (Real.log_le_log ha hab)) hN.le
    rw [abs_le]
    constructor <;> simp only [a, b, sub_div] at * <;> linarith
  refine (mul_le_mul_of_nonneg_right hle h0).trans ?_
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hN.le
  calc (Real.log b - Real.log a) * ρ ≤ (b - a) / a * a :=
        mul_le_mul hlog (le_max_right _ _) h0 (div_nonneg (sub_nonneg.2 hab) ha.le)
    _ = b - a := div_mul_cancel₀ _ ha.ne'
    _ ≤ ρ' - ρ := hb

end logCutoff

/-- A point moved by an integral number of periods has its parameter in the unit interval. -/
private theorem exists_add_int_mem (p : ℝ × ℂ) :
    ∃ n : ℤ, (p + ((n : ℝ), 0)).1 ∈ Icc (0 : ℝ) 1 :=
  ⟨-⌊p.1⌋, by constructor <;> simp <;> linarith [Int.floor_le p.1, Int.lt_floor_add_one p.1]⟩

private theorem exists_bound_periodic {E : Type*} [NormedAddCommGroup E] {u : ℝ → E}
    (hu : Continuous u) (hper : Periodic u 1) : ∃ C, 0 ≤ C ∧ ∀ t, ‖u t‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) hu.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun t => ?_⟩
  obtain ⟨s, hs, e⟩ := hper.exists_mem_Ico₀ one_pos t
  exact e ▸ (hC s (Ico_subset_Icc_self hs)).trans (le_max_left _ _)

/-- **The reparametrisation near the axis.** -/
private theorem exists_homeomorph_reparam {φ : ℝ → ℝ} (hc : Continuous φ) (hm : StrictMono φ)
    (h1 : ∀ t, φ (t + 1) = φ t + 1) {δ ε : ℝ} (hδ : 0 < δ) (hδε : δ < ε) :
    ∃ Λ : ℝ × ℂ ≃ₜ ℝ × ℂ, (∀ p, Λ (p + (1, 0)) = Λ p + (1, 0)) ∧
      (∀ p, ε ≤ ‖p.2‖ → Λ p = p) ∧ (∀ p, ‖p.2‖ ≤ δ → Λ p = (φ p.1, p.2)) ∧
      ∀ p, φ p.1 = p.1 → Λ p = p := by
  obtain ⟨N, hN, hNε⟩ : ∃ N, 0 < N ∧ δ * Real.exp N = ε :=
    ⟨Real.log (ε / δ), Real.log_pos ((one_lt_div hδ).2 hδε), by
      rw [Real.exp_log (div_pos (hδ.trans hδε) hδ), mul_div_cancel₀ _ hδ.ne']⟩
  have hv : ∀ ρ, logCutoff δ N ρ ∈ Icc (0 : ℝ) 1 := logCutoff_mem hδ hN
  let G : ℝ × ℂ → ℝ × ℂ := fun p => (p.1 + logCutoff δ N ‖p.2‖ * (φ p.1 - p.1), p.2)
  obtain ⟨C, -, hC⟩ := exists_bound_periodic (u := fun t => φ t - t) (hc.sub continuous_id)
    fun t => by simp only [h1]; ring
  have hG : Continuous G :=
    (continuous_fst.add (((continuous_logCutoff hδ).comp continuous_snd.norm).mul
      ((hc.comp continuous_fst).sub continuous_fst))).prodMk continuous_snd
  obtain ⟨Λ, hΛ⟩ := Canon.exists_homeomorph_of_bounded_displacement hG (C := C) (fun p q e => by
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      refine Prod.ext ?_ e2
      rw [e2] at e1
      obtain ⟨h0, h01⟩ := hv ‖q.2‖
      have hmono : StrictMono fun t => t + logCutoff δ N ‖q.2‖ * (φ t - t) := fun s t hst => by
        rcases h0.eq_or_lt with h | h
        · simp only [← h]; linarith
        · simp only
          nlinarith [hm hst]
      exact hmono.injective e1)
    fun p => by
      rw [Prod.norm_def]
      refine max_le ?_ ?_
      · simp only [G, Prod.fst_sub, add_sub_cancel_left, norm_mul]
        refine le_trans ?_ (hC p.1)
        exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.2 ⟨by linarith [(hv ‖p.2‖).1], (hv _).2⟩)
      · simp only [G, Prod.snd_sub, sub_self, norm_zero]
        exact (norm_nonneg _).trans (hC p.1)
  refine ⟨Λ, fun p => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩ <;> rw [hΛ]
  · ext <;> simp [G, h1]
    ring
  · simp [G, logCutoff_of_ge hδ hN (hNε.trans_le hp)]
  · simp [G, logCutoff_of_le hp]
  · simp [G, hp]

/-- **The rotation of the discs near the axis.** -/
private theorem exists_homeomorph_rotation {Z : ℝ → ℝ → ℂ}
    (hZ : ContinuousOn (uncurry Z) (Icc (0 : ℝ) 1 ×ˢ univ)) (hn : ∀ u t, u ∈ Icc (0 : ℝ) 1 → ‖Z u t‖ = 1)
    (hper : ∀ u, Periodic (Z u) 1) (h0 : ∀ t, Z 0 t = 1) {δ ε : ℝ} (hδ : 0 < δ) (hδε : δ < ε) :
    ∃ Λ : ℝ × ℂ ≃ₜ ℝ × ℂ, (∀ p, Λ (p + (1, 0)) = Λ p + (1, 0)) ∧
      (∀ p, ε ≤ ‖p.2‖ → Λ p = p) ∧ (∀ p, ‖p.2‖ ≤ δ → Λ p = (p.1, Z 1 p.1 * p.2)) ∧
      ∀ p, (∀ u ∈ Icc (0 : ℝ) 1, Z u p.1 = 1) → Λ p = p := by
  obtain ⟨N, hN, hNε⟩ : ∃ N, 0 < N ∧ δ * Real.exp N = ε :=
    ⟨Real.log (ε / δ), Real.log_pos ((one_lt_div hδ).2 hδε), by
      rw [Real.exp_log (div_pos (hδ.trans hδε) hδ), mul_div_cancel₀ _ hδ.ne']⟩
  let G : ℝ × ℂ → ℝ × ℂ := fun p => (p.1, Z (logCutoff δ N ‖p.2‖) p.1 * p.2)
  have hG : Continuous G :=
    continuous_fst.prodMk ((hZ.comp_continuous (f := fun p : ℝ × ℂ => (logCutoff δ N ‖p.2‖, p.1))
      (((continuous_logCutoff hδ).comp continuous_snd.norm).prodMk continuous_fst)
      fun p => ⟨logCutoff_mem hδ hN _, trivial⟩).mul continuous_snd)
  have hnorm : ∀ p, ‖(G p).2‖ = ‖p.2‖ := fun p => by
    rw [show (G p).2 = Z (logCutoff δ N ‖p.2‖) p.1 * p.2 from rfl, norm_mul,
      hn _ _ (logCutoff_mem hδ hN _), one_mul]
  obtain ⟨Λ, hΛ⟩ := Canon.exists_homeomorph_of_bounded_displacement hG (C := 2 * ε)
    (fun p q e => by
      have e1' : (G p).1 = (G q).1 := congrArg Prod.fst e
      have e1 : p.1 = q.1 := e1'
      have e2 : ‖p.2‖ = ‖q.2‖ := by rw [← hnorm p, ← hnorm q, e]
      refine Prod.ext e1 (mul_left_cancel₀ ?_ ((congrArg Prod.snd e).trans
        (show (G q).2 = Z (logCutoff δ N ‖p.2‖) p.1 * q.2 by rw [e1, e2])))
      exact norm_pos_iff.1 (by rw [hn _ _ (logCutoff_mem hδ hN _)]; exact one_pos))
    fun p => by
      rw [Prod.norm_def]
      refine max_le (by simp [G]; linarith) ?_
      rcases le_total ε ‖p.2‖ with h | h
      · simp [G, logCutoff_of_ge hδ hN (hNε.trans_le h), h0]
        linarith
      · refine (norm_sub_le _ _).trans ?_
        rw [hnorm]
        linarith
  refine ⟨Λ, fun p => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩ <;> rw [hΛ]
  · ext <;> simp [G, hper _ p.1]
  · simp [G, logCutoff_of_ge hδ hN (hNε.trans_le hp), h0]
  · simp [G, logCutoff_of_le hp]
  · simp [G, hp _ (logCutoff_mem hδ hN _)]

/-- **The blend near the axis.**  A map that fixes the axis and whose differential along it is
upper triangular with positive diagonal is blended with the identity. -/
private theorem exists_homeomorph_blend {ψ : ℝ × ℂ → ℝ × ℂ} {ε : ℝ} (hε : 0 < ε)
    (hs : ∀ p, ‖p.2‖ < ε → ContDiffAt ℝ ∞ ψ p) (hsh : ∀ p, ψ (p + (1, 0)) = ψ p + (1, 0))
    (hax : ∀ t, ψ (t, 0) = (t, 0))
    (hre : ∀ t, (fderiv ℝ ψ (t, 0) (0, 1)).2.im = 0 ∧ 0 < (fderiv ℝ ψ (t, 0) (0, 1)).2.re)
    (him : ∀ t, 0 < (fderiv ℝ ψ (t, 0) (0, Complex.I)).2.im) {r : ℝ} (hr : 0 < r) :
    ∃ (Λ : ℝ × ℂ ≃ₜ ℝ × ℂ) (δ : ℝ), 0 < δ ∧ (∀ p, Λ (p + (1, 0)) = Λ p + (1, 0)) ∧
      (∀ p, r ≤ ‖p.2‖ → Λ p = p) ∧
      (∀ p, ‖p.2‖ ≤ δ → Λ p = ψ p ∧ ‖(ψ p).2‖ ≤ r) ∧ ∀ p, ψ p = p → Λ p = p := by
  classical
  have hopen : IsOpen {p : ℝ × ℂ | ‖p.2‖ < ε} := isOpen_lt continuous_snd.norm continuous_const
  have hcd : ContDiffOn ℝ ∞ ψ {p : ℝ × ℂ | ‖p.2‖ < ε} := fun p hp => (hs p hp).contDiffWithinAt
  have hdc : ContinuousOn (fderiv ℝ ψ) {p : ℝ × ℂ | ‖p.2‖ < ε} :=
    hcd.continuousOn_fderiv_of_isOpen hopen (by simp)
  have hd : ∀ p : ℝ × ℂ, ‖p.2‖ < ε → DifferentiableAt ℝ ψ p := fun p hp =>
    (hs p hp).differentiableAt (by simp)
  have hax' : ∀ t, ((t, 0) : ℝ × ℂ) ∈ {p : ℝ × ℂ | ‖p.2‖ < ε} := fun t => by simpa
  -- the differentials along the axis, and all their combinations with the identity, are bounded below
  have hL : ∀ t (v : ℝ × ℂ), fderiv ℝ ψ (t, 0) v =
      (v.1, 0) + v.2.re • fderiv ℝ ψ (t, 0) (0, 1) + v.2.im • fderiv ℝ ψ (t, 0) (0, Complex.I) := by
    intro t v
    have h1 : fderiv ℝ ψ (t, 0) (1, 0) = (1, 0) :=
      ((hd _ (hax' t)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℂ)))).unique
        (((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℂ))).congr_of_eventuallyEq
          (Eventually.of_forall hax))
    have e : fderiv ℝ ψ (t, 0) v = fderiv ℝ ψ (t, 0) (v.1 • ((1, 0) : ℝ × ℂ) +
        v.2.re • ((0, 1) : ℝ × ℂ) + v.2.im • ((0, Complex.I) : ℝ × ℂ)) := by
      congr 1
      ext <;> simp
    rw [e, map_add, map_add, map_smul, map_smul, map_smul, h1]
    simp
  have hne : ∀ t, ∀ u ∈ Icc (0 : ℝ) 1, ∀ v : ℝ × ℂ,
      v + u • (fderiv ℝ ψ (t, 0) v - v) = 0 → v = 0 := by
    intro t u hu v hv
    rw [hL] at hv
    have e2 := congrArg (fun x : ℝ × ℂ => x.2.im) hv
    have e1 := congrArg (fun x : ℝ × ℂ => x.2.re) hv
    have e0 := congrArg (fun x : ℝ × ℂ => x.1) hv
    simp [(hre t).1] at e2 e1 e0
    have hi : v.2.im * ((1 - u) + u * (fderiv ℝ ψ (t, 0) (0, Complex.I)).2.im) = 0 := by linarith
    have hi0 : v.2.im = 0 := (mul_eq_zero.1 hi).resolve_right (by
      rcases hu.1.eq_or_lt with h | h
      · rw [← h]; norm_num
      · nlinarith [him t, hu.2])
    have hr0 : v.2.re = 0 := by
      have : v.2.re * ((1 - u) + u * (fderiv ℝ ψ (t, 0) (0, 1)).2.re) = 0 := by
        rw [hi0] at e1; linarith
      exact (mul_eq_zero.1 this).resolve_right (by
        rcases hu.1.eq_or_lt with h | h
        · rw [← h]; norm_num
        · nlinarith [(hre t).2, hu.2])
    rw [hi0, hr0] at e0
    exact Prod.ext (by simpa using e0) (Complex.ext hr0 hi0)
  obtain ⟨m, hm, hlow⟩ : ∃ m > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, ∀ v : ℝ × ℂ,
      m * ‖v‖ ≤ ‖v + u • (fderiv ℝ ψ (t, 0) v - v)‖ := by
    have hcont : ContinuousOn (fun x : (ℝ × ℝ) × (ℝ × ℂ) =>
        ‖x.2 + x.1.2 • (fderiv ℝ ψ (x.1.1, 0) x.2 - x.2)‖)
        ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ sphere 0 1) :=
      (continuous_snd.continuousOn.add (continuous_fst.snd.continuousOn.smul
        (((hdc.comp (continuous_fst.fst.prodMk continuous_const).continuousOn
          fun x _ => hax' x.1.1).clm_apply continuous_snd.continuousOn).sub
            continuous_snd.continuousOn))).norm
    have hne' : ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ sphere (0 : ℝ × ℂ) 1).Nonempty :=
      ⟨((0, 0), (1, 0)), ⟨⟨left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩, by simp⟩⟩
    obtain ⟨x, hx, hmin⟩ := ((isCompact_Icc.prod isCompact_Icc).prod
      (isCompact_sphere _ _)).exists_isMinOn hne' hcont
    refine ⟨‖x.2 + x.1.2 • (fderiv ℝ ψ (x.1.1, 0) x.2 - x.2)‖,
      norm_pos_iff.2 fun e => ?_, fun t ht u hu v => ?_⟩
    · have := hne x.1.1 x.1.2 hx.1.2 x.2 e
      simp [this] at hx
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have := hmin (show ((t, u), ‖v‖⁻¹ • v) ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ sphere 0 1 from
      ⟨⟨ht, hu⟩, by simp [norm_smul, norm_ne_zero_iff.2 hv]⟩)
    rw [Set.mem_ofPred_eq] at this
    simp only [map_smul, ← smul_sub, smul_comm u, ← smul_add, norm_smul, norm_inv, norm_norm] at this
    rwa [← le_div_iff₀ (norm_pos_iff.2 hv), div_eq_inv_mul]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    (f := fun t => fderiv ℝ ψ ((t, 0) : ℝ × ℂ))
    (hdc.comp (continuous_id.prodMk continuous_const).continuousOn fun t _ => hax' t)
  -- uniform nearness of the differential
  obtain ⟨η, hη, hη1, hηε, hnear⟩ : ∃ η > 0, η ≤ 1 ∧ η ≤ ε / 2 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ q : ℝ × ℂ, q ∈ ball ((t, 0) : ℝ × ℂ) η →
        ‖fderiv ℝ ψ q - fderiv ℝ ψ (t, 0)‖ ≤ m / 4 := by
    have hK : IsCompact (Icc (-1 : ℝ) 2 ×ˢ closedBall (0 : ℂ) (ε / 2)) :=
      isCompact_Icc.prod (isCompact_closedBall _ _)
    obtain ⟨η, hη, h⟩ := Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous
      (hdc.mono fun p hp => show ‖p.2‖ < ε from
        lt_of_le_of_lt (mem_closedBall_zero_iff.1 hp.2) (by linarith))) (m / 4) (by linarith)
    refine ⟨min η (min 1 (ε / 2)), lt_min hη (lt_min one_pos (by linarith)),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _),
      fun t ht q hq => ?_⟩
    rw [mem_ball] at hq
    have h1 : dist q.1 t ≤ dist q (t, (0 : ℂ)) := by rw [Prod.dist_eq]; exact le_max_left _ _
    have h2 : ‖q.2‖ ≤ dist q (t, (0 : ℂ)) := by
      rw [Prod.dist_eq, ← dist_zero_right]; exact le_max_right _ _
    have hq1 := hq.trans_le ((min_le_right η _).trans (min_le_left _ _))
    have hq2 := hq.trans_le ((min_le_right η _).trans (min_le_right _ _))
    rw [← dist_eq_norm]
    refine (h q ⟨?_, ?_⟩ (t, 0) ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      (hq.trans_le (min_le_left _ _))).le
    · rw [Real.dist_eq, abs_le] at h1
      constructor <;> linarith [ht.1, ht.2]
    · exact mem_closedBall_zero_iff.2 (h2.trans hq2.le)
    · exact mem_closedBall_self (by linarith)
  set B : ℝ := m / 4 + M + 1 with hB
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (left_mem_Icc.2 zero_le_one))
  have hB0 : 1 ≤ B := by rw [hB]; linarith
  have hdiff : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ ball ((t, 0) : ℝ × ℂ) η, ∀ q' ∈ ball ((t, 0) : ℝ × ℂ) η,
      ‖ψ q' - ψ q - fderiv ℝ ψ (t, 0) (q' - q)‖ ≤ m / 4 * ‖q' - q‖ := by
    intro t ht q hq q' hq'
    refine (convex_ball _ _).norm_image_sub_le_of_norm_fderiv_le' (fun x hx => hd x ?_)
      (fun x hx => hnear t ht x hx) hq hq'
    have : dist x.2 0 ≤ dist x (t, (0 : ℂ)) := by rw [Prod.dist_eq]; exact le_max_right _ _
    rw [mem_ball] at hx
    rw [← dist_zero_right]
    linarith
  have hmove : ∀ p : ℝ × ℂ, ‖p.2‖ < η → ‖ψ p - p‖ ≤ B * ‖p.2‖ := by
    intro p hp
    obtain ⟨n, hn⟩ := exists_add_int_mem p
    have e : ψ p - p = ψ (p + ((n : ℝ), 0)) - (p + ((n : ℝ), 0)) := by
      have hper : Periodic (fun s : ℝ => ψ (p + (s, 0)) - (p + (s, 0))) 1 := fun s => by
        simp only
        rw [show p + (s + 1, (0 : ℂ)) = p + (s, 0) + (1, 0) by simp [add_assoc], hsh]
        abel
      simpa only [mul_one, Prod.mk_zero_zero, add_zero] using (hper.int_mul_eq n).symm
    rw [e]
    clear e
    set q := p + ((n : ℝ), (0 : ℂ)) with hq
    have hqw : q.2 = p.2 := by simp [hq]
    have hmem : q ∈ ball ((q.1, 0) : ℝ × ℂ) η := by
      rw [mem_ball, Prod.dist_eq]
      simpa [hqw] using hp
    have h := hdiff q.1 hn (q.1, 0) (mem_ball_self hη) q hmem
    rw [hax] at h
    have e' : q - (q.1, 0) = (0, p.2) := by ext <;> simp [hqw]
    rw [e'] at h
    have hnw : ‖((0 : ℝ), p.2)‖ = ‖p.2‖ := by simp [Prod.norm_def]
    calc ‖ψ q - q‖ = ‖(ψ q - (q.1, 0) - fderiv ℝ ψ (q.1, 0) (0, p.2)) +
          (fderiv ℝ ψ (q.1, 0) (0, p.2) - (0, p.2))‖ := by
            congr 1
            rw [← e']
            abel
      _ ≤ m / 4 * ‖p.2‖ + (M * ‖p.2‖ + ‖p.2‖) := by
        refine (norm_add_le _ _).trans (add_le_add (hnw ▸ h) ((norm_sub_le _ _).trans ?_))
        refine add_le_add ?_ hnw.le
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (hnw.symm ▸ mul_le_mul_of_nonneg_right (hM _ hn) (norm_nonneg _))
      _ = B * ‖p.2‖ := by rw [hB]; ring
  -- the cut-off and the map
  set N : ℝ := 4 * B / m with hNdef
  have hN : 0 < N := div_pos (by linarith) hm
  set R : ℝ := min (η / (8 * B)) (r / (2 * B)) with hRdef
  have hR : 0 < R := lt_min (by positivity) (by positivity)
  have hR1 : R * (8 * B) ≤ η := (le_div_iff₀ (by positivity)).1 (min_le_left _ _)
  have hR2 : R * (2 * B) ≤ r := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  set δ : ℝ := R * Real.exp (-N) with hδdef
  have hδ : 0 < δ := mul_pos hR (Real.exp_pos _)
  have hδR : δ ≤ R := mul_le_of_le_one_right hR.le (Real.exp_le_one_iff.2 (by linarith))
  have hRδ : δ * Real.exp N = R := by
    rw [hδdef, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hRη : 4 * R ≤ η := by nlinarith
  set χ : ℝ × ℂ → ℝ := fun p => logCutoff δ N ‖p.2‖ with hχdef
  have hχ : ∀ p, χ p ∈ Icc (0 : ℝ) 1 := fun p => logCutoff_mem hδ hN _
  have hχ0 : ∀ p : ℝ × ℂ, R ≤ ‖p.2‖ → χ p = 0 := fun p hp =>
    logCutoff_of_ge hδ hN (hRδ.trans_le hp)
  let G : ℝ × ℂ → ℝ × ℂ := fun p => p + χ p • (ψ p - p)
  have hG : Continuous G := continuous_iff_continuousAt.2 fun p => by
    by_cases hp : ‖p.2‖ < η
    · exact continuousAt_id.add
        (((continuous_logCutoff hδ).comp continuous_snd.norm).continuousAt.smul
          ((hd p (by linarith)).continuousAt.sub continuousAt_id))
    · refine continuousAt_id.congr ?_
      filter_upwards [(isOpen_lt continuous_const continuous_snd.norm).mem_nhds
        (show R < ‖p.2‖ by linarith [not_lt.1 hp])] with q hq
      simp [G, hχ0 q (le_of_lt hq)]
  have hdisp : ∀ p : ℝ × ℂ, ‖G p - p‖ ≤ B * R := fun p => by
    simp only [G, add_sub_cancel_left, norm_smul]
    by_cases hp : R ≤ ‖p.2‖
    · simp [hχ0 p hp]; positivity
    · push Not at hp
      refine (mul_le_of_le_one_left (norm_nonneg _) (abs_le.2
        ⟨by linarith [(hχ p).1], (hχ p).2⟩)).trans ?_
      exact (hmove p (by linarith)).trans (mul_le_mul_of_nonneg_left hp.le (by linarith))
  have hGsh : ∀ p, G (p + (1, 0)) = G p + (1, 0) := fun p => by
    simp only [G, χ, hsh, Prod.snd_add, add_zero]
    rw [show ψ p + (1, 0) - (p + (1, 0)) = ψ p - p by abel]
    abel
  have hkey : ∀ p q : ℝ × ℂ, p.1 ∈ Icc (0 : ℝ) 1 → ‖p.2‖ ≤ ‖q.2‖ → G p = G q → p = q := by
    intro p q hp hle e
    by_cases hpR : R ≤ ‖p.2‖
    · simpa [G, hχ0 p hpR, hχ0 q (hpR.trans hle)] using e
    push Not at hpR
    have hΔ : ‖q - p‖ ≤ 2 * (B * R) := by
      calc ‖q - p‖ = ‖(G p - p) - (G q - q)‖ := by rw [e]; congr 1; abel
        _ ≤ _ := (norm_sub_le _ _).trans (by linarith [hdisp p, hdisp q])
    have hpb : p ∈ ball ((p.1, 0) : ℝ × ℂ) η := by
      rw [mem_ball, Prod.dist_eq]
      simpa using (show ‖p.2‖ < η by linarith)
    have hqb : q ∈ ball ((p.1, 0) : ℝ × ℂ) η := by
      rw [mem_ball]
      refine lt_of_le_of_lt (dist_triangle q p _) ?_
      rw [dist_eq_norm, Prod.dist_eq]
      simp
      nlinarith
    set L := fderiv ℝ ψ ((p.1, 0) : ℝ × ℂ)
    set Δ := q - p
    have hE : ‖ψ q - ψ p - L Δ‖ ≤ m / 4 * ‖Δ‖ := hdiff p.1 hp p hpb q hqb
    have hsum : Δ + χ q • (L Δ - Δ) =
        -(χ q • (ψ q - ψ p - L Δ) + (χ q - χ p) • (ψ p - p)) := by
      have e' : Δ + χ q • (ψ q - q) - χ p • (ψ p - p) = 0 := by
        rw [show Δ + χ q • (ψ q - q) - χ p • (ψ p - p) = G q - G p by simp only [G, Δ]; abel, e,
          sub_self]
      rw [eq_neg_iff_add_eq_zero, ← e']
      simp only [Δ, smul_sub, sub_smul]
      abel
    have h1 : ‖(χ q - χ p) • (ψ p - p)‖ ≤ B / N * ‖Δ‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_left (hmove p (by linarith)) (abs_nonneg _)).trans ?_
      have h := mul_le_mul_of_nonneg_left (abs_logCutoff_sub hδ hN (norm_nonneg p.2) hle)
        (show 0 ≤ B by linarith)
      have h' : ‖q.2‖ - ‖p.2‖ ≤ ‖Δ‖ := (norm_sub_norm_le _ _).trans (norm_snd_le Δ)
      calc |χ q - χ p| * (B * ‖p.2‖) = B * (|χ q - χ p| * ‖p.2‖) := by ring
        _ ≤ B * ((‖q.2‖ - ‖p.2‖) / N) := h
        _ ≤ B * (‖Δ‖ / N) := by gcongr
        _ = B / N * ‖Δ‖ := by ring
    have h2 : m * ‖Δ‖ ≤ m / 4 * ‖Δ‖ + B / N * ‖Δ‖ := by
      refine (hlow p.1 hp (χ q) (hχ q) Δ).trans ?_
      rw [hsum, norm_neg]
      refine (norm_add_le _ _).trans (add_le_add ?_ h1)
      rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (abs_le.2 ⟨by linarith [(hχ q).1], (hχ q).2⟩)).trans hE
    rw [hNdef, show B / (4 * B / m) = m / 4 by field_simp] at h2
    have : ‖Δ‖ = 0 := le_antisymm (by nlinarith [norm_nonneg Δ]) (norm_nonneg _)
    exact (sub_eq_zero.1 (norm_eq_zero.1 this)).symm
  have hinj : Injective G := by
    intro p q e
    wlog hle : ‖p.2‖ ≤ ‖q.2‖ generalizing p q
    · exact (this e.symm (not_le.1 hle).le).symm
    obtain ⟨n, hn⟩ := exists_add_int_mem p
    refine add_right_cancel (b := ((n : ℝ), (0 : ℂ))) (hkey _ _ hn (by simpa using hle) ?_)
    have hper : ∀ x, G (x + ((n : ℝ), 0)) = G x + ((n : ℝ), 0) := fun x => by
      have hp : Periodic (fun s : ℝ => G (x + (s, 0)) - (x + (s, 0))) 1 := fun s => by
        simp only
        rw [show x + (s + 1, (0 : ℂ)) = x + (s, 0) + (1, 0) by simp [add_assoc], hGsh]
        abel
      have := hp.int_mul_eq n
      simp only [mul_one, Prod.mk_zero_zero, add_zero] at this
      rw [sub_eq_iff_eq_add] at this
      rw [this]
      abel
    rw [hper, hper, e]
  obtain ⟨Λ, hΛ⟩ := Canon.exists_homeomorph_of_bounded_displacement hG hinj hdisp
  refine ⟨Λ, δ, hδ, fun p => ?_, fun p hp => ?_, fun p hp => ⟨?_, ?_⟩, fun p hp => ?_⟩
  · rw [hΛ, hGsh]
  · rw [hΛ]
    simp [G, hχ0 p (le_trans (by nlinarith) hp)]
  · rw [hΛ]
    simp [G, χ, logCutoff_of_le hp]
  · have h1 := hmove p (by linarith)
    have h2 : ‖(ψ p).2‖ ≤ ‖p.2‖ + ‖ψ p - p‖ := by
      have := norm_snd_le (ψ p - p)
      have := norm_le_norm_add_norm_sub' (ψ p).2 p.2
      simp only [Prod.snd_sub] at *
      linarith
    nlinarith
  · rw [hΛ]
    simp [G, hp]

/-- **A periodic homeomorphism with a given germ along the axis.**  The map `ψ` is periodic and
smooth within `ε` of the axis, which it moves by `φ`; its determinant there is positive, and the
field `Z` deforms the first disc direction into its image.  Then some periodic homeomorphism equals
`ψ` near the axis and is the identity off the `ε`-neighbourhood of the axis and over the set `T`
of parameters where `ψ` is the identity and `Z` is constant. -/
theorem exists_homeomorph_of_axis_germ {ψ : ℝ × ℂ → ℝ × ℂ} {φ : ℝ → ℝ} {Z : ℝ → ℝ → ℂ} {ε : ℝ}
    {T : Set ℝ} (hε : 0 < ε) (hs : ∀ p, ‖p.2‖ < ε → ContDiffAt ℝ ∞ ψ p)
    (hsh : ∀ p, ‖p.2‖ < ε → ψ (p + (1, 0)) = ψ p + (1, 0))
    (hφ : TangleB.IsIncrDiffeo φ) (hφ1 : ∀ t, φ (t + 1) = φ t + 1)
    (hax : ∀ t, ψ (t, 0) = (φ t, 0))
    (hdet : ∀ t, 0 < (conj (fderiv ℝ ψ (t, 0) (0, 1)).2 *
      (fderiv ℝ ψ (t, 0) (0, Complex.I)).2).im)
    (hZ : ContinuousOn (uncurry Z) (Icc (0 : ℝ) 1 ×ˢ univ))
    (hZ0 : ∀ u t, u ∈ Icc (0 : ℝ) 1 → Z u t ≠ 0) (hZper : ∀ u, Periodic (Z u) 1)
    (hZstart : ∀ t, ∃ c : ℝ, 0 < c ∧ Z 0 t = c)
    (hZend : ∀ t, ∃ c : ℝ, 0 < c ∧ Z 1 t = c • (fderiv ℝ ψ (t, 0) (0, 1)).2)
    (hTψ : ∀ t ∈ T, ∀ w : ℂ, ‖w‖ < ε → ψ (t, w) = (t, w))
    (hTZ : ∀ t ∈ T, ∀ u ∈ Icc (0 : ℝ) 1, ∃ c : ℝ, 0 < c ∧ Z u t = c) :
    ∃ (Λ : ℝ × ℂ ≃ₜ ℝ × ℂ) (δ : ℝ), 0 < δ ∧ δ < ε ∧ (∀ p, Λ (p + (1, 0)) = Λ p + (1, 0)) ∧
      (∀ p, ε ≤ ‖p.2‖ → Λ p = p) ∧ (∀ p, p.1 ∈ T → Λ p = p) ∧
      ∀ p, ‖p.2‖ ≤ δ → Λ p = ψ p := by
  classical
  -- the normalised field and the turning along the axis
  let Zn : ℝ → ℝ → ℂ := fun u t => ‖Z u t‖⁻¹ • Z u t
  have hunit : ∀ (c : ℝ) (z : ℂ), 0 < c → ‖c • z‖⁻¹ • c • z = ‖z‖⁻¹ • z := fun c z hc => by
    rw [norm_smul, Real.norm_of_nonneg hc.le, smul_smul, mul_inv, mul_right_comm,
      inv_mul_cancel₀ hc.ne', one_mul]
  have hpos : ∀ c : ℝ, 0 < c → ‖(c : ℂ)‖⁻¹ • (c : ℂ) = 1 := fun c hc => by
    rw [Complex.norm_real, Real.norm_of_nonneg hc.le, Complex.real_smul, Complex.ofReal_inv,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hc.ne')]
  set a : ℝ → ℂ := fun t => (fderiv ℝ ψ (t, 0) (0, 1)).2 with hadef
  have ha : ∀ t, a t ≠ 0 := fun t e => by simpa [show (fderiv ℝ ψ (t, 0) (0, 1)).2 = 0 from e] using hdet t
  set u : ℝ → ℂ := fun t => ‖a t‖⁻¹ • a t with hudef
  have hu1 : ∀ t, Zn 1 t = u t := fun t => by
    obtain ⟨c, hc, e⟩ := hZend t
    simp only [Zn, e, hunit c _ hc]
    rfl
  have hnorm : ∀ t, ‖u t‖ = 1 := fun t => by simp [hudef, norm_ne_zero_iff.2 (ha t)]
  have hconj : ∀ t, u t * conj (u t) = 1 := fun t => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; simp
  have has : ∀ t, ContDiffAt ℝ ∞ a t := fun t =>
    contDiffAt_snd.comp t (((hs (t, 0) (by simpa)).fderiv_right (m := ∞) (by simp)).comp t
      (contDiffAt_id.prodMk contDiffAt_const) |>.clm_apply contDiffAt_const)
  have hus : ContDiff ℝ ∞ u := contDiff_iff_contDiffAt.2 fun t =>
    (((has t).norm ℝ (ha t)).inv (norm_ne_zero_iff.2 (ha t))).smul (has t)
  set φi := Function.invFun φ with hφidef
  have hφi : TangleB.IsIncrDiffeo φi := hφ.invFun
  have hl : ∀ t, φi (φ t) = t := hφ.invFun_apply
  have hφi1 : ∀ t, φi (t + 1) = φi t + 1 := hφ.invFun_add_one hφ1
  have huper : ∀ t, u (t + 1) = u t := fun t => by
    rw [← hu1, ← hu1]; simp only [Zn, hZper 1 t]
  -- the germ without reparametrisation and turning
  let ψ₁ : ℝ × ℂ → ℝ × ℂ := fun p =>
    if ‖p.2‖ < ε then (φi (ψ p).1, conj (u (φi (ψ p).1)) * (ψ p).2) else p
  have hψ₁ : ∀ p : ℝ × ℂ, ‖p.2‖ < ε →
      ψ₁ =ᶠ[𝓝 p] fun q => (φi (ψ q).1, conj (u (φi (ψ q).1)) * (ψ q).2) := fun p hp => by
    filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds hp] with q hq
    exact if_pos hq
  have hsm : ∀ p : ℝ × ℂ, ‖p.2‖ < ε → ContDiffAt ℝ ∞ ψ₁ p := fun p hp => by
    refine ContDiffAt.congr_of_eventuallyEq ?_ (hψ₁ p hp)
    have h1 : ContDiffAt ℝ ∞ (fun q => φi (ψ q).1) p :=
      hφi.contDiff.contDiffAt.comp p (contDiffAt_fst.comp p (hs p hp))
    exact h1.prodMk (((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.contDiffAt.comp p
      (hus.contDiffAt.comp p h1)).mul (contDiffAt_snd.comp p (hs p hp)))
  have hsh₁ : ∀ p, ψ₁ (p + (1, 0)) = ψ₁ p + (1, 0) := fun p => by
    by_cases hp : ‖p.2‖ < ε
    · simp only [ψ₁, Prod.snd_add, add_zero, if_pos hp, hsh p hp, Prod.fst_add, hφi1, huper]
      simp
    · simp [ψ₁, hp]
  have hax₁ : ∀ t, ψ₁ (t, 0) = (t, 0) := fun t => by simp [ψ₁, hε, hax, hl]
  have hderiv : ∀ t v, (fderiv ℝ ψ₁ (t, 0) v).2 = conj (u t) * (fderiv ℝ ψ (t, 0) v).2 := by
    intro t v
    have hp : ‖((t, 0) : ℝ × ℂ).2‖ < ε := by simpa
    have hψd := ((hs _ hp).differentiableAt (by simp)).hasFDerivAt
    have h1 : DifferentiableAt ℝ (fun q => φi (ψ q).1) (t, 0) :=
      (hφi.contDiff.differentiable (by simp) _).comp _ hψd.differentiableAt.fst
    have h2 : DifferentiableAt ℝ (fun q => conj (u (φi (ψ q).1))) ((t, 0) : ℝ × ℂ) :=
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt).comp _
        ((hus.differentiable (by simp) _).comp _ h1)
    rw [(hψ₁ _ hp).fderiv_eq, HasFDerivAt.fderiv (f := fun q => (φi (ψ q).1,
      conj (u (φi (ψ q).1)) * (ψ q).2)) (h1.hasFDerivAt.prodMk (h2.hasFDerivAt.mul hψd.snd))]
    simp [hax, hl]
  have hca : ∀ t, conj (u t) * a t = (‖a t‖ : ℝ) := fun t => by
    simp only [hudef, Complex.real_smul, map_mul, Complex.conj_ofReal]
    rw [mul_assoc, Complex.conj_mul', Complex.ofReal_inv]
    field_simp [Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (ha t))]
  have hre : ∀ t, (fderiv ℝ ψ₁ (t, 0) (0, 1)).2.im = 0 ∧ 0 < (fderiv ℝ ψ₁ (t, 0) (0, 1)).2.re :=
    fun t => by rw [hderiv, hca]; simpa using ha t
  have him : ∀ t, 0 < (fderiv ℝ ψ₁ (t, 0) (0, Complex.I)).2.im := fun t => by
    rw [hderiv, hudef]
    simp only [Complex.real_smul, map_mul, Complex.conj_ofReal]
    rw [mul_assoc, Complex.im_ofReal_mul]
    exact mul_pos (inv_pos.2 (norm_pos_iff.2 (ha t))) (hdet t)
  -- the three steps
  have hnZ : ∀ s t, s ∈ Icc (0 : ℝ) 1 → ‖Zn s t‖ = 1 := fun s t hs' => by
    simp [Zn, norm_ne_zero_iff.2 (hZ0 s t hs')]
  obtain ⟨ΛR, hR1, hRout, hRin, hRfix⟩ := exists_homeomorph_reparam hφ.contDiff.continuous
    hφ.strictMono hφ1 (half_pos hε) (half_lt_self hε)
  obtain ⟨Λθ, hθ1, hθout, hθin, hθfix⟩ := exists_homeomorph_rotation (Z := Zn)
    ((hZ.norm.inv₀ fun x hx => norm_ne_zero_iff.2 (hZ0 x.1 x.2 hx.1)).smul hZ) hnZ
    (fun s t => by simp only [Zn, hZper s t])
    (fun t => by obtain ⟨c, hc, e⟩ := hZstart t; simp only [Zn, e, hpos c hc])
    (half_pos hε) (half_lt_self hε)
  obtain ⟨Λb, δ, hδ, hb1, hbout, hbin, hbfix⟩ := exists_homeomorph_blend hε hsm hsh₁ hax₁ hre him
    (half_pos hε)
  refine ⟨(Λb.trans Λθ).trans ΛR, min δ (ε / 2), lt_min hδ (half_pos hε),
    (min_le_right _ _).trans_lt (half_lt_self hε), fun p => ?_, fun p hp => ?_, fun p hp => ?_,
    fun p hp => ?_⟩
  · simp only [Homeomorph.trans_apply, hb1, hθ1, hR1]
  · simp only [Homeomorph.trans_apply]
    rw [hbout p (by linarith), hθout p hp, hRout p hp]
  · have hφp : φ p.1 = p.1 := by
      have := (hax p.1).symm.trans (hTψ p.1 hp 0 (by simpa))
      exact (Prod.mk.inj this).1
    have hu' : ∀ s ∈ Icc (0 : ℝ) 1, Zn s p.1 = 1 := fun s hs' => by
      obtain ⟨c, hc, e⟩ := hTZ p.1 hp s hs'
      simp only [Zn, e, hpos c hc]
    have hψ₁p : ψ₁ p = p := by
      by_cases h : ‖p.2‖ < ε
      · simp only [ψ₁, if_pos h, hTψ p.1 hp p.2 h]
        have : φi p.1 = p.1 := by conv_lhs => rw [← hφp, hl]
        rw [this, ← hu1, hu' 1 (right_mem_Icc.2 zero_le_one)]
        simp
      · exact if_neg h
    simp only [Homeomorph.trans_apply]
    rw [hbfix p hψ₁p, hθfix p hu', hRfix p hφp]
  · have hpδ : ‖p.2‖ ≤ δ := hp.trans (min_le_left _ _)
    have hpε : ‖p.2‖ < ε := lt_of_le_of_lt (hp.trans (min_le_right _ _)) (half_lt_self hε)
    obtain ⟨e, hsmall⟩ := hbin p hpδ
    simp only [Homeomorph.trans_apply]
    rw [e, hθin _ hsmall, hu1, hRin _ (by rw [norm_mul, hnorm, one_mul]; exact hsmall)]
    simp only [ψ₁, if_pos hpε, hφ.apply_invFun, hφidef]
    rw [← mul_assoc, hconj, one_mul]

end FiniteTypeFoundations

end
