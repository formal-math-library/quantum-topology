/-
Traces of legs moved by small changes of coordinates.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.Shown

/-!
# Traces moved by small changes of coordinates

A once differentiable change of coordinates near the identity, together with its derivative, and
equal to it outside a compact part of the open tetrahedron keeps an upright square upright and a
trace of a leg a trace, when the trace leaves the square across one of its two bases in the
plane of the square.

Route: the conditions on a compact set are open in the coordinates and their derivatives.  Where
the trace is seen on the square near its start, the front view separates the two by a multiple of
their distance, which a map of small Lipschitz defect keeps.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.injOn_of_upright`: upright squares are injective in the front view.
* `FieldTheoryResults.Orbifold.Rigidity.exists_upright_perturb`: upright squares stay upright.
* `FieldTheoryResults.Orbifold.Rigidity.IsLegTrace.exists_perturb`: traces stay traces.
-/

open Set Filter Function Metric RibbonGraphB DefectTQFT DefectTQFT.DualModel
open scoped ContDiff Topology

noncomputable section

namespace FieldTheoryResults.Orbifold.Rigidity

variable {κ : ℝ × ℝ → ℝ × ℝ × ℝ}

/-- A positive continuous function on a compact family is positive for all parameters near the
given one. -/
theorem exists_forall_pos {P : Type*} [PseudoMetricSpace P] {S : Set ℝ} (hS : IsCompact S)
    {Φ : ℝ × P → ℝ} (hΦ : ContinuousOn Φ (S ×ˢ univ)) {p₀ : P} (h : ∀ u ∈ S, 0 < Φ (u, p₀)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u ∈ S, ∀ p, dist p p₀ ≤ ε → 0 < Φ (u, p) := by
  have h1 : ∀ᶠ p in 𝓝 p₀, ∀ u ∈ S, 0 < Φ (u, p) := by
    have h2 : ∀ u ∈ S, ∀ᶠ q : ℝ × P in 𝓝 (u, p₀), q.1 ∈ S → 0 < Φ q := fun u hu => by
      have := (hΦ (u, p₀) ⟨hu, mem_univ _⟩).eventually (eventually_gt_nhds (h u hu))
      rw [eventually_nhdsWithin_iff] at this
      exact this.mono fun q hq hqS => hq ⟨hqS, mem_univ _⟩
    have := hS.eventually_forall_of_forall_eventually (P := fun p u => u ∈ S → 0 < Φ (u, p))
      (x₀ := p₀) fun u hu => (continuous_swap.tendsto (p₀, u)).eventually (h2 u hu)
    exact this.mono fun p hp u hu => hp u hu hu
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 h1
  filter_upwards [Ioo_mem_nhdsGT hr] with ε hε u hu p hp
  exact hball (hp.trans_lt hε.2) u hu

/-- A negative continuous function of two vector fields on a compact set stays negative when
both are moved by one linear map near the identity. -/
theorem exists_forall_neg_map {S : Set ℝ} (hS : IsCompact S) {v w : ℝ → ℝ × ℝ × ℝ}
    (hv : ContinuousOn v S) (hw : ContinuousOn w S) {ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ → ℝ}
    (hψ : Continuous fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => ψ p.1 p.2)
    (h : ∀ u ∈ S, ψ (v u) (w u) < 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ A : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ,
      ‖A - ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)‖ ≤ ε → ∀ u ∈ S, ψ (A (v u)) (A (w u)) < 0 := by
  have hc : ∀ {f : ℝ → ℝ × ℝ × ℝ}, ContinuousOn f S → ContinuousOn
      (fun p : ℝ × ((ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) => p.2 (f p.1)) (S ×ˢ univ) := fun hf =>
    continuous_snd.continuousOn.clm_apply
      (hf.comp continuous_fst.continuousOn fun p hp => hp.1)
  filter_upwards [exists_forall_pos (P := (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) hS
    (Φ := fun p => -ψ (p.2 (v p.1)) (p.2 (w p.1)))
    (hψ.comp_continuousOn ((hc hv).prodMk (hc hw))).neg
    (p₀ := ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) fun u hu => neg_pos.2 (h u hu)] with ε hε A hA u hu
  exact neg_pos.1 (hε u hu A (by rwa [dist_eq_norm]))

/-- **An upright square is injective in the front view.** -/
theorem injOn_of_upright (hκ : ContDiffOn ℝ 1 κ unitSquare)
    (hup : ∀ q ∈ unitSquare, ∀ w : ℝ × ℝ, w ≠ 0 →
      0 < w.1 * (frontView (fderivWithin ℝ κ unitSquare q w)).1 +
        w.2 * (frontView (fderivWithin ℝ κ unitSquare q w)).2) :
    InjOn (fun q => frontView (κ q)) unitSquare := by
  intro q hq q' hq' e
  by_contra hne
  set d := q' - q with hd
  have hd0 : d ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  set γ : ℝ → ℝ × ℝ := fun s => q + s • d
  have hγ : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ unitSquare := fun s hs =>
    ((convex_Icc 0 1).prod (convex_Icc 0 1)).add_smul_sub_mem hq hq' hs
  set f : ℝ → ℝ := fun s => d.1 * (frontView (κ (γ s))).1 + d.2 * (frontView (κ (γ s))).2
  have hdf : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f
      (d.1 * (frontView (fderivWithin ℝ κ unitSquare (γ s) d)).1 +
        d.2 * (frontView (fderivWithin ℝ κ unitSquare (γ s) d)).2) (Icc 0 1) s := fun s hs => by
    have h1 : HasDerivWithinAt γ d (Icc 0 1) s :=
      (((hasDerivAt_id s).smul_const d).const_add q).congr_deriv (one_smul ℝ d) |>.hasDerivWithinAt
    have h2 := frontView.hasFDerivAt.comp_hasDerivWithinAt s
      (((hκ _ (hγ s hs)).differentiableWithinAt one_ne_zero).hasFDerivWithinAt.comp_hasDerivWithinAt
        s h1 fun x hx => hγ x hx)
    have h3 : HasDerivWithinAt (fun v => (frontView (κ (γ v))).1)
        (frontView (fderivWithin ℝ κ unitSquare (γ s) d)).1 (Icc 0 1) s := h2.fst
    have h4 : HasDerivWithinAt (fun v => (frontView (κ (γ v))).2)
        (frontView (fderivWithin ℝ κ unitSquare (γ s) d)).2 (Icc 0 1) s := h2.snd
    exact (h3.const_mul d.1).add (h4.const_mul d.2)
  have hmono : StrictMonoOn f (Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) (fun s hs => (hdf s hs).continuousWithinAt)
      fun s hs => ?_
    rw [interior_Icc] at hs
    rw [((hdf s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)).deriv]
    exact hup _ (hγ s (Ioo_subset_Icc_self hs)) d hd0
  have := hmono (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one
  simp only [f, γ, zero_smul, add_zero, one_smul, hd, add_sub_cancel] at this
  simp only at e
  rw [e] at this
  exact lt_irrefl _ this

/-- The derivative of a changed square. -/
theorem fderivWithin_comp_square (hκ : ContDiffOn ℝ 1 κ unitSquare)
    {g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hg : ContDiff ℝ 1 g) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    fderivWithin ℝ (g ∘ κ) unitSquare q =
      (fderiv ℝ g (κ q)).comp (fderivWithin ℝ κ unitSquare q) :=
  fderiv_comp_fderivWithin q (hg.differentiable one_ne_zero _)
    ((hκ q hq).differentiableWithinAt one_ne_zero)
    (((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)) q hq)

/-- **An upright square stays upright** under small changes of coordinates. -/
theorem exists_upright_perturb (hκ : ContDiffOn ℝ 1 κ unitSquare)
    (hup : ∀ q ∈ unitSquare, ∀ w : ℝ × ℝ, w ≠ 0 →
      0 < w.1 * (frontView (fderivWithin ℝ κ unitSquare q w)).1 +
        w.2 * (frontView (fderivWithin ℝ κ unitSquare q w)).2) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ 1 g →
      (∀ y, ‖fderiv ℝ g y - ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)‖ ≤ ε) →
      ∀ q ∈ unitSquare, ∀ w : ℝ × ℝ, w ≠ 0 →
        0 < w.1 * (frontView (fderivWithin ℝ (g ∘ κ) unitSquare q w)).1 +
          w.2 * (frontView (fderivWithin ℝ (g ∘ κ) unitSquare q w)).2 := by
  have hu : UniqueDiffOn ℝ unitSquare :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)
  set S : Set ((ℝ × ℝ) × (ℝ × ℝ)) := unitSquare ×ˢ sphere 0 1
  set F : (ℝ × ℝ) × (ℝ × ℝ) → ((ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) → ℝ := fun x A =>
    x.2.1 * (frontView (A (fderivWithin ℝ κ unitSquare x.1 x.2))).1 +
      x.2.2 * (frontView (A (fderivWithin ℝ κ unitSquare x.1 x.2))).2
  have hS : IsCompact S := (isCompact_Icc.prod isCompact_Icc).prod (isCompact_sphere 0 1)
  have hev : ∀ᶠ A in 𝓝 (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)), ∀ x ∈ S, 0 < F x A := by
    have h2 : ∀ x ∈ S, ∀ᶠ y : ((ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) in
        𝓝 (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ), x), y.2 ∈ S → 0 < F y.2 y.1 := by
      intro x hx
      have hc : ContinuousOn (fun y => F (Prod.snd y) (Prod.fst y))
          ((univ : Set ((ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ)) ×ˢ S) := by
        have hD : ContinuousOn (fun y : ((ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) =>
            frontView (y.1 (fderivWithin ℝ κ unitSquare y.2.1 y.2.2))) (univ ×ˢ S) := by
          refine frontView.continuous.comp_continuousOn (continuous_fst.continuousOn.clm_apply ?_)
          refine (((hκ.continuousOn_fderivWithin hu le_rfl).comp
            (continuous_fst.comp continuous_snd).continuousOn ?_).clm_apply
            (continuous_snd.comp continuous_snd).continuousOn)
          exact fun y hy => hy.2.1
        exact ((continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousOn.mul
          hD.fst).add ((continuous_snd.comp (continuous_snd.comp continuous_snd)).continuousOn.mul
            hD.snd)
      have hne : x.2 ≠ 0 := fun e => by simpa [e] using hx.2
      have := (hc (ContinuousLinearMap.id ℝ _, x) ⟨mem_univ _, hx⟩).eventually
        (eventually_gt_nhds (show 0 < F x (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) from
          hup _ hx.1 _ hne))
      rw [eventually_nhdsWithin_iff] at this
      exact this.mono fun y hy hyS => hy ⟨mem_univ _, hyS⟩
    exact (hS.eventually_forall_of_forall_eventually
      (P := fun A x => x ∈ S → 0 < F x A) h2).mono fun A hA x hx => hA x hx hx
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
  filter_upwards [Ioo_mem_nhdsGT hr] with ε hε g hg hgε q hq w hw
  have hA : dist (fderiv ℝ g (κ q)) (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) < r := by
    rw [dist_eq_norm]
    exact (hgε _).trans_lt hε.2
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have h := hball hA (q, ‖w‖⁻¹ • w) ⟨hq, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']⟩
  rw [fderivWithin_comp_square hκ hg hq]
  simp only [F, map_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
  have h' := mul_pos (mul_pos hn hn) h
  field_simp at h'
  exact h'

/-- Near its start a trace that leaves a square across a base in its plane is apart from it in
the front view by a multiple of their distance. -/
theorem eventually_apart (hκ : ContDiffOn ℝ 1 κ unitSquare)
    (hup : ∀ q ∈ unitSquare, ∀ w : ℝ × ℝ, w ≠ 0 →
      0 < w.1 * (frontView (fderivWithin ℝ κ unitSquare q w)).1 +
        w.2 * (frontView (fderivWithin ℝ κ unitSquare q w)).2)
    {l : ℝ} (hl : 0 < l) {z : ℝ → ℝ × ℝ × ℝ} (hz : ContDiffOn ℝ 1 z (Icc 0 l)) {x a b : ℝ}
    {top : Bool} (hx : (x, level top) ∈ unitSquare) (hb : 0 < b) (h0 : z 0 = κ (x, level top))
    (hd : derivWithin z (Icc 0 l) 0 =
      fderivWithin ℝ κ unitSquare (x, level top) (a, b * outward top)) :
    ∃ c > (0 : ℝ), ∀ᶠ p : ℝ × (ℝ × ℝ) in 𝓝[Icc 0 l ×ˢ unitSquare] (0, (x, level top)),
      c * ‖z p.1 - κ p.2‖ ≤ ‖frontView (z p.1) - frontView (κ p.2)‖ := by
  set q₀ : ℝ × ℝ := (x, level top)
  set w : ℝ × ℝ := (a, b * outward top)
  set A : (ℝ × ℝ) →L[ℝ] ℝ × ℝ := frontView.comp (fderivWithin ℝ κ unitSquare q₀)
  have hA : LinearMap.ker A.toLinearMap = ⊥ := LinearMap.ker_eq_bot'.2 fun v hv => by
    by_contra hv0
    have h1 : frontView (fderivWithin ℝ κ unitSquare q₀ v) = 0 := hv
    simpa [h1] using hup q₀ hx v hv0
  obtain ⟨C, hC0, hC⟩ := A.toLinearMap.exists_antilipschitzWith hA
  set P : Set (ℝ × (ℝ × ℝ)) := Icc 0 l ×ˢ unitSquare
  set Λ : (ℝ × (ℝ × ℝ)) →L[ℝ] ℝ × ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).smulRight (fderivWithin ℝ κ unitSquare q₀ w) -
      (fderivWithin ℝ κ unitSquare q₀).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hF : HasFDerivWithinAt (fun p : ℝ × (ℝ × ℝ) => z p.1 - κ p.2) Λ P (0, q₀) := by
    have h1 : HasFDerivWithinAt z (ContinuousLinearMap.toSpanSingleton ℝ
        (fderivWithin ℝ κ unitSquare q₀ w)) (Icc 0 l) 0 := hd ▸
      ((hz 0 ⟨le_rfl, hl.le⟩).differentiableWithinAt one_ne_zero).hasDerivWithinAt.hasFDerivWithinAt
    have h1' := h1.comp ((0 : ℝ), q₀)
      (hasFDerivWithinAt_fst (𝕜 := ℝ) (s := P) (p := ((0 : ℝ), q₀))) fun p hp => hp.1
    have h2' := ((hκ q₀ hx).differentiableWithinAt one_ne_zero).hasFDerivWithinAt.comp
      ((0 : ℝ), q₀) (hasFDerivWithinAt_snd (𝕜 := ℝ) (s := P) (p := ((0 : ℝ), q₀))) fun p hp => hp.2
    refine (h1'.sub h2').congr_fderiv ?_
    ext <;> simp [Λ, w]
  -- the derivative separates
  set M : ℝ := (1 + ‖w‖) / b + 1
  have hM : 0 < M := by positivity
  have hlow : ∀ p ∈ P, ‖p - (0, q₀)‖ ≤ M * (C * ‖frontView (Λ (p - (0, q₀)))‖) := by
    rintro ⟨u, q⟩ ⟨hu, hq⟩
    set v : ℝ × ℝ := u • w - (q - q₀) with hv
    have e : frontView (Λ ((u, q) - ((0 : ℝ), q₀))) = A v := by
      simp [Λ, A, hv, Prod.mk_sub_mk, map_sub, map_smul]
    rw [e]
    have hsgn : 0 ≤ outward top * (level top - q.2) := by
      obtain ⟨-, h1, h2⟩ := hq
      cases top <;> simp [level, outward] <;> linarith
    have hv2 : u * b ≤ ‖v‖ := by
      refine le_trans ?_ (norm_snd_le v)
      refine le_trans ?_ (le_of_eq_of_le (show |outward top * v.2| = _ from rfl)
        (by cases top <;> simp [outward, Real.norm_eq_abs]))
      refine le_trans ?_ (le_abs_self _)
      have : outward top * v.2 = u * b + outward top * (level top - q.2) := by
        simp only [hv, w, q₀, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]
        cases top <;> simp [outward, level] <;> ring
      linarith
    have hu' : u ≤ ‖v‖ / b := (le_div_iff₀ hb).2 hv2
    have hvq : ‖q - q₀‖ ≤ u * ‖w‖ + ‖v‖ := by
      calc ‖q - q₀‖ = ‖u • w - v‖ := by simp [hv]
        _ ≤ ‖u • w‖ + ‖v‖ := norm_sub_le _ _
        _ = u * ‖w‖ + ‖v‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu.1]
    have hCv : ‖v‖ ≤ C * ‖A v‖ := hC.le_mul_norm (map_zero _) v
    calc ‖(u, q) - ((0 : ℝ), q₀)‖ ≤ u + ‖q - q₀‖ := by
            rw [Prod.mk_sub_mk, sub_zero, Prod.norm_mk]
            refine max_le ?_ (by linarith [hu.1])
            rw [Real.norm_eq_abs, abs_of_nonneg hu.1]
            linarith [norm_nonneg (q - q₀)]
      _ ≤ u * (1 + ‖w‖) + ‖v‖ := by linarith
      _ ≤ ‖v‖ / b * (1 + ‖w‖) + ‖v‖ := by gcongr
      _ = M * ‖v‖ := by simp only [M]; ring
      _ ≤ M * (C * ‖A v‖) := by gcongr
  set c₀ : ℝ := 1 / (M * C) with hc₀
  have hC' : (0 : ℝ) < C := hC0
  have hF' := frontView.hasFDerivAt.comp_hasFDerivWithinAt ((0 : ℝ), q₀) hF
  have hzero : z 0 - κ q₀ = 0 := sub_eq_zero.2 h0
  have hsmall := hF'.isLittleO.def (show 0 < c₀ / 2 by positivity)
  have hbig := hF.isBigO_sub.exists_pos
  obtain ⟨B, hB, hB'⟩ := hbig
  refine ⟨c₀ / 2 / B, by positivity, ?_⟩
  filter_upwards [hsmall, hB'.bound, self_mem_nhdsWithin] with p hp hp' hpP
  simp only [Function.comp_apply, ContinuousLinearMap.coe_comp, hzero, sub_zero, map_zero] at hp hp'
  have h3 : c₀ * ‖p - (0, q₀)‖ ≤ ‖frontView (Λ (p - (0, q₀)))‖ := by
    rw [hc₀, one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    linarith [hlow p hpP]
  have h4 : c₀ / 2 * ‖p - (0, q₀)‖ ≤ ‖frontView (z p.1) - frontView (κ p.2)‖ := by
    rw [← map_sub]
    linarith [norm_le_insert (frontView (z p.1 - κ p.2)) (frontView (Λ (p - (0, q₀)))),
      norm_nonneg (p - (0, q₀))]
  calc c₀ / 2 / B * ‖z p.1 - κ p.2‖ ≤ c₀ / 2 / B * (B * ‖p - (0, q₀)‖) := by gcongr
    _ = c₀ / 2 * ‖p - (0, q₀)‖ := by field_simp
    _ ≤ _ := h4

/-- The open conditions on a trace hold after small changes of the points and vectors. -/
theorem IsLegTrace.exists_open_perturb {K : Set (ℝ × ℝ × ℝ)} {j : Fin 4} {l : ℝ}
    {z n : ℝ → ℝ × ℝ × ℝ} (h : IsLegTrace K j l z n) {l₀ : ℝ} (hl₀ : l₀ ∈ Ico 0 l) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∀ u ∈ Icc 0 l, ∀ y, ‖y‖ ≤ ε →
        0 < (legCoord j (z u + y)).1 ∧ 0 < (legCoord j (z u + y)).2.1) ∧
      ∀ A : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ, ‖A - ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)‖ ≤ ε →
        (∀ u ∈ Icc 0 l, ((legVector j).symm (A (derivWithin z (Icc 0 l) u))).2.2 < 0) ∧
        (∀ u ∈ Icc 0 l₀, outward (isUpper j) *
          det3 ((legVector j).symm (A (derivWithin z (Icc 0 l) u))) (sheet j)
            ((legVector j).symm (A (n u))) < 0) ∧
        outward (isUpper j) * det3 ((legVector j).symm (A (derivWithin z (Icc 0 l) 0))) (sheet j)
          (0, 0, faceSide j / 4) < 0 := by
  set z' : ℝ → ℝ × ℝ × ℝ := derivWithin z (Icc 0 l)
  set Lc := (legVector j).symm
  have hud := uniqueDiffOn_Icc h.pos
  have hz'c : ContinuousOn z' (Icc 0 l) := h.contDiffOn.continuousOn_derivWithin hud le_rfl
  have hzc := h.contDiffOn.continuousOn
  have hold : ∀ u ∈ Icc 0 l, derivWithin (fun v => legCoord j (z v)) (Icc 0 l) u = Lc (z' u) :=
    fun u hu => ((hasFDerivAt_legCoord j (z u)).comp_hasDerivWithinAt u
      ((h.contDiffOn u hu).differentiableWithinAt one_ne_zero).hasDerivWithinAt).derivWithin
        (hud u hu)
  have hI0 : Icc 0 l₀ ⊆ Icc 0 l := Icc_subset_Icc_right hl₀.2.le
  have hI0' : Icc 0 l₀ ⊆ Ico 0 l := fun u hu => ⟨hu.1, hu.2.trans_lt hl₀.2⟩
  have happ := exists_forall_neg_map (ψ := fun x _ => (Lc x).2.2) isCompact_Icc hz'c hz'c
    (by fun_prop) fun u hu => hold u hu ▸ h.approach u hu
  have hfr := exists_forall_neg_map
    (ψ := fun x y => outward (isUpper j) * det3 (Lc x) (sheet j) (Lc y)) isCompact_Icc
    (hz'c.mono hI0) (h.continuousOn_framing.mono hI0') (by unfold det3; fun_prop) fun u hu => by
      have h1 := h.framed u (hI0' hu)
      rw [hold u (hI0 hu), fderiv_legCoord] at h1
      exact h1
  have hfu := exists_forall_neg_map
    (ψ := fun x _ => outward (isUpper j) * det3 (Lc x) (sheet j) (0, 0, faceSide j / 4))
    isCompact_singleton (hz'c.mono (singleton_subset_iff.2 (left_mem_Icc.2 h.pos.le)))
    continuousOn_const (by unfold det3; fun_prop) (w := 0) fun u hu => by
      obtain rfl : u = 0 := hu
      exact hold 0 (left_mem_Icc.2 h.pos.le) ▸ h.frontUp
  have hqu := exists_forall_pos (P := ℝ × ℝ × ℝ) isCompact_Icc
    (Φ := fun p => min (legCoord j (z p.1 + p.2)).1 (legCoord j (z p.1 + p.2)).2.1) (p₀ := 0)
    (by
      have hc := (contDiff_legCoord j).continuous.comp_continuousOn
        ((hzc.comp continuous_fst.continuousOn fun p hp => hp.1).add continuous_snd.continuousOn)
          (s := Icc 0 l ×ˢ (univ : Set (ℝ × ℝ × ℝ)))
      exact hc.fst.inf hc.snd.fst)
    fun u hu => by
      rw [add_zero]
      exact lt_min (h.quarter u hu).1 (h.quarter u hu).2
  filter_upwards [happ, hfr, hfu, hqu] with ε happ hfr hfu hqu
  exact ⟨fun u hu y hy => lt_min_iff.1 (hqu u hu y (by rwa [dist_zero_right])),
    fun A hA => ⟨happ A hA, hfr A hA, hfu A hA 0 rfl⟩⟩

/-- The square and a trace from it are seen apart after small changes of coordinates. -/
theorem IsLegTrace.exists_beside_perturb (hκ : ContDiffOn ℝ 1 κ unitSquare)
    (hup : ∀ q ∈ unitSquare, ∀ w : ℝ × ℝ, w ≠ 0 →
      0 < w.1 * (frontView (fderivWithin ℝ κ unitSquare q w)).1 +
        w.2 * (frontView (fderivWithin ℝ κ unitSquare q w)).2)
    {j : Fin 4} {l : ℝ} {z n : ℝ → ℝ × ℝ × ℝ} (h : IsLegTrace (κ '' unitSquare) j l z n)
    {x a b : ℝ} {top : Bool} (hx : (x, level top) ∈ unitSquare) (hb : 0 < b)
    (h0 : z 0 = κ (x, level top))
    (hd : derivWithin z (Icc 0 l) 0 =
      fderivWithin ℝ κ unitSquare (x, level top) (a, b * outward top)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, Differentiable ℝ g →
      (∀ y, ‖g y - y‖ ≤ ε ∧ ‖fderiv ℝ g y - ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)‖ ≤ ε) →
      ∀ u ∈ Icc (0 : ℝ) l, ∀ p ∈ (g ∘ κ) '' unitSquare, frontView ((g ∘ z) u) = frontView p →
        (u = 0 ∧ p = (g ∘ z) 0) ∨
          ∀ p' ∈ (g ∘ κ) '' unitSquare, (legCoord j ((g ∘ z) u)).2.2 < (legCoord j p').2.2 := by
  set Lc : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
    ((legVector j).symm : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ)
  -- apart from the square
  obtain ⟨c, hc, hnear⟩ := eventually_apart hκ hup h.pos h.contDiffOn hx hb h0 hd
  rw [eventually_nhdsWithin_iff, _root_.eventually_nhds_iff] at hnear
  obtain ⟨N, hN, hNo, h0N⟩ := hnear
  have hinj := injOn_of_upright hκ hup
  have hκc := hκ.continuousOn
  have hzc := h.contDiffOn.continuousOn
  set S₂ : Set (ℝ × (ℝ × ℝ)) := (Icc 0 l ×ˢ unitSquare) \ N
  set S₃ : Set ((ℝ × (ℝ × ℝ)) × (ℝ × ℝ)) := S₂ ×ˢ unitSquare
  set F : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) → ℝ := fun p =>
    max ‖frontView (z p.1.1) - frontView (κ p.1.2)‖
      ((legCoord j (κ p.2)).2.2 - (legCoord j (z p.1.1)).2.2) with hF
  have hS₃ : IsCompact S₃ := ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).diff
    hNo).prod (isCompact_Icc.prod isCompact_Icc)
  have hFc : ContinuousOn F S₃ := by
    have e1 : ContinuousOn (fun p : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) => z p.1.1) S₃ :=
      hzc.comp (continuous_fst.comp continuous_fst).continuousOn fun p hp => hp.1.1.1
    have e2 : ContinuousOn (fun p : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) => κ p.1.2) S₃ :=
      hκc.comp (continuous_snd.comp continuous_fst).continuousOn fun p hp => hp.1.1.2
    have e3 : ContinuousOn (fun p : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) => κ p.2) S₃ :=
      hκc.comp continuous_snd.continuousOn fun p hp => hp.2
    exact ((frontView.continuous.comp_continuousOn e1).sub
      (frontView.continuous.comp_continuousOn e2)).norm.sup
        ((((contDiff_legCoord j).continuous.comp_continuousOn e3).snd.snd).sub
          ((contDiff_legCoord j).continuous.comp_continuousOn e1).snd.snd)
  have hFpos : ∀ p ∈ S₃, 0 < F p := by
    rintro ⟨⟨u, q⟩, q'⟩ ⟨⟨⟨hu, hq⟩, hnN⟩, hq'⟩
    by_cases e : frontView (z u) = frontView (κ q)
    · refine lt_max_of_lt_right ?_
      rcases h.beside u hu _ (mem_image_of_mem κ hq) e with ⟨rfl, e'⟩ | hlt
      · refine absurd ?_ hnN
        show ((0 : ℝ), q) ∈ N
        have hqx : q = (x, level top) := hinj hq hx (congrArg frontView (e'.trans h0))
        rw [hqx]
        exact h0N
      · exact sub_pos.2 (hlt _ (mem_image_of_mem κ hq'))
    · exact lt_max_of_lt_left (norm_pos_iff.2 (sub_ne_zero.2 e))
  obtain ⟨η, hη, hηle⟩ := hS₃.exists_forall_le' hFc hFpos
  set Mf := ‖frontView‖
  set Mc := ‖Lc‖
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Mf * ε < c ∧ 2 * (Mf * ε) < η ∧ 2 * (Mc * ε) < η := by
    refine (Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_)).filter_mono nhdsWithin_le_nhds
    all_goals
      refine ((Continuous.tendsto (by fun_prop) (0 : ℝ)).eventually_lt_const ?_)
      simpa
  filter_upwards [hsmall] with ε ⟨hεc, hεη, hεη'⟩ g hg hgε u hu p hp e
  have hlip : ∀ y y', ‖(g y - y) - (g y' - y')‖ ≤ ε * ‖y - y'‖ := fun y y' =>
    Convex.norm_image_sub_le_of_norm_fderiv_le (f := fun y => g y - y)
      (fun y _ => (hg y).sub differentiableAt_id)
      (fun y _ => by
        rw [fderiv_fun_sub (hg y) differentiableAt_fun_id, fderiv_fun_id]
        exact (hgε y).2)
      convex_univ (mem_univ y') (mem_univ y)
  obtain ⟨q, hq, rfl⟩ := hp
  have e' : frontView (g (z u)) = frontView (g (κ q)) := e
  have hdiff : frontView (z u) - frontView (κ q) =
      -frontView ((g (z u) - z u) - (g (κ q) - κ q)) := by
    simp only [map_sub, e']
    abel
  have hbound : ‖frontView (z u) - frontView (κ q)‖ ≤ Mf * (ε * ‖z u - κ q‖) := by
    rw [hdiff, norm_neg]
    exact (frontView.le_opNorm _).trans (by gcongr; exact hlip _ _)
  by_cases hn : (u, q) ∈ N
  · have h1 : c * ‖z u - κ q‖ ≤ ‖frontView (z u) - frontView (κ q)‖ := hN _ hn ⟨hu, hq⟩
    have h2 : ‖z u - κ q‖ = 0 := by nlinarith [norm_nonneg (z u - κ q)]
    rw [norm_eq_zero, sub_eq_zero] at h2
    rcases h.beside u hu _ (mem_image_of_mem κ hq) (congrArg frontView h2) with ⟨h3, h4⟩ | hlt
    · exact Or.inl ⟨h3, congrArg g h4⟩
    · exact absurd (hlt _ (mem_image_of_mem κ hq)) (by rw [h2]; exact lt_irrefl _)
  · refine Or.inr ?_
    rintro _ ⟨q', hq', rfl⟩
    have h1 := hηle ((u, q), q') ⟨⟨⟨hu, hq⟩, hn⟩, hq'⟩
    simp only [hF] at h1
    have h2 : ‖frontView (z u) - frontView (κ q)‖ ≤ 2 * (Mf * ε) := by
      rw [hdiff, norm_neg]
      refine (frontView.le_opNorm _).trans ?_
      rw [show 2 * (Mf * ε) = Mf * (ε + ε) by ring]
      gcongr
      exact (norm_sub_le _ _).trans (add_le_add (hgε _).1 (hgε _).1)
    have h3 : η ≤ (legCoord j (κ q')).2.2 - (legCoord j (z u)).2.2 := by
      rcases le_max_iff.1 h1 with h4 | h4
      · linarith
      · exact h4
    have hτ : ∀ y, |(legCoord j (g y)).2.2 - (legCoord j y).2.2| ≤ Mc * ε := fun y => by
      have e : legCoord j (g y) - legCoord j y = Lc (g y - y) := by
        have e0 : ∀ x, legCoord j x = Lc (x - legPoint j 0) := fun x => by
          show _ = (legVector j).symm (x - legPoint j 0)
          conv_rhs => rw [← legPoint_legCoord j x, legPoint_eq_legVector]
          simp
        rw [e0, e0, ← map_sub]
        congr 1
        abel
      have h5 := (norm_snd_le _).trans ((norm_snd_le _).trans
        ((Lc.le_opNorm (g y - y)).trans (mul_le_mul_of_nonneg_left (hgε y).1 (norm_nonneg _))))
      rw [← e] at h5
      simpa [Real.norm_eq_abs] using h5
    show (legCoord j (g (z u))).2.2 < (legCoord j (g (κ q'))).2.2
    linarith [abs_le.1 (hτ (z u)), abs_le.1 (hτ (κ q'))]

/-- **A trace of a leg stays a trace** under small changes of coordinates that are the identity
outside a compact part of the open tetrahedron. -/
theorem IsLegTrace.exists_perturb (hκ : ContDiffOn ℝ 1 κ unitSquare)
    (hup : ∀ q ∈ unitSquare, ∀ w : ℝ × ℝ, w ≠ 0 →
      0 < w.1 * (frontView (fderivWithin ℝ κ unitSquare q w)).1 +
        w.2 * (frontView (fderivWithin ℝ κ unitSquare q w)).2)
    {j : Fin 4} {l : ℝ} {z n : ℝ → ℝ × ℝ × ℝ} (h : IsLegTrace (κ '' unitSquare) j l z n)
    {x a b : ℝ} {top : Bool} (hx : (x, level top) ∈ unitSquare) (hb : 0 < b)
    (h0 : z 0 = κ (x, level top))
    (hd : derivWithin z (Icc 0 l) 0 =
      fderivWithin ℝ κ unitSquare (x, level top) (a, b * outward top))
    {L : Set (ℝ × ℝ × ℝ)} (hL : IsCompact L) (hLo : L ⊆ openTetrahedron) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ 1 g → (∀ y ∉ L, g y = y) →
      (∀ y, ‖g y - y‖ ≤ ε ∧ ‖fderiv ℝ g y - ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)‖ ≤ ε) →
      IsLegTrace ((g ∘ κ) '' unitSquare) j l (g ∘ z) (fun u => fderiv ℝ g (z u) (n u)) := by
  set Lc : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
    ((legVector j).symm : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ)
  set z' : ℝ → ℝ × ℝ × ℝ := derivWithin z (Icc 0 l)
  have hud := uniqueDiffOn_Icc h.pos
  have hzd : ∀ u ∈ Icc 0 l, HasDerivWithinAt z (z' u) (Icc 0 l) u := fun u hu =>
    ((h.contDiffOn u hu).differentiableWithinAt one_ne_zero).hasDerivWithinAt
  have hold : ∀ u ∈ Icc 0 l, derivWithin (fun v => legCoord j (z v)) (Icc 0 l) u = Lc (z' u) :=
    fun u hu => ((hasFDerivAt_legCoord j (z u)).comp_hasDerivWithinAt u (hzd u hu)).derivWithin
      (hud u hu)
  have hzc := h.contDiffOn.continuousOn
  -- before the face the change may reach
  obtain ⟨l₀, hl₀, hl₀'⟩ : ∃ l₀ ∈ Ico 0 l, ∀ u ∈ Icc l₀ l, z u ∉ L := by
    have hlL : z l ∉ L := fun hm => by simpa [h.finish] using hLo hm j
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.1
      ((hzc l ⟨h.pos.le, le_rfl⟩).preimage_mem_nhdsWithin (hL.isClosed.isOpen_compl.mem_nhds hlL))
    refine ⟨max 0 (l - r / 2), ⟨le_max_left _ _, max_lt h.pos (by linarith)⟩, fun u hu => ?_⟩
    refine hsub ⟨?_, (le_max_left _ _).trans hu.1, hu.2⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hu.2, (le_max_right 0 (l - r / 2)).trans hu.1]
  obtain ⟨δ, hδ, hδsub⟩ := hL.exists_cthickening_subset_open
    DualModel.isOpen_openTetrahedron hLo
  have hopen := h.exists_open_perturb hl₀
  have hbeside := h.exists_beside_perturb hκ hup hx hb h0 hd
  filter_upwards [hopen, hbeside, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)]
    with ε ⟨hqu, hopen⟩ hbeside hεδ g hg hgL hgε
  have hεδ : ε < δ := hεδ
  have hgo : MapsTo g openTetrahedron openTetrahedron := fun y hy => by
    by_cases hyL : y ∈ L
    · refine hδsub (mem_cthickening_of_dist_le _ y δ L hyL ?_)
      rw [dist_eq_norm]
      exact (hgε y).1.trans hεδ.le
    · rwa [hgL y hyL]
  have hnew : ∀ u ∈ Icc 0 l, derivWithin (fun v => legCoord j ((g ∘ z) v)) (Icc 0 l) u =
      Lc (fderiv ℝ g (z u) (z' u)) := fun u hu =>
    ((hasFDerivAt_legCoord j _).comp_hasDerivWithinAt u
      ((hg.differentiable one_ne_zero (z u)).hasFDerivAt.comp_hasDerivWithinAt u
        (hzd u hu))).derivWithin (hud u hu)
  have hid : ∀ u ∈ Icc l₀ l, fderiv ℝ g (z u) = ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) :=
    fun u hu => by
      rw [Filter.EventuallyEq.fderiv_eq (f := id) (eventually_of_mem
        (hL.isClosed.isOpen_compl.mem_nhds (hl₀' u hu)) fun y hy => hgL y hy), fderiv_id]
  refine
    { pos := h.pos
      contDiffOn := hg.comp_contDiffOn h.contDiffOn
      continuousOn_framing := ?_
      mem := fun u hu => hgo (h.mem u hu)
      start := ⟨(x, level top), hx, congrArg g h0.symm⟩
      finish := ?_
      quarter := fun u hu => ?_
      approach := fun u hu => ?_
      framed := fun u hu => ?_
      frontUp := ?_
      beside := fun u hu p hp e => ?_ }
  · exact ((hg.continuous_fderiv one_ne_zero).comp_continuousOn
      (hzc.mono Ico_subset_Icc_self)).clm_apply h.continuousOn_framing
  · show bary (g (z l)) j = 0
    rw [hgL _ (hl₀' l ⟨hl₀.2.le, le_rfl⟩)]
    exact h.finish
  · have h1 := hqu u hu (g (z u) - z u) (hgε _).1
    rw [add_sub_cancel] at h1
    exact h1
  · rw [hnew u hu]
    exact (hopen _ (hgε _).2).1 u hu
  · rw [hnew u (Ico_subset_Icc_self hu), fderiv_legCoord]
    rcases le_or_gt u l₀ with hu0 | hu0
    · exact (hopen _ (hgε _).2).2.1 u ⟨hu.1, hu0⟩
    · have h1 := h.framed u hu
      rw [hold u (Ico_subset_Icc_self hu), fderiv_legCoord] at h1
      simpa [hid u ⟨hu0.le, hu.2.le⟩] using h1
  · rw [hnew 0 (left_mem_Icc.2 h.pos.le)]
    exact (hopen _ (hgε _).2).2.2
  · exact hbeside g (hg.differentiable one_ne_zero) hgε u hu p hp e

end FieldTheoryResults.Orbifold.Rigidity

end
