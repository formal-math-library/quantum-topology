/-
Nearly holomorphic functions over a disc that are zero.
-/
import Canon.Lemmas.BareCurves.HolomorphicFunctions

/-!
# Nearly holomorphic functions over a disc

On a part of a compact surface with boundary let `s` be a function with values in the unit disc and
`f` a pair of functions, all of them nearly holomorphic. Near the circle let `f` and `s f` be
holomorphic functions of `1 / s` that continue to a disc about zero. So the surface closes up to one
without holes, up to real boundary values, and by Stokes' theorem `f` and `s f` are constant.

## Main result

* `BareCurves.eq_zero_of_nearly_holomorphic`
-/

open Complex Filter Manifold Metric Set Topology
open FurtherProofs.OoguriVafa
open scoped ContDiff

noncomputable section

namespace BareCurves

/-! ### Closing up the plane -/

/-- A map of the plane to itself that is zero on a disc and the identity outside a larger one. -/
private def squash (w : ℂ) : ℂ := Real.smoothTransition (3 * (normSq w - 16 / 9)) • w

private theorem contDiff_squash : ContDiff ℝ ∞ squash := by
  have h : ContDiff ℝ ∞ fun z : ℂ => normSq z := by
    simp only [normSq_apply]
    exact (reCLM.contDiff.mul reCLM.contDiff).add (imCLM.contDiff.mul imCLM.contDiff)
  exact (Real.smoothTransition.contDiff.comp (contDiff_const.mul (h.sub contDiff_const))).smul
    contDiff_id

private theorem squash_eq_zero {w : ℂ} (hw : ‖w‖ ≤ 4 / 3) : squash w = 0 := by
  rw [squash, Real.smoothTransition.zero_of_nonpos, zero_smul]
  rw [normSq_eq_norm_sq]
  nlinarith [norm_nonneg w]

private theorem squash_eq {w : ℂ} (hw : 16 / 11 ≤ ‖w‖) : squash w = w := by
  rw [squash, Real.smoothTransition.one_of_one_le, one_smul]
  rw [normSq_eq_norm_sq]
  nlinarith [norm_nonneg w]

private theorem norm_squash_le (w : ℂ) : ‖squash w‖ ≤ ‖w‖ := by
  rw [squash, norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)

/-- The map `squash` does not reverse the orientation. -/
private theorem squash_nonneg (w v : ℂ) :
    0 ≤ (star (fderiv ℝ squash w v) * fderiv ℝ squash w (I * v)).im := by
  have hN : HasFDerivAt (fun z : ℂ => normSq z) ((2 * w.re) • reCLM + (2 * w.im) • imCLM) w := by
    have h1 : (fun z : ℂ => normSq z) = fun z => z.re ^ 2 + z.im ^ 2 := by
      funext z
      rw [normSq_apply]
      ring
    rw [h1]
    refine ((reCLM.hasFDerivAt.pow 2).add (imCLM.hasFDerivAt.pow 2)).congr_fderiv
      (ContinuousLinearMap.ext fun v => ?_)
    simp
  set t := 3 * (normSq w - 16 / 9)
  have h1 : HasFDerivAt (fun z : ℂ => 3 * (normSq z - 16 / 9)) _ w :=
    (hN.sub_const _).const_mul 3
  have h2 := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) t).hasDerivAt
  have h3 := (h2.comp_hasFDerivAt w h1).smul (hasFDerivAt_id w)
  have h4 : fderiv ℝ squash w = _ := h3.fderiv
  have h5 : 0 ≤ deriv Real.smoothTransition t := Real.smoothTransition.monotone.deriv_nonneg
  have h6 := Real.smoothTransition.nonneg t
  have h7 : (star (fderiv ℝ squash w v) * fderiv ℝ squash w (I * v)).im =
      Real.smoothTransition t * (v.re ^ 2 + v.im ^ 2) * (Real.smoothTransition t +
        6 * deriv Real.smoothTransition t * (w.re ^ 2 + w.im ^ 2)) := by
    rw [h4]
    simp [t]
    ring
  rw [h7]
  positivity

/-! ### The area of a pair of functions -/

/-- The pairs of vectors of the plane. -/
private abbrev Pair : Type := (Fin 2 → ℂ) × (Fin 2 → ℂ)

/-- The imaginary part of the Hermitian product of two pairs of vectors. -/
private def pairArea : Pair →L[ℝ] Pair →L[ℝ] ℝ :=
  let L : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := reCLM.smulRight imCLM - imCLM.smulRight reCLM
  let P (k : Fin 2) : (Fin 2 → ℂ) →L[ℝ] ℂ := .proj k
  ∑ k, (L.bilinearComp ((P k).comp (.fst ℝ _ _)) ((P k).comp (.fst ℝ _ _)) +
    L.bilinearComp ((P k).comp (.snd ℝ _ _)) ((P k).comp (.snd ℝ _ _)))

private theorem pairArea_apply (u v : Pair) : pairArea u v =
    ∑ k, ((star (u.1 k) * v.1 k).im + (star (u.2 k) * v.2 k).im) := by
  simp [pairArea]
  ring

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S]

/-- **Stokes' theorem** for pairs of functions whose area is not negative. -/
private theorem pairArea_eq_zero [CompactSpace S] {G : S → Pair}
    (hG : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Pair) ∞ G)
    (hb : ∀ p ∈ (𝓡∂ 2).boundary S, pairArea (G p) (partialDeriv G 1 p) = 0)
    (h0 : ∀ p, 0 ≤ pairArea (partialDeriv G 1 p) (partialDeriv G 0 p)) (p : S) :
    pairArea (partialDeriv G 1 p) (partialDeriv G 0 p) = 0 := by
  have h1 (j : Fin 2) (p : S) : partialDeriv (fun p => pairArea (G p)) j p =
      pairArea (partialDeriv G j p) := by
    rw [partialDeriv_comp_fderiv pairArea.differentiableAt (hG.mdifferentiableAt (by simp)),
      pairArea.fderiv]
  have h2 (u v : Pair) : pairArea v u = -pairArea u v := by
    rw [pairArea_apply, pairArea_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
    ring
  have h3 := wedge_eq_zero_of_nonneg (κ := fun p => pairArea (G p)) hG
    (pairArea.contDiff.contMDiff.comp hG) hb (fun p => by
      rw [h1, h1, h2 (partialDeriv G 1 p) (partialDeriv G 0 p)]
      linarith [h0 p]) p
  rw [h1, h1, h2 (partialDeriv G 1 p) (partialDeriv G 0 p)] at h3
  linarith

/-- The area of two functions that are nearly holomorphic, and whose quotient is so, too. -/
private theorem le_pairArea {u v : Pair} {s : ℂ} {f : Fin 2 → ℂ} {σ σ' : ℂ} (hs : ‖s‖ ≤ 1)
    (hf : ‖f‖ ≤ 1) (hu : u.2 = σ • f + s • u.1) (hv : v.2 = σ' • f + s • v.1)
    (h1 : ‖σ' - I * σ‖ ≤ 1 / 100 * (‖u.1‖ + ‖f‖ * ‖σ‖))
    (h2 : ‖v.1 - I • u.1‖ ≤ 1 / 100 * (‖u.1‖ + ‖f‖ * ‖σ‖)) :
    1 / 2 * (‖u.1‖ ^ 2 + ‖u.2‖ ^ 2) ≤ pairArea u v := by
  have h0 (a b : Fin 2 → ℂ) : ‖a‖ ^ 2 - 2 * ‖a‖ * ‖b - I • a‖ ≤ ∑ k, (star (a k) * b k).im := by
    have h3 (k : Fin 2) : ‖a k‖ ^ 2 - ‖a‖ * ‖b - I • a‖ ≤ (star (a k) * b k).im := by
      have h4 : (star (a k) * b k).im = ‖a k‖ ^ 2 + (star (a k) * (b - I • a) k).im := by
        rw [← normSq_eq_norm_sq, normSq_apply]
        simp
        ring
      have h5 := (abs_le.1 (abs_im_le_norm (star (a k) * (b - I • a) k))).1
      rw [norm_mul, norm_star] at h5
      have h6 := mul_le_mul (norm_le_pi_norm a k) (norm_le_pi_norm (b - I • a) k) (norm_nonneg _)
        (norm_nonneg _)
      linarith
    have h4 : ‖a‖ ≤ max ‖a 0‖ ‖a 1‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2
      (Fin.forall_fin_two.2 ⟨le_max_left _ _, le_max_right _ _⟩)
    have h5 : ‖a‖ ^ 2 ≤ ‖a 0‖ ^ 2 + ‖a 1‖ ^ 2 := by
      rcases max_choice ‖a 0‖ ‖a 1‖ with h | h <;> rw [h] at h4 <;>
        linarith [pow_le_pow_left₀ (norm_nonneg a) h4 2, sq_nonneg ‖a 0‖, sq_nonneg ‖a 1‖]
    rw [Fin.sum_univ_two]
    linarith [h3 0, h3 1]
  have h3 : ‖f‖ * ‖σ‖ ≤ ‖u.1‖ + ‖u.2‖ := by
    have h4 : σ • f = u.2 - s • u.1 := by rw [hu, add_sub_cancel_right]
    rw [mul_comm, ← norm_smul, h4]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, add_comm]
    exact add_le_add_left (mul_le_of_le_one_left (norm_nonneg _) hs) _
  have h4 : ‖v.2 - I • u.2‖ ≤ 2 * (1 / 100 * (‖u.1‖ + ‖f‖ * ‖σ‖)) := by
    have h5 : v.2 - I • u.2 = (σ' - I * σ) • f + s • (v.1 - I • u.1) := by
      rw [hu, hv]
      module
    rw [h5, two_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hf).trans h1
    · rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs).trans h2
  rw [pairArea_apply, Finset.sum_add_distrib]
  have h5 := h0 u.1 v.1
  have h6 := h0 u.2 v.2
  have h7 := mul_le_mul_of_nonneg_left h2 (norm_nonneg u.1)
  have h8 := mul_le_mul_of_nonneg_left h4 (norm_nonneg u.2)
  have h9 := mul_le_mul_of_nonneg_left h3 (norm_nonneg u.1)
  have h10 := mul_le_mul_of_nonneg_left h3 (norm_nonneg u.2)
  nlinarith [sq_nonneg (‖u.1‖ - ‖u.2‖)]

/-- Where a pair is a holomorphic function of `squash z⁻¹`, its area is not negative. -/
private theorem pairArea_outer_nonneg {Φ : ℂ → Pair} {z : ℂ} (hz : z ≠ 0)
    (hΦ : DifferentiableAt ℂ Φ (squash z⁻¹)) (v : ℂ) :
    0 ≤ pairArea (fderiv ℝ (fun z => Φ (squash z⁻¹)) z v)
      (fderiv ℝ (fun z => Φ (squash z⁻¹)) z (I * v)) := by
  have h1 := (hasDerivAt_inv hz).hasFDerivAt.restrictScalars ℝ
  have h2 := (contDiff_squash.differentiable (by simp) z⁻¹).hasFDerivAt
  have h3 := hΦ.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have h4 (v : ℂ) : fderiv ℝ (fun z => Φ (squash z⁻¹)) z v =
      fderiv ℝ squash z⁻¹ (-(z ^ 2)⁻¹ * v) • deriv Φ (squash z⁻¹) := by
    have h5 : fderiv ℝ (fun z => Φ (squash z⁻¹)) z = _ := (h3.comp z (h2.comp z h1)).fderiv
    rw [h5]
    simp [mul_comm]
  have h5 (a b : ℂ) (ψ : Pair) : pairArea (a • ψ) (b • ψ) =
      (star a * b).im * ∑ k, (normSq (ψ.1 k) + normSq (ψ.2 k)) := by
    rw [pairArea_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [normSq_apply]
    ring
  rw [h4, h4, h5, mul_left_comm]
  exact mul_nonneg (squash_nonneg _ _) (Finset.sum_nonneg fun k _ =>
    add_nonneg (normSq_nonneg _) (normSq_nonneg _))

omit [BorderedRiemannSurface S] in
/-- The derivatives of the pair `(f, s f)`. -/
private theorem partialDeriv_pair {s : S → ℂ} {f : S → Fin 2 → ℂ} {p : S}
    (hs : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) s p)
    (hf : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Fin 2 → ℂ) f p) (j : Fin 2) :
    partialDeriv (fun p => (f p, s p • f p)) j p =
      (partialDeriv f j p, partialDeriv s j p • f p + s p • partialDeriv f j p) := by
  have h1 : HasFDerivAt (fun q : ℂ × (Fin 2 → ℂ) => (q.2, q.1 • q.2)) _ (s p, f p) :=
    hasFDerivAt_snd.prodMk ((hasFDerivAt_fst (𝕜 := ℝ)).fun_smul hasFDerivAt_snd)
  have h2 := partialDeriv_comp_fderiv (f := fun q => (s q, f q)) h1.differentiableAt
    (hs.prodMk_space hf) j
  have h3 := partialDeriv_comp_fderiv (f := fun q => (s q, f q)) differentiableAt_fst
    (hs.prodMk_space hf) j
  have h4 := partialDeriv_comp_fderiv (f := fun q => (s q, f q)) differentiableAt_snd
    (hs.prodMk_space hf) j
  rw [fderiv_fst] at h3
  rw [fderiv_snd] at h4
  rw [h1.fderiv] at h2
  refine h2.trans ?_
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_snd', add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst'] at h3 h4 ⊢
  rw [← h3, ← h4, add_comm]

open Classical in
/-- The pair `(f, s f)` on `O`, closed up where `s` is near the circle. -/
private def closedUp (O : Set S) (s : S → ℂ) (f : S → Fin 2 → ℂ) (Φ : ℂ → Pair) (p : S) : Pair :=
  if p ∈ O then if 5 / 8 < ‖s p‖ then Φ (squash (s p)⁻¹) else (f p, s p • f p) else Φ 0

omit [BorderedRiemannSurface S] in
/-- The derivatives of functions that agree near a point. -/
private theorem partialDeriv_congr {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f g : S → V}
    {p : S} (h : f =ᶠ[𝓝 p] g) (j : Fin 2) : partialDeriv f j p = partialDeriv g j p := by
  rw [partialDeriv, h.mfderiv_eq]
  rfl

section Closed

variable {O : Set S} (hO : IsOpen O) {s : S → ℂ} {f : S → Fin 2 → ℂ}
  (hs : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ s O) (hf : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, Fin 2 → ℂ) ∞ f O)
  {Φ : ℂ → Pair} (hΦ : DifferentiableOn ℂ Φ (ball 0 (8 / 5)))
  (h : ∀ p ∈ O, 5 / 8 < ‖s p‖ → (f p, s p • f p) = Φ (s p)⁻¹)
  (hK : IsCompact {p ∈ O | ‖s p‖ ≤ 3 / 4})

include hO hs h in
omit [BorderedRiemannSurface S] in
/-- Where `s` is small, the pair does not change. -/
private theorem closedUp_inner {p : S} (hp : p ∈ O) (hp1 : ‖s p‖ < 11 / 16) :
    closedUp O s f Φ =ᶠ[𝓝 p] fun q => (f q, s q • f q) := by
  filter_upwards [hO.mem_nhds hp, (hs.continuousOn.continuousAt (hO.mem_nhds hp)).norm.eventually_lt
    continuousAt_const hp1] with q hq hq1
  rw [closedUp, if_pos hq]
  split_ifs with h1
  · rw [squash_eq, h q hq h1]
    rw [norm_inv, le_inv_comm₀ (by norm_num) (by linarith)]
    norm_num
    exact hq1.le
  · rfl

include hO hs in
omit [BorderedRiemannSurface S] in
/-- Where `s` is not small, the pair is a function of `s`. -/
private theorem closedUp_outer {p : S} (hp : p ∈ O) (hp1 : 5 / 8 < ‖s p‖) :
    closedUp O s f Φ =ᶠ[𝓝 p] fun q => Φ (squash (s q)⁻¹) := by
  filter_upwards [hO.mem_nhds hp, continuousAt_const.eventually_lt
    (hs.continuousOn.continuousAt (hO.mem_nhds hp)).norm hp1] with q hq hq1
  rw [closedUp, if_pos hq, if_pos hq1]

include hK in
/-- The pair is constant off `O`. -/
private theorem closedUp_off {p : S} (hp : p ∉ O) : closedUp O s f Φ =ᶠ[𝓝 p] fun _ => Φ 0 := by
  filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h => hp h.1] with q hq
  rw [closedUp]
  split_ifs with h1 h2
  · rw [squash_eq_zero]
    have h3 : 3 / 4 < ‖s q‖ := not_le.1 fun h3 => hq ⟨h1, h3⟩
    rw [norm_inv, inv_le_comm₀ (by linarith) (by norm_num)]
    norm_num
    exact h3.le
  · exact absurd ⟨h1, (not_lt.1 h2).trans (by norm_num)⟩ hq
  · rfl

include hΦ in
/-- The function that closes up the pair is smooth. -/
private theorem mem_ball_and_contDiffAt {z : ℂ} (hz : 5 / 8 < ‖z‖) :
    squash z⁻¹ ∈ ball (0 : ℂ) (8 / 5) ∧ ContDiffAt ℝ ∞ (fun z => Φ (squash z⁻¹)) z := by
  have h1 : squash z⁻¹ ∈ ball (0 : ℂ) (8 / 5) := by
    rw [mem_ball_zero_iff]
    refine (norm_squash_le _).trans_lt ?_
    rw [norm_inv, inv_lt_comm₀ (by linarith) (by norm_num)]
    norm_num
    exact hz
  exact ⟨h1, ((hΦ.analyticAt (isOpen_ball.mem_nhds h1)).contDiffAt.restrict_scalars ℝ).comp z
    (contDiff_squash.contDiffAt.comp z (contDiffAt_inv ℝ (norm_pos_iff.1 (by linarith))))⟩

include hO hs hf hΦ h hK in
/-- The closed pair is smooth. -/
private theorem contMDiff_closedUp : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Pair) ∞ (closedUp O s f Φ) := by
  intro p
  by_cases hp : p ∈ O
  · have h1 := hs.contMDiffAt (hO.mem_nhds hp)
    rcases lt_or_ge (5 / 8) ‖s p‖ with h2 | h2
    · exact ((mem_ball_and_contDiffAt hΦ h2).2.contMDiffAt.comp p h1).congr_of_eventuallyEq
        (closedUp_outer hO hs hp h2)
    · refine ContMDiffAt.congr_of_eventuallyEq ?_
        (closedUp_inner hO hs h hp (h2.trans_lt (by norm_num)))
      have h3 : ContDiff ℝ ∞ fun q : ℂ × (Fin 2 → ℂ) => (q.2, q.1 • q.2) :=
        contDiff_snd.prodMk (contDiff_fst.smul contDiff_snd)
      exact h3.contMDiff.contMDiffAt.comp p (h1.prodMk_space (hf.contMDiffAt (hO.mem_nhds hp)))
  · exact contMDiffAt_const.congr_of_eventuallyEq (closedUp_off hK hp)

/-- The imaginary parts of the pair are zero. -/
private def IsReal (u : Pair) : Prop := ∀ k, (u.1 k).im = 0 ∧ (u.2 k).im = 0

private theorem IsReal.pairArea_eq_zero {u v : Pair} (hu : IsReal u) (hv : IsReal v) :
    pairArea u v = 0 := by
  rw [pairArea_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  simp [hu k, hv k]

include hO hs hf hΦ h hK in
/-- Along the boundary the one-form of the pair is zero. -/
private theorem pairArea_boundary (hr : ∀ p ∈ O, p ∈ (𝓡∂ 2).boundary S →
      IsReal (closedUp O s f Φ p)) {p : S} (hp : p ∈ (𝓡∂ 2).boundary S) :
    pairArea (closedUp O s f Φ p) (partialDeriv (closedUp O s f Φ) 1 p) = 0 := by
  by_cases hpO : p ∈ O
  · have hG := contMDiff_closedUp hO hs hf hΦ h hK
    have h1 (T : Pair →L[ℝ] ℝ) (hT : ∀ u, IsReal u → T u = 0) :
        T (partialDeriv (closedUp O s f Φ) 1 p) = 0 := by
      have h2 := partialDeriv_comp_fderiv (A := T) T.differentiableAt
        (hG.mdifferentiableAt (x := p) (by simp)) 1
      rw [T.fderiv] at h2
      rw [← h2]
      refine partialDeriv_one_eq_zero hp
        ((T.contDiff.contMDiff.comp hG).mdifferentiableAt (by simp)) ?_
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hpO)] with q hq hqO
      rw [hT _ (hr q hqO hq), hT _ (hr p hpO hp)]
    refine (hr p hpO hp).pairArea_eq_zero fun k => ⟨?_, ?_⟩
    · exact h1 (imCLM.comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) k).comp
        (.fst ℝ _ _))) fun u hu => (hu k).1
    · exact h1 (imCLM.comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) k).comp
        (.snd ℝ _ _))) fun u hu => (hu k).2
  · have h1 : partialDeriv (closedUp O s f Φ) 1 p = 0 := by
      rw [partialDeriv_congr (closedUp_off hK hpO), partialDeriv, mfderiv_const]
      rfl
    rw [h1, map_zero]

section Area

variable (hs1 : ∀ p ∈ O, ‖s p‖ ≤ 1) (hf1 : ∀ p ∈ O, ‖f p‖ ≤ 1)
  (hs' : ∀ p ∈ O, ‖partialDeriv s 0 p - I * partialDeriv s 1 p‖ ≤
    1 / 100 * (‖partialDeriv f 1 p‖ + ‖f p‖ * ‖partialDeriv s 1 p‖))
  (hf' : ∀ p ∈ O, ‖partialDeriv f 0 p - I • partialDeriv f 1 p‖ ≤
    1 / 100 * (‖partialDeriv f 1 p‖ + ‖f p‖ * ‖partialDeriv s 1 p‖))
  (hh : ∀ p ∈ O, 5 / 8 < ‖s p‖ → partialDeriv s 0 p = I * partialDeriv s 1 p)

include hO hs hf h hs1 hf1 hs' hf' in
omit [BorderedRiemannSurface S] in
/-- The area of the pair where `s` is small. -/
private theorem le_area {p : S} (hp : p ∈ O) (hp1 : ‖s p‖ < 11 / 16) :
    1 / 2 * (‖partialDeriv f 1 p‖ ^ 2 +
      ‖partialDeriv s 1 p • f p + s p • partialDeriv f 1 p‖ ^ 2) ≤
        pairArea (partialDeriv (closedUp O s f Φ) 1 p) (partialDeriv (closedUp O s f Φ) 0 p) := by
  have h1 (j : Fin 2) := (partialDeriv_congr (closedUp_inner hO hs h hp hp1) j).trans
    (partialDeriv_pair ((hs.contMDiffAt (hO.mem_nhds hp)).mdifferentiableAt (by simp))
      ((hf.contMDiffAt (hO.mem_nhds hp)).mdifferentiableAt (by simp)) j)
  rw [h1, h1]
  exact le_pairArea (u := (_, _)) (v := (_, _)) (σ := partialDeriv s 1 p) (σ' := partialDeriv s 0 p)
    (hs1 p hp) (hf1 p hp) rfl rfl (hs' p hp) (hf' p hp)

include hO hs hf hΦ h hK hs1 hf1 hs' hf' hh in
/-- The area of the pair is not negative. -/
private theorem area_nonneg (p : S) : 0 ≤ pairArea (partialDeriv (closedUp O s f Φ) 1 p)
    (partialDeriv (closedUp O s f Φ) 0 p) := by
  by_cases hp : p ∈ O
  · rcases lt_or_ge (5 / 8) ‖s p‖ with h2 | h2
    · obtain ⟨h3, h4⟩ := mem_ball_and_contDiffAt hΦ h2
      have h5 (j : Fin 2) := (partialDeriv_congr (closedUp_outer hO hs (f := f) (Φ := Φ) hp h2)
        j).trans (partialDeriv_comp_fderiv (A := fun z => Φ (squash z⁻¹))
          (h4.differentiableAt (by simp))
            ((hs.contMDiffAt (hO.mem_nhds hp)).mdifferentiableAt (by simp)) j)
      rw [h5, h5, hh p hp h2]
      exact pairArea_outer_nonneg (norm_pos_iff.1 (by linarith))
        (hΦ.differentiableAt (isOpen_ball.mem_nhds h3)) _
    · exact (by positivity : (0 : ℝ) ≤ _).trans
        (le_area hO hs hf h hs1 hf1 hs' hf' hp (h2.trans_lt (by norm_num)))
  · have h1 : partialDeriv (closedUp O s f Φ) 1 p = 0 := by
      rw [partialDeriv_congr (closedUp_off hK hp), partialDeriv, mfderiv_const]
      rfl
    rw [h1, map_zero]
    rfl

end Area

end Closed

omit [BorderedRiemannSurface S] in
/-- A map whose derivatives are zero has the differential zero. -/
private theorem mfderiv_eq_zero {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : S → V}
    {p : S} (h : ∀ j, partialDeriv f j p = 0) : mfderiv (𝓡∂ 2) 𝓘(ℝ, V) f p = 0 := by
  have key (T : EuclideanSpace ℝ (Fin 2) →L[ℝ] V) (h0 : ∀ j, T (EuclideanSpace.single j 1) = 0) :
      T = 0 := ContinuousLinearMap.ext fun v => by
    have hv : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
      ext k; fin_cases k <;> simp
    rw [hv]
    simp [h0]
  exact key _ h

/-- **Nearly holomorphic functions over a disc** are zero if they continue, as functions of `1 / s`,
to holomorphic functions of a disc, and are zero at its centre. -/
theorem eq_zero_of_nearly_holomorphic [CompactSpace S] {O : Set S} (hO : IsOpen O) {s : S → ℂ}
    {f : S → Fin 2 → ℂ} (hs : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ s O)
    (hf : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, Fin 2 → ℂ) ∞ f O) (hs1 : ∀ p ∈ O, ‖s p‖ ≤ 1)
    (hf1 : ∀ p ∈ O, ‖f p‖ ≤ 1)
    (hsb : ∀ p ∈ O, p ∈ (𝓡∂ 2).boundary S → star (s p) = s p ∧ star (f p) = f p)
    (hs' : ∀ p ∈ O, ‖partialDeriv s 0 p - I * partialDeriv s 1 p‖ ≤
      1 / 100 * (‖partialDeriv f 1 p‖ + ‖f p‖ * ‖partialDeriv s 1 p‖))
    (hf' : ∀ p ∈ O, ‖partialDeriv f 0 p - I • partialDeriv f 1 p‖ ≤
      1 / 100 * (‖partialDeriv f 1 p‖ + ‖f p‖ * ‖partialDeriv s 1 p‖))
    (hb : ∀ p ∈ O, ∃ q ∈ connectedComponent p, q ∈ O → (s q, f q) ≠ (s p, f p))
    {φ χ : ℂ → Fin 2 → ℂ} (hφ : DifferentiableOn ℂ φ (ball 0 (8 / 5)))
    (hχ : DifferentiableOn ℂ χ (ball 0 (8 / 5))) (hφ0 : φ 0 = 0)
    (hr : (O ∩ (𝓡∂ 2).boundary S).Nonempty → ∀ x : ℝ, |x| < 8 / 5 →
      star (φ x) = φ x ∧ star (χ x) = χ x)
    (h : ∀ p ∈ O, 5 / 8 < ‖s p‖ → f p = φ (s p)⁻¹ ∧ s p • f p = χ (s p)⁻¹ ∧
      partialDeriv s 0 p = I * partialDeriv s 1 p)
    (hK : IsCompact {p ∈ O | ‖s p‖ ≤ 3 / 4})
    (hn : ∃ p ∈ O, 5 / 8 < ‖s p‖ ∧ ‖s p‖ < 11 / 16 ∧ partialDeriv s 1 p ≠ 0) :
    ∀ p ∈ O, f p = 0 := by
  have hΦ : DifferentiableOn ℂ (fun z => (φ z, χ z)) (ball 0 (8 / 5)) := hφ.prodMk hχ
  have hΦf (p : S) (hp : p ∈ O) (hp1 : 5 / 8 < ‖s p‖) :
      (f p, s p • f p) = (φ (s p)⁻¹, χ (s p)⁻¹) := Prod.ext (h p hp hp1).1 (h p hp hp1).2.1
  have h1 := pairArea_eq_zero (contMDiff_closedUp hO hs hf hΦ hΦf hK)
    (fun p hp => pairArea_boundary hO hs hf hΦ hΦf hK (fun p hp hpb => ?_) hp)
    (area_nonneg hO hs hf hΦ hΦf hK hs1 hf1 hs' hf' fun p hp hp1 => (h p hp hp1).2.2)
  · have h2 (p : S) (hp : p ∈ O) (hp1 : ‖s p‖ < 11 / 16) : (∀ j, partialDeriv f j p = 0) ∧
        (f p ≠ 0 → ∀ j, partialDeriv s j p = 0) := by
      have h3 := (le_area hO hs hf hΦf hs1 hf1 hs' hf' hp hp1).trans_eq (h1 p)
      have h4 : partialDeriv f 1 p = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
        (le_antisymm (by linarith [sq_nonneg ‖partialDeriv s 1 p • f p + s p • partialDeriv f 1 p‖])
          (sq_nonneg _)))
      rw [h4, norm_zero, smul_zero, add_zero] at h3
      have h5 : partialDeriv s 1 p • f p = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
        (le_antisymm (by linarith) (sq_nonneg _)))
      have h6 : ‖f p‖ * ‖partialDeriv s 1 p‖ = 0 := by rw [mul_comm, ← norm_smul, h5, norm_zero]
      have h7 := hs' p hp
      have h8 := hf' p hp
      rw [h6, h4, norm_zero, add_zero, mul_zero] at h7 h8
      rw [smul_zero, sub_zero] at h8
      refine ⟨Fin.forall_fin_two.2 ⟨norm_le_zero_iff.1 h8, h4⟩, fun h0 => ?_⟩
      have h9 := (smul_eq_zero.1 h5).resolve_right h0
      rw [h9, mul_zero, sub_zero] at h7
      exact Fin.forall_fin_two.2 ⟨norm_le_zero_iff.1 h7, h9⟩
    have hU : IsOpen (O ∩ (fun q => ‖s q‖) ⁻¹' Iio (11 / 16)) :=
      hs.continuousOn.norm.isOpen_inter_preimage hO isOpen_Iio
    have hsc (p : S) (hp : p ∈ O) : ContinuousAt s p :=
      hs.continuousOn.continuousAt (hO.mem_nhds hp)
    have hfc (p : S) (hp : p ∈ O) : ContinuousAt f p :=
      hf.continuousOn.continuousAt (hO.mem_nhds hp)
    have h3 (p : S) (hp : p ∈ O) (hp1 : ‖s p‖ < 11 / 16) : ∀ᶠ q in 𝓝 p, f q = f p :=
      eventually_eq_of_mfderiv_eq_zero hU (fun q hq =>
        (hf.contMDiffAt (hO.mem_nhds hq.1)).mdifferentiableAt (by simp))
          (fun q hq => mfderiv_eq_zero (h2 q hq.1 hq.2).1) ⟨hp, hp1⟩
    have h4 : EqOn φ 0 (ball 0 (8 / 5)) := by
      obtain ⟨p, hp, hp1, hp2, hp3⟩ := hn
      have h5 : (s p)⁻¹ ∈ ball (0 : ℂ) (8 / 5) := by
        rw [mem_ball_zero_iff, norm_inv, inv_lt_comm₀ (by linarith) (by norm_num)]
        norm_num
        exact hp1
      have h6 : ∃ᶠ z in 𝓝[≠] (s p)⁻¹, φ z = φ (s p)⁻¹ := fun h6 => hp3 (by
        have h7 : ∀ᶠ q in 𝓝 p, s q = s p := by
          have h8 := ((hsc p hp).inv₀ (norm_pos_iff.1 (by linarith))).eventually
            (eventually_nhdsWithin_iff.1 h6)
          filter_upwards [h8, hO.mem_nhds hp, continuousAt_const.eventually_lt (hsc p hp).norm hp1,
            h3 p hp hp2] with q hq hqO hq1 hqf
          by_contra h9
          refine hq (fun h10 => h9 (inv_injective h10)) ?_
          rw [Pi.inv_apply, ← (h q hqO hq1).1, ← (h p hp hp1).1, hqf]
        rw [partialDeriv_congr h7, partialDeriv, mfderiv_const]
        rfl)
      have h7 := (hφ.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq
        analyticOnNhd_const (convex_ball 0 _).isPreconnected h5 h6
      intro z hz
      rw [h7 hz, Pi.zero_apply, ← hφ0]
      exact (h7 (mem_ball_self (by norm_num))).symm
    intro p hp
    by_contra hp0
    have h5 (q : S) (hq : q ∈ O) (hq0 : f q ≠ 0) : ‖s q‖ ≤ 5 / 8 := not_lt.1 fun h6 => hq0 (by
      rw [(h q hq h6).1, h4, Pi.zero_apply]
      rw [mem_ball_zero_iff, norm_inv, inv_lt_comm₀ (by linarith) (by norm_num)]
      norm_num
      exact h6)
    let C : Set S := {q ∈ O | s q = s p ∧ f q = f p}
    have hC : IsClopen C := by
      refine ⟨isClosed_of_closure_subset fun q hq => ?_, isOpen_iff_eventually.2 fun q hq => ?_⟩
      · have h6 : C ⊆ {p ∈ O | ‖s p‖ ≤ 3 / 4} := fun x hx =>
          ⟨hx.1, (h5 x hx.1 (hx.2.2 ▸ hp0)).trans (by norm_num)⟩
        have h7 : q ∈ O := (closure_minimal h6 hK.isClosed hq).1
        have := mem_closure_iff_nhdsWithin_neBot.1 hq
        have h8 : ∀ᶠ x in 𝓝[C] q, x ∈ C := self_mem_nhdsWithin
        exact ⟨h7, tendsto_nhds_unique_of_eventuallyEq (hsc q h7).continuousWithinAt
          tendsto_const_nhds (h8.mono fun x hx => hx.2.1), tendsto_nhds_unique_of_eventuallyEq
            (hfc q h7).continuousWithinAt tendsto_const_nhds (h8.mono fun x hx => hx.2.2)⟩
      · have hq0 : f q ≠ 0 := hq.2.2 ▸ hp0
        have hq1 := (h5 q hq.1 hq0).trans_lt (by norm_num : (5 / 8 : ℝ) < 11 / 16)
        have h6 := eventually_eq_of_mfderiv_eq_zero
          (hU.inter (hf.continuousOn.isOpen_inter_preimage hO isOpen_ne)) (fun x hx =>
            (hs.contMDiffAt (hO.mem_nhds hx.1.1)).mdifferentiableAt (by simp))
          (fun x hx => mfderiv_eq_zero ((h2 x hx.1.1 hx.1.2).2 hx.2.2)) ⟨⟨hq.1, hq1⟩, hq.1, hq0⟩
        filter_upwards [hO.mem_nhds hq.1, h6, h3 q hq.1 hq1] with x hx hxs hxf
        exact ⟨hx, hxs.trans hq.2.1, hxf.trans hq.2.2⟩
    obtain ⟨q, hq, hq1⟩ := hb p hp
    have h6 : q ∈ C := hC.connectedComponent_subset ⟨hp, rfl, rfl⟩ hq
    exact hq1 h6.1 (Prod.ext h6.2.1 h6.2.2)
  · obtain ⟨h2, h3⟩ := hsb p hp hpb
    have h4 (k : Fin 2) : (f p k).im = 0 := conj_eq_iff_im.1 (congrFun h3 k)
    rw [closedUp, if_pos hp]
    split_ifs with h5
    · obtain ⟨x, hx⟩ := conj_eq_iff_real.1 h2
      have h6 := (mem_ball_and_contDiffAt hΦ h5).1
      obtain ⟨r, h7⟩ : ∃ r : ℝ, squash (s p)⁻¹ = r := ⟨_, by
        rw [squash, hx, ← ofReal_inv, real_smul, ← ofReal_mul]⟩
      rw [h7, mem_ball_zero_iff, norm_real] at h6
      rw [h7]
      exact fun k => ⟨conj_eq_iff_im.1 (congrFun (hr ⟨p, hp, hpb⟩ r h6).1 k),
        conj_eq_iff_im.1 (congrFun (hr ⟨p, hp, hpb⟩ r h6).2 k)⟩
    · exact fun k => ⟨h4 k, by simp [h4 k, conj_eq_iff_im.1 h2]⟩

end BareCurves
