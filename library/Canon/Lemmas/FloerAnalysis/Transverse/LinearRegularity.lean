/-
Bounded solutions of linear Cauchy-Riemann systems on the strip have bounded derivatives.
-/
import Canon.Lemmas.FloerAnalysis.REG.Bootstrap
import Canon.Lemmas.FloerAnalysis.REG.EndBounds
import Canon.Lemmas.FloerAnalysis.REG.Interior
import Canon.Lemmas.FloerAnalysis.REG.Lipschitz
import Canon.Lemmas.FloerAnalysis.Transverse.StripBounds

/-!
# Regularity of linear systems on the strip

A bounded continuous solution of `∂u/∂s + J ∂u/∂t + B u = g` on the strip, smooth inside and in
the kernel of `P` on the edges, has bounded derivatives of all orders up to the edges when the
coefficients and `g` have and `v ↦ (P v, P (J v))` is uniformly injective on the edges.  The pair
of the solution and of its reflection in a vertical line is an edge family at every centre, and
after a scaling it is small enough for the gradient bound, the equation being linear.

## Main results

* `FloerAnalysis.Transverse.hasUniformDerivBounds_pair`: the bounds of the reflected pairs.
* `FloerAnalysis.Transverse.hasUniformDerivBounds_of_linear_equation`: the theorem.
-/

open Set Metric HeegaardFloer
open scoped ContDiff Topology

noncomputable section

namespace FloerAnalysis.Transverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The open strip. -/
def openStrip : Set (ℝ × ℝ) :=
  Ioo 0 1 ×ˢ univ

theorem isOpen_openStrip : IsOpen openStrip := isOpen_Ioo.prod isOpen_univ

theorem openStrip_subset_strip : openStrip ⊆ strip :=
  prod_mono Ioo_subset_Icc_self Subset.rfl

/-- A map with bounded derivatives on the strip has bounded derivatives after affine changes of
variable that are contractions. -/
theorem hasUniformDerivBounds_affine {ι : Type*} {f : ℝ × ℝ → E}
    (hf : HasUniformDerivBounds ⊤ (fun _ : Unit => f) strip) (Φ : ℝ × ℝ →L[ℝ] ℝ × ℝ)
    (hΦ : ‖Φ‖ ≤ 1) (c : ι → ℝ × ℝ) {r : ℝ} (hr : 0 < r)
    (hst : ∀ i, ∀ z ∈ closedRect r r, c i + Φ z ∈ strip) :
    HasUniformDerivBounds ⊤ (fun i z => f (c i + Φ z)) (closedRect r r) := by
  have hs := uniqueDiffOn_closedRect hr hr
  have key : ∀ (i : ι), ∀ z ∈ closedRect r r,
      ContDiffWithinAt ℝ ∞ (fun z => f (c i + Φ z)) (closedRect r r) z ∧ ∀ n : ℕ, ∀ C : ℝ,
        (∀ j ≤ n, ‖iteratedFDerivWithin ℝ j f strip (c i + Φ z)‖ ≤ C) →
        ‖iteratedFDerivWithin ℝ n (fun z => f (c i + Φ z)) (closedRect r r) z‖ ≤
          n.factorial * C :=
    fun i z hz => contDiffWithinAt_and_norm_le_of_affine hs isOpen_univ ⟨hz, mem_univ _⟩ Φ hΦ
      (c i) (fun y hy => hst i y hy.1) TR.uniqueDiffOn_strip (fun y _ => rfl)
      ((hf.1 ()).of_le le_rfl)
  refine ⟨fun i z hz => (key i z hz).1.of_le le_rfl, fun n _ => ?_⟩
  obtain ⟨C, -, hC⟩ := hf.exists_forall_le n le_top
  exact ⟨n.factorial * C, fun i z hz =>
    (key i z hz).2 n C fun j hj => hC j hj () _ (hst i z hz)⟩

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **Reflected pairs.**  At centres `c i`, `c' i` where the pair of a bounded solution at
`c i + z` and at `c' i + (-z₁, z₂)` satisfies a uniformly injective condition on the edge, the
pairs have bounded derivatives of all orders on a smaller rectangle. -/
theorem hasUniformDerivBounds_pair [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] {ι : Type*}
    {J B : ℝ × ℝ → E →L[ℝ] E} {g u : ℝ × ℝ → E}
    (hJ : HasUniformDerivBounds ⊤ (fun _ : Unit => J) strip)
    (hB : HasUniformDerivBounds ⊤ (fun _ : Unit => B) strip)
    (hg : HasUniformDerivBounds ⊤ (fun _ : Unit => g) strip)
    (hsq : ∀ p ∈ strip, ∀ v, J p (J p v) = -v)
    {M : ℝ} (hM : ∀ p ∈ strip, ‖u p‖ ≤ M) (hu : ContinuousOn u strip)
    (hsm : ContDiffOn ℝ ∞ u openStrip)
    (heq : ∀ z ∈ openStrip, fderiv ℝ u z (1, 0) + J z (fderiv ℝ u z (0, 1)) + B z (u z) = g z)
    (c c' : ι → ℝ × ℝ) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hc : ∀ i, ∀ z ∈ closedRect r r, c i + z ∈ strip ∧ c' i + flipS z ∈ strip)
    (hco : ∀ i, ∀ z ∈ openRect r r, c i + z ∈ openStrip ∧ c' i + flipS z ∈ openStrip)
    {Q : E × E →L[ℝ] W}
    (hQ : ∀ i, ∀ t ∈ Icc (-r) r, Q (u (c i + (0, t)), u (c' i + (0, t))) = 0)
    (hinj : ∃ k : ℝ, ∀ i, ∀ z ∈ closedRect r r, ∀ v : E × E, ‖v‖ ≤
      k * (‖Q v‖ + ‖Q (J (c i + z) v.1, -J (c' i + flipS z) v.2)‖)) :
    HasUniformDerivBounds ⊤ (fun i z => (u (c i + z), u (c' i + flipS z)))
      (closedRect (r / 4) (r / 4)) := by
  have hs := uniqueDiffOn_closedRect hr hr
  set κ := {e : ℝ // 0 < e ∧ e * (|M| + 1) < 1 ∧ e ≤ 1}
  set O : Set (E × E) := ball 0 1
  have hsO : UniqueDiffOn ℝ (closedRect r r ×ˢ O) := uniqueDiffOn_closedRect_prod hr hr isOpen_ball
  have hbdd : Bornology.IsBounded (closedRect r r ×ˢ O) :=
    isCompact_closedRect.isBounded.prod isBounded_ball
  have hfl : ‖flipS‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    rw [one_mul, norm_flipS_apply]
  have hid : ‖ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  -- the coefficients at the centres
  have mv : ∀ {Y : Type _} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : ℝ × ℝ → Y},
      HasUniformDerivBounds ⊤ (fun _ : Unit => f) strip →
      HasUniformDerivBounds ⊤ (fun (j : ι × κ) (x : (ℝ × ℝ) × E × E) => f (c j.1 + x.1))
          (closedRect r r ×ˢ O) ∧
        HasUniformDerivBounds ⊤
          (fun (j : ι × κ) (x : (ℝ × ℝ) × E × E) => f (c' j.1 + flipS x.1))
          (closedRect r r ×ˢ O) := by
    intro Y _ _ f hf
    have hfst : HasUniformDerivBounds ⊤
        (fun (_ : ι × κ) => ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) (E × E)) : _ → ℝ × ℝ))
        (closedRect r r ×ˢ O) := .of_clm _ hbdd hsO
    exact ⟨(hasUniformDerivBounds_affine hf _ hid (fun j : ι × κ => c j.1) hr
        fun j z hz => (hc j.1 z hz).1).comp hfst hs hsO fun _ x hx => hx.1,
      (hasUniformDerivBounds_affine hf _ hfl (fun j : ι × κ => c' j.1) hr
        fun j z hz => (hc j.1 z hz).2).comp hfst hs hsO fun _ x hx => hx.1⟩
  have hv : HasUniformDerivBounds ⊤ (fun (_ : ι × κ) (x : (ℝ × ℝ) × E × E) => x.2.1)
      (closedRect r r ×ˢ O) :=
    .of_clm ((ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (E × E)))
      hbdd hsO
  have hw : HasUniformDerivBounds ⊤ (fun (_ : ι × κ) (x : (ℝ × ℝ) × E × E) => x.2.2)
      (closedRect r r ×ˢ O) :=
    .of_clm ((ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (E × E)))
      hbdd hsO
  have hε : HasUniformDerivBounds ⊤ (fun (j : ι × κ) (_ : (ℝ × ℝ) × E × E) => (j.2 : ℝ))
      (closedRect r r ×ˢ O) :=
    .of_const (C := 1) fun j => by rw [Real.norm_eq_abs, abs_of_pos j.2.2.1]; exact j.2.2.2.2
  have hA := (((mv hJ).1.prodMk ((mv hJ).2.neg hsO) hsO).clm_comp
    (ContinuousLinearMap.prodMapL ℝ E E E E) hsO)
  have hI₁ := ((hε.bilinear (mv hg).1 (ContinuousLinearMap.lsmul ℝ ℝ) hsO).sub
    ((mv hB).1.clm_apply hv hsO) hsO)
  have hI₂ := ((hε.bilinear (mv hg).2 (ContinuousLinearMap.lsmul ℝ ℝ) hsO).sub
    ((mv hB).2.clm_apply hw hsO) hsO)
  have hI := hI₁.prodMk (hI₂.neg hsO) hsO
  obtain ⟨k, hk⟩ := hinj
  have hgraph : ∀ (j : ι × κ), ∀ z ∈ closedRect r r,
      ((j.2 : ℝ) • u (c j.1 + z), (j.2 : ℝ) • u (c' j.1 + flipS z)) ∈ O := by
    intro j z hz
    have hb : ∀ p ∈ strip, ‖(j.2 : ℝ) • u p‖ < 1 := fun p hp => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos j.2.2.1]
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((hM p hp).trans ?_) j.2.2.1.le) j.2.2.2.1
      linarith [le_abs_self M]
    rw [mem_ball_zero_iff, Prod.norm_def]
    exact max_lt (hb _ (hc j.1 z hz).1) (hb _ (hc j.1 z hz).2)
  have hfam : IsEdgeFamily Q O r r
      (fun j x => ContinuousLinearMap.prodMapL ℝ E E E E
        (J (c j.1 + x.1), -J (c' j.1 + flipS x.1)))
      (fun (j : ι × κ) x => ((j.2 : ℝ) • g (c j.1 + x.1) - B (c j.1 + x.1) x.2.1,
        -((j.2 : ℝ) • g (c' j.1 + flipS x.1) - B (c' j.1 + flipS x.1) x.2.2)))
      (fun j z => ((j.2 : ℝ) • u (c j.1 + z), (j.2 : ℝ) • u (c' j.1 + flipS z))) :=
    { pos_left := hr
      pos_right := hr
      isOpen_range := isOpen_ball
      convex_range := convex_ball _ _
      isBounded_range := isBounded_ball
      coeff := hA
      inhom := hI
      sq_apply := fun j x hx v => by
        ext <;> simp [hsq _ (hc j.1 x.1 hx.1).1, hsq _ (hc j.1 x.1 hx.1).2]
      injective_bound := ⟨k, fun j x hx v => hk j.1 x.1 hx.1 v⟩
      continuousOn := fun j => by
        exact (continuousOn_const.smul (hu.comp (by fun_prop) fun z hz => (hc j.1 z hz).1)).prodMk
          (continuousOn_const.smul (hu.comp (by fun_prop) fun z hz => (hc j.1 z hz).2))
      mapsTo := hgraph
      contDiffOn := fun j => by
        exact (contDiffOn_const.smul (hsm.comp ((contDiff_const.add contDiff_id).contDiffOn)
            fun z hz => (hco j.1 z hz).1)).prodMk
          (contDiffOn_const.smul (hsm.comp ((contDiff_const.add flipS.contDiff).contDiffOn)
            fun z hz => (hco j.1 z hz).2))
      equation := fun j z hz => by
        set e : ℝ := j.2.1
        obtain ⟨hp, hp'⟩ := hco j.1 z hz
        have hd : ∀ {q}, q ∈ openStrip → DifferentiableAt ℝ u q := fun hq =>
          (hsm.differentiableOn (by simp)).differentiableAt (isOpen_openStrip.mem_nhds hq)
        have h₁ := hasFDerivAt_comp_translate (c := c j.1) (z := z)
          (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (hd hp)
        have h₂ := hasFDerivAt_comp_translate (c := c' j.1) (z := z) flipS (hd hp')
        have hf := (h₁.const_smul e).prodMk (h₂.const_smul e)
        have hf' : HasFDerivAt (fun q => (e • u (c j.1 + q), e • u (c' j.1 + flipS q))) _ z := hf
        have e₁ : flipS ((1 : ℝ), (0 : ℝ)) = -((1 : ℝ), (0 : ℝ)) := by simp [flipS_apply]
        have e₂ : flipS ((0 : ℝ), (1 : ℝ)) = ((0 : ℝ), (1 : ℝ)) := by simp [flipS_apply]
        have q₁ := congrArg (fun v => e • v) (heq _ hp)
        have q₂ := congrArg (fun v => e • v) (heq _ hp')
        simp only [smul_add] at q₁ q₂
        simp only [dirDeriv, hf'.fderiv]
        ext <;>
          simp only [ContinuousLinearMap.prod_apply, smul_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.id_apply, e₁, e₂, map_neg, map_smul, smul_neg,
            ContinuousLinearMap.prodMapL_apply, ContinuousLinearMap.coe_prodMap', Prod.map_apply,
            Prod.mk_add_mk, neg_apply]
        · rw [← q₁]; abel
        · rw [← q₂]; abel
      boundary := fun j t ht => by
        rw [show ((j.2 : ℝ) • u (c j.1 + (0, t)), (j.2 : ℝ) • u (c' j.1 + flipS (0, t))) =
            (j.2 : ℝ) • (u (c j.1 + (0, t)), u (c' j.1 + (0, t))) by simp [flipS_apply],
          map_smul, hQ j.1 t ht, smul_zero] }
  obtain ⟨η, hη, L, hL⟩ := hfam.exists_gradient_bound_of_small
  obtain ⟨e, he, he₁, he₂, heη⟩ : ∃ e : ℝ, 0 < e ∧ e * (|M| + 1) < 1 ∧ e ≤ 1 ∧
      e * (‖Q‖ * |M|) ≤ η := by
    have hK : (0 : ℝ) < |M| + 2 + ‖Q‖ * |M| / η := by positivity
    refine ⟨1 / (|M| + 2 + ‖Q‖ * |M| / η), by positivity, ?_, ?_, ?_⟩
    · rw [div_mul_eq_mul_div, one_mul, div_lt_one hK]
      linarith [show 0 ≤ ‖Q‖ * |M| / η by positivity]
    · rw [div_le_one hK]
      linarith [abs_nonneg M, show 0 ≤ ‖Q‖ * |M| / η by positivity]
    · rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hK, mul_add, mul_div_cancel₀ _ hη.ne']
      exact le_add_of_nonneg_left (by positivity)
  set ε : κ := ⟨e, he, he₁, he₂⟩
  have hgrad : ∀ i : ι, ∀ z ∈ openRect (r / 2) (r / 2),
      ‖fderiv ℝ (fun z => (e • u (c i + z), e • u (c' i + flipS z))) z‖ ≤ L / r := fun i z hz =>
    hL (i, ε) 0 r hr hr1 le_rfl (by simp) (fun q hq => by
      rw [zero_sub, zero_add] at hq
      refine (Q.le_opNorm _).trans ((mul_le_mul_of_nonneg_left ?_ (norm_nonneg Q)).trans
        ((show ‖Q‖ * (e * |M|) = e * (‖Q‖ * |M|) by ring).le.trans heη))
      have hb : ∀ p ∈ strip, ‖e • u p‖ ≤ e * |M| := fun p hp => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos he]
        exact mul_le_mul_of_nonneg_left ((hM p hp).trans (le_abs_self M)) he.le
      rw [Prod.norm_def]
      exact max_le (hb _ (hc i q hq).1) (hb _ (hc i q hq).2)) z
      (by rw [zero_sub, zero_add]; exact hz)
  have h := (((hfam.comp_index fun i : ι => (i, ε)).mono (half_pos hr) (by linarith) (half_pos hr)
    (by linarith)).hasUniformDerivBounds hgrad (by positivity) (by linarith : r / 4 < r / 2)
    (by positivity) (by linarith : r / 4 < r / 2)).clm_comp
    (e⁻¹ • ContinuousLinearMap.id ℝ (E × E))
    (uniqueDiffOn_closedRect (by positivity) (by positivity))
  exact h.congr fun i z _ => by simp [ε, smul_smul, inv_mul_cancel₀ he.ne']

/-- **Linear regularity on the strip.**  A bounded continuous solution, smooth inside and in the
kernel of `P` on the edges, of a linear Cauchy-Riemann system with bounded derivatives of all
orders, uniformly injective on the edges, has bounded derivatives of all orders. -/
theorem hasUniformDerivBounds_of_linear_equation [FiniteDimensional ℝ E] [FiniteDimensional ℝ W]
    (P : E →L[ℝ] W) {J B : ℝ × ℝ → E →L[ℝ] E} {g u : ℝ × ℝ → E}
    (hJ : HasUniformDerivBounds ⊤ (fun _ : Unit => J) strip)
    (hB : HasUniformDerivBounds ⊤ (fun _ : Unit => B) strip)
    (hg : HasUniformDerivBounds ⊤ (fun _ : Unit => g) strip)
    (hsq : ∀ p ∈ strip, ∀ v, J p (J p v) = -v)
    {k : ℝ} (hinj : ∀ p ∈ strip, p.1 = 0 ∨ p.1 = 1 → ∀ v, ‖v‖ ≤ k * (‖P v‖ + ‖P (J p v)‖))
    {M : ℝ} (hM : ∀ p ∈ strip, ‖u p‖ ≤ M) (hu : ContinuousOn u strip)
    (hsm : ContDiffOn ℝ ∞ u openStrip)
    (heq : ∀ z ∈ openStrip, fderiv ℝ u z (1, 0) + J z (fderiv ℝ u z (0, 1)) + B z (u z) = g z)
    (hedge : ∀ t : ℝ, P (u (0, t)) = 0 ∧ P (u (1, t)) = 0) :
    HasUniformDerivBounds ⊤ (fun _ : Unit => u) strip := by
  obtain ⟨L₁, hL₁0, hL₁⟩ := hJ.exists_norm_fderivWithin_le le_top TR.uniqueDiffOn_strip
  obtain ⟨C, hC0, hC⟩ := hJ.exists_norm_le
  have hlip : ∀ p ∈ strip, ∀ q ∈ strip, ‖J p - J q‖ ≤ L₁ * ‖p - q‖ := fun p hp q hq =>
    ((convex_Icc (0 : ℝ) 1).prod convex_univ).norm_image_sub_le_of_norm_fderivWithin_le
      ((hJ.1 ()).differentiableOn (by simp)) (fun z hz => hL₁ () z hz) hq hp
  set K := max k 0
  have hinj' : ∀ p ∈ strip, p.1 = 0 ∨ p.1 = 1 → ∀ v, ‖v‖ ≤ K * (‖P v‖ + ‖P (J p v)‖) :=
    fun p hp he v => (hinj p hp he v).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  obtain ⟨r, hr, hr4, hrK, hrC⟩ : ∃ r > 0, r ≤ 1 / 4 ∧ K * ‖P‖ * L₁ * r ≤ 1 / 2 ∧
      C * (L₁ * r) ≤ 1 / 2 := by
    refine ⟨1 / (4 + 2 * (K * ‖P‖ * L₁) + 2 * (C * L₁)), by positivity, ?_, ?_, ?_⟩
    · gcongr
      nlinarith [show 0 ≤ K * ‖P‖ * L₁ by positivity, mul_nonneg hC0 hL₁0]
    · rw [mul_one_div, div_le_iff₀ (by positivity)]
      nlinarith [show 0 ≤ K * ‖P‖ * L₁ by positivity, mul_nonneg hC0 hL₁0]
    · rw [← mul_assoc, mul_one_div, div_le_iff₀ (by positivity)]
      nlinarith [show 0 ≤ K * ‖P‖ * L₁ by positivity, mul_nonneg hC0 hL₁0]
  have hnear : ∀ p ∈ strip, ∀ q ∈ strip, ‖p - q‖ ≤ r → q.1 = 0 ∨ q.1 = 1 → ∀ v,
      ‖v‖ ≤ 2 * K * (‖P v‖ + ‖P (J p v)‖) := fun p hp q hq hpq hqe v => by
    have h1 : ‖P ((J p - J q) v)‖ ≤ ‖P‖ * (L₁ * r) * ‖v‖ :=
      (P.le_opNorm _).trans ((mul_le_mul_of_nonneg_left ((J p - J q).le_opNorm v)
        (norm_nonneg _)).trans (by
          rw [← mul_assoc]
          gcongr
          exact (hlip p hp q hq).trans (mul_le_mul_of_nonneg_left hpq hL₁0)))
    have h2 : P (J q v) = P (J p v) - P ((J p - J q) v) := by simp
    have h3 := hinj' q hq hqe v
    have h4 : ‖P (J q v)‖ ≤ ‖P (J p v)‖ + ‖P‖ * (L₁ * r) * ‖v‖ := by
      rw [h2]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl h1)
    have h5 : K * (‖P‖ * (L₁ * r) * ‖v‖) ≤ 1 / 2 * ‖v‖ := by
      rw [show K * (‖P‖ * (L₁ * r) * ‖v‖) = K * ‖P‖ * L₁ * r * ‖v‖ by ring]
      exact mul_le_mul_of_nonneg_right hrK (norm_nonneg _)
    nlinarith [h3, h4, h5, le_max_right k 0]
  -- the pairs at the edges
  have hedgeFam := hasUniformDerivBounds_pair hJ hB hg hsq hM hu hsm heq
    (fun t : ℝ => (0, t)) (fun t : ℝ => (1, t)) hr (by linarith)
    (fun t z hz => by
      refine ⟨⟨?_, mem_univ _⟩, ⟨?_, mem_univ _⟩⟩ <;>
        simp [flipS_apply] <;> constructor <;> linarith [hz.1.1, hz.1.2])
    (fun t z hz => by
      refine ⟨⟨?_, mem_univ _⟩, ⟨?_, mem_univ _⟩⟩ <;>
        simp [flipS_apply] <;> constructor <;> linarith [hz.1.1, hz.1.2])
    (Q := P.prodMap P) (fun t τ _ => by simp [hedge (t + τ)])
    ⟨2 * K, fun t z hz v => by
      have hz1 : |z.1| ≤ r := abs_le.2 ⟨by linarith [hz.1.1], hz.1.2⟩
      have h₁ := hnear ((0, t) + z) (⟨by simp; constructor <;> linarith [hz.1.1, hz.1.2],
        mem_univ _⟩) (0, t + z.2) ⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩
        (by simpa [Prod.norm_def, abs_sub_comm] using hz1) (Or.inl rfl) v.1
      have h₂ := hnear ((1, t) + flipS z) (⟨by
          simp [flipS_apply]; constructor <;> linarith [hz.1.1, hz.1.2], mem_univ _⟩)
        (1, t + z.2) ⟨right_mem_Icc.2 zero_le_one, mem_univ _⟩
        (by simpa [Prod.norm_def, flipS_apply] using hz1) (Or.inr rfl) v.2
      have hK0 : 0 ≤ 2 * K := by positivity
      rw [Prod.norm_def]
      refine max_le (h₁.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hK0))
        (h₂.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hK0)) <;>
        simp [Prod.norm_def]⟩
  -- the pairs inside
  set ρ := r / 4 with hρ
  have hinFam := hasUniformDerivBounds_pair hJ hB hg hsq hM hu hsm heq
    (fun c : (Icc ρ (1 - ρ) ×ˢ univ : Set (ℝ × ℝ)) => (c : ℝ × ℝ))
    (fun c : (Icc ρ (1 - ρ) ×ˢ univ : Set (ℝ × ℝ)) => (c : ℝ × ℝ)) (r := ρ / 2) (by positivity)
    (by linarith)
    (fun c z hz => by
      refine ⟨⟨?_, mem_univ _⟩, ⟨?_, mem_univ _⟩⟩ <;>
        simp [flipS_apply] <;> constructor <;> linarith [hz.1.1, hz.1.2, c.2.1.1, c.2.1.2])
    (fun c z hz => by
      refine ⟨⟨?_, mem_univ _⟩, ⟨?_, mem_univ _⟩⟩ <;>
        simp [flipS_apply] <;> constructor <;> linarith [hz.1.1, hz.1.2, c.2.1.1, c.2.1.2])
    (Q := ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E) (fun c t _ => by simp)
    ⟨2 * C * (1 + C) + 2, fun c z hz v => by
      set A₁ := J ((c : ℝ × ℝ) + z)
      set A₂ := J ((c : ℝ × ℝ) + flipS z)
      have hp₁ : (c : ℝ × ℝ) + z ∈ strip := ⟨by
        simp; constructor <;> linarith [hz.1.1, hz.1.2, c.2.1.1, c.2.1.2], mem_univ _⟩
      have hp₂ : (c : ℝ × ℝ) + flipS z ∈ strip := ⟨by
        simp [flipS_apply]; constructor <;> linarith [hz.1.1, hz.1.2, c.2.1.1, c.2.1.2],
        mem_univ _⟩
      have h12 : ‖A₁ - A₂‖ ≤ L₁ * r := (hlip _ hp₁ _ hp₂).trans
        (mul_le_mul_of_nonneg_left (by
          simp [Prod.norm_def, flipS_apply]
          rw [abs_le]; constructor <;> linarith [hz.1.1, hz.1.2]) hL₁0)
      simp only [sub_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
      set p := v.1 - v.2
      set q := A₁ v.1 - -A₂ v.2 with hq
      have h2 : (2 : ℝ) • A₁ v.1 = q + A₂ p + (A₁ - A₂) v.1 := by
        simp [hq, p, two_smul]
      have h3 : ‖v.1‖ ≤ C * ‖A₁ v.1‖ := by
        conv_lhs => rw [← norm_neg, ← hsq _ hp₁ v.1]
        exact (A₁.le_opNorm _).trans (mul_le_mul_of_nonneg_right (hC () _ hp₁) (norm_nonneg _))
      have h4 : 2 * ‖A₁ v.1‖ ≤ ‖q‖ + C * ‖p‖ + L₁ * r * ‖v.1‖ := by
        have := congrArg norm h2
        rw [norm_smul, Real.norm_eq_abs, abs_two] at this
        rw [this]
        exact (norm_add₃_le).trans (add_le_add (add_le_add le_rfl ((A₂.le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hC () _ hp₂) (norm_nonneg _))))
          (((A₁ - A₂).le_opNorm _).trans (mul_le_mul_of_nonneg_right h12 (norm_nonneg _))))
      have h5 : C * (L₁ * r) * ‖v.1‖ ≤ 1 / 2 * ‖v.1‖ :=
        mul_le_mul_of_nonneg_right hrC (norm_nonneg _)
      have h6 : ‖v.1‖ ≤ C * ‖q‖ + C * C * ‖p‖ := by nlinarith [norm_nonneg v.1]
      have h7 : ‖v.2‖ ≤ ‖v.1‖ + ‖p‖ :=
        (show v.2 = v.1 - p by simp [p]) ▸ norm_sub_le v.1 p
      rw [Prod.norm_def]
      refine max_le ?_ ?_ <;>
        nlinarith [mul_nonneg hC0 (norm_nonneg q), mul_nonneg hC0 (norm_nonneg p),
          mul_nonneg (mul_nonneg hC0 hC0) (norm_nonneg p),
          mul_nonneg (mul_nonneg hC0 hC0) (norm_nonneg q), norm_nonneg p, norm_nonneg q]⟩
  -- every point of the strip is covered
  have hcov : ∀ n : ℕ, ∃ D : ℝ, ∀ x ∈ strip, ContDiffWithinAt ℝ ∞ u strip x ∧
      ‖iteratedFDerivWithin ℝ n u strip x‖ ≤ D := by
    intro n
    obtain ⟨D₁, -, hD₁⟩ := (hedgeFam.clm_comp (ContinuousLinearMap.fst ℝ E E)
      (uniqueDiffOn_closedRect (by positivity) (by positivity))).exists_forall_le n le_top
    obtain ⟨D₂, -, hD₂⟩ := (hedgeFam.clm_comp (ContinuousLinearMap.snd ℝ E E)
      (uniqueDiffOn_closedRect (by positivity) (by positivity))).exists_forall_le n le_top
    obtain ⟨D₃, -, hD₃⟩ := (hinFam.clm_comp (ContinuousLinearMap.fst ℝ E E)
      (uniqueDiffOn_closedRect (by positivity) (by positivity))).exists_forall_le n le_top
    refine ⟨max (max (n.factorial * D₁) (n.factorial * D₂)) D₃, fun x hx => ?_⟩
    have hR := uniqueDiffOn_closedRect (show (0 : ℝ) < r / 4 by positivity)
      (show (0 : ℝ) < r / 4 by positivity)
    rcases lt_or_ge x.1 ρ with hlo | hlo
    · have key := contDiffWithinAt_and_norm_le_of_affine (u := u)
        (g := fun z => u ((0, x.2) + z)) (t := closedRect (r / 4) (r / 4)) (x := x)
        TR.uniqueDiffOn_strip (U := Iio ρ ×ˢ Ioo (x.2 - ρ) (x.2 + ρ))
        (isOpen_Iio.prod isOpen_Ioo) ⟨hx, hlo, by constructor <;> linarith⟩
        (ContinuousLinearMap.id ℝ (ℝ × ℝ)) ContinuousLinearMap.norm_id_le (0, -x.2)
        (fun y hy => ⟨⟨by simpa using hy.1.1.1, by simpa using hy.2.1.le⟩,
          by constructor <;> simp <;> linarith [hy.2.2.1, hy.2.2.2]⟩)
        hR (fun y _ => congrArg u (by ext <;> simp))
        (((hedgeFam.clm_comp (ContinuousLinearMap.fst ℝ E E) hR).1 x.2).of_le le_rfl)
      exact ⟨key.1, (key.2 n D₁ fun j hj => hD₁ j hj x.2 _
        ⟨⟨by simpa using hx.1.1, by simpa using hlo.le⟩,
          by constructor <;> simp <;> positivity⟩).trans
        ((le_max_left _ _).trans (le_max_left _ _))⟩
    rcases lt_or_ge (1 - ρ) x.1 with hhi | hhi
    · have key := contDiffWithinAt_and_norm_le_of_affine (u := u)
        (g := fun z => u ((1, x.2) + flipS z)) (t := closedRect (r / 4) (r / 4)) (x := x)
        TR.uniqueDiffOn_strip (U := Ioi (1 - ρ) ×ˢ Ioo (x.2 - ρ) (x.2 + ρ))
        (isOpen_Ioi.prod isOpen_Ioo) ⟨hx, hhi, by constructor <;> linarith⟩
        flipS (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
          rw [one_mul, norm_flipS_apply]) (1, -x.2)
        (fun y hy => ⟨⟨by simp [flipS_apply]; linarith [hy.1.1.2],
            by simp [flipS_apply]; linarith [show 1 - ρ < y.1 from hy.2.1]⟩,
          by constructor <;> simp [flipS_apply] <;> linarith [hy.2.2.1, hy.2.2.2]⟩)
        hR (fun y _ => congrArg u (by ext <;> simp [flipS_apply]))
        (((hedgeFam.clm_comp (ContinuousLinearMap.snd ℝ E E) hR).1 x.2).of_le le_rfl)
      exact ⟨key.1, (key.2 n D₂ fun j hj => hD₂ j hj x.2 _
        ⟨⟨by simp [flipS_apply]; linarith [hx.1.2], by simp [flipS_apply]; linarith⟩,
          by constructor <;> simp [flipS_apply] <;> positivity⟩).trans
        ((le_max_right _ _).trans (le_max_left _ _))⟩
    · have hxo : x ∈ openStrip := ⟨⟨by linarith, by linarith⟩, mem_univ _⟩
      have hcd := hsm.contDiffAt (isOpen_openStrip.mem_nhds hxo)
      have hcn : ContDiffAt ℝ (n : ℕ∞) u x := hcd.of_le (by exact_mod_cast le_top)
      refine ⟨hcd.contDiffWithinAt, le_trans ?_ (le_max_right _ _)⟩
      have h0 : ((0 : ℝ), (0 : ℝ)) ∈ closedRect (ρ / 2 / 4) (ρ / 2 / 4) :=
        ⟨⟨le_rfl, by positivity⟩, by linarith, by positivity⟩
      have h : ‖iteratedFDerivWithin ℝ n (fun z => u (x + z))
          (closedRect (ρ / 2 / 4) (ρ / 2 / 4)) (0, 0)‖ ≤ D₃ :=
        hD₃ n le_rfl ⟨x, ⟨hlo, hhi⟩, mem_univ _⟩ _ h0
      have hx0 : x + ((0 : ℝ), (0 : ℝ)) = x := add_zero x
      have hshift : ContDiffAt ℝ n (fun z => u (x + z)) ((0 : ℝ), (0 : ℝ)) := by
        refine ContDiffAt.comp (g := u) _ ?_ (contDiffAt_const.add contDiffAt_id)
        rw [hx0]
        exact hcn
      rw [iteratedFDerivWithin_eq_iteratedFDeriv TR.uniqueDiffOn_strip hcn hx]
      rwa [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_closedRect (by positivity)
          (by positivity)) hshift h0, iteratedFDeriv_comp_add_left, hx0] at h
  exact ⟨fun _ x hx => ((hcov 0).choose_spec x hx).1.of_le le_rfl,
    fun n _ => (hcov n).imp fun D hD _ x hx => (hD x hx).2⟩

end FloerAnalysis.Transverse
