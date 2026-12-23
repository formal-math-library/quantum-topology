/-
A zero of an equation with a band term as a piece with a column.
-/
import Canon.Lemmas.FloerAnalysis.TRI.HomotopyCoreTerm
import Canon.Lemmas.FloerAnalysis.TRI.HomotopyGlueColumn
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedOpenness
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedQuasilinear
import Canon.Lemmas.FloerAnalysis.TRI.RectangleBandEquation

/-!
# A band term and a piece with a column

The equation of rectangles of nearby heights is, at a height `c + t`, the equation of the strip
without the punctures plus `(c + t) w` times `∂ξ/∂s`, for a weight `w` supported in a band.  Where
`1 + c w` is bounded below it is, after division by `1 + c w`, a quasilinear equation at `t = 0`
plus a term in the band, so a zero at which the derivative in height and section is bijective is
a piece that is nondegenerate with the derivative in the height as column (Ozsváth and Szabó,
proof of Theorem 8.16).

## Main definitions

* `FloerAnalysis.Punctured.heightMap`: the equation.
* `FloerAnalysis.Punctured.bandChange`: its change between two heights at a point.

## Main results

* `FloerAnalysis.Punctured.exists_band_piece`: the piece, its column and its term.
-/

open MeasureTheory Set Metric Filter HeegaardFloer
open scoped Real ENNReal NNReal ContDiff Topology

noncomputable section

namespace FloerAnalysis.Punctured

open GLUB (Coefficients Jets)

/-- Coefficients multiplied by a bounded scalar function are coefficients. -/
theorem exists_coefficients_smul {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℝ≥0∞} (K : Coefficients μ p V) {m : Ω → ℝ}
    (hm : AEStronglyMeasurable m μ) {B : ℝ} (hB₀ : 0 ≤ B) (hB : ∀ x, |m x| ≤ B) :
    ∃ K' : Coefficients μ p V, K'.radius = K.radius ∧ (∀ x v, K'.a x v = m x • K.a x v) ∧
      (∀ x v, K'.b x v = m x • K.b x v) ∧ (∀ x v, K'.Da x v = m x • K.Da x v) ∧
      ∀ x v, K'.Db x v = m x • K.Db x v := by
  have hle : ∀ (x : Ω) {n b : ℝ}, 0 ≤ n → n ≤ b → ‖m x‖ * n ≤ B * b := fun x n b hn h =>
    mul_le_mul (hB x) h hn hB₀
  refine ⟨{
    a := fun x v => m x • K.a x v
    b := fun x v => m x • K.b x v
    Da := fun x v => m x • K.Da x v
    Db := fun x v => m x • K.Db x v
    radius := K.radius
    bound := B * K.bound
    radius_pos := K.radius_pos
    bound_nonneg := mul_nonneg hB₀ K.bound_nonneg
    ae_hasFDeriv_a := K.ae_hasFDeriv_a.mono fun x hx z hz => (hx z hz).const_smul (m x)
    ae_hasFDeriv_b := K.ae_hasFDeriv_b.mono fun x hx z hz => (hx z hz).const_smul (m x)
    ae_bound := K.ae_bound.mono fun x hx z hz =>
      ⟨(ContinuousLinearMap.opNorm_smul_le (m x) (K.a x z)).trans
          (hle x (norm_nonneg _) (hx z hz).1),
        (ContinuousLinearMap.opNorm_smul_le (m x) (K.Da x z)).trans
          (hle x (norm_nonneg _) (hx z hz).2.1),
        (ContinuousLinearMap.opNorm_smul_le (m x) (K.Db x z)).trans
          (hle x (norm_nonneg _) (hx z hz).2.2)⟩
    ae_lipschitz := K.ae_lipschitz.mono fun x hx z hz z' hz' => by
      rw [mul_assoc, show m x • K.Da x z - m x • K.Da x z' = m x • (K.Da x z - K.Da x z') by module,
        show m x • K.Db x z - m x • K.Db x z' = m x • (K.Db x z - K.Db x z') by module]
      exact ⟨(ContinuousLinearMap.opNorm_smul_le (m x) _).trans
          (hle x (norm_nonneg _) (hx z hz z' hz').1),
        (ContinuousLinearMap.opNorm_smul_le (m x) _).trans
          (hle x (norm_nonneg _) (hx z hz z' hz').2)⟩
    aestronglyMeasurable_comp := fun u hu hmem => by
      obtain ⟨h₁, h₂, h₃, h₄⟩ := K.aestronglyMeasurable_comp u hu hmem
      exact ⟨hm.smul h₁, hm.smul h₂, hm.smul h₃, hm.smul h₄⟩
    memLp_b_zero := MemLp.of_le_mul K.memLp_b_zero
      (hm.smul K.memLp_b_zero.aestronglyMeasurable)
      (Eventually.of_forall fun x =>
        (norm_smul_le (m x) _).trans (hle x (norm_nonneg _) le_rfl)) },
    rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- A bijective map of a number and a vector, with its part in the vector, is an isomorphism
with its part in the number as column. -/
theorem exists_equiv_of_bijective {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (T : ℝ × X →L[ℝ] Y) (hT : Function.Bijective T) (A : X →L[ℝ] Y)
    (hA : ∀ η, A η = T (0, η)) :
    ∃ e : (X × ℝ) ≃L[ℝ] Y × (Fin 0 → ℝ),
      ∀ z, e z = (A z.1 + z.2 • T (1, 0), (0 : X →L[ℝ] (Fin 0 → ℝ)) z.1) := by
  set L : X × ℝ →L[ℝ] Y × (Fin 0 → ℝ) :=
    (T.comp ((ContinuousLinearMap.snd ℝ _ _).prod (ContinuousLinearMap.fst ℝ _ _))).prod 0
  have hinj : L.ker = ⊥ := LinearMap.ker_eq_bot.2 fun u v h => by
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (hT.1 (congrArg Prod.fst h : T (u.2, u.1) = T (v.2, v.1)))
    exact Prod.ext h₂ h₁
  have hsurj : L.range = ⊤ := LinearMap.range_eq_top.2 fun y => by
    obtain ⟨u, hu⟩ := hT.2 y.1
    exact ⟨(u.2, u.1), Prod.ext hu (Subsingleton.elim _ _)⟩
  refine ⟨ContinuousLinearEquiv.ofBijective L hinj hsurj, fun z => Prod.ext ?_
    (Subsingleton.elim _ _)⟩
  show T (z.2, z.1) = A z.1 + z.2 • T (1, 0)
  rw [hA, ← map_smul, ← map_add]
  simp

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : Finset ℝ} {hC : IsSpaced C}

/-- Multiplication by a bounded continuous function of the time is a continuous linear map. -/
theorem exists_timeMultiplier {m : ℝ → ℝ} (hm : Continuous m) {B : ℝ} (hB : ∀ s, |m s| ≤ B) :
    ∃ M : Lp (Fin d → ℂ) p (puncturedMeasure C) →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C),
      ∀ f, M f =ᵐ[puncturedMeasure C] fun x => m x.2 • f x := by
  have hm' : MemLp (fun x : ℝ × ℝ => m x.2) ⊤ (puncturedMeasure C) :=
    memLp_top_of_bound (hm.comp continuous_snd).aestronglyMeasurable B
      (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (hB _))
  refine ⟨(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)).holderL
    (puncturedMeasure C) ⊤ p p (hm'.toLp _), fun f => ?_⟩
  refine (ContinuousLinearMap.coeFn_holder _ _ _).trans ?_
  filter_upwards [hm'.coeFn_toLp] with x hx
  rw [hx]
  rfl

/-! ### The change of the coefficients -/

variable {U : Set ℝ} {ρ R r c : ℝ} {a : TR.LeadCoeff d ℝ} {b : TR.ZeroCoeff d ℝ} {w : ℝ → ℝ}

/-- Uniform bounds of the derivatives make the change in one variable, and its variation in the
other, small with the increment. -/
theorem exists_param_change_le {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {δ : ℝ} {f : ℝ × ℝ → ℝ × E → G}
    (hf : HasUniformDerivBounds ⊤ (fun x : puncturedStrip C => f x)
      (ball c δ ×ˢ ball (0 : E) r)) :
    ∃ B, 0 ≤ B ∧ ∀ x ∈ puncturedStrip C, ∀ t : ℝ, |t| < δ → ∀ v ∈ ball (0 : E) r,
      ‖f x (c + t, v) - f x (c, v)‖ ≤ B * |t| ∧
      ‖(f x (c + t, v) - f x (c, v)) - (f x (c + t, 0) - f x (c, 0))‖ ≤ B * |t| * ‖v‖ := by
  have hu : UniqueDiffOn ℝ (ball c δ ×ˢ ball (0 : E) r) :=
    (isOpen_ball.prod isOpen_ball).uniqueDiffOn
  have hf' := hf.fderivWithin hu (m := ⊤) le_top
  obtain ⟨B₁, hB₁0, hB₁⟩ := hf.exists_norm_fderivWithin_le le_top hu
  obtain ⟨B₂, -, hB₂⟩ := hf'.exists_norm_fderivWithin_le le_top hu
  refine ⟨max B₁ B₂, le_max_of_le_left hB₁0, fun x hx t ht v hv => ?_⟩
  set S := ball c δ ×ˢ ball (0 : E) r
  have hS : Convex ℝ S := (convex_ball _ _).prod (convex_ball _ _)
  have hcm : c ∈ ball c δ := mem_ball_self ((abs_nonneg t).trans_lt ht)
  have htm : c + t ∈ ball c δ := by rwa [mem_ball, Real.dist_eq, add_sub_cancel_left]
  have hdist : ∀ u : E, ‖((c + t, u) : ℝ × E) - (c, u)‖ = |t| := fun u => by
    simp [Prod.norm_def, abs_nonneg]
  refine ⟨(hS.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => (((hf.1 ⟨x, hx⟩).differentiableOn (by simp)) z hz).hasFDerivWithinAt)
    (fun z hz => (hB₁ ⟨x, hx⟩ z hz).trans (le_max_left _ _)) ⟨hcm, hv⟩ ⟨htm, hv⟩).trans_eq
      (by rw [hdist]), ?_⟩
  have hd : ∀ s ∈ ball c δ, ∀ u ∈ ball (0 : E) r, HasFDerivWithinAt (fun u => f x (s, u))
      ((fderivWithin ℝ (f x) S (s, u)).comp (ContinuousLinearMap.inr ℝ ℝ E)) (ball 0 r) u :=
    fun s hs u hu' =>
      (((hf.1 ⟨x, hx⟩).differentiableOn (by simp) (s, u) ⟨hs, hu'⟩).hasFDerivWithinAt).comp u
        (hasFDerivAt_prodMk_right s u).hasFDerivWithinAt fun u' hu'' => ⟨hs, hu''⟩
  have hD : ∀ u ∈ ball (0 : E) r,
      ‖(fderivWithin ℝ (f x) S (c + t, u)).comp (ContinuousLinearMap.inr ℝ ℝ E) -
        (fderivWithin ℝ (f x) S (c, u)).comp (ContinuousLinearMap.inr ℝ ℝ E)‖ ≤
        max B₁ B₂ * |t| := fun u hu' => by
    rw [← ContinuousLinearMap.sub_comp]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine le_trans (mul_le_of_le_one_right (norm_nonneg _)
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u' => by simp [Prod.norm_def])) ?_
    exact (hS.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz => (((hf'.1 ⟨x, hx⟩).differentiableOn (by simp)) z hz).hasFDerivWithinAt)
      (fun z hz => (hB₂ ⟨x, hx⟩ z hz).trans (le_max_right _ _)) ⟨hcm, hu'⟩ ⟨htm, hu'⟩).trans_eq
        (by rw [hdist])
  have h0 : (0 : E) ∈ ball (0 : E) r := mem_ball_self ((norm_nonneg v).trans_lt
    (mem_ball_zero_iff.1 hv))
  refine ((convex_ball (0 : E) r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun u => f x (c + t, u) - f x (c, u))
    (fun u hu' => (hd _ htm u hu').fun_sub (hd _ hcm u hu')) hD h0 hv).trans_eq ?_
  rw [sub_zero]

/-- Everywhere on the strip the change of the coefficients is at most a multiple of the parameter,
the jet and the indicator of the core. -/
theorem exists_coreChange_bound_uniform (hab : IsPuncturedCoeff C U ρ R a b) (hc : c ∈ U)
    (hr : r < ρ) :
    ∃ B δ, 0 ≤ B ∧ 0 < δ ∧ closedBall c δ ⊆ U ∧ ∀ x ∈ puncturedStrip C, ∀ t : ℝ, |t| ≤ δ →
      ∀ j : TR.Jet d, ‖j.1‖ ≤ r → ‖coreChange C a b c t x j‖ ≤
        B * |t| * (‖j‖ + (core C R).indicator (fun _ => 1) x) := by
  obtain ⟨δ₁, hδ₁, hδU⟩ := nhds_basis_closedBall.mem_iff.1 (hab.isOpen.mem_nhds hc)
  obtain ⟨r', hrr', hr'ρ⟩ := exists_between hr
  obtain ⟨Ba, hBa0, hBa⟩ := exists_param_change_le (r := r') (c := c) (δ := δ₁)
    (f := fun x z => a x z) (hab.bounded_lead.uniform (fun x hx => hab.contDiffOn_lead.comp
      (f := fun z : ℝ × (Fin d → ℂ) => (x, z)) (contDiff_prodMk_right x).contDiffOn
      fun z hz => ⟨hx, hz⟩) isOpen_ball ball_subset_closedBall hδU (isCompact_closedBall c δ₁)
      hr'ρ)
  obtain ⟨Bp, hBp0, hBp⟩ := exists_param_change_le (r := r') (c := c) (δ := δ₁)
    (uniform_zeroPieces hab isOpen_ball ball_subset_closedBall hδU (isCompact_closedBall c δ₁)
      hr'ρ)
  obtain ⟨Bs, hBs0, hBs⟩ := exists_norm_assemble_le (d := d) C
  refine ⟨Ba + Bs * Bp, δ₁ / 2, by positivity, half_pos hδ₁,
    (closedBall_subset_closedBall (half_le_self hδ₁.le)).trans hδU, fun x hx t ht j hj => ?_⟩
  have htδ : |t| < δ₁ := ht.trans_lt (half_lt_self hδ₁)
  have htU : c + t ∈ U := hδU (by rw [mem_closedBall, Real.dist_eq, add_sub_cancel_left]; exact htδ.le)
  have hv : j.1 ∈ ball (0 : Fin d → ℂ) r' := mem_ball_zero_iff.2 (hj.trans_lt hrr')
  have hvρ : j.1 ∈ ball (0 : Fin d → ℂ) ρ := ball_subset_ball hr'ρ.le hv
  obtain ⟨ea, -⟩ := hBa x hx t htδ _ hv
  obtain ⟨ep, ep'⟩ := hBp x hx t htδ _ hv
  have hp : ‖zeroPieces C a b x (c + t, j.1) - zeroPieces C a b x (c, j.1)‖ ≤
      Bp * |t| * (‖j.1‖ + (core C R).indicator (fun _ => 1) x) := by
    by_cases hxK : x ∈ core C R
    · rw [indicator_of_mem hxK, mul_add, mul_one]
      exact ep.trans (le_add_of_nonneg_left (by positivity))
    · rw [indicator_of_notMem hxK, add_zero]
      rwa [zeroPieces_eq_zero hab hx hxK htU, zeroPieces_eq_zero hab hx hxK hc, sub_self,
        sub_zero] at ep'
  have hI : 0 ≤ (core C R).indicator (fun _ => (1 : ℝ)) x :=
    indicator_nonneg (fun _ _ => zero_le_one) _
  rw [coreChange_eq, smul_sub]
  show ‖_ + (scaledZero C b x (c + t, j.1) - scaledZero C b x (c, j.1))‖ ≤ _
  rw [← assemble_zeroPieces hab hx (z := (c + t, j.1)) ⟨htU, hvρ⟩,
    ← assemble_zeroPieces hab hx (z := (c, j.1)) ⟨hc, hvρ⟩, ← map_sub, add_mul (Ba) (Bs * Bp),
    add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul ea ?_ (norm_nonneg _)
      (by positivity))
    exact ((norm_snd_le j.2).trans (norm_snd_le j)).trans (le_add_of_nonneg_right hI)
  · refine (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul (hBs x) hp (norm_nonneg _)
      hBs0).trans ?_)
    rw [mul_assoc Bs Bp, mul_assoc Bs]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add (norm_fst_le j) le_rfl) (by positivity)) hBs0

/-! ### The equation -/

/-- The equation with a band term. -/
def heightMap (a : TR.LeadCoeff d ℝ) (b : TR.ZeroCoeff d ℝ) (w : ℝ → ℝ)
    (z : ℝ × PuncturedSections d hC p) : Lp (Fin d → ℂ) p (puncturedMeasure C) :=
  puncturedMap a b z + z.1 • bandTerm w z.2

/-- The change of the equation between two parameters, at a point and a jet. -/
def bandChange (C : Finset ℝ) (a : TR.LeadCoeff d ℝ) (b : TR.ZeroCoeff d ℝ) (w : ℝ → ℝ)
    (c t : ℝ) (x : ℝ × ℝ) (j : TR.Jet d) : Fin d → ℂ :=
  coreChange C a b c t x j + (t * w x.2) • j.2.1

/-- The derivative of the equation. -/
theorem fderiv_heightMap (hp : 2 < p) (hp' : p ≠ ⊤) (hab : IsPuncturedCoeff C U ρ R a b)
    {ξ : PuncturedSections d hC p} (hz : (c, ξ) ∈ puncturedDomain U ρ) (t : ℝ)
    (η : PuncturedSections d hC p) :
    fderiv ℝ (heightMap a b w) (c, ξ) (t, η) = fderiv ℝ (puncturedMap a b) (c, ξ) (t, η) +
      (c • bandTerm w η + t • bandTerm w ξ) := by
  set L := bandTerm (hC := hC) (p := p) (d := d) w
  set φ : ℝ × PuncturedSections d hC p →L[ℝ] ℝ :=
    ContinuousLinearMap.fst ℝ ℝ (PuncturedSections d hC p)
  set N := L.comp (ContinuousLinearMap.snd ℝ ℝ (PuncturedSections d hC p))
  have hd : DifferentiableAt ℝ (puncturedMap a b) (c, ξ) :=
    ((contDiffOn_puncturedMap hp hp' hab).contDiffAt
      ((isOpen_puncturedDomain hp hp' hab.isOpen ρ).mem_nhds hz)).differentiableAt (by simp)
  have h₂ : HasFDerivAt (fun q : ℝ × PuncturedSections d hC p => φ q • N q)
      (φ (c, ξ) • N + φ.smulRight (N (c, ξ))) (c, ξ) :=
    φ.hasFDerivAt.smul N.hasFDerivAt
  have hfun : heightMap (hC := hC) (p := p) a b w = fun q => puncturedMap a b q + φ q • N q := rfl
  have h₃ := hd.hasFDerivAt.fun_add h₂
  rw [hfun, h₃.fderiv]
  rfl

variable {ξ : PuncturedSections d hC p}
  {M : Lp (Fin d → ℂ) p (puncturedMeasure C) →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C)}

/-- The coefficients of the equation divided by `1 + c w`. -/
theorem exists_divided_coefficients (hp : 2 < p) (hp' : p ≠ ⊤)
    (hab : IsPuncturedCoeff C U ρ R a b) (hc : c ∈ U) (hr₀ : 0 < r) (hr : r < ρ)
    (hw : Continuous w) {Bw : ℝ} (hBw : ∀ s, |w s| ≤ Bw) (hlow : ∀ s, 1 / 2 ≤ 1 + c * w s)
    (hξ : ∀ x, 2 * ‖rep ξ x‖ ≤ r)
    (hM : ∀ f, M f =ᵐ[puncturedMeasure C] fun x => (1 + c * w x.2)⁻¹ • f x)
    {J : Jets (puncturedMeasure C) p (Fin d → ℂ) (PuncturedSections d hC p)}
    (hJ : ∀ η : PuncturedSections d hC p, ∀ᵐ x ∂puncturedMeasure C,
      J.val η x = rep η x ∧
      J.ds η x = ((η : Lp (TR.Jet d) p (puncturedMeasure C)) x).2.1 ∧
      J.dt η x = ((η : Lp (TR.Jet d) p (puncturedMeasure C)) x).2.2) :
    ∃ (K' : Coefficients (puncturedMeasure C) p (Fin d → ℂ)) (hin : K'.InBall J ξ),
      K'.radius = r ∧ (∀ᵐ x ∂puncturedMeasure C, ‖J.val ξ x‖ ≤ r / 2) ∧
      (∀ x v, K'.a x v = (1 + c * w x.2)⁻¹ • a x (c, v)) ∧
      (∀ x v, K'.b x v = (1 + c * w x.2)⁻¹ • scaledZero C b x (c, v)) ∧
      K'.op J ξ = M (heightMap a b w (c, ξ)) ∧
      ∀ η, K'.deriv J hin η = M (fderiv ℝ (heightMap a b w) (c, ξ) (0, η)) := by
  have hpos : ∀ s, 0 < 1 + c * w s := fun s => by linarith [hlow s]
  have hμB : ∀ s, |(1 + c * w s)⁻¹| ≤ 2 := fun s => by
    rw [abs_inv, abs_of_pos (hpos s)]
    exact inv_le_of_inv_le₀ two_pos (by linarith [hlow s])
  have hμc : Continuous fun s => (1 + c * w s)⁻¹ :=
    (continuous_const.add (continuous_const.mul hw)).inv₀ fun s => (hpos s).ne'
  obtain ⟨K, hKr, hKa, hKb, -⟩ := exists_coefficients p hab hc hr₀ hr
  obtain ⟨K', hK'r, hK'a, hK'b, hK'Da, hK'Db⟩ := exists_coefficients_smul K
    (m := fun x : ℝ × ℝ => (1 + c * w x.2)⁻¹) (hμc.comp continuous_snd).aestronglyMeasurable
    zero_le_two fun x => hμB x.2
  have hsol : ∀ᵐ x ∂puncturedMeasure C, ‖J.val ξ x‖ ≤ r / 2 := by
    filter_upwards [hJ ξ] with x hx
    rw [hx.1]
    linarith [hξ x]
  have hin : K.InBall J ξ := by
    filter_upwards [hsol] with x hx
    rw [mem_closedBall_zero_iff, hKr]
    linarith
  have hin' : K'.InBall J ξ := by
    filter_upwards [hin] with x hx
    rwa [hK'r]
  set L := bandTerm (hC := hC) (p := p) (d := d) w
  have hL := coeFn_bandTerm (hC := hC) (p := p) (d := d) hw hBw
  have hmem : (c, ξ) ∈ puncturedDomain (d := d) (hC := hC) (p := p) U ρ :=
    ⟨hc, r, hr, fun x => by linarith [hξ x, norm_nonneg (rep ξ x)]⟩
  refine ⟨K', hin', hK'r.trans hKr, hsol, fun x v => by rw [hK'a, hKa],
    fun x v => by rw [hK'b, hKb], ?_, fun η => ?_⟩
  · refine Lp.ext ((K'.coeFn_op J hin').trans ?_)
    filter_upwards [hM (heightMap a b w (c, ξ)), Lp.coeFn_add (puncturedMap a b (c, ξ)) (c • L ξ),
      (op_eq_puncturedMap hJ hKa hKb hin) ▸ K.coeFn_op J hin, Lp.coeFn_smul c (L ξ), hL ξ,
      hJ ξ] with x h₁ h₂ h₃ h₄ h₅ h₆
    rw [h₁]
    show _ = _ • (⇑(puncturedMap a b (c, ξ) + c • L ξ) x)
    rw [h₂, Pi.add_apply, h₃, h₄, Pi.smul_apply, h₅]
    simp only [Coefficients.opFun, GLUB.quasilinear, hK'a, hK'b, smul_apply, h₆.2.1]
    match_scalars <;> field_simp [(hpos x.2).ne']
  · have hd : DifferentiableAt ℝ (puncturedMap a b) (c, ξ) :=
      ((contDiffOn_puncturedMap hp hp' hab).contDiffAt
        ((isOpen_puncturedDomain hp hp' hab.isOpen ρ).mem_nhds hmem)).differentiableAt (by simp)
    have hslice := (hd.hasFDerivAt.comp ξ (hasFDerivAt_prodMk_right c ξ)).unique
      (hasFDerivAt_puncturedMap_slice hJ hKa hKb hin (half_pos hr₀) (by
        filter_upwards [hsol] with x hx
        rw [hKr]
        linarith))
    have hη : fderiv ℝ (puncturedMap a b) (c, ξ) (0, η) = K.deriv J hin η := by
      rw [← hslice]
      rfl
    rw [fderiv_heightMap hp hp' hab hmem, hη, zero_smul, add_zero]
    refine Lp.ext ((K'.coeFn_deriv J hin' η).trans ?_)
    filter_upwards [hM (K.deriv J hin η + c • L η), Lp.coeFn_add (K.deriv J hin η) (c • L η),
      K.coeFn_deriv J hin η, Lp.coeFn_smul c (L η), hL η, hJ η] with x h₁ h₂ h₃ h₄ h₅ h₆
    rw [h₁, h₂, Pi.add_apply, h₃, h₄, Pi.smul_apply, h₅]
    simp only [Coefficients.derivFun, GLUB.quasilinearDeriv, hK'a, hK'Da, hK'Db, smul_apply,
      h₆.2.1]
    match_scalars <;> field_simp [(hpos x.2).ne']

/-- The term of the divided equation in the parameter. -/
theorem exists_band_term (hp : 2 < p) (hp' : p ≠ ⊤) (hab : IsPuncturedCoeff C U ρ R a b)
    (hc : c ∈ U) (hr₀ : 0 < r) (hr : r < ρ) (hw : Continuous w) {Bw : ℝ}
    (hBw : ∀ s, |w s| ≤ Bw) (hξ : ∀ x, 2 * ‖rep ξ x‖ ≤ r)
    (hM : ∀ f, M f =ᵐ[puncturedMeasure C] fun x => (1 + c * w x.2)⁻¹ • f x) :
    ∃ K ≥ (0 : ℝ), ∃ δ > 0, δ ≤ r / 2 ∧ closedBall c δ ⊆ U ∧
      ∃ F : PuncturedSections d hC p × ℝ → Lp (Fin d → ℂ) p (puncturedMeasure C),
        F 0 = 0 ∧
        HasStrictFDerivAt F ((ContinuousLinearMap.snd ℝ (PuncturedSections d hC p) ℝ).smulRight
          (M (fderiv ℝ (heightMap a b w) (c, ξ) (1, 0)))) 0 ∧
        ∀ z, |z.2| ≤ δ → (∀ x, ‖rep z.1 x‖ ≤ δ) →
          ‖F z‖ ≤ K * |z.2| * (1 + ‖z.1‖) ∧
          F z =ᵐ[puncturedMeasure C] fun x => (1 + c * w x.2)⁻¹ •
            bandChange C a b w c z.2 x
              (((ξ + z.1 : PuncturedSections d hC p) : Lp (TR.Jet d) p (puncturedMeasure C)) x) := by
  set L := bandTerm (hC := hC) (p := p) (d := d) w
  have hL := coeFn_bandTerm (hC := hC) (p := p) (d := d) hw hBw
  have hmem : (c, ξ) ∈ puncturedDomain (d := d) (hC := hC) (p := p) U ρ :=
    ⟨hc, r, hr, fun x => by linarith [hξ x, norm_nonneg (rep ξ x)]⟩
  obtain ⟨B, δ₁, hB₀, hδ₁, hδU, hB⟩ := exists_coreChange_bound_uniform hab hc hr
  set δ := min δ₁ (r / 2)
  have hδ : 0 < δ := lt_min hδ₁ (half_pos hr₀)
  have hδU' : closedBall c δ ⊆ U :=
    (closedBall_subset_closedBall (min_le_left _ _)).trans hδU
  set E := ‖ξ‖ + ‖indicatorConstLp p (isCompact_core C R).measurableSet
    (measure_core_lt_top C R).ne (((1 : Fin d → ℂ), 0, 0) : TR.Jet d)‖
  have hE : 0 ≤ E := add_nonneg (norm_nonneg _) (norm_nonneg _)
  set F : PuncturedSections d hC p × ℝ → Lp (Fin d → ℂ) p (puncturedMeasure C) :=
    fun z => M (coreTerm a b c ξ z + z.2 • L (ξ + z.1))
  refine ⟨‖M‖ * (B * E + B + ‖L‖ * (‖ξ‖ + 1)), by positivity, δ, hδ, min_le_right _ _, hδU', F,
    by simp [F, coreTerm], ?_, fun z ht hζ => ?_⟩
  · have h₂ : HasStrictFDerivAt (fun z : PuncturedSections d hC p × ℝ => z.2 • L (ξ + z.1))
        ((0 : ℝ) • L.comp (ContinuousLinearMap.fst ℝ (PuncturedSections d hC p) ℝ) +
          (ContinuousLinearMap.snd ℝ (PuncturedSections d hC p) ℝ).smulRight (L ξ)) 0 := by
      have h := (hasStrictFDerivAt_snd (𝕜 := ℝ) (p := (0 : PuncturedSections d hC p × ℝ))).fun_smul
        (L.hasStrictFDerivAt.comp (0 : PuncturedSections d hC p × ℝ)
          ((hasStrictFDerivAt_fst (𝕜 := ℝ)
            (p := (0 : PuncturedSections d hC p × ℝ))).const_add ξ))
      refine h.congr_fderiv ?_
      simp
    refine (M.hasStrictFDerivAt.comp (0 : PuncturedSections d hC p × ℝ)
      ((hasStrictFDerivAt_coreTerm hp hp' hab hmem).add h₂)).congr_fderiv
        (ContinuousLinearMap.ext fun z => ?_)
    simp [fderiv_heightMap hp hp' hab hmem, parameterColumn, L]
  have hsum : ∀ x, ‖rep (ξ + z.1) x‖ ≤ r := fun x => by
    rw [map_add, Pi.add_apply]
    linarith [norm_add_le (rep ξ x) (rep z.1 x), hξ x, hζ x, min_le_right δ₁ (r / 2)]
  refine ⟨?_, ?_⟩
  · have h₁ := norm_coreTerm_le (Rc := R) (ξ₀ := ξ) (z := z) hp hp' hab hr hδ.le hδU' hB₀
      (fun x hx t ht j hj => hB x hx t (ht.trans (min_le_left _ _)) j hj)
      (K := B * E + B) (le_add_of_nonneg_left (by positivity))
      (le_add_of_nonneg_right hB₀) ht hsum
    have h₂ : ‖z.2 • L (ξ + z.1)‖ ≤ ‖L‖ * (‖ξ‖ + 1) * |z.2| * (1 + ‖z.1‖) := by
      rw [norm_smul, Real.norm_eq_abs]
      have h := (L.le_opNorm (ξ + z.1)).trans
        (mul_le_mul_of_nonneg_left (norm_add_le ξ z.1) (norm_nonneg L))
      refine (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans ?_
      have : 0 ≤ |z.2| * ‖L‖ * (‖ξ‖ * ‖z.1‖ + 1) := by positivity
      linarith
    refine (M.le_opNorm _).trans ?_
    refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h₁ h₂))
      (norm_nonneg M)).trans_eq ?_
    ring
  · filter_upwards [hM (coreTerm a b c ξ z + z.2 • L (ξ + z.1)),
      Lp.coeFn_add (coreTerm a b c ξ z) (z.2 • L (ξ + z.1)),
      coreTerm_ae_self hp hp' hab hr hδ.le hδU' ht hsum, Lp.coeFn_smul z.2 (L (ξ + z.1)),
      hL (ξ + z.1)] with x h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₂, Pi.add_apply, h₃, h₄, Pi.smul_apply, h₅]
    exact congrArg _ (congrArg _ (smul_smul z.2 (w x.2) _))

/-- **A zero of the equation with a band term is a piece with a column,** where `1 + c w` is at
least a half and the derivative in parameter and section is bijective. -/
theorem exists_band_piece (hp : 2 < p) (hp' : p ≠ ⊤) (hab : IsPuncturedCoeff C U ρ R a b)
    (hc : c ∈ U) (hr₀ : 0 < r) (hr : r < ρ) (hw : Continuous w) {Bw : ℝ}
    (hBw : ∀ s, |w s| ≤ Bw) (hlow : ∀ s, 1 / 2 ≤ 1 + c * w s)
    (hξ : ∀ x, 2 * ‖rep ξ x‖ ≤ r)
    (hzero : heightMap a b w (c, ξ) = 0)
    (hbij : Function.Bijective (fderiv ℝ (heightMap a b w) (c, ξ))) :
    ∃ (Q : PuncturedPiece (CR.realSubspace d) hC p (Fin 0 → ℝ))
      (col : Lp (Fin d → ℂ) p (puncturedMeasure C)),
      Q.IsNondegenerateWith col ∧ Q.sol = ξ ∧ Q.coeff.radius = r ∧
      (∀ x v, Q.coeff.a x v = (1 + c * w x.2)⁻¹ • a x (c, v)) ∧
      (∀ x v, Q.coeff.b x v = (1 + c * w x.2)⁻¹ • scaledZero C b x (c, v)) ∧
      ∃ K ≥ (0 : ℝ), ∃ δ > 0, δ ≤ r / 2 ∧ closedBall c δ ⊆ U ∧
      ∃ F : PuncturedSections d hC p × ℝ → Lp (Fin d → ℂ) p (puncturedMeasure C),
        F 0 = 0 ∧
        HasStrictFDerivAt F
          ((ContinuousLinearMap.snd ℝ (PuncturedSections d hC p) ℝ).smulRight col) 0 ∧
        ∀ z, |z.2| ≤ δ → (∀ x, ‖rep z.1 x‖ ≤ δ) →
          ‖F z‖ ≤ K * |z.2| * (1 + ‖z.1‖) ∧
          F z =ᵐ[puncturedMeasure C] fun x => (1 + c * w x.2)⁻¹ •
            bandChange C a b w c z.2 x
              (((ξ + z.1 : PuncturedSections d hC p) : Lp (TR.Jet d) p (puncturedMeasure C)) x) := by
  have := completeSpace_puncturedSections (d := d) (hC := hC) hp hp'
  have hpos : ∀ s, 0 < 1 + c * w s := fun s => by linarith [hlow s]
  obtain ⟨M, hM⟩ := exists_timeMultiplier (d := d) (p := p) (C := C)
    (m := fun s => (1 + c * w s)⁻¹)
    ((continuous_const.add (continuous_const.mul hw)).inv₀ fun s => (hpos s).ne') (B := 2)
    fun s => by
      rw [abs_inv, abs_of_pos (hpos s)]
      exact inv_le_of_inv_le₀ two_pos (by linarith [hlow s])
  obtain ⟨N, hN⟩ := exists_timeMultiplier (d := d) (p := p) (C := C)
    (m := fun s => 1 + c * w s) (continuous_const.add (continuous_const.mul hw))
    (B := 1 + |c| * Bw) fun s => (abs_add_le _ _).trans (by
      rw [abs_one, abs_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hBw s) (abs_nonneg c)))
  have hMN : Function.Bijective M := by
    refine Function.bijective_iff_has_inverse.2 ⟨N, fun f => Lp.ext ?_, fun f => Lp.ext ?_⟩
    · filter_upwards [hN (M f), hM f] with x h₁ h₂
      rw [h₁, h₂, smul_smul, mul_inv_cancel₀ (hpos _).ne', one_smul]
    · filter_upwards [hM (N f), hN f] with x h₁ h₂
      rw [h₁, h₂, smul_smul, inv_mul_cancel₀ (hpos _).ne', one_smul]
  obtain ⟨J, hJ⟩ := exists_jets (d := d) (hC := hC) hp hp'
  have hst : IsStoredJets J := fun η => by
    filter_upwards [hJ η, rep_ae_eq η] with x hx hr'
    exact ⟨hx.1.trans hr'.symm, hx.2⟩
  obtain ⟨K', hin', hK'r, hsol, hK'a, hK'b, hop, hsec⟩ :=
    exists_divided_coefficients hp hp' hab hc hr₀ hr hw hBw hlow hξ hM hJ
  obtain ⟨Kb, hKb, δ, hδ, hδr, hδU, F, hF⟩ :=
    exists_band_term hp hp' hab hc hr₀ hr hw hBw hξ hM
  have hmem : (c, ξ) ∈ puncturedDomain (d := d) (hC := hC) (p := p) U ρ :=
    ⟨hc, r, hr, fun x => by linarith [hξ x, norm_nonneg (rep ξ x)]⟩
  set D := fderiv ℝ (heightMap a b w) (c, ξ) with hDdef
  refine ⟨{
    jets := J
    isStoredJets := hst
    coeff := K'
    sol := ξ
    ae_norm_sol_le := by rw [hK'r]; exact hsol
    op_sol := by rw [hop, hzero, map_zero]
    functional := 0
    window := 0
    functional_eq_zero := fun _ _ => rfl }, M (D (1, 0)), ?_, rfl, hK'r, hK'a, hK'b,
    Kb, hKb, δ, hδ, hδr, hδU, F, hF⟩
  obtain ⟨e, he⟩ := exists_equiv_of_bijective (M.comp D) (hMN.comp hbij) (K'.deriv J hin')
    hsec
  exact ⟨e, he⟩

end FloerAnalysis.Punctured
