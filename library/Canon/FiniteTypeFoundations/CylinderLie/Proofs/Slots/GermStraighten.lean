/-
A germ along a line which turns nowhere is a homeomorphism supported near the line.
-/
import Canon.Lemmas.Analysis.LogCutoff
import Canon.Lemmas.Analysis.NormalInterpolation
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Straightening a germ along a line

In `ℂ × ℝ` let a map be given near the line `{0} × ℝ` which keeps the line, is the identity at
the heights beyond `T` and is differentiable with positive derivative.  Across the line the
derivative is `x ↦ α x + β x̄` with `‖β‖ < ‖α‖`.  If `α` has a logarithm which vanishes beyond
`T`, then near the line the map is a homeomorphism supported in any tube around the line:
the heights are blended with a cut-off, the part `x ↦ x + (β / α) x̄` is blended with a
logarithmic cut-off, being a contraction off the identity, and the factor `α` is blended as the
exponential of its logarithm.

## Main results

* `FiniteTypeFoundations.LineGerms.exists_homeomorph_eq_germ`: the homeomorphism.
-/

open Set Filter Metric Topology
open scoped ContDiff ComplexConjugate

noncomputable section

namespace FiniteTypeFoundations.LineGerms

/-- A continuous injective self-map of `ℂ × ℝ` with compact support is a homeomorphism. -/
theorem exists_homeomorph_of_injective {F : ℂ × ℝ → ℂ × ℝ} (hc : Continuous F)
    (hi : Function.Injective F) {K : Set (ℂ × ℝ)} (hK : IsCompact K) (hid : ∀ q ∉ K, F q = q) :
    ∃ Φ : (ℂ × ℝ) ≃ₜ (ℂ × ℝ), ∀ q, Φ q = F q := by
  have ho : IsOpenMap F := Brouwer.isOpenMap_of_continuous_of_injective (E := ℂ × ℝ) (F := ℂ × ℝ)
    rfl continuous_id Function.injective_id
    (fun q => ⟨OpenPartialHomeomorph.refl _, mem_univ q⟩)
    (fun q => ⟨OpenPartialHomeomorph.refl _, mem_univ q⟩) hc hi
  have hclosed : IsClosed (range F) := by
    have hfix : EqOn F id (interior K)ᶜ := by
      rw [← closure_compl]
      exact (show EqOn F id Kᶜ from hid).closure hc continuous_id
    have e : range F = F '' K ∪ (interior K)ᶜ := by
      ext y
      refine ⟨?_, fun hy => hy.elim (fun h => image_subset_range F K h) fun h => ⟨y, hfix h⟩⟩
      rintro ⟨q, rfl⟩
      by_cases hq : q ∈ K
      · exact Or.inl ⟨q, hq, rfl⟩
      · exact Or.inr (by rw [hid q hq]; exact fun h => hq (interior_subset h))
    rw [e]
    exact (hK.image hc).isClosed.union isOpen_interior.isClosed_compl
  have huniv : range F = univ :=
    IsClopen.eq_univ ⟨hclosed, ho.isOpen_range⟩ (range_nonempty F)
  exact ⟨(Equiv.ofBijective F ⟨hi, range_eq_univ.1 huniv⟩).toHomeomorphOfContinuousOpen hc ho,
    fun _ => rfl⟩

/-- A logarithmic cut-off changes little against the radius. -/
theorem mul_abs_sub_le {η : ℝ} {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hη : 0 ≤ η)
    (hd : ∀ s, 0 ≤ s → -η ≤ s * deriv χ s ∧ s * deriv χ s ≤ 0) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) : a * |χ b - χ a| ≤ η * (b - a) := by
  rcases ha.eq_or_lt with rfl | ha'
  · simpa using mul_nonneg hη hab
  have h := (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le (f := χ) (C := η / a)
    (fun x _ => (hχ.differentiable (by simp)).differentiableAt) (fun x hx => ?_)
    (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
  · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ b - a)] at h
    calc a * |χ b - χ a| ≤ a * (η / a * (b - a)) := mul_le_mul_of_nonneg_left h ha
      _ = η * (b - a) := by field_simp
  · obtain ⟨h1, h2⟩ := hd x (ha.trans hx.1)
    have hx0 : 0 < x := ha'.trans_le hx.1
    rw [Real.norm_eq_abs, le_div_iff₀ ha']
    calc |deriv χ x| * a ≤ |deriv χ x| * x := mul_le_mul_of_nonneg_left hx.1 (abs_nonneg _)
      _ = |x * deriv χ x| := by rw [abs_mul, abs_of_pos hx0, mul_comm]
      _ ≤ η := abs_le.2 ⟨h1, h2.trans hη⟩

/-- A small map blended with a logarithmic cut-off stays small. -/
theorem norm_blend_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {η σ L : ℝ}
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hη : 0 ≤ η) (hL : 0 ≤ L)
    (hd : ∀ s, 0 ≤ s → -η ≤ s * deriv χ s ∧ s * deriv χ s ≤ 0)
    (h01 : ∀ s, 0 ≤ χ s ∧ χ s ≤ 1) (hout : ∀ s, σ ≤ s → χ s = 0) {e : E → E} (he₀ : e 0 = 0)
    (he : ∀ z z', ‖z‖ ≤ σ → ‖z'‖ ≤ σ → ‖e z - e z'‖ ≤ L * ‖z - z'‖) (z z' : E) :
    ‖χ ‖z‖ • e z - χ ‖z'‖ • e z'‖ ≤ L * (1 + η) * ‖z - z'‖ := by
  wlog hzz : ‖z'‖ ≤ ‖z‖ generalizing z z'
  · rw [norm_sub_rev, norm_sub_rev z]
    exact this z' z (le_of_not_ge hzz)
  have hnn : 0 ≤ L * (1 + η) * ‖z - z'‖ := by positivity
  rcases le_or_gt σ ‖z'‖ with h' | h'
  · simpa [hout _ h', hout _ (h'.trans hzz)] using hnn
  have h1 : ‖χ ‖z‖ • (e z - e z')‖ ≤ L * ‖z - z'‖ := by
    rcases le_or_gt σ ‖z‖ with h | h
    · simpa [hout _ h] using mul_nonneg hL (norm_nonneg (z - z'))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (h01 _).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h01 _).2).trans (he z z' h.le h'.le)
  have h2 : ‖(χ ‖z‖ - χ ‖z'‖) • e z'‖ ≤ L * η * ‖z - z'‖ := by
    have h := he z' 0 h'.le (by simpa using (norm_nonneg z').trans h'.le)
    rw [he₀, sub_zero, sub_zero] at h
    rw [norm_smul, Real.norm_eq_abs]
    calc |χ ‖z‖ - χ ‖z'‖| * ‖e z'‖ ≤ |χ ‖z‖ - χ ‖z'‖| * (L * ‖z'‖) :=
          mul_le_mul_of_nonneg_left h (abs_nonneg _)
      _ = L * (‖z'‖ * |χ ‖z‖ - χ ‖z'‖|) := by ring
      _ ≤ L * (η * (‖z‖ - ‖z'‖)) :=
          mul_le_mul_of_nonneg_left (mul_abs_sub_le hχ hη hd (norm_nonneg _) hzz) hL
      _ ≤ L * η * ‖z - z'‖ := by
          rw [mul_assoc]
          gcongr
          exact norm_sub_norm_le z z'
  calc ‖χ ‖z‖ • e z - χ ‖z'‖ • e z'‖
      = ‖χ ‖z‖ • (e z - e z') + (χ ‖z‖ - χ ‖z'‖) • e z'‖ := by
        congr 1
        rw [smul_sub, sub_smul]
        abel
    _ ≤ L * ‖z - z'‖ + L * η * ‖z - z'‖ := (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = L * (1 + η) * ‖z - z'‖ := by ring

/-- The factor `α` of a map `x ↦ α x + β x̄` of the plane. -/
def confPart (A : ℂ →L[ℝ] ℂ) : ℂ := (A 1 - Complex.I * A Complex.I) / 2

/-- The factor `β` of a map `x ↦ α x + β x̄` of the plane. -/
def antiPart (A : ℂ →L[ℝ] ℂ) : ℂ := (A 1 + Complex.I * A Complex.I) / 2

theorem apply_eq_confPart_add (A : ℂ →L[ℝ] ℂ) (x : ℂ) :
    A x = confPart A * x + antiPart A * conj x := by
  have h : A x = x.re • A 1 + x.im • A Complex.I := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  rw [h, confPart, antiPart]
  apply Complex.ext <;> simp <;> ring

/-- The derivative across the line. -/
def crossDeriv (a : ℂ × ℝ → ℂ) (q : ℂ × ℝ) : ℂ →L[ℝ] ℂ :=
  (fderiv ℝ a q).comp (ContinuousLinearMap.inl ℝ ℂ ℝ)

/-- A tube round the heights `[-T, T]` in an open set containing them. -/
theorem exists_tube {V : Set (ℂ × ℝ)} (hV : IsOpen V) {T : ℝ}
    (h : ∀ t ∈ Icc (-T) T, ((0 : ℂ), t) ∈ V) :
    ∃ s > 0, ∀ q : ℂ × ℝ, ‖q.1‖ ≤ s → q.2 ∈ Icc (-T) T → q ∈ V := by
  obtain ⟨u, v, huo, -, h0u, hv, huv⟩ := generalized_tube_lemma (isCompact_singleton (x := (0 : ℂ)))
    (isCompact_Icc (a := -T) (b := T)) hV (by rintro ⟨z, t⟩ ⟨rfl, ht⟩; exact h t ht)
  obtain ⟨ε, hε, hεu⟩ := Metric.isOpen_iff.1 huo 0 (h0u rfl)
  exact ⟨ε / 2, half_pos hε, fun q hq ht =>
    huv ⟨hεu (mem_ball_zero_iff.2 (hq.trans_lt (half_lt_self hε))), hv ht⟩⟩

variable {T r : ℝ} {V : Set (ℂ × ℝ)}

/-- The support of the homeomorphisms. -/
theorem isCompact_support (r T : ℝ) :
    IsCompact (closedBall (0 : ℂ) r ×ˢ Icc (-T) T) :=
  (isCompact_closedBall 0 r).prod isCompact_Icc

theorem notMem_support_cases {q : ℂ × ℝ} (h : q ∉ closedBall (0 : ℂ) r ×ˢ Icc (-T) T) :
    r ≤ ‖q.1‖ ∨ T ≤ |q.2| := by
  rw [mem_prod, not_and_or, mem_closedBall_zero_iff, not_le, mem_Icc, ← abs_le, not_le] at h
  exact h.imp le_of_lt le_of_lt

/-- **The part across the line.**  A map of the discs which fixes their centres, with logarithm
`ℓ` of its conformal factor, is near the line a homeomorphism supported in the tube. -/
theorem exists_homeomorph_eq_fibre {a : ℂ × ℝ → ℂ} (hV : IsOpen V) (hl : ∀ t, ((0 : ℂ), t) ∈ V)
    (ha : ContDiffOn ℝ 1 a V) (h0 : ∀ t, a (0, t) = 0)
    (hout : ∀ q, T ≤ |q.2| → a q = q.1)
    (hpos : ∀ t, ‖antiPart (crossDeriv a (0, t))‖ < ‖confPart (crossDeriv a (0, t))‖)
    {ℓ : ℝ → ℂ} (hℓc : Continuous ℓ) (hℓ : ∀ t, Complex.exp (ℓ t) = confPart (crossDeriv a (0, t)))
    (hℓ0 : ∀ t, T ≤ |t| → ℓ t = 0) (hr : 0 < r) :
    ∃ Φ : (ℂ × ℝ) ≃ₜ (ℂ × ℝ), (∀ q, r ≤ ‖q.1‖ ∨ T ≤ |q.2| → Φ q = q) ∧
      ∃ ρ > 0, ∀ q, ‖q.1‖ < ρ → Φ q = (a q, q.2) := by
  -- the part which is a contraction off the identity
  let e : ℂ × ℝ → ℂ := fun q => a q * Complex.exp (-ℓ q.2) - q.1
  let B : ℂ × ℝ → ℝ := fun q =>
    ‖Complex.exp (-ℓ q.2) • crossDeriv a q - ContinuousLinearMap.id ℝ ℂ‖
  have hDc : ContinuousOn (crossDeriv a) V :=
    (ha.continuousOn_fderiv_of_isOpen hV le_rfl).clm_comp continuousOn_const
  have hBc : ContinuousOn B V :=
    ((((Complex.continuous_exp.comp (hℓc.comp continuous_snd).neg).continuousOn).smul hDc).sub
      continuousOn_const).norm
  have hB0 : ∀ t, B (0, t) < 1 := fun t => by
    have hα : confPart (crossDeriv a (0, t)) ≠ 0 := hℓ t ▸ Complex.exp_ne_zero _
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      fun x => le_of_eq ?_) ((div_lt_one (norm_pos_iff.2 hα)).2 (hpos t))
    rw [show (Complex.exp (-ℓ t) • crossDeriv a (0, t) - ContinuousLinearMap.id ℝ ℂ) x =
      Complex.exp (-ℓ t) * crossDeriv a (0, t) x - x from rfl, Complex.exp_neg, hℓ,
      apply_eq_confPart_add, mul_add, inv_mul_cancel_left₀ hα, add_sub_cancel_left, norm_mul,
      norm_mul, norm_inv, Complex.norm_conj]
    ring
  obtain ⟨L, hL0, hL1, hL⟩ : ∃ L : ℝ, 0 ≤ L ∧ L < 1 ∧ ∀ t ∈ Icc (-T) T, B (0, t) < L := by
    rcases (Icc (-T) T).eq_empty_or_nonempty with h | h
    · exact ⟨0, le_rfl, one_pos, by simp [h]⟩
    obtain ⟨t₀, -, hmax⟩ := isCompact_Icc.exists_isMaxOn h
      (hBc.comp (continuous_const.prodMk continuous_id).continuousOn fun t _ => hl t)
    exact ⟨(1 + B (0, t₀)) / 2, by positivity, by linarith [hB0 t₀], fun t ht => by
      have := hmax ht
      simp only [mem_ofPred_eq, Function.comp_apply, id_eq] at this
      linarith [hB0 t₀]⟩
  obtain ⟨s, hs, hsV⟩ := exists_tube (hBc.isOpen_inter_preimage hV isOpen_Iio)
    (fun t ht => ⟨hl t, hL t ht⟩ : ∀ t ∈ Icc (-T) T, ((0 : ℂ), t) ∈ V ∩ B ⁻¹' Iio L)
  have hezero : ∀ t, e (0, t) = 0 := fun t => by simp [e, h0]
  have heout : ∀ q, T ≤ |q.2| → e q = 0 := fun q hq => by simp [e, hout q hq, hℓ0 _ hq]
  have hlip : ∀ (t : ℝ) (z z' : ℂ), ‖z‖ ≤ s → ‖z'‖ ≤ s →
      ‖e (z, t) - e (z', t)‖ ≤ L * ‖z - z'‖ := fun t z z' hz hz' => by
    rcases le_or_gt T |t| with ht | ht
    · rw [heout (z, t) ht, heout (z', t) ht, sub_self, norm_zero]
      exact mul_nonneg hL0 (norm_nonneg _)
    have ht' : t ∈ Icc (-T) T := ⟨by linarith [abs_lt.1 ht], by linarith [abs_lt.1 ht]⟩
    refine (convex_closedBall (0 : ℂ) s).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun z : ℂ => e (z, t))
      (f' := fun x => Complex.exp (-ℓ t) • crossDeriv a (x, t) - ContinuousLinearMap.id ℝ ℂ)
      (fun x hx => ?_) (fun x hx => (hsV (x, t) (mem_closedBall_zero_iff.1 hx) ht').2.le)
      (mem_closedBall_zero_iff.2 hz') (mem_closedBall_zero_iff.2 hz)
    have h1 : HasFDerivAt a (fderiv ℝ a (x, t)) (x, t) :=
      ((ha.contDiffAt (hV.mem_nhds (hsV (x, t) (mem_closedBall_zero_iff.1 hx) ht').1))
        |>.differentiableAt one_ne_zero).hasFDerivAt
    have h2 : HasFDerivAt (fun z : ℂ => a (z, t)) (crossDeriv a (x, t)) x :=
      h1.comp x (hasFDerivAt_prodMk_left x t)
    have h3 := (h2.mul_const' (Complex.exp (-ℓ t))).sub (hasFDerivAt_id x)
    exact h3.hasFDerivWithinAt.congr_fderiv (by ext; simp)
  have hec : ContinuousOn e {q | ‖q.1‖ < s} := by
    intro q hq
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hqV : q ∈ V
    · exact ((ha.continuousOn.continuousAt (hV.mem_nhds hqV)).mul
        (Complex.continuous_exp.comp (hℓc.comp continuous_snd).neg).continuousAt).sub
          continuous_fst.continuousAt
    · have hT : T < |q.2| := lt_of_not_ge fun h => hqV (hsV q hq.le (abs_le.1 h)).1
      refine continuousAt_const.congr (f := fun _ => (0 : ℂ)) ?_
      filter_upwards [(continuous_abs.comp continuous_snd).continuousAt.eventually
        (eventually_gt_nhds hT)] with p hp
      exact (heout p (le_of_lt hp)).symm
  -- the exponential
  obtain ⟨D, hD⟩ : ∃ D, ∀ t, |(ℓ t).re| ≤ D := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn
      (Complex.continuous_re.comp hℓc).continuousOn
    refine ⟨max C 0, fun t => ?_⟩
    rcases le_or_gt T |t| with ht | ht
    · simp [hℓ0 t ht]
    · exact ((hC t ⟨by linarith [abs_lt.1 ht], by linarith [abs_lt.1 ht]⟩).trans (le_max_left _ _))
  have hDn : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  obtain ⟨ε₂, χ₂, hε₂, hεr, hχ₂, h01₂, hin₂, hout₂, hd₂⟩ :=
    exists_logCutoff (η := 1 / (D + 1)) (σ := r) (by positivity) hr
  obtain ⟨η, hη, hηL⟩ : ∃ η : ℝ, 0 < η ∧ L * (1 + η) < 1 :=
    ⟨(1 - L) / 2, by linarith, by nlinarith⟩
  obtain ⟨ε₁, χ₁, hε₁, hεσ, hχ₁, h01₁, hin₁, hout₁, hd₁⟩ :=
    exists_logCutoff (η := η) (σ := min (s / 2) r) hη (lt_min (half_pos hs) hr)
  let near : ℂ × ℝ → ℂ × ℝ := fun q => (q.1 + χ₁ ‖q.1‖ • e q, q.2)
  have hnc : Continuous near := by
    refine (continuous_fst.add (continuous_iff_continuousAt.2 fun q => ?_)).prodMk continuous_snd
    rcases lt_or_ge ‖q.1‖ s with hq | hq
    · exact ((hχ₁.continuous.comp continuous_fst.norm).continuousAt).smul
        (hec.continuousAt ((isOpen_lt continuous_fst.norm continuous_const).mem_nhds hq))
    · refine continuousAt_const.congr (f := fun _ => (0 : ℂ)) ?_
      filter_upwards [continuous_fst.norm.continuousAt.eventually
        (eventually_gt_nhds (show s / 2 < ‖q.1‖ by linarith))] with p hp
      rw [hout₁ _ ((min_le_left _ _).trans hp.le), zero_smul]
  have hni : Function.Injective near := by
    rintro ⟨z, t⟩ ⟨z', t'⟩ h
    obtain ⟨h1, rfl⟩ := Prod.ext_iff.1 h
    have hb := norm_blend_sub_le hχ₁ hη.le hL0 hd₁ h01₁ hout₁ (e := fun z => e (z, t)) (hezero t)
      (fun x y hx hy => hlip t x y (hx.trans ((min_le_left _ _).trans (by linarith)))
        (hy.trans ((min_le_left _ _).trans (by linarith)))) z z'
    have hz : z - z' = -(χ₁ ‖z‖ • e (z, t) - χ₁ ‖z'‖ • e (z', t)) := by
      simp only [near] at h1
      linear_combination (norm := module) h1
    rw [← norm_neg (χ₁ ‖z‖ • e (z, t) - _), ← hz] at hb
    have : ‖z - z'‖ = 0 := by nlinarith [norm_nonneg (z - z')]
    rw [sub_eq_zero.1 (norm_eq_zero.1 this)]
  let grow : ℂ × ℝ → ℂ × ℝ := fun q => (q.1 * Complex.exp (χ₂ ‖q.1‖ • ℓ q.2), q.2)
  have hgc : Continuous grow := by
    have := hχ₂.continuous
    fun_prop
  have hgi : Function.Injective grow := by
    rintro ⟨z, t⟩ ⟨z', t'⟩ h
    obtain ⟨h1, rfl⟩ := Prod.ext_iff.1 h
    have hnorm : ∀ x : ℂ, ‖x * Complex.exp (χ₂ ‖x‖ • ℓ t)‖ =
        ‖x‖ * Real.exp (χ₂ ‖x‖ * (ℓ t).re) := fun x => by
      rw [norm_mul, Complex.norm_exp, Complex.smul_re, smul_eq_mul]
    have hmono : StrictMonoOn (fun u => u * Real.exp (χ₂ u * (ℓ t).re)) (Ici 0) := by
      have hd : Differentiable ℝ χ₂ := hχ₂.differentiable (by simp)
      refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by have := hχ₂.continuous; fun_prop)
        fun u hu => ?_
      rw [interior_Ici] at hu
      rw [(((hasDerivAt_id' u).fun_mul ((hd u).hasDerivAt.mul_const (ℓ t).re).exp)).deriv]
      obtain ⟨h1, h2⟩ := hd₂ u hu.le
      have hb : |u * deriv χ₂ u * (ℓ t).re| ≤ 1 / (D + 1) * D := by
        rw [abs_mul]
        exact mul_le_mul (abs_le.2 ⟨h1, h2.trans (by positivity)⟩) (hD t) (abs_nonneg _)
          (by positivity)
      have hlt : 1 / (D + 1) * D < 1 := by
        rw [one_div, inv_mul_lt_iff₀ (by linarith)]
        linarith
      have hk : 0 < 1 + u * deriv χ₂ u * (ℓ t).re := by linarith [(abs_le.1 hb).1]
      have := mul_pos (Real.exp_pos (χ₂ u * (ℓ t).re)) hk
      simp only [one_mul]
      linarith
    have hn := congrArg norm h1
    simp only [grow, hnorm] at hn
    have hn' : ‖z‖ = ‖z'‖ := hmono.injOn (norm_nonneg z) (norm_nonneg z') hn
    simp only [grow, hn'] at h1
    exact Prod.ext (mul_right_cancel₀ (Complex.exp_ne_zero _) h1) rfl
  have hsupp : ∀ q, r ≤ ‖q.1‖ ∨ T ≤ |q.2| → grow (near q) = q := fun q hq => by
    have h1 : χ₁ ‖q.1‖ • e q = 0 := by
      rcases hq with h | h
      · rw [hout₁ _ ((min_le_right _ _).trans h), zero_smul]
      · rw [heout q h, smul_zero]
    have h2 : χ₂ ‖q.1‖ • ℓ q.2 = 0 := by
      rcases hq with h | h
      · rw [hout₂ _ h, zero_smul]
      · rw [hℓ0 _ h, smul_zero]
    have e : near q = q := by simp only [near, h1, add_zero]
    simp only [e, grow, h2, Complex.exp_zero, mul_one]
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_of_injective (hgc.comp hnc) (hgi.comp hni)
    (isCompact_support r T) fun q hq => hsupp q (notMem_support_cases hq)
  refine ⟨Φ, fun q hq => (hΦ q).trans (hsupp q hq), min ε₁ (ε₂ / 2), lt_min hε₁ (half_pos hε₂),
    fun q hq => (hΦ q).trans ?_⟩
  have hq1 : ‖q.1‖ ≤ ε₁ := (hq.trans_le (min_le_left _ _)).le
  have hqs : ‖q.1‖ ≤ s := hq1.trans (hεσ.le.trans ((min_le_left _ _).trans (by linarith)))
  have he : ‖e q‖ ≤ ‖q.1‖ := by
    have := hlip q.2 q.1 0 hqs (by simpa using hs.le)
    rw [hezero, sub_zero, sub_zero] at this
    exact this.trans (mul_le_of_le_one_left (norm_nonneg _) hL1.le)
  have hsum : ‖q.1 + e q‖ ≤ ε₂ := (norm_add_le _ _).trans
    (by linarith [hq.trans_le (min_le_right ε₁ (ε₂ / 2))])
  simp only [Function.comp_apply, grow, near, hin₁ _ hq1, one_smul, hin₂ _ hsum]
  simp [e, mul_assoc, ← Complex.exp_add]

/-- The derivative across the line of a map which kills the line is the derivative at a vector
off it. -/
theorem fderiv_eq_crossDeriv {a : ℂ × ℝ → ℂ} {t : ℝ} (ha : DifferentiableAt ℝ a (0, t))
    (h0 : ∀ u, a (0, u) = 0) (q : ℂ × ℝ) :
    fderiv ℝ a (0, t) q = crossDeriv a (0, t) q.1 := by
  have h : fderiv ℝ a (0, t) (0, 1) = 0 := by
    have h1 := ha.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t (0 : ℂ)).prodMk (hasDerivAt_id t))
    have h2 : (a ∘ Prod.mk (0 : ℂ)) = fun _ => 0 := funext h0
    rw [h2] at h1
    exact h1.unique (hasDerivAt_const t 0)
  conv_lhs => rw [show q = (q.1, (0 : ℝ)) + q.2 • ((0 : ℂ), (1 : ℝ)) by simp]
  rw [map_add, map_smul, h, smul_zero, add_zero]
  rfl

/-- **A germ along the line which turns nowhere.**  A map near the line which keeps it, is the
identity at the heights beyond `T`, moves the heights regularly and has across the line a positive
derivative whose conformal factor has a logarithm vanishing beyond `T` is near the line a
homeomorphism supported in the tube of radius `r` between the heights `-T` and `T`. -/
theorem exists_homeomorph_eq_germ {v : ℂ × ℝ → ℂ × ℝ} (hV : IsOpen V)
    (hl : ∀ t, ((0 : ℂ), t) ∈ V) (hv : ContDiffOn ℝ 1 v V) (h0 : ∀ t, (v (0, t)).1 = 0)
    (hout : ∀ q ∈ V, T ≤ |q.2| → v q = q)
    (hup : ∀ t, fderiv ℝ (fun q => (v q).2) (0, t) (0, 1) ≠ 0)
    (hpos : ∀ t, ‖antiPart (crossDeriv (fun q => (v q).1) (0, t))‖ <
      ‖confPart (crossDeriv (fun q => (v q).1) (0, t))‖)
    {ℓ : ℝ → ℂ} (hℓc : Continuous ℓ)
    (hℓ : ∀ t, Complex.exp (ℓ t) = confPart (crossDeriv (fun q => (v q).1) (0, t)))
    (hℓ0 : ∀ t, T ≤ |t| → ℓ t = 0) (hr : 0 < r) :
    ∃ Φ : (ℂ × ℝ) ≃ₜ (ℂ × ℝ), (∀ q, r ≤ ‖q.1‖ ∨ T ≤ |q.2| → Φ q = q) ∧
      ∃ ρ > 0, ∀ q ∈ V, ‖q.1‖ < ρ → Φ q = v q := by
  classical
  -- the map is extended by the identity at the heights beyond `T`
  set V' : Set (ℂ × ℝ) := V ∪ {q | T < |q.2|} with hV'
  have hoT : IsOpen {q : ℂ × ℝ | T < |q.2|} :=
    isOpen_lt continuous_const (continuous_abs.comp continuous_snd)
  have hV'o : IsOpen V' := hV.union hoT
  let w : ℂ × ℝ → ℂ × ℝ := fun q => if T ≤ |q.2| then q else v q
  have hwV : EqOn w v V := fun q hq => by
    simp only [w]
    split_ifs with h
    · exact (hout q hq h).symm
    · rfl
  have hwT : ∀ q, T ≤ |q.2| → w q = q := fun q h => if_pos h
  have hwc : ContDiffOn ℝ 1 w V' := by
    refine (hv.congr hwV).union_of_isOpen (contDiffOn_id.congr fun q hq => ?_) hV hoT
    exact hwT q (le_of_lt hq)
  have hev : ∀ t, w =ᶠ[𝓝 ((0 : ℂ), t)] v := fun t => hwV.eventuallyEq_of_mem (hV.mem_nhds (hl t))
  have hD1 : ∀ t, crossDeriv (fun q => (w q).1) (0, t) = crossDeriv (fun q => (v q).1) (0, t) :=
    fun t => congrArg (ContinuousLinearMap.comp · _)
      (show (fun q => (w q).1) =ᶠ[_] fun q => (v q).1 from (hev t).fun_comp Prod.fst).fderiv_eq
  have hD2 : ∀ t, fderiv ℝ (fun q => (w q).2) (0, t) = fderiv ℝ (fun q => (v q).2) (0, t) :=
    fun t => (show (fun q => (w q).2) =ᶠ[_] fun q => (v q).2 from
      (hev t).fun_comp Prod.snd).fderiv_eq
  -- the heights
  let b : ℂ × ℝ → ℝ := fun q => (w q).2
  have hbc : ContDiffOn ℝ 1 b V' := contDiff_snd.comp_contDiffOn hwc
  let P : ℂ × ℝ → ℝ := fun q => fderiv ℝ b q (0, 1)
  have hPc : ContinuousOn P V' :=
    (hbc.continuousOn_fderiv_of_isOpen hV'o le_rfl).clm_apply continuousOn_const
  have hPT : ∀ q : ℂ × ℝ, T < |q.2| → P q = 1 := fun q hq => by
    have e : b =ᶠ[𝓝 q] Prod.snd := by
      filter_upwards [hoT.mem_nhds hq] with p hp
      exact congrArg Prod.snd (hwT p (le_of_lt hp))
    simp [P, e.fderiv_eq, fderiv_snd]
  have hP0 : ∀ t, 0 < P (0, t) := by
    have hc : Continuous fun t => P (0, t) := hPc.comp_continuous (by fun_prop)
      fun t => Or.inl (hl t)
    have hne : ∀ t, P (0, t) ≠ 0 := fun t => by
      show fderiv ℝ b (0, t) (0, 1) ≠ 0
      rw [hD2 t]
      exact hup t
    intro t
    by_contra h
    have h1 : P (0, |T| + 1) = 1 :=
      hPT _ (by show T < |(|T| + 1)|; rw [abs_of_nonneg (by positivity)]; linarith [le_abs_self T])
    obtain ⟨u, hu⟩ := intermediate_value_univ t (|T| + 1) hc
      (⟨not_lt.1 h, by simp [h1]⟩ : (0 : ℝ) ∈ Icc (P (0, t)) (P (0, |T| + 1)))
    exact hne u hu
  obtain ⟨s, hs, hsV⟩ := exists_tube (hPc.isOpen_inter_preimage hV'o isOpen_Ioi)
    (fun t _ => ⟨Or.inl (hl t), hP0 t⟩ : ∀ t ∈ Icc (-T) T, ((0 : ℂ), t) ∈ V' ∩ P ⁻¹' Ioi 0)
  have hmem : ∀ q : ℂ × ℝ, ‖q.1‖ ≤ s → q ∈ V' ∧ 0 < P q := fun q hq => by
    rcases lt_or_ge T |q.2| with h | h
    · exact ⟨Or.inr h, by rw [hPT q h]; norm_num⟩
    · exact hsV q hq (abs_le.1 h)
  have hbm : ∀ z : ℂ, ‖z‖ ≤ s → StrictMono fun t => b (z, t) := fun z hz => by
    refine strictMono_of_deriv_pos fun t => ?_
    have h1 : HasDerivAt (fun t => b (z, t)) (P (z, t)) t :=
      ((hbc.contDiffAt (hV'o.mem_nhds (hmem (z, t) hz).1)).differentiableAt one_ne_zero).hasFDerivAt
        |>.comp_hasDerivAt t ((hasDerivAt_const t z).prodMk (hasDerivAt_id t))
    rw [h1.deriv]
    exact (hmem (z, t) hz).2
  obtain ⟨r₁, hr₁, hr₁s, hr₁r⟩ : ∃ r₁ > 0, r₁ < s ∧ r₁ ≤ r :=
    ⟨min (s / 2) r, lt_min (half_pos hs) hr, (min_le_left _ _).trans_lt (half_lt_self hs),
      min_le_right _ _⟩
  let χ : ℝ → ℝ := fun u => max 0 (min 1 (2 - 2 * u / r₁))
  have hχ0 : ∀ u, r₁ ≤ u → χ u = 0 := fun u hu => max_eq_left ((min_le_right _ _).trans (by
    rw [sub_nonpos, le_div_iff₀ hr₁]; linarith))
  have hχ1 : ∀ u, u ≤ r₁ / 2 → χ u = 1 := fun u hu => by
    have : 1 ≤ 2 - 2 * u / r₁ := by
      rw [le_sub_comm, div_le_iff₀ hr₁]; linarith
    simp only [χ, min_eq_left this, zero_le_one, max_eq_right]
  have hχ01 : ∀ u, 0 ≤ χ u ∧ χ u ≤ 1 := fun u =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let lift : ℂ × ℝ → ℂ × ℝ := fun q => (q.1, q.2 + χ ‖q.1‖ * (b q - q.2))
  have hlc : Continuous lift := by
    refine continuous_fst.prodMk (continuous_snd.add (continuous_iff_continuousAt.2 fun q => ?_))
    rcases lt_or_ge ‖q.1‖ s with hq | hq
    · exact ((by fun_prop : Continuous χ).comp continuous_fst.norm).continuousAt.mul
        ((hbc.continuousOn.continuousAt (hV'o.mem_nhds (hmem q hq.le).1)).sub
          continuous_snd.continuousAt)
    · refine continuousAt_const.congr (f := fun _ => (0 : ℝ)) ?_
      filter_upwards [continuous_fst.norm.continuousAt.eventually
        (eventually_gt_nhds (show r₁ < ‖q.1‖ by linarith))] with p hp
      rw [hχ0 _ hp.le, zero_mul]
  have hli : Function.Injective lift := by
    rintro ⟨z, t⟩ ⟨z', t'⟩ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    simp only [lift] at h1 h2
    subst h1
    refine Prod.ext rfl ((StrictMono.injective (f := fun x => x + χ ‖z‖ * (b (z, x) - x))
      fun x y hxy => ?_) h2)
    show x + χ ‖z‖ * (b (z, x) - x) < y + χ ‖z‖ * (b (z, y) - y)
    rcases le_or_gt r₁ ‖z‖ with h | h
    · rw [hχ0 _ h]; linarith
    have : b (z, x) < b (z, y) := hbm z (h.trans hr₁s).le hxy
    obtain ⟨h1, h1'⟩ := hχ01 ‖z‖
    rcases h1.eq_or_lt with h1 | h1
    · rw [← h1]; linarith
    · nlinarith [mul_pos h1 (sub_pos.2 this), mul_nonneg (sub_nonneg.2 h1') (sub_nonneg.2 hxy.le)]
  have hlfix : ∀ q, r ≤ ‖q.1‖ ∨ T ≤ |q.2| → lift q = q := fun q hq => by
    rcases hq with h | h
    · simp [lift, hχ0 _ (hr₁r.trans h)]
    · simp [lift, b, hwT q h]
  obtain ⟨Ψ, hΨ⟩ := exists_homeomorph_of_injective hlc hli (isCompact_support r T)
    fun q hq => hlfix q (notMem_support_cases hq)
  have hΨ1 : ∀ p, (Ψ.symm p).1 = p.1 := fun p => by
    conv_rhs => rw [← Ψ.apply_symm_apply p, hΨ]
  have hΨT : ∀ q : ℂ × ℝ, T ≤ |q.2| → Ψ.symm q = q := fun q h => by
    conv_lhs => rw [← hlfix q (Or.inr h), ← hΨ]
    exact Ψ.symm_apply_apply q
  -- the inverse is differentiable near the line
  set W : Set (ℂ × ℝ) := {q | ‖q.1‖ < r₁ / 2} with hW
  have hWo : IsOpen W := isOpen_lt continuous_fst.norm continuous_const
  have hWs : ∀ q ∈ W, ‖q.1‖ ≤ s := fun q hq => le_of_lt <| lt_of_lt_of_le hq (by linarith)
  have hlift : ∀ q ∈ W, Ψ q = (q.1, b q) := fun q hq => by
    rw [hΨ]
    simp only [lift, hχ1 _ (le_of_lt hq), one_mul, add_sub_cancel]
  have hΨsymm : ∀ p ∈ W, ContDiffAt ℝ 1 Ψ.symm p := by
    intro p hp
    have hq : Ψ.symm p ∈ W := by rw [hW, mem_ofPred_eq, hΨ1]; exact hp
    obtain ⟨hqV, hqP⟩ := hmem _ (hWs _ hq)
    have hb := hbc.contDiffAt (hV'o.mem_nhds hqV)
    let D : ℂ × ℝ →L[ℝ] ℂ × ℝ :=
      (ContinuousLinearMap.fst ℝ ℂ ℝ).prod (fderiv ℝ b (Ψ.symm p))
    have hDi : Function.Injective D.toLinearMap := by
      refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
      obtain ⟨hx1, hx2⟩ := Prod.ext_iff.1 hx
      have hx' : x = x.2 • ((0 : ℂ), (1 : ℝ)) := Prod.ext (by simpa [D] using hx1) (by simp)
      have : x.2 * P (Ψ.symm p) = 0 := by
        have h := hx2
        simp only [D, ContinuousLinearMap.coe_coe, ContinuousLinearMap.prod_apply] at h
        rwa [hx', map_smul, smul_eq_mul] at h
      rw [hx', (mul_eq_zero.1 this).resolve_right hqP.ne', zero_smul]
    have he : (fun q => (q.1, b q)) =ᶠ[𝓝 (Ψ.symm p)] Ψ := by
      filter_upwards [hWo.mem_nhds hq] with q hq
      exact (hlift q hq).symm
    exact Ψ.toOpenPartialHomeomorph.contDiffAt_symm (mem_univ p)
      (f₀' := (LinearEquiv.ofInjectiveEndo D.toLinearMap hDi).toContinuousLinearEquiv)
      (((hasFDerivAt_fst).prodMk
        (hb.differentiableAt one_ne_zero).hasFDerivAt).congr_of_eventuallyEq he.symm)
      ((contDiffAt_fst.prodMk hb).congr_of_eventuallyEq he.symm)
  -- the part across the line, at the new heights
  let a : ℂ × ℝ → ℂ := fun p => (w (Ψ.symm p)).1
  have hac : ContDiffOn ℝ 1 a (W ∪ {q | T < |q.2|}) := by
    refine ContDiffOn.union_of_isOpen (fun p hp => ?_)
      (contDiff_fst.contDiffOn.congr fun p hp => ?_) hWo hoT
    · exact (contDiffAt_fst.comp p (((hwc.contDiffAt (hV'o.mem_nhds
        (hmem _ (by rw [hΨ1]; exact hWs p hp)).1))).comp p (hΨsymm p hp))).contDiffWithinAt
    · simp [a, hΨT p (le_of_lt hp), hwT p (le_of_lt hp)]
  have ha0 : ∀ t, a (0, t) = 0 := fun t => by
    have h : Ψ.symm (0, t) = (0, (Ψ.symm (0, t)).2) := Prod.ext (hΨ1 _) rfl
    show (w _).1 = 0
    rw [h, hwV (hl _)]
    exact h0 _
  have hlW : ∀ t, ((0 : ℂ), t) ∈ W := fun t => by simp [hW, hr₁]
  have hcross : ∀ t, crossDeriv a (0, t) =
      crossDeriv (fun q => (v q).1) (0, (Ψ.symm (0, t)).2) := fun t => by
    set u := (Ψ.symm (0, t)).2
    have hu : Ψ.symm (0, t) = (0, u) := Prod.ext (hΨ1 _) rfl
    have hbu : b (0, u) = t := by
      have := congrArg Prod.snd (hlift (0, u) (hlW u))
      rwa [← hu, Ψ.apply_symm_apply, eq_comm, hu] at this
    have hb := (hbc.contDiffAt (hV'o.mem_nhds (Or.inl (hl u)))).differentiableAt one_ne_zero
    have hda : DifferentiableAt ℝ a (0, b (0, u)) :=
      (hac.contDiffAt ((hWo.union hoT).mem_nhds (Or.inl (hlW _)))).differentiableAt one_ne_zero
    have h1 : HasFDerivAt (fun q => (w q).1)
        ((fderiv ℝ a (0, b (0, u))).comp
          ((ContinuousLinearMap.fst ℝ ℂ ℝ).prod (fderiv ℝ b (0, u)))) (0, u) := by
      refine (HasFDerivAt.comp (g := a) ((0 : ℂ), u) hda.hasFDerivAt
        (hasFDerivAt_fst.prodMk hb.hasFDerivAt)).congr_of_eventuallyEq ?_
      filter_upwards [hWo.mem_nhds (hlW u)] with q hq
      simp only [Function.comp_apply, a, ← hlift q hq, Ψ.symm_apply_apply]
    rw [← hD1, ← hbu]
    refine ContinuousLinearMap.ext fun x => ?_
    show crossDeriv a (0, b (0, u)) x = fderiv ℝ (fun q => (w q).1) (0, u) (x, 0)
    rw [h1.fderiv, ContinuousLinearMap.comp_apply, fderiv_eq_crossDeriv hda ha0]
    rfl
  obtain ⟨Φ, hΦ, ρ, hρ, hΦρ⟩ := exists_homeomorph_eq_fibre (hWo.union hoT)
    (fun t => Or.inl (hlW t)) hac ha0
    (fun q hq => by simp [a, hΨT q hq, hwT q hq]) (fun t => by rw [hcross]; exact hpos _)
    (hℓc.comp (continuous_snd.comp (Ψ.symm.continuous.comp (by fun_prop : Continuous
      fun t : ℝ => ((0 : ℂ), t))))) (fun t => by rw [hcross]; exact hℓ _)
    (fun t ht => by simp [hΨT (0, t) ht, hℓ0 t ht]) hr
  refine ⟨Ψ.trans Φ, fun q hq => ?_, min ρ (r₁ / 2), lt_min hρ (half_pos hr₁), fun q hqV hq => ?_⟩
  · rw [Homeomorph.trans_apply, hΨ, hlfix q hq]
    exact hΦ q hq
  · have hqW : q ∈ W := hq.trans_le (min_le_right _ _)
    rw [Homeomorph.trans_apply, hlift q hqW,
      hΦρ (q.1, b q) (hq.trans_le (min_le_left _ _))]
    show ((w (Ψ.symm (q.1, b q))).1, b q) = v q
    rw [← hlift q hqW, Ψ.symm_apply_apply, ← hwV hqV]

end FiniteTypeFoundations.LineGerms

end
