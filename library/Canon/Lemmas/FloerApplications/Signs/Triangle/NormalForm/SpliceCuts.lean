/-
Moving and cutting off sections, and how the normal forms see it.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Setting
import Canon.Lemmas.FloerAnalysis.TRI.GlueSections
import Canon.Lemmas.FloerAnalysis.TRI.VertexGlued

/-!
# Cut-offs of the time between the strip and the strip without the origin

A strip is joined to the strip without the origin at one of its two ends: it is moved to the time
`2 σ T` and the cut-offs of a long neck are read in the time `σ t`.  A shift of sections has the
values of the moved section at every point, almost commutes with operators whose
fields agree where it is seen, with an error of the slope, and is small on right-hand sides
that are small where it is seen.

## Main definitions

* `FarFloer.Signs.IsLeadMap`: an operator between the Banach spaces that has the formula of a
  lead field and a field of order zero; `FarFloer.Signs.IsModelMap`: that of a normal form.
* `FarFloer.Signs.sideCut`, `FarFloer.Signs.sidePart`: the cut-offs.

## Main results

* `FarFloer.Signs.rep_shiftSections`: the values of a moved section.
* `FarFloer.Signs.norm_shift_comm_le`: the commutation.
* `FarFloer.Signs.norm_shiftValue_le_of_eq`: shifts see the tail alone.
-/

open MeasureTheory Set Filter Topology
open HeegaardFloer (strip)
open FloerAnalysis FloerAnalysis.Punctured
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {C C' : Finset ℝ} {hC : IsSpaced C}
  {hC' : IsSpaced C'} {χ : ℝ → ℝ} {τ : ℝ}

/-- The formula of the operator with the lead field `A` and the field of order zero `B` on the
strip without the punctures `C`, in the stored jets. -/
def IsLeadMap (A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (L : PuncturedSections d hC p →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C)) : Prop :=
  ∀ η : PuncturedSections d hC p, ⇑(L η) =ᵐ[puncturedMeasure C] fun x =>
    ((η : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (puncturedMeasure C)) x).2.1 +
      A x ((η : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (puncturedMeasure C)) x).2.2 +
      scale C x •
        B x ((η : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (puncturedMeasure C)) x).1

/-- The formula of the normal form with the potential `B`: the lead field is `i`. -/
abbrev IsModelMap (B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (L : PuncturedSections d hC p →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C)) : Prop :=
  IsLeadMap (fun _ => Gauge.mulI d) B L

/-- A point of the strip is off the punctures unless it is one of them. -/
theorem mem_puncturedStrip_iff {x : ℝ × ℝ} :
    x ∈ puncturedStrip C ↔ x ∈ strip ∧ ∀ c ∈ C, x ≠ (0, c) := by
  refine and_congr_right fun hx => forall₂_congr fun c _ => not_congr ?_
  rw [cornerSize_eq_zero_iff (by simpa [Complex.equivRealProdCLM_symm_apply] using hx.1),
    Prod.ext_iff]
  simp [Complex.ext_iff, Complex.equivRealProdCLM_symm_apply]

/-- **The values of a moved section.** -/
theorem rep_shiftSections (h : IsShiftCut C C' χ τ) (ξ : PuncturedSections d hC p) {x : ℝ × ℝ}
    (hx : x ∈ puncturedStrip C') :
    rep (shiftSections (hC' := hC') h ξ) x = χ x.2 • rep ξ (moveTime τ x) := by
  refine eqOn_puncturedStrip_of_ae (rep_shiftSections_ae h ξ) (continuousOn_rep _) ?_ hx
  intro y hy
  obtain ⟨hys, hyc⟩ := mem_puncturedStrip_iff.1 hy
  by_cases hc : ∃ c, c - τ ∈ C ∧ y = (0, c)
  · obtain ⟨c, hcC, rfl⟩ := hc
    have h0 : χ c = 0 := by_contra fun h' => hyc c ((h.mem_iff c h').2 hcC) rfl
    have hev : (fun z : ℝ × ℝ => χ z.2 • rep ξ (moveTime τ z)) =ᶠ[𝓝 (0, c)] fun _ => 0 := by
      filter_upwards [(isOpen_lt (show Continuous fun z : ℝ × ℝ => |z.2 - c| by fun_prop)
        continuous_const).mem_nhds (show |((0, c) : ℝ × ℝ).2 - c| < 1 by simp)] with z hz
      rw [h.eq_near c (Or.inr hcC) z.2 hz, h0, zero_smul]
    exact (continuousAt_const.congr hev.symm).continuousWithinAt
  · have hopen : IsOpen ((fun z : ℝ × ℝ => moveTime τ z) ⁻¹' (↑(C.image fun c => ((0 : ℝ), c)) :
        Set (ℝ × ℝ))ᶜ) :=
      (Finset.finite_toSet _).isClosed.isOpen_compl.preimage (by unfold moveTime; fun_prop)
    have hy' : y ∈ (fun z : ℝ × ℝ => moveTime τ z) ⁻¹' (↑(C.image fun c => ((0 : ℝ), c)) :
        Set (ℝ × ℝ))ᶜ := by
      simp only [mem_preimage, mem_compl_iff, Finset.coe_image, mem_image, not_exists, not_and]
      intro c hcC e
      refine hc ⟨c + τ, by simpa using hcC, ?_⟩
      simp only [moveTime, Prod.ext_iff] at e
      exact Prod.ext e.1.symm (by linarith [e.2])
    refine ((h.isCutoff.contDiff.continuous.comp continuous_snd).continuousWithinAt).smul
      (((continuousOn_rep ξ).comp (s := puncturedStrip C' ∩ (fun z : ℝ × ℝ => moveTime τ z) ⁻¹'
          (↑(C.image fun c => ((0 : ℝ), c)) : Set (ℝ × ℝ))ᶜ) (by unfold moveTime; fun_prop) ?_ y
        ⟨hy, hy'⟩).mono_of_mem_nhdsWithin
        (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hy'))))
    rintro z ⟨hz, hz'⟩
    refine mem_puncturedStrip_iff.2 ⟨⟨(mem_puncturedStrip_iff.1 hz).1.1, mem_univ _⟩,
      fun c hcC e => hz' ?_⟩
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨c, hcC, e.symm⟩)

/-- The jets of a moved section at one point. -/
theorem shiftField_apply (C C' : Finset ℝ) (χ : ℝ → ℝ) (τ : ℝ) (x : ℝ × ℝ)
    (j : (Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) :
    shiftField C C' χ τ x j = (χ x.2 • j.1, χ x.2 • scaleRatio C C' τ x • j.2.1,
      χ x.2 • scaleRatio C C' τ x • j.2.2 + (scale C' x * deriv χ x.2) • j.1) := by
  rw [shiftField, jetPull_apply]
  simp [scaleRatio, mul_smul]

/-- Multiplication by `i` keeps norms. -/
theorem norm_mulI (v : Fin d → ℂ) : ‖Gauge.mulI d v‖ = ‖v‖ := by
  simp [Gauge.mulI, Pi.norm_def]

/-- The slope of a cut-off times the moved values is short. -/
theorem isSubstitution_cutSlope (h : IsShiftCut C C' χ τ) {K : ℝ} (hK : ∀ t, |deriv χ t| ≤ K) :
    IsSubstitution (puncturedMeasure C') (puncturedMeasure C) (shiftRegion χ) (moveTime τ)
      (fun x => (scale C' x * deriv χ x.2) • ContinuousLinearMap.id ℝ (Fin d → ℂ))
      ((1 + 9 * C'.card : ℕ) : ℝ≥0) K.toNNReal where
  measurableSet := measurableSet_shiftRegion χ
  aemeasurable := (measurePreserving_moveTime τ).measurable.aemeasurable
  map_le := h.map_moveTime_le
  aestronglyMeasurable := (((measurable_scale C').1.mul
    ((measurable_deriv χ).comp measurable_snd)).stronglyMeasurable.smul_const
      _).aestronglyMeasurable
  ae_bound := Eventually.of_forall fun x => by
    rw [← norm_toNNReal]
    refine Real.toNNReal_le_toNNReal (le_trans ?_ (hK x.2))
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (scale_spec C' x).1]
    exact (mul_le_of_le_one_right (mul_nonneg (scale_spec C' x).1.le (abs_nonneg _))
      ContinuousLinearMap.norm_id_le).trans
        (mul_le_of_le_one_left (abs_nonneg _) (scale_spec C' x).2.1)

/-- **A shift almost commutes with operators** whose fields agree where it is seen, with the bound
`a` of the lead field. -/
theorem norm_shift_comm_le (h : IsShiftCut C C' χ τ) {K : ℝ} (hK : ∀ t, |deriv χ t| ≤ K)
    {A A' B B' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {L : PuncturedSections d hC p →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C)}
    {L' : PuncturedSections d hC' p →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C')}
    (hL : IsLeadMap A B L) (hL' : IsLeadMap A' B' L') {a : ℝ} (ha : 0 ≤ a)
    (hA' : ∀ x ∈ interior strip, ∀ v, ‖A' x v‖ ≤ a * ‖v‖)
    (hA : ∀ x ∈ interior strip, χ x.2 ≠ 0 → A' x = A (moveTime τ x))
    (hB : ∀ x ∈ interior strip, χ x.2 ≠ 0 → B' x = B (moveTime τ x))
    (ξ : PuncturedSections d hC p) :
    ‖L' (shiftSections h ξ) - shiftValue h (L ξ)‖ ≤ a * (K * (1 + 9 * C'.card)) * ‖ξ‖ := by
  set j : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (puncturedMeasure C) :=
    (ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (puncturedMeasure C))
  set v := (ContinuousLinearMap.fst ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ))).compLp j
  have hs := isSubstitution_cutSlope (d := d) h hK
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  rw [mul_assoc a]
  refine (Lp.norm_le_mul_norm_of_ae_le_mul (c := a) (g := substitution hs v) ?_).trans
    (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_of_opNorm_le _
      (LinearMap.mkContinuous_norm_le _ (by positivity) _) v).trans ?_) ha)
  · filter_upwards [Lp.coeFn_sub (L' (shiftSections h ξ)) (shiftValue h (L ξ)),
      hL' (shiftSections h ξ), coeFn_shiftJets h j, coeFn_shiftValue_smul h (L ξ),
      ae_moveTime (hL ξ) C' τ, ae_mem_interior C', coeFn_substitution hs v,
      ae_moveTime (ContinuousLinearMap.coeFn_compLp
        (ContinuousLinearMap.fst ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ))) j) C' τ,
      ae_cut_eq_zero C' χ] with x e₁ e₂ e₃ e₄ e₅ hx e₆ e₇ e₈
    rw [e₁, Pi.sub_apply, e₂, e₄, coe_shiftSections, e₃, e₅, e₆]
    by_cases hχ : x ∈ shiftRegion χ
    swap
    · obtain ⟨h0, h1⟩ := e₈ hχ
      simp [shiftField, jetPull_apply, h0, h1, substitutionFun, hχ]
    rw [substitutionFun, indicator_of_mem hχ, smul_apply, ContinuousLinearMap.id_apply,
      show v (moveTime τ x) = (j (moveTime τ x)).1 from e₇, shiftField_apply]
    refine le_trans (le_of_eq (congrArg norm ?_))
      (hA' x hx ((scale C' x * deriv χ x.2) • (j (moveTime τ x)).1))
    simp only [map_add, map_smul, smul_add]
    by_cases h0 : χ x.2 = 0
    · simp [h0]
    rw [hA x hx h0, hB x hx h0, show scale C' x = scaleRatio C C' τ x * scale C (moveTime τ x) by
      rw [scaleRatio, mul_assoc, mul_comm (unscale C _), (scale_spec C (moveTime τ x)).2.2,
        mul_one]]
    simp only [mul_smul, smul_comm (scale C (moveTime τ x)) (χ x.2),
      smul_comm (scaleRatio C C' τ x) (χ x.2)]
    abel
  · have hv : ‖v‖ ≤ ‖ξ‖ := (ContinuousLinearMap.norm_compLp_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ _ _))
    rw [Real.coe_toNNReal _ hK0]
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (by simpa using natCast_rpow_le (p := p) (9 * C'.card)) hK0) hv (norm_nonneg _)
      (by positivity)

/-- A shift does not see a right-hand side where its cut-off vanishes. -/
theorem norm_shiftValue_le_of_eq (h : IsShiftCut C C' χ τ)
    {f u : Lp (Fin d → ℂ) p (puncturedMeasure C)}
    (hu : ∀ᵐ y ∂puncturedMeasure C, χ (y.2 + τ) ≠ 0 → u y = f y) :
    ‖shiftValue h f‖ ≤ √(1 + 9 * C.card) * (1 + 9 * C'.card) * ‖u‖ := by
  have he : shiftValue h f = shiftValue h u := Lp.ext <| by
    filter_upwards [coeFn_shiftValue_smul h f, coeFn_shiftValue_smul h u, ae_moveTime hu C' τ]
      with x e₁ e₂ e₃
    rw [e₁, e₂]
    by_cases h0 : χ x.2 = 0
    · simp [h0]
    · rw [e₃ (by simpa [moveTime] using h0)]
  rw [he]
  refine ((shiftValue h).le_opNorm u).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg u))
  exact norm_shiftValue_le h

/-- The cut-off of insertion of the triangle (`false`) or the strip (`true`) at the end `σ`, for the
strip moved to the time `2 σ U` and a window of scale `T` that ends at `σ t = 2 U - T / 2`. -/
def sideCut (σ : ℤˣ) (U T : ℝ) (k : Bool) (t : ℝ) : ℝ :=
  insCut T k (((σ : ℤ) : ℝ) * t - 2 * (U - T))

/-- The partition of the identity at the end `σ`. -/
def sidePart (σ : ℤˣ) (U T : ℝ) (k : Bool) (t : ℝ) : ℝ :=
  partCut T k (((σ : ℤ) : ℝ) * t - 2 * (U - T))

/-- The time of the strip joined at the end `σ`. -/
def sideShift (σ : ℤˣ) (T : ℝ) : ℝ :=
  ((σ : ℤ) : ℝ) * (2 * T)

variable {σ : ℤˣ} {U T : ℝ}

/-- The sign of an end has modulus one. -/
theorem abs_coe_units (σ : ℤˣ) : |((σ : ℤ) : ℝ)| = 1 := by
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp

/-- The time of the joined strip read in the time of the end. -/
theorem mul_sideShift (σ : ℤˣ) (T : ℝ) : ((σ : ℤ) : ℝ) * sideShift σ T = 2 * T := by
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [sideShift]

/-- A cut-off read in the time of an end, moved by `c`, is one. -/
theorem isCutoff_side {χ : ℝ → ℝ} (hχ : GLUA.IsCutoff χ) (σ : ℤˣ) (c : ℝ) :
    GLUA.IsCutoff fun t => χ (((σ : ℤ) : ℝ) * t - c) := by
  refine ⟨hχ.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const),
    fun t => hχ.abs_le_one _, hχ.exists_slope.imp fun K hK t => ?_⟩
  rw [deriv_comp_mul_left (f := fun u => χ (u - c)), deriv_comp_sub_const, smul_eq_mul, abs_mul,
    abs_coe_units, one_mul]
  exact hK _

/-- The slopes of the cut-offs of the ends. -/
theorem exists_slope_sideCut : ∃ K, 0 ≤ K ∧ ∀ σ U T k t,
    |deriv (sideCut σ U T k) t| ≤ K / |T| ∧ |deriv (sidePart σ U T k) t| ≤ K / |T| := by
  obtain ⟨K, hK0, hK⟩ := exists_slope_insCut
  refine ⟨K, hK0, fun σ U T k t => ?_⟩
  have e : ∀ (f : ℝ → ℝ) (c : ℝ), |deriv (fun t => f (((σ : ℤ) : ℝ) * t - c)) t| =
      |deriv f (((σ : ℤ) : ℝ) * t - c)| := fun f c => by
    rw [deriv_comp_mul_left (f := fun u => f (u - c)), deriv_comp_sub_const, smul_eq_mul, abs_mul,
      abs_coe_units, one_mul]
  exact ⟨(e (insCut T k) _).trans_le (hK T k _).1, (e (partCut T k) _).trans_le (hK T k _).2⟩

/-- Restricting and inserting multiplies by the partition of the identity. -/
theorem sideCut_mul_sidePart (σ : ℤˣ) (U T : ℝ) (k : Bool) :
    (fun t => sideCut σ U T k t * sidePart σ U T k t) = sidePart σ U T k :=
  funext fun _ => insCut_mul_partCut T k _

/-- Where the cut-offs are not zero. -/
theorem side_support (hT : 4 ≤ T) {t : ℝ} :
    (sideCut σ U T false t ≠ 0 → ((σ : ℤ) : ℝ) * t ≤ 2 * U - T / 2) ∧
      (sideCut σ U T true t ≠ 0 → 2 * U - 3 * T / 2 ≤ ((σ : ℤ) : ℝ) * t) ∧
      (sidePart σ U T false t ≠ 0 → ((σ : ℤ) : ℝ) * t ≤ 2 * U - T / 2) ∧
      (sidePart σ U T true t ≠ 0 → 2 * U - 3 * T / 2 ≤ ((σ : ℤ) : ℝ) * t) := by
  have h : ∀ k, sidePart σ U T k t ≠ 0 → sideCut σ U T k t ≠ 0 := fun k hk h0 =>
    hk (by rw [← congrFun (sideCut_mul_sidePart σ U T k) t, h0, zero_mul])
  have hf : sideCut σ U T false t ≠ 0 → ((σ : ℤ) : ℝ) * t ≤ 2 * U - T / 2 := fun hk => by
    have h' : ((σ : ℤ) : ℝ) * t - 2 * (U - T) ≤ 3 * T / 2 :=
      le_of_insCut_ne_zero (by linarith) (k := false) hk
    linarith
  have ht : sideCut σ U T true t ≠ 0 → 2 * U - 3 * T / 2 ≤ ((σ : ℤ) : ℝ) * t := fun hk => by
    have h' : T / 2 ≤ ((σ : ℤ) : ℝ) * t - 2 * (U - T) :=
      le_of_insCut_ne_zero (by linarith) (k := true) hk
    linarith
  exact ⟨hf, ht, fun hk => hf (h false hk), fun hk => ht (h true hk)⟩

/-- On the side of the triangle the cut-offs are those of the triangle. -/
theorem side_of_lt (hT : 4 ≤ T) {t : ℝ} (ht : ((σ : ℤ) : ℝ) * t < 2 * U - 3 * T / 2) :
    sideCut σ U T false t = 1 ∧ sideCut σ U T true t = 0 ∧ sidePart σ U T false t = 1 ∧
      sidePart σ U T true t = 0 := by
  have h1 : sidePart σ U T true t = 0 :=
    by_contra fun h => absurd ((side_support hT).2.2.2 h) (not_le.2 ht)
  have h2 : sidePart σ U T false t = 1 := by
    have := partCut_add T (((σ : ℤ) : ℝ) * t - 2 * (U - T))
    simp only [sidePart] at h1 ⊢
    linarith
  refine ⟨?_, by_contra fun h => absurd ((side_support hT).2.1 h) (not_le.2 ht), h2, h1⟩
  have := congrFun (sideCut_mul_sidePart σ U T false) t
  simpa [h2] using this

/-- On the side of the strip they are those of the strip. -/
theorem side_of_gt (hT : 4 ≤ T) {t : ℝ} (ht : 2 * U - T / 2 < ((σ : ℤ) : ℝ) * t) :
    sideCut σ U T false t = 0 ∧ sideCut σ U T true t = 1 ∧ sidePart σ U T false t = 0 ∧
      sidePart σ U T true t = 1 := by
  have h1 : sidePart σ U T false t = 0 :=
    by_contra fun h => absurd ((side_support hT).2.2.1 h) (not_le.2 ht)
  have h2 : sidePart σ U T true t = 1 := by
    have := partCut_add T (((σ : ℤ) : ℝ) * t - 2 * (U - T))
    simp only [sidePart] at h1 ⊢
    linarith
  refine ⟨by_contra fun h => absurd ((side_support hT).1 h) (not_le.2 ht), ?_, h1, h2⟩
  have := congrFun (sideCut_mul_sidePart σ U T true) t
  simpa [h2] using this

/-- The cut-offs of the triangle are shifts of the strip without the origin to itself. -/
theorem isShiftCut_zero {χ : ℝ → ℝ} (hχ : GLUA.IsCutoff χ)
    (h1 : ∀ t, |t| ≤ 1 → χ t = χ 0) : IsShiftCut ({0} : Finset ℝ) {0} χ 0 :=
  ⟨hχ, fun c hc t ht => by
    obtain rfl : c = 0 := by simpa using hc
    exact h1 t (by simpa using ht.le), fun c _ => by simp⟩

/-- A cut-off that vanishes near the origin moves sections of the strip to the strip without it. -/
theorem isShiftCut_empty {χ : ℝ → ℝ} (hχ : GLUA.IsCutoff χ) (τ : ℝ)
    (h0 : ∀ t, |t| ≤ 1 → χ t = 0) : IsShiftCut (∅ : Finset ℝ) {0} χ τ :=
  ⟨hχ, fun c hc t ht => by
    obtain rfl : c = 0 := by simpa using hc
    rw [h0 t (by simpa using ht.le), h0 0 (by simp)], fun c hc => by
    simp only [Finset.mem_singleton, Finset.notMem_empty, iff_false]
    rintro rfl
    exact hc (h0 0 (by simp))⟩

end FarFloer.Signs
