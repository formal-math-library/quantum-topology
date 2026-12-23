/-
The uniform inverse of the glued linearisation.
-/
import Canon.Lemmas.FloerAnalysis.TRI.GlueDefect

/-!
# The uniform inverse

The maps that insert the pieces and restrict to them are bounded independently of the neck, and
they commute with the linearisations up to the slope of the cut-offs, the distance of the spliced
section to the moved zeros and that of the coefficients to the moved ones.  So for long necks the
glued linearisation, completed by the normalisations of both pieces, has a bounded inverse, with a
bound independent of the neck.

## Main results

* `FloerAnalysis.Punctured.exists_glue_norm_le`: the bounds of the operators.
* `FloerAnalysis.Punctured.exists_sup_bound_glued`: the embedding into the bounded functions is
  uniform in the neck.
* `FloerAnalysis.Punctured.exists_commutator_le`: the commutators with the linearisations.
* `FloerAnalysis.Punctured.exists_inverse_glued`: the inverse.
-/

open MeasureTheory Set Filter Topology Metric HeegaardFloer
open scoped Real ENNReal NNReal

noncomputable section

namespace FloerAnalysis.Punctured

open GLUB (Jets Coefficients)

/-- Translation back and forth is the identity. -/
theorem moveTime_moveTime_neg (τ : ℝ) (x : ℝ × ℝ) : moveTime τ (moveTime (-τ) x) = x := by
  simp [moveTime]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {R : Submodule ℝ V}

/-- The bound of a shift of sections from the numbers of punctures and the slope. -/
theorem norm_shiftSections_le {C C' : Finset ℝ} {hC : IsSpaced C} {hC' : IsSpaced C'}
    {χ : ℝ → ℝ} {τ : ℝ} (h : IsShiftCut C C' χ τ) {N : ℕ} (hN : C.card ≤ N) (hN' : C'.card ≤ N)
    {K : ℝ} (hK : ∀ t, |deriv χ t| ≤ K) :
    ‖(shiftSections h : puncturedSpace R hC p →L[ℝ] puncturedSpace R hC' p)‖ ≤
      (3 + K + 18 * N) * (1 + 9 * N) ∧
    ‖(shiftValue h : Lp V p (puncturedMeasure C) →L[ℝ] Lp V p (puncturedMeasure C'))‖ ≤
      (3 + K + 18 * N) * (1 + 9 * N) := by
  have hK₀ : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have h1 : (C.card : ℝ) ≤ N := Nat.cast_le.2 hN
  have h2 : (C'.card : ℝ) ≤ N := Nat.cast_le.2 hN'
  have hs : √(1 + 9 * (C.card : ℝ)) ≤ 1 + 9 * N := by
    refine (Real.sqrt_le_iff).2 ⟨by positivity, ?_⟩
    nlinarith
  refine ⟨ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ => ?_,
    (norm_shiftValue_le h).trans (mul_le_mul (by linarith) (by linarith) (by positivity)
      (by positivity))⟩
  rw [Submodule.coe_norm, coe_shiftSections, Submodule.coe_norm]
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact (norm_shiftJets_le h hK).trans (mul_le_mul (by linarith) (by linarith) (by positivity)
    (by positivity))

variable {C : Bool → Finset ℝ} {hC : ∀ k, IsSpaced (C k)} {G : Bool → Type*}
  [∀ k, NormedAddCommGroup (G k)] [∀ k, NormedSpace ℝ (G k)]
  (P : ∀ k, PuncturedPiece R (hC k) p (G k)) {T : ℝ}

variable (p R hC) in
/-- The operators between the pieces and the glued strip are bounded independently of the neck. -/
theorem exists_glue_norm_le : ∃ c : ℝ, 1 ≤ c ∧ ∀ T ≥ (1 : ℝ), ∀ (hN : IsLongNeck C T) (k : Bool),
    ‖(shiftSections (hN.isShiftCut_ins k) :
      puncturedSpace R (hC k) p →L[ℝ] puncturedSpace R (hN.isSpaced hC) p)‖ ≤ c ∧
    ‖(shiftSections (hN.isShiftCut_res k) :
      puncturedSpace R (hN.isSpaced hC) p →L[ℝ] puncturedSpace R (hC k) p)‖ ≤ c ∧
    ‖(shiftSections (hN.isShiftCut_splice k) :
      puncturedSpace R (hC k) p →L[ℝ] puncturedSpace R (hN.isSpaced hC) p)‖ ≤ c ∧
    ‖(shiftValue (hN.isShiftCut_res k) :
      Lp V p (puncturedMeasure (gluePunctures C T)) →L[ℝ] Lp V p (puncturedMeasure (C k)))‖ ≤
        c := by
  obtain ⟨K, hK₀, hK⟩ := exists_slope_insCut
  obtain ⟨L, hL₀, hL⟩ := exists_slope_spliceCut
  set N := (C false).card + (C true).card
  refine ⟨(3 + (K + L) + 18 * N) * (1 + 9 * N), ?_, fun T hT hN k => ?_⟩
  · exact one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) N])
      (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hk : (C k).card ≤ N := by cases k <;> simp [N]
  have hT' : K / |T| ≤ K + L :=
    (div_le_self hK₀ (hT.trans (le_abs_self T))).trans (le_add_of_nonneg_right hL₀)
  refine ⟨(norm_shiftSections_le _ hk (card_gluePunctures_le C T)
      fun t => (hK T k t).1.trans hT').1,
    (norm_shiftSections_le _ (card_gluePunctures_le C T) hk fun t => ?_).1,
    (norm_shiftSections_le _ hk (card_gluePunctures_le C T)
      fun t => (hL T k t).trans (le_add_of_nonneg_left hK₀)).1,
    (norm_shiftSections_le (R := R) (hC := hN.isSpaced hC) (hC' := hC k) _
      (card_gluePunctures_le C T) hk fun t => ?_).2⟩ <;>
  · rw [deriv_comp_add_const]
    exact (hK T k _).2.trans hT'

/-- Restricting and inserting gives back every section. -/
theorem sum_shiftSections_ins_res (hN : IsLongNeck C T)
    (ξ : puncturedSpace R (hN.isSpaced hC) p) :
    ∑ k, shiftSections (hN.isShiftCut_ins k)
      (shiftSections (hC' := hC k) (hN.isShiftCut_res k) ξ) = ξ :=
  Subtype.ext <| by
    rw [Submodule.coe_sum]
    exact sum_shiftJets_ins_res hN (ξ : Lp (V × V × V) p (puncturedMeasure (gluePunctures C T)))

/-- **The embedding into the bounded functions is uniform in the neck.** -/
theorem exists_sup_bound_glued (Jk : ∀ k, Jets (puncturedMeasure (C k)) p V
    (puncturedSpace R (hC k) p)) (hJk : ∀ k, IsStoredJets (Jk k)) : ∃ S : ℝ, 0 ≤ S ∧
    ∀ T ≥ (1 : ℝ), ∀ (hN : IsLongNeck C T)
    (J : Jets (puncturedMeasure (gluePunctures C T)) p V (puncturedSpace R (hN.isSpaced hC) p)),
    IsStoredJets J → ∀ ξ, ∀ᵐ x ∂puncturedMeasure (gluePunctures C T), ‖J.val ξ x‖ ≤ S * ‖ξ‖ := by
  obtain ⟨c, hc, hb⟩ := exists_glue_norm_le p R hC
  have hc₀ : 0 ≤ c := zero_le_one.trans hc
  have hS := fun k => (Jk k).supConst_nonneg
  refine ⟨∑ k, (Jk k).supConst * c, Finset.sum_nonneg fun k _ => mul_nonneg (hS k) hc₀,
    fun T hT hN J hJ ξ => ?_⟩
  have hk : ∀ k, ∀ᵐ x ∂puncturedMeasure (gluePunctures C T),
      ‖J.val (shiftSections (hN.isShiftCut_ins k)
        (shiftSections (hC' := hC k) (hN.isShiftCut_res k) ξ)) x‖ ≤
          (Jk k).supConst * c * ‖ξ‖ := fun k => by
    filter_upwards [coeFn_jets_shiftSections (hN.isShiftCut_ins k) (hJk k) hJ
        (shiftSections (hC' := hC k) (hN.isShiftCut_res k) ξ),
      ae_moveTime ((Jk k).ae_norm_val_le (shiftSections (hN.isShiftCut_res k) ξ))
        (gluePunctures C T) (glueShift T k)] with x hx hb'
    rw [hx.1, norm_smul, Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (norm_nonneg _) ((isCutoff_insCut T k).abs_le_one _)).trans
      (hb'.trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_of_opNorm_le _ (hb T hT hN k).2.1 _))
      (hS k)
  have hsum : J.val ξ = J.val (shiftSections (hN.isShiftCut_ins true)
        (shiftSections (hC' := hC true) (hN.isShiftCut_res true) ξ)) +
      J.val (shiftSections (hN.isShiftCut_ins false)
        (shiftSections (hC' := hC false) (hN.isShiftCut_res false) ξ)) := by
    conv_lhs => rw [← sum_shiftSections_ins_res (hC := hC) hN ξ]
    rw [Fintype.sum_bool, map_add]
  filter_upwards [hk true, hk false, Lp.coeFn_add
    (J.val (shiftSections (hN.isShiftCut_ins true)
      (shiftSections (hC' := hC true) (hN.isShiftCut_res true) ξ)))
    (J.val (shiftSections (hN.isShiftCut_ins false)
      (shiftSections (hC' := hC false) (hN.isShiftCut_res false) ξ)))] with x h₁ h₀ he
  rw [hsum, he, Pi.add_apply, Fintype.sum_bool, add_mul]
  exact norm_add_le_of_le h₁ h₀

/-- The normalisation of a piece sees an insertion only of that piece. -/
theorem gluedFunctional_ins (hN : IsLongNeck C T) {k : Bool} (hw : 4 * (P k).window ≤ T) :
    (∀ x : puncturedSpace R (hC k) p,
      gluedFunctional P hN k (shiftSections (hN.isShiftCut_ins k) x) = (P k).functional x) ∧
    ∀ j ≠ k, ∀ x : puncturedSpace R (hC j) p,
      gluedFunctional P hN k (shiftSections (hN.isShiftCut_ins j) x) = 0 := by
  have key : ∀ (j : Bool) (x : puncturedSpace R (hC j) p), ∀ᵐ y ∂puncturedMeasure (C k),
      |y.2| ≤ (P k).window → (shiftJets (hN.isShiftCut_res k) (shiftJets (hN.isShiftCut_ins j)
        (x : Lp (V × V × V) p (puncturedMeasure (C j))))) y =
      if j = k then (x : Lp (V × V × V) p (puncturedMeasure (C j)))
        (moveTime (glueShift T j) (moveTime (-glueShift T k) y)) else 0 := fun j x => by
    filter_upwards [coeFn_shiftJets (hN.isShiftCut_res k) (shiftJets (hN.isShiftCut_ins j)
        (x : Lp (V × V × V) p (puncturedMeasure (C j)))),
      ae_moveTime (coeFn_shiftJets (hN.isShiftCut_ins j)
        (x : Lp (V × V × V) p (puncturedMeasure (C j)))) (C k) (-glueShift T k)] with y h₁ h₂ hy
    rw [h₁, h₂]
    have hyk : |(moveTime (-glueShift T k) y).2 - glueShift T k| ≤ (P k).window := by
      simpa [moveTime] using hy
    obtain ⟨i₁, i₂, -, -, -⟩ := cuts_eq_of_abs_le hN.four_le hw hyk j
    obtain ⟨-, -, q₁, q₂, -⟩ := cuts_eq_of_abs_le hN.four_le hw hyk k
    rw [if_pos rfl] at q₁
    have e : (moveTime (-glueShift T k) y).2 = y.2 + glueShift T k := by simp [moveTime]
    rw [e] at q₁ q₂
    rw [shiftField, shiftField, i₁, i₂, q₁, deriv_comp_add_const, q₂]
    rcases eq_or_ne j k with rfl | hj
    · have hρ : scale (C j) y * unscale (gluePunctures C T) (moveTime (-glueShift T j) y) *
          (scale (gluePunctures C T) (moveTime (-glueShift T j) y) * unscale (C j) y) = 1 := by
        have h₁ := (scale_spec (C j) y).2.2
        have h₂ := (scale_spec (gluePunctures C T) (moveTime (-glueShift T j) y)).2.2
        linear_combination h₁ + (scale (C j) y * unscale (C j) y) * h₂
      simp only [if_true, zero_smul, smul_zero, moveTime_moveTime_neg, jetPull_apply]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [smul_smul, hρ]
    · simp [hj, jetPull_apply]
  refine ⟨fun x => ?_, fun j hj x => ?_⟩
  · rw [gluedFunctional, ContinuousLinearMap.comp_apply]
    refine (P k).functional_congr ?_
    filter_upwards [key k x] with y hy h
    simp only [coe_shiftSections]
    rw [hy h, if_pos rfl, moveTime_moveTime_neg]
  · rw [gluedFunctional, ContinuousLinearMap.comp_apply]
    refine (P k).functional_eq_zero _ ?_
    filter_upwards [key j x] with y hy h
    simp only [coe_shiftSections]
    rw [hy h, if_neg hj]

/-- The values of the zeros are uniformly small in their tails. -/
theorem eventually_val_tail {R₀ : ℝ} (hP : IsJoinedPieces P R₀) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∀ᵐ x ∂puncturedMeasure (gluePunctures C T), ∀ k,
      T / 2 ≤ endHeight k (moveTime (glueShift T k) x) → ‖(movedJet P T k x).1‖ ≤ ε := by
  choose R' hR' using fun k => hP.small k ε hε
  filter_upwards [eventually_ge_atTop (2 * R' false), eventually_ge_atTop (2 * R' true)]
    with T h₀ h₁
  refine ae_all_iff.2 fun k => ?_
  filter_upwards [ae_moveTime (hR' k) (gluePunctures C T) (glueShift T k)] with x hx h
  exact hx (le_trans (by cases k <;> linarith) h)

/-- The insertion of a piece commutes with the linearisations up to the errors. -/
theorem norm_deriv_ins_sub_le (hN : IsLongNeck C T) (k : Bool)
    {J : Jets (puncturedMeasure (gluePunctures C T)) p V (puncturedSpace R (hN.isSpaced hC) p)}
    (hJ : IsStoredJets J) {c : Coefficients (puncturedMeasure (gluePunctures C T)) p V}
    (hr : (P k).coeff.radius ≤ c.radius) (hin : c.InBall J (gluedSection P hN)) {η ε : ℝ}
    (hη : ∀ t, |deriv (insCut T k) t| ≤ η) (hε : 0 ≤ ε)
    (hnear : ∀ᵐ x ∂puncturedMeasure (gluePunctures C T), insCut T k x.2 ≠ 0 →
      (∀ z ∈ closedBall (0 : V) (P k).coeff.radius,
        ‖c.a x z - (P k).coeff.a (moveTime (glueShift T k) x) z‖ ≤ ε ∧
        ‖c.Da x z - (P k).coeff.Da (moveTime (glueShift T k) x) z‖ ≤ ε ∧
        ‖c.Db x z - scaleRatio (C k) (gluePunctures C T) (glueShift T k) x •
          (P k).coeff.Db (moveTime (glueShift T k) x) z‖ ≤ ε) ∧
      ‖J.val (gluedSection P hN) x - (movedJet P T k x).1‖ ≤ ε)
    {e : Lp V p (puncturedMeasure (gluePunctures C T))}
    (he : ∀ᵐ x ∂puncturedMeasure (gluePunctures C T), insCut T k x.2 ≠ 0 →
      ‖J.dt (gluedSection P hN) x - (movedJet P T k x).2.2‖ ≤ ‖e x‖)
    {L B : ℝ} (hL : 1 ≤ L) (hS : J.supConst ≤ L) (hS' : (P k).jets.supConst ≤ L)
    (hA : ‖J.dt (gluedSection P hN)‖ ≤ B) (hA' : ‖(P k).jets.dt (P k).sol‖ ≤ B)
    (x : puncturedSpace R (hC k) p) :
    ‖c.deriv J hin (shiftSections (hN.isShiftCut_ins k) x) -
      shiftValue (hN.isShiftCut_ins k) ((P k).coeff.deriv (P k).jets (P k).inBall x)‖ ≤
      (1 + c.bound) * (8 * (1 + neckFactor C) ^ 2 * (1 + L) * (1 + B)) * (η + ε + ‖e‖) * ‖x‖ := by
  have h := hN.isShiftCut_ins k
  have nJ := hJ.norm_le
  have nP := (P k).isStoredJets.norm_le
  refine h.isWeightedMove_glue.norm_deriv_sub_le (P k).jets J c (P k).coeff hin (P k).inBall hr
    (χ := fun x => insCut T k x.2)
    (χ' := fun x => scale (gluePunctures C T) x * deriv (insCut T k) x.2)
    (((isCutoff_insCut T k).contDiff.continuous.measurable.comp
      measurable_snd).aestronglyMeasurable)
    ((abs_nonneg _).trans (hη 0)) hε ?_
    (coeFn_jets_shiftSections h (P k).isStoredJets hJ x) hnear he ?_
    ⟨nJ.1.trans hL, nJ.2.2.trans hL, hS⟩ ⟨nP.1.trans hL, nP.2.2.trans hL, hS'⟩ hA hA'
  · filter_upwards [ae_cut_eq_zero (gluePunctures C T) (insCut T k)] with y hy
    exact ⟨(isCutoff_insCut T k).abs_le_one _, abs_scale_mul_le (hη _),
      fun hA => ⟨(hy hA).1, by rw [(hy hA).2, mul_zero]⟩⟩
  · filter_upwards [coeFn_shiftValue_smul h ((P k).coeff.deriv (P k).jets (P k).inBall x),
      ae_moveTime ((P k).coeff.coeFn_deriv (P k).jets (P k).inBall x) (gluePunctures C T)
        (glueShift T k)] with y h₁ h₂
    rw [h₁, h₂]

/-- The restriction to a piece commutes with the linearisations up to the errors. -/
theorem norm_deriv_res_sub_le (hN : IsLongNeck C T) (k : Bool)
    {J : Jets (puncturedMeasure (gluePunctures C T)) p V (puncturedSpace R (hN.isSpaced hC) p)}
    (hJ : IsStoredJets J) {c : Coefficients (puncturedMeasure (gluePunctures C T)) p V}
    (hr : c.radius = (P k).coeff.radius) (hin : c.InBall J (gluedSection P hN)) {η ε : ℝ}
    (hη : ∀ t, |deriv (partCut T k) t| ≤ η) (hε : 0 ≤ ε)
    (hnear : ∀ᵐ x ∂puncturedMeasure (gluePunctures C T), insCut T k x.2 ≠ 0 →
      (∀ z ∈ closedBall (0 : V) (P k).coeff.radius,
        ‖c.a x z - (P k).coeff.a (moveTime (glueShift T k) x) z‖ ≤ ε ∧
        ‖c.Da x z - (P k).coeff.Da (moveTime (glueShift T k) x) z‖ ≤ ε ∧
        ‖c.Db x z - scaleRatio (C k) (gluePunctures C T) (glueShift T k) x •
          (P k).coeff.Db (moveTime (glueShift T k) x) z‖ ≤ ε) ∧
      ‖J.val (gluedSection P hN) x - (movedJet P T k x).1‖ ≤ ε)
    {e : Lp V p (puncturedMeasure (gluePunctures C T))}
    (he : ∀ᵐ x ∂puncturedMeasure (gluePunctures C T), insCut T k x.2 ≠ 0 →
      ‖J.dt (gluedSection P hN) x - (movedJet P T k x).2.2‖ ≤ ‖e x‖)
    {L B : ℝ} (hL : 1 ≤ L) (hS : J.supConst ≤ L) (hS' : (P k).jets.supConst ≤ L)
    (hA : ‖J.dt (gluedSection P hN)‖ ≤ B) (hA' : ‖(P k).jets.dt (P k).sol‖ ≤ B)
    (w : puncturedSpace R (hN.isSpaced hC) p) :
    ‖shiftValue (hN.isShiftCut_res k) (c.deriv J hin w) -
      (P k).coeff.deriv (P k).jets (P k).inBall (shiftSections (hN.isShiftCut_res k) w)‖ ≤
      (1 + (P k).coeff.bound) * (8 * (1 + neckFactor C) ^ 2 * (1 + L) * (1 + B)) *
        (η + (1 + neckFactor C) * ε + (1 + neckFactor C) ^ 2 * ‖e‖) * ‖w‖ := by
  set KK : ℝ≥0 := neckFactor C
  have h := hN.isShiftCut_res k
  have hmv := h.isWeightedMove_piece
  set s := glueShift T k with hs_def
  have nJ := hJ.norm_le
  have nP := (P k).isStoredJets.norm_le
  set e' := substitution (hmv.isSubstitution_slope (V := V)) e with he'_def
  have hne : ∀ y : ℝ × ℝ, partCut T k (y.2 + s) ≠ 0 → insCut T k (moveTime (-s) y).2 ≠ 0 :=
    fun y h0 hi => h0 <| by
      rw [show (moveTime (-s) y).2 = y.2 + s by simp [moveTime]] at hi
      rw [← insCut_mul_partCut, hi, zero_mul]
  have hK : ∀ᵐ y ∂puncturedMeasure (C k), partCut T k (y.2 + s) ≠ 0 →
      y ∈ shiftRegion (fun t => partCut T k (t + s)) ∧
        |scaleRatio (gluePunctures C T) (C k) (-s) y| ≤ KK := by
    filter_upwards [(ae_restrict_iff' hmv.measurableSet).1 hmv.ae_abs_ratio_le,
      ae_mem_interior (C k)] with y hy hi h0
    have hm : y ∈ shiftRegion (fun t => partCut T k (t + s)) :=
      ⟨interior_subset hi, subset_tsupport _ (Function.mem_support.2 h0)⟩
    exact ⟨hm, hy hm⟩
  have hflip : ∀ y : ℝ × ℝ, scaleRatio (gluePunctures C T) (C k) (-s) y *
      scaleRatio (C k) (gluePunctures C T) s (moveTime (-s) y) = 1 := fun y => by
    have := scaleRatio_mul_scaleRatio (C k) (gluePunctures C T) s (moveTime (-s) y)
    rwa [moveTime_moveTime_neg] at this
  have he' : ‖e'‖ ≤ (1 + KK) ^ 2 * ‖e‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      (IsWeightedMove.norm_substitution_le _ (le_add_of_nonneg_left zero_le)) (norm_nonneg _))
  rw [norm_sub_rev]
  refine (hmv.norm_deriv_sub_le J (P k).jets (P k).coeff c (P k).inBall hin hr.le
    (χ := fun y => partCut T k (y.2 + s))
    (χ' := fun y => scale (C k) y * deriv (fun t => partCut T k (t + s)) y.2)
    (((isCutoff_partCut T k).contDiff.continuous.measurable.comp
      (measurable_snd.add_const s)).aestronglyMeasurable)
    (ε := (1 + KK) * ε) ((abs_nonneg _).trans (hη 0)) (mul_nonneg (by positivity) hε) ?_
    (coeFn_jets_shiftSections h hJ (P k).isStoredJets w) ?_ (e := e') ?_ ?_
    ⟨nP.1.trans hL, nP.2.2.trans hL, hS'⟩ ⟨nJ.1.trans hL, nJ.2.2.trans hL, hS⟩ hA' hA).trans ?_
  · filter_upwards [ae_cut_eq_zero (C k) (fun t => partCut T k (t + s))] with y hy
    refine ⟨(isCutoff_partCut T k).abs_le_one _, abs_scale_mul_le ?_,
      fun hA => ⟨(hy hA).1, by rw [(hy hA).2, mul_zero]⟩⟩
    rw [deriv_comp_add_const]
    exact hη _
  · filter_upwards [ae_moveTime hnear (C k) (-s), hK] with y hy hy' h0
    obtain ⟨hn, hv⟩ := hy (hne y h0)
    rw [movedJet, ← hs_def, moveTime_moveTime_neg] at hv
    have hKK : (1 : ℝ) ≤ 1 + KK := le_add_of_nonneg_right KK.coe_nonneg
    refine ⟨fun z hz => ?_, ?_⟩
    · obtain ⟨h₁, h₂, h₃⟩ := hn z (hr ▸ hz)
      rw [moveTime_moveTime_neg] at h₁ h₂ h₃
      refine ⟨?_, ?_, ?_⟩
      · exact (norm_sub_rev _ _).trans_le (h₁.trans (le_mul_of_one_le_left hε hKK))
      · exact (norm_sub_rev ((P k).coeff.Da y z) _).trans_le
          (h₂.trans (le_mul_of_one_le_left hε hKK))
      · rw [show (P k).coeff.Db y z = (scaleRatio (gluePunctures C T) (C k) (-s) y *
            scaleRatio (C k) (gluePunctures C T) s (moveTime (-s) y)) • (P k).coeff.Db y z by
          rw [hflip, one_smul], mul_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, norm_sub_rev]
        exact mul_le_mul ((hy' h0).2.trans (le_add_of_nonneg_left zero_le_one)) h₃ (norm_nonneg _)
          (by positivity)
    · rw [norm_sub_rev]; exact hv.trans (le_mul_of_one_le_left hε hKK)
  · filter_upwards [ae_moveTime he (C k) (-s), hK,
      coeFn_substitution (hmv.isSubstitution_slope (V := V)) e] with y hy hy' hsub h0
    rw [he'_def, hsub, substitutionFun, indicator_of_mem (hy' h0).1, smul_apply,
      ContinuousLinearMap.id_apply]
    have hh := hy (hne y h0)
    simp only [movedJet, ← hs_def, moveTime_moveTime_neg] at hh
    rw [norm_smul]
    calc _ = ‖scaleRatio (gluePunctures C T) (C k) (-s) y •
          (scaleRatio (C k) (gluePunctures C T) s (moveTime (-s) y) • (P k).jets.dt (P k).sol y -
            J.dt (gluedSection P hN) (moveTime (-s) y))‖ := by
          rw [smul_sub, smul_smul, hflip, one_smul]
      _ ≤ _ := by
          rw [norm_smul, norm_sub_rev]
          exact mul_le_mul_of_nonneg_left hh (norm_nonneg _)
  · filter_upwards [coeFn_shiftValue_smul h (c.deriv J hin w),
      ae_moveTime (c.coeFn_deriv J hin w) (C k) (-s)] with y h₁ h₂
    rw [h₁, h₂]
  · have := (P k).coeff.bound_nonneg
    have hL₀ : 0 ≤ L := zero_le_one.trans hL
    have hB₀ : 0 ≤ B := (norm_nonneg _).trans hA
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) ?_) (norm_nonneg _)
    positivity

/-- On long necks the spliced section is near the moved zeros, in the supremum of the values and,
for the derivative along the strip, up to a small section. -/
theorem eventually_glue_distance (hp : p ≠ ∞) {R₀ : ℝ} (hP : IsJoinedPieces P R₀) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∀ (hN : IsLongNeck C T)
      (J : Jets (puncturedMeasure (gluePunctures C T)) p V (puncturedSpace R (hN.isSpaced hC) p)),
      IsStoredJets J → ∀ k,
      (∀ᵐ x ∂puncturedMeasure (gluePunctures C T), insCut T k x.2 ≠ 0 →
        ‖J.val (gluedSection P hN) x - (movedJet P T k x).1‖ ≤ ε) ∧
      ∃ e : Lp V p (puncturedMeasure (gluePunctures C T)), ‖e‖ ≤ ε ∧
        ∀ᵐ x ∂puncturedMeasure (gluePunctures C T), insCut T k x.2 ≠ 0 →
          ‖J.dt (gluedSection P hN) x - (movedJet P T k x).2.2‖ ≤ ‖e x‖ := by
  obtain ⟨L, hL₀, hL⟩ := exists_slope_spliceCut
  set εg : ℝ := ε / ((3 + L + L) * 2) with hεg
  filter_upwards [eventually_ge_atTop (16 : ℝ),
    eventually_val_tail P hP (show 0 < ε / 3 by positivity),
    eventually_exists_tail P hp (show 0 < εg by positivity)] with T hT hval htail hN J hJ k
  obtain ⟨g, hgn, hg⟩ := htail hN
  have hdist := norm_gluedSection_sub_le P hT hN hJ hL
  refine ⟨?_, ?_⟩
  · filter_upwards [hdist, hval] with x hd hv hne
    exact ((hd k hne).1 _ (by positivity) fun j _ hj => hv j hj).trans (by linarith)
  have hset : MeasurableSet {x : ℝ × ℝ | insCut T k x.2 ≠ 0} :=
    ((isCutoff_insCut T k).contDiff.continuous.measurable.comp measurable_snd
      (measurableSet_singleton 0).compl)
  set J' := (hN.isShiftCut_ins k).isWeightedMove_glue.pullJets (P k).jets
  have hmem := (Lp.memLp (J.dt (gluedSection P hN) - J'.dt (P k).sol)).indicator hset
  refine ⟨hmem.toLp _, (GLUB.Lp_norm_le_sum_of_ae_le (V := V × V × V)
    (c := ![3 + L + L, 3 + L + L]) (g := ![g false, g true])
    (fun i => by fin_cases i <;> simp <;> positivity) ?_).trans ?_, ?_⟩
  · filter_upwards [MemLp.coeFn_toLp hmem, Lp.coeFn_sub (J.dt (gluedSection P hN))
      (J'.dt (P k).sol), (hN.isShiftCut_ins k).isWeightedMove_glue.coeFn_pullJets (P k).jets
      (P k).sol, ae_mem_interior (gluePunctures C T), hdist, hg] with x hx hs hp' hi hd hgx
    simp only [Fin.sum_univ_two, Matrix.cons_val, ← mul_add]
    rw [hx]
    rcases eq_or_ne (insCut T k x.2) 0 with h0 | h0
    · rw [indicator_of_notMem (show x ∉ {x : ℝ × ℝ | insCut T k x.2 ≠ 0} from fun h => h h0),
        norm_zero]
      positivity
    · rw [indicator_of_mem (show x ∈ {x : ℝ × ℝ | insCut T k x.2 ≠ 0} from h0), hs, Pi.sub_apply,
        hp'.2.2, indicator_of_mem (show x ∈ shiftRegion (insCut T k) from
          ⟨interior_subset hi, subset_tsupport _ (Function.mem_support.2 h0)⟩)]
      refine (hd k h0).2 _ (by positivity) fun j hj hj' => (hgx j hj hj').trans ?_
      cases j
      exacts [le_add_of_nonneg_right (norm_nonneg _), le_add_of_nonneg_left (norm_nonneg _)]
  · simp only [Fin.sum_univ_two, Matrix.cons_val, ← mul_add]
    refine (mul_le_mul_of_nonneg_left (add_le_add (hgn false) (hgn true))
      (by positivity)).trans_eq ?_
    rw [hεg]
    field_simp
    ring
  · filter_upwards [MemLp.coeFn_toLp hmem, Lp.coeFn_sub (J.dt (gluedSection P hN))
      (J'.dt (P k).sol), (hN.isShiftCut_ins k).isWeightedMove_glue.coeFn_pullJets (P k).jets
      (P k).sol, ae_mem_interior (gluePunctures C T)] with x hx hs hp' hi h0
    rw [hx, indicator_of_mem (show x ∈ {x : ℝ × ℝ | insCut T k x.2 ≠ 0} from h0), hs,
      Pi.sub_apply, hp'.2.2, indicator_of_mem (show x ∈ shiftRegion (insCut T k) from
        ⟨interior_subset hi, subset_tsupport _ (Function.mem_support.2 h0)⟩)]
    rfl

variable (p R hC) in
/-- The derivatives along the strip of the spliced section and of both zeros are bounded
independently of the neck. -/
theorem exists_norm_dt_le : ∃ c : ℝ, 1 ≤ c ∧ ∀ (P : ∀ k, PuncturedPiece R (hC k) p (G k)),
    ∀ T ≥ (1 : ℝ), ∀ (hN : IsLongNeck C T)
    (J : Jets (puncturedMeasure (gluePunctures C T)) p V (puncturedSpace R (hN.isSpaced hC) p)),
    IsStoredJets J → ‖J.dt (gluedSection P hN)‖ ≤ c * (‖(P false).sol‖ + ‖(P true).sol‖) ∧
      ∀ k, ‖(P k).jets.dt (P k).sol‖ ≤ c * (‖(P false).sol‖ + ‖(P true).sol‖) := by
  obtain ⟨c, hc, hb⟩ := exists_glue_norm_le p R hC
  refine ⟨c, hc, fun P T hT hN J hJ => ⟨?_, fun k => ?_⟩⟩
  · refine ((J.dt.le_of_opNorm_le hJ.norm_le.2.2 _).trans_eq (one_mul _)).trans ?_
    rw [gluedSection, Fintype.sum_bool, add_comm, mul_add]
    exact norm_add_le_of_le (ContinuousLinearMap.le_of_opNorm_le _ (hb T hT hN false).2.2.1 _)
      (ContinuousLinearMap.le_of_opNorm_le _ (hb T hT hN true).2.2.1 _)
  · refine (((P k).jets.dt.le_of_opNorm_le (P k).isStoredJets.norm_le.2.2 _).trans_eq
      (one_mul _)).trans ((?_ : ‖(P k).sol‖ ≤ ‖(P false).sol‖ + ‖(P true).sol‖).trans
        (le_mul_of_one_le_left (by positivity) hc))
    cases k <;> linarith [norm_nonneg (P false).sol, norm_nonneg (P true).sol]

/-- The error of a commutator is below its allowance. -/
theorem commutator_const_le {b B K L A η ε e θ x : ℝ} (hb : b ≤ B) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hL : 0 ≤ L) (hA : 0 ≤ A) (hx : 0 ≤ x) (h : η + ε + e ≤ 3 * θ)
    (he : 0 ≤ η + ε + e) :
    (1 + b) * (8 * (1 + K) ^ 2 * (1 + L) * (1 + A)) * (η + ε + e) * x ≤
      (1 + B) * (8 * (1 + K) ^ 2 * (1 + L) * (1 + A)) * (3 * θ) * x :=
  mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    h he (by positivity)) hx

/-- **The commutators.**  For long necks and glued coefficients near the moved ones, insertion
and restriction of each piece commute with the linearisations up to any given error. -/
theorem exists_commutator_le (hp : p ≠ ∞) {R₀ : ℝ} (hP : IsJoinedPieces P R₀) (B S : ℝ) {ε' : ℝ}
    (hε' : 0 < ε') :
    ∃ δ₀ > 0, ∀ᶠ T in atTop, ∀ hN : IsLongNeck C T,
      ∀ J : Jets (puncturedMeasure (gluePunctures C T)) p V (puncturedSpace R (hN.isSpaced hC) p),
      IsStoredJets J → J.supConst ≤ S →
      ∀ (c : Coefficients (puncturedMeasure (gluePunctures C T)) p V) (δ : ℝ), δ ≤ δ₀ →
      IsGluedCoefficients P c R₀ B δ → ∀ hin : c.InBall J (gluedSection P hN), ∀ k,
      (∀ x, ‖c.deriv J hin (shiftSections (hN.isShiftCut_ins k) x) -
        shiftValue (hN.isShiftCut_ins k) ((P k).coeff.deriv (P k).jets (P k).inBall x)‖ ≤
          ε' * ‖x‖) ∧
      ∀ w, ‖shiftValue (hN.isShiftCut_res k) (c.deriv J hin w) -
        (P k).coeff.deriv (P k).jets (P k).inBall (shiftSections (hN.isShiftCut_res k) w)‖ ≤
          ε' * ‖w‖ := by
  obtain ⟨cA, hcA, hdt⟩ := exists_norm_dt_le p R hC (G := G)
  obtain ⟨K₁, hK₁, hslope⟩ := exists_slope_insCut
  set KK : ℝ := ((neckFactor C : ℝ≥0) : ℝ)
  set Lc : ℝ := 1 + |S| + ∑ k, (P k).jets.supConst
  set A : ℝ := cA * (‖(P false).sol‖ + ‖(P true).sol‖)
  set Bm : ℝ := |B| + ∑ k, (P k).coeff.bound
  set Kc : ℝ := (1 + Bm) * (8 * (1 + KK) ^ 2 * (1 + Lc) * (1 + A))
  have hKK : 0 ≤ KK := NNReal.coe_nonneg _
  have hLc : 1 ≤ Lc ∧ S ≤ Lc ∧ ∀ k, (P k).jets.supConst ≤ Lc := by
    have hS := fun k => (P k).jets.supConst_nonneg
    have hsum := Finset.sum_nonneg (s := Finset.univ) fun k _ => hS k
    refine ⟨by linarith [abs_nonneg S], by linarith [le_abs_self S], fun k => ?_⟩
    linarith [abs_nonneg S, Finset.single_le_sum (fun k _ => hS k) (Finset.mem_univ k)]
  have hBm : 0 ≤ Bm ∧ B ≤ Bm ∧ ∀ k, (P k).coeff.bound ≤ Bm := by
    have hb := fun k => (P k).coeff.bound_nonneg
    have hsum := Finset.sum_nonneg (s := Finset.univ) fun k _ => hb k
    refine ⟨by linarith [abs_nonneg B], by linarith [le_abs_self B], fun k => ?_⟩
    linarith [abs_nonneg B, Finset.single_le_sum (fun k _ => hb k) (Finset.mem_univ k)]
  have hA₀ : 0 ≤ A := by positivity
  have hL₀ : 0 ≤ Lc := zero_le_one.trans hLc.1
  have hKc : 0 ≤ Kc := by have := hBm.1; positivity
  obtain ⟨θ, hθ, hθs⟩ : ∃ θ > 0, Kc * (3 * θ) ≤ ε' := by
    refine ⟨ε' / (3 * (Kc + 1)), by positivity, ?_⟩
    rw [show Kc * (3 * (ε' / (3 * (Kc + 1)))) = Kc / (Kc + 1) * ε' by field_simp]
    exact mul_le_of_le_one_left hε'.le ((div_le_one (by positivity)).2 (by linarith))
  obtain ⟨ε, hε, hεθ⟩ : ∃ ε > 0, (1 + KK) * ε ≤ θ ∧ (1 + KK) ^ 2 * ε ≤ θ ∧ ε ≤ θ := by
    refine ⟨θ / (1 + KK) ^ 2, by positivity, ?_, (mul_div_cancel₀ θ (by positivity)).le,
      div_le_self hθ.le (one_le_pow₀ (le_add_of_nonneg_right hKK))⟩
    rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ (le_add_of_nonneg_right hKK) two_ne_zero) hθ.le
  refine ⟨ε, hε, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (2 * R₀),
    (tendsto_const_nhds.div_atTop tendsto_abs_atTop_atTop :
      Tendsto (fun T => K₁ / |T|) atTop (𝓝 0)).eventually_le_const hθ,
    eventually_glue_distance P hp hP hε]
    with T hT hTR hη hdist hN J hJ hS c δ hδ hc hin
  choose hval e hen he using hdist hN J hJ
  have hnear : ∀ k, ∀ᵐ x ∂puncturedMeasure (gluePunctures C T), insCut T k x.2 ≠ 0 →
      (∀ z ∈ closedBall (0 : V) (P k).coeff.radius,
        ‖c.a x z - (P k).coeff.a (moveTime (glueShift T k) x) z‖ ≤ ε ∧
        ‖c.Da x z - (P k).coeff.Da (moveTime (glueShift T k) x) z‖ ≤ ε ∧
        ‖c.Db x z - scaleRatio (C k) (gluePunctures C T) (glueShift T k) x •
          (P k).coeff.Db (moveTime (glueShift T k) x) z‖ ≤ ε) ∧
      ‖J.val (gluedSection P hN) x - (movedJet P T k x).1‖ ≤ ε := fun k => by
    filter_upwards [hc.near k, hval k] with x hx hv hne
    refine ⟨fun z hz => ?_, hv hne⟩
    have hside : x.2 ∈ neckSide T k := by
      have := le_of_insCut_ne_zero (by linarith) hne
      cases k <;> simp only [neckSide, cond_true, cond_false, mem_Iic, mem_Ici] at this ⊢ <;>
        linarith
    obtain ⟨n₁, n₂, n₃, -⟩ := hx hside z hz
    exact ⟨n₁.trans hδ, n₂.trans hδ, n₃.trans hδ⟩
  obtain ⟨hA, hA'⟩ := hdt P T hT hN J hJ
  have hε₀ : 0 ≤ ε := hε.le
  have hη₀ : 0 ≤ K₁ / |T| := by positivity
  have hins : ∀ k (x : puncturedSpace R (hC k) p),
      ‖c.deriv J hin (shiftSections (hN.isShiftCut_ins k) x) -
        shiftValue (hN.isShiftCut_ins k) ((P k).coeff.deriv (P k).jets (P k).inBall x)‖ ≤
        Kc * (3 * θ) * ‖x‖ := fun k x =>
    (norm_deriv_ins_sub_le P hN k hJ (hc.radius_eq k).ge hin (fun t => (hslope T k t).1) hε₀
      (hnear k) (he k) hLc.1 (hS.trans hLc.2.1) (hLc.2.2 k) hA (hA' k) x).trans
      (commutator_const_le (hc.bound_le.trans hBm.2.1) hBm.1 hKK hL₀ hA₀ (norm_nonneg _)
        (by linarith [hen k, hεθ.2.2]) (by positivity))
  have hres : ∀ k (w : puncturedSpace R (hN.isSpaced hC) p),
      ‖shiftValue (hN.isShiftCut_res k) (c.deriv J hin w) -
        (P k).coeff.deriv (P k).jets (P k).inBall (shiftSections (hN.isShiftCut_res k) w)‖ ≤
        Kc * (3 * θ) * ‖w‖ := fun k w =>
    (norm_deriv_res_sub_le P hN k hJ (hc.radius_eq k) hin (fun t => (hslope T k t).2) hε₀
      (hnear k) (he k) hLc.1 (hS.trans hLc.2.1) (hLc.2.2 k) hA (hA' k) w).trans
      (commutator_const_le (hBm.2.2 k) hBm.1 hKK hL₀ hA₀ (norm_nonneg _)
        (by linarith [(mul_le_mul_of_nonneg_left (hen k) (sq_nonneg (1 + KK))).trans hεθ.2.1,
          hεθ.1])
        (by positivity))
  exact fun k => ⟨fun x => (hins k x).trans (mul_le_mul_of_nonneg_right hθs (norm_nonneg x)),
    fun w => (hres k w).trans (mul_le_mul_of_nonneg_right hθs (norm_nonneg w))⟩

/-- **The uniform inverse.**  For long necks and glued coefficients near the moved ones, the
linearisation at the spliced section completed by the normalisations of two nondegenerate pieces
is invertible with one bound. -/
theorem exists_inverse_glued [∀ k, CompleteSpace (G k)] (hp : p ≠ ∞)
    (hR : IsClosed (chartSpace R p : Set (Lp (V × V × V) p (volume.restrict strip))))
    {R₀ : ℝ} (hP : IsJoinedPieces P R₀) (hreg : ∀ k, (P k).IsNondegenerate) (B S : ℝ) :
    ∃ M : ℝ, ∃ δ₀ > 0, ∀ᶠ T in atTop, ∀ hN : IsLongNeck C T,
      ∀ J : Jets (puncturedMeasure (gluePunctures C T)) p V (puncturedSpace R (hN.isSpaced hC) p),
      IsStoredJets J → J.supConst ≤ S →
      ∀ (c : Coefficients (puncturedMeasure (gluePunctures C T)) p V) (δ : ℝ), δ ≤ δ₀ →
      IsGluedCoefficients P c R₀ B δ → ∀ hin : c.InBall J (gluedSection P hN),
      ∃ E : puncturedSpace R (hN.isSpaced hC) p ≃L[ℝ]
          Lp V p (puncturedMeasure (gluePunctures C T)) × (∀ k, G k),
        (∀ w, E w = (c.deriv J hin w, fun k => gluedFunctional P hN k w)) ∧
        ‖(E.symm : Lp V p (puncturedMeasure (gluePunctures C T)) × (∀ k, G k) →L[ℝ]
          puncturedSpace R (hN.isSpaced hC) p)‖ ≤ M := by
  obtain ⟨cN, hcN, hb⟩ := exists_glue_norm_le p R hC
  choose e₀ he₀ using hreg
  set M₀ : ℝ := ∑ k, ‖((e₀ k).symm : Lp V p (puncturedMeasure (C k)) × G k →L[ℝ]
    puncturedSpace R (hC k) p)‖
  have hM₀ : 0 ≤ M₀ := Finset.sum_nonneg fun k _ => ContinuousLinearMap.opNorm_nonneg _
  obtain ⟨ε', hε', hε's⟩ : ∃ ε' > 0, 2 * cN * M₀ * ε' ≤ 1 / 2 := by
    refine ⟨1 / (1 + 4 * (cN * M₀)), by positivity, ?_⟩
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨δ₀, hδ₀, hev⟩ := exists_commutator_le P hp hP B S hε'
  refine ⟨2 * 2 * cN * cN * M₀, δ₀, hδ₀, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (4 * (P false).window),
    eventually_ge_atTop (4 * (P true).window), hev]
    with T hT hw₀ hw₁ hev hN J hJ hS c δ hδ hc hin
  have hcom := hev hN J hJ hS c δ hδ hc hin
  have := (isClosed_puncturedSpace (hN.isSpaced hC) hR).completeSpace_coe
  obtain ⟨E, hE, hEn⟩ := GLUB.exists_inverse_of_augmented_patching
    (W := puncturedSpace R (hN.isSpaced hC) p)
    (X := fun k => puncturedSpace R (hC k) p) (Z := fun k => Lp V p (puncturedMeasure (C k)))
    (c.deriv J hin) (gluedFunctional P hN) (fun k => (P k).coeff.deriv (P k).jets (P k).inBall)
    (fun k => (P k).functional) e₀ he₀ (fun k => shiftSections (hN.isShiftCut_ins k))
    (fun k => shiftSections (hN.isShiftCut_res k)) (fun k => shiftValue (hN.isShiftCut_ins k))
    (fun k => shiftValue (hN.isShiftCut_res k)) hcN hM₀ hε'.le
    (fun w => sum_shiftSections_ins_res hN w) (fun y => sum_shiftValue_ins_res hN y)
    (fun k => Finset.single_le_sum (fun k _ => ContinuousLinearMap.opNorm_nonneg
      ((e₀ k).symm : Lp V p (puncturedMeasure (C k)) × G k →L[ℝ] puncturedSpace R (hC k) p))
      (Finset.mem_univ k))
    (fun k => (hb T hT hN k).1) (fun k => (hb T hT hN k).2.2.2) (fun k => (hcom k).1)
    (fun k => (hcom k).2)
    (fun k => (gluedFunctional_ins P hN (by cases k <;> assumption)).1)
    (fun i j x hij => (gluedFunctional_ins P hN (k := j) (by cases j <;> assumption)).2 i hij x)
    (fun k w => rfl) (by rwa [Fintype.card_bool, Nat.cast_two])
  exact ⟨E, hE, hEn.trans_eq (by simp)⟩

end FloerAnalysis.Punctured
