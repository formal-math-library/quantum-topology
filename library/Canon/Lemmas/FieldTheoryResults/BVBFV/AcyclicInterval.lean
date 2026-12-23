/-
The free interval with two residual fields integrated out.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.BFHiddenFaces
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Composition
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.HomotopyTensor
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Independence
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Pushforward
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Reduced.Segment
import Canon.Lemmas.FieldTheoryResults.BVBFV.FreeInterval
import Canon.Lemmas.FieldTheoryResults.BVBFV.State

/-!
# Integrating out two residual fields of the interval

The residual fields `t` and `dt` of the interval are acyclic.  When they are integrated out, the
propagator of the free theory between the two ends changes its sign.

## Main results

* `FieldTheoryResults.BVBFV.FreeInterval.exists_isPushforwardState`
* `FieldTheoryResults.BVBFV.FreeInterval.isPushforwardState_values`
-/

open scoped Manifold ContDiff
open Module Set

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV.FreeInterval

open _root_.BVBFV IntervalModel IntervalPropagator QuantisationTheory.BVBFV
open IntervalWitness (acyclicBases acyclicMatrix)

/-- The coordinate of `t`. -/
def atT : fields.Res := (0 : Fin 2)

/-- The coordinate of `dt`. -/
def atDt : fields.Res := (1 : Fin 2)

/-- They are different. -/
theorem atT_ne_atDt : atT ≠ atDt := fun h => absurd (congrArg Fin.val h) Nat.zero_ne_one

/-- There are no others. -/
theorem residual_cases (r : fields.Res) : r = atT ∨ r = atDt :=
  match r with
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

/-- The differential sends `t` to `dt` and `dt` to zero. -/
theorem differential_residual :
    fields.differential atT atT = 0 ∧ fields.differential atT atDt = 1 ∧
      fields.differential atDt atT = 0 ∧ fields.differential atDt atDt = 0 :=
  ⟨IntervalWitness.residualDifferential_zero.1, IntervalWitness.residualDifferential_zero.2,
    IntervalWitness.residualDifferential_one 0, IntervalWitness.residualDifferential_one 1⟩

/-- The form degrees. -/
theorem deg_residual : fields.deg atT = 0 ∧ fields.deg atDt = 1 := ⟨rfl, rfl⟩

/-- The four coordinates. -/
theorem residual_coord_cases (y : Bool × Unit × fields.Res) :
    y = (true, (), atT) ∨ y = (false, (), atT) ∨ y = (true, (), atDt) ∨ y = (false, (), atDt) := by
  obtain ⟨b, ⟨⟩, r⟩ := y
  rcases residual_cases r with rfl | rfl <;> cases b <;> simp

/-- Their degrees. -/
theorem residual_degree_values :
    coordinateDegree (ι := Unit) fields.deg (true, (), atT) = 1 ∧
      coordinateDegree (ι := Unit) fields.deg (false, (), atT) = -2 ∧
      coordinateDegree (ι := Unit) fields.deg (true, (), atDt) = 0 ∧
      coordinateDegree (ι := Unit) fields.deg (false, (), atDt) = -1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A coordinate is determined by its degree. -/
theorem coordinate_eq_of_degree {y y' : Bool × Unit × fields.Res}
    (h : coordinateDegree (ι := Unit) fields.deg y = coordinateDegree (ι := Unit) fields.deg y') :
    y = y' := by
  obtain ⟨d₀, d₀', d₁, d₁'⟩ := residual_degree_values
  rcases residual_coord_cases y with rfl | rfl | rfl | rfl <;>
    rcases residual_coord_cases y' with rfl | rfl | rfl | rfl <;>
      simp_all

open scoped Classical in
/-- The kernel of the homotopy that removes `t` and `dt`. -/
def removal (r s : fields.Res) : ℝ := if r = atT ∧ s = atDt then -1 else 0

open scoped Classical in
/-- The action of `t` and `dt` as a matrix. -/
theorem actionMatrix_residual (y z : Bool × Unit × fields.Res) :
    actionMatrix fields Unit y z = if y = (true, (), atT) ∧ z = (false, (), atDt) then 1 else
      if y = (false, (), atDt) ∧ z = (true, (), atT) then -1 else 0 := by
  obtain ⟨D₀₀, D₀₁, D₁₀, D₁₁⟩ := differential_residual
  obtain ⟨g₀, g₁⟩ := deg_residual
  rcases residual_coord_cases y with rfl | rfl | rfl | rfl <;>
    rcases residual_coord_cases z with rfl | rfl | rfl | rfl <;>
      simp [actionMatrix, ResidualSpace.actionCoefficient, koszulSign, D₀₀, D₀₁, D₁₀, D₁₁, g₀, g₁,
        atT_ne_atDt, atT_ne_atDt.symm]

/-- No line of a fibre integral over `t` and `dt` has a part along the even coordinate. -/
theorem line_atDt {inst : DecidableEq Unit} {m : ℕ} {de : Fin m → ℤ}
    {e : Fin m → Bool × Unit × fields.Res → ℝ} {q : Matrix (Fin m) (Fin m) ℝ}
    (he : ∀ r y, coordinateDegree fields.deg y ≠ de r → e r y = 0)
    (hact : ∀ r s, @actionValue _ _ _ inst _ fields (e r) (e s) = q r s) (hdet : q.det ≠ 0)
    (r : Fin m) : e r (true, (), atDt) = 0 := by
  have d₁ := residual_degree_values.2.2.1
  by_contra hne
  have hr : de r = 0 := (not_not.1 fun h => hne (he r _ fun h' => h (h'.symm.trans d₁)))
  refine hdet (Matrix.det_eq_zero_of_row_eq_zero r fun s => ?_)
  rw [← hact]
  refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z _ => ?_
  rcases eq_or_ne y (true, (), atDt) with rfl | hy
  · refine mul_eq_zero_of_right _ ?_
    rcases residual_coord_cases z with rfl | rfl | rfl | rfl <;>
      simp [ResidualSpace.actionCoefficient, differential_residual.2.2]
  · rw [he r y fun h => hy (coordinate_eq_of_degree (h.trans (hr.trans d₁.symm))), zero_mul,
      zero_mul]

open scoped Classical in
/-- **The contraction of a fibre integral over `t` and `dt` does not depend on the lines.** -/
theorem contractionTensor_acyclic {m : ℕ} {e : Fin m → Bool × Unit × fields.Res → ℝ}
    {q : Matrix (Fin m) (Fin m) ℝ} (he : ∀ r, e r (true, (), atDt) = 0)
    (hc : IsHomotopyTensor fields nothing acyclicMatrix
      (contractionTensor e q)) :
    contractionTensor e q = kernelTensor Unit fields removal := by
  obtain ⟨d₀, d₀', d₁, d₁'⟩ := residual_degree_values
  have : IsEmpty nothing.Res := inferInstanceAs (IsEmpty acyclicBases.gaugeData.Res)
  have h1 := congrFun (congrFun hc.homotopy (false, (), atT)) (true, (), atT)
  have h2 := congrFun (congrFun hc.homotopy (true, (), atDt)) (false, (), atDt)
  rw [Matrix.add_apply, Matrix.mul_assoc, pairingMatrix_mul_apply, mul_pairingMatrix_apply,
    Matrix.sub_apply] at h1 h2
  simp [Matrix.mul_apply, actionMatrix_residual, atT_ne_atDt, atT_ne_atDt.symm, pairingMatrix,
    QuantisationTheory.BVBFV.pairingSign, koszulSign, deg_residual.1, deg_residual.2] at h1 h2
  have h3 : contractionTensor e q (true, (), atDt) (true, (), atDt) = 0 := by
    simp [contractionTensor, Matrix.mul_apply, he]
  ext y z
  rcases residual_coord_cases y with rfl | rfl | rfl | rfl <;>
    rcases residual_coord_cases z with rfl | rfl | rfl | rfl <;>
      first
        | refine (hc.homogeneous _ _ ?_).trans ?_
          · simp [d₀, d₀', d₁, d₁']
          · simp [kernelTensor, removal, atT_ne_atDt, atT_ne_atDt.symm]
        | simp [h1, h2, h3, kernelTensor, removal, deg_residual.1]

/-- **Integrating out `t` and `dt` changes the propagator:** on boundary fields every fibre integral
of the state is the state with the shifted propagator. -/
theorem coeff_fibreIntegral_acyclic
    {Ψ₀ : List (compositeSpace 0 (interval leftEnd).N Unit nothing.Res
      (interval leftEnd).aPart nothing.deg).Point → StateRing}
    {κ₀ : LaurentSeries ℂ}
    (h : ∃ L, IsFibreIntegral 0 (interval leftEnd).aPart fields.deg nothing.deg
      (componentMatrix Unit acyclicMatrix) L
      (fields.state (free (interval leftEnd)).toInteraction) Ψ₀ κ₀)
    {l : List ((nothing.gaugeData.variables Unit).Point)}
    {l' : List (fields.gaugeData.variables Unit).Point}
    (hl : (substitutionMap (W := fields) (W' := nothing)
      (componentMatrix Unit acyclicMatrix)).choices l = [l']) (K : ℕ) :
    PowerSeries.coeff K (Ψ₀ l) = PowerSeries.coeff K
      (segmentState fields removal (free (interval leftEnd)).toInteraction 1 l') := by
  obtain ⟨_, m, de, e, f, σ, q, g, -, hdeg, horth, hdual, -, -, -, hqq, hdet, -, hg₂, hFg, hΨ, -⟩ :=
    h
  have he := fun r y => (hdeg r y).1
  have hq := fun r s => (hqq r s).2
  have hact := fun r s => actionValue_eq_exponent he hq hg₂ hFg r s
  have hc := isHomotopyTensor_contractionTensor (isResidualReduction_nothing _ _) σ hdeg horth hdual
    hdet hq fun r s => (congrArg (fun i => @actionValue _ _ _ i _ fields (e r) (e s))
      (Subsingleton.elim _ _)).trans (hact r s)
  have h₀ : nothing.residualAction (ι := Unit) = 0 := funext fun k => by
    unfold ResidualSpace.residualAction
    split
    · next x _ _ _ => exact isEmptyElim (α := acyclicBases.gaugeData.Res) x.2.2
    · rfl
  have h1 := eventually_coeff_eq_contractionExp (isResidualReduction_nothing _ _) he
    (fun r x => (horth r x).1) hq hact
    (feynmanState_mem_formalFunctionals fields.deg_le (FreeModel.feynmanStateConverges _ _ _ _)) hFg
    hΨ l K
  have h2 := eventually_coeff_feynmanState_segment (V := (free (interval leftEnd)).toInteraction)
    (K := removal) (fun _ _ _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun t _ =>
      isEmptyElim t) (fun r r' hr => by
      obtain ⟨rfl, rfl⟩ := not_not.1 fun h => hr (if_neg h)
      rfl) K l'
  obtain ⟨N, h3, h4⟩ := (h1.and h2).exists
  rw [h3, h4, contractionTensor_acyclic (line_atDt he hact hdet) hc,
    h₀, exp_zero', one_mul', comap, hl]
  simp

/-- Along the segment the propagator between the ends goes from `-1` to `1`. -/
theorem segmentData_eta_ends (s : ℝ) :
    (segmentData fields removal s).eta ((interval leftEnd).incl (Sum.inr 0 : Ends),
      (interval leftEnd).incl (Sum.inl 0 : Ends)) ![] = 2 * s - 1 := by
  have h : kernelShift fields removal ((interval leftEnd).incl (Sum.inr 0 : Ends),
      (interval leftEnd).incl (Sum.inl 0 : Ends)) ![] = 2 := by
    refine (kernelShift_apply fields removal _ ![]).trans ((Finset.sum_eq_single
      (⟨(atT, atDt), rfl⟩ : NeighbourPair fields) (fun p _ hp => ?_)
      fun h => absurd (Finset.mem_univ _) h).trans ?_)
    · rw [removal, if_neg fun h => hp (Subtype.ext (Prod.ext h.1 h.2)), zero_mul, zero_mul]
    · have hc : crossValue ((fields.chi atT).1 ((interval leftEnd).incl (Sum.inr 0 : Ends)))
          ((fields.chiDual atDt).1 ((interval leftEnd).incl (Sum.inl 0 : Ends))) ![] = 2 := by
        refine (wedgeValue_cons_scalar _ _ _).trans ((congrArg₂ (· * ·) rfl
          ((wedgeValue_cons_scalar _ _ _).trans (mul_one _))).trans ?_)
        show ((1 : unitInterval) : ℝ) * (2 * (1 - ((0 : unitInterval) : ℝ))) = 2
        simp
      rw [hc]
      simp [removal, deg_residual.1]
  have h0 : fields.propagator ((interval leftEnd).incl (Sum.inr 0 : Ends),
      (interval leftEnd).incl (Sum.inl 0 : Ends)) ![] = -1 := by
    show IntervalWitness.residualKernel ((1 : unitInterval), (0 : unitInterval)) = -1
    simp [IntervalWitness.residualKernel, Manifold.IntervalForms.stepAffine]
    norm_num
  show fields.propagator _ ![] + s * kernelShift fields removal _ ![] = _
  rw [h, h0]
  ring

/-- The state along the segment on a `𝔹`-field at the right and an `𝔸`-field at the left end. -/
theorem coeff_segmentState_ends (s : ℝ) (β : sideForms 0 (interval leftEnd).N leftEndᶜ 0)
    (α : sideForms 0 (interval leftEnd).N leftEnd 0) :
    PowerSeries.coeff 0 (segmentState fields removal (free (interval leftEnd)).toInteraction s
      [SegmentGluing.boundaryField fields.gaugeData false β,
        SegmentGluing.boundaryField fields.gaugeData true α]) =
      hbarMonomial (Complex.I * ((2 * s - 1) * ((β.1 (Sum.inr 0 : Ends) ![] : ℂ) *
        (α.1 (Sum.inl 0 : Ends) ![] : ℂ)))) (-1) := by
  classical
  let : Fintype (interval leftEnd).N := inferInstanceAs (Fintype Ends)
  refine (SegmentGluing.coeff_zero_state_pair (G := segmentData fields removal s) _ β α _ _).trans
    ?_
  refine congrArg (hbarMonomial · (-1)) ((congrArg (-Complex.I * ·) (SegmentGluing.sum_ends β α
    fun z z' => ((segmentData fields removal s).eta ((interval leftEnd).incl z,
      (interval leftEnd).incl z') ![] : ℂ))).trans ?_)
  rw [segmentData_eta_ends]
  push_cast
  ring

/-- The torsion of the interval relative to its left end exists in all bases. -/
theorem exists_isRelativeTorsion (k : ℕ → ℕ)
    (b : ∀ p, Basis (Fin (k p)) ℝ ((interval leftEnd).cohomologyA p)) :
    ∃ t, IsRelativeTorsion (interval leftEnd) b t := by
  obtain rfl : k = IntervalEdge.bettiOne := funext fun p => not_not.1 fun h0 => by
    have := (subsingleton_left p).1
    exact (b p).ne_zero ⟨0, Nat.pos_of_ne_zero h0⟩ (Subsingleton.elim _ _)
  rw [show b = IntervalWitness.acyclicClasses from
    funext fun p => Module.Basis.eq_of_apply_eq fun j => j.elim0]
  exact ⟨1, IntervalWitness.isRelativeTorsion_acyclic⟩

/-- **The state has a BV pushforward** to the space without residual fields. -/
theorem exists_isPushforwardState :
    ∃ L φ, fields.IsPushforwardState (free _) nothing acyclicMatrix L φ := by
  obtain ⟨φ, h⟩ := QuantisationTheory.BVBFV.exists_isPushforwardState exists_isRelativeTorsion
    (free _).toInteraction (fun t => isEmptyElim t) (isResidualReduction_nothing _ _)
  exact (isPushforwardState_iff.2 h).imp fun _ h => ⟨φ, h⟩

/-- **Its values:** it is one without fields and `(i/ħ) β α` on a `𝔹`-field `β` and an `𝔸`-field `α`
at the ends. -/
theorem isPushforwardState_values {L φ}
    (h : fields.IsPushforwardState (free _) nothing acyclicMatrix L φ)
    (β : sideForms 0 (interval leftEnd).N leftEndᶜ 0)
    (α : sideForms 0 (interval leftEnd).N leftEnd 0) :
    φ [] = 1 ∧ φ (ends nothing β α) = HahnSeries.single (-1)
      (Complex.I * ((β.1 (Sum.inr 0 : Ends) ![] : ℂ) * (α.1 (Sum.inl 0 : Ends) ![] : ℂ))) := by
  obtain ⟨κ, κ₀, Ψ₀, f, hM, hκ, hF, hf, rfl⟩ := isPushforwardState_iff.1 ⟨L, h⟩
  have hone : κ * κ₀ = 1 := by
    refine isTorsionFactor_unique (isTorsionFactor_mul_fibreConstant hM hκ hF)
      ((isTorsionFactor_ofBases_iff (c := acyclicBases) Unit).2 ⟨IntervalEdge.bettiOne,
        IntervalWitness.acyclicClasses, 1, IntervalWitness.acyclicClasses_match,
        IntervalWitness.isRelativeTorsion_acyclic, ?_⟩)
    simp [torsionOrder, IntervalEdge.bettiOne, phase, phaseExponent]
  rw [hone, one_smul]
  have hval : ∀ {l l'} (_ : (substitutionMap (W := fields) (W' := nothing)
      (componentMatrix Unit acyclicMatrix)).choices l = [l']) {z : ℂ} {d : ℤ},
      PowerSeries.coeff 0 (segmentState fields removal (free _).toInteraction 1 l') =
        hbarMonomial z d → f l = HahnSeries.single d z := fun {l l'} hl {z d} h => by
    ext e
    rw [(hf l e).2, finsum_eq_single _ 0 fun K hK => ?_, coeff_fibreIntegral_acyclic hF hl, h,
      hbarMonomial, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, HahnSeries.coeff_single]
    · simp only [eq_comm]
    · obtain ⟨K, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK
      rw [coeff_fibreIntegral_acyclic hF hl]
      exact congrArg (fun p : LaurentPolynomial ℂ => p.coeff e)
        (FreeModel.coeff_feynmanState_succ _ _ _ _ _ K)
  refine ⟨(hval (l := []) (l' := []) rfl (z := 1) (d := 0) ?_).trans rfl,
    hval (l' := [SegmentGluing.boundaryField fields.gaugeData false β,
      SegmentGluing.boundaryField fields.gaugeData true α]) rfl
        ((coeff_segmentState_ends 1 β α).trans ?_)⟩
  · refine (coeff_zero_feynmanState_empty _ _).trans ?_
    simp [hbarMonomial]
  · push_cast
    ring_nf

end FieldTheoryResults.BVBFV.FreeInterval
