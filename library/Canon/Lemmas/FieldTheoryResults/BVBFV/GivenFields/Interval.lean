/-
A segment with given residual fields glued to another segment.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Glued.Formal
import Canon.Lemmas.QuantisationTheory.BVBFV.CutInterval
import Canon.Lemmas.FieldTheoryResults.BVBFV.FreeInterval
import Canon.Lemmas.FieldTheoryResults.BVBFV.GivenFields.EndFields
import Canon.Lemmas.FieldTheoryResults.BVBFV.GivenFields.NoSpectators
import Canon.Lemmas.FieldTheoryResults.BVBFV.GluedIntervals.AnyFields
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeamPairing.Point

/-!
# Given residual fields on a segment

A segment with any residual fields is glued at its right end to a segment without residual fields.
The states are paired along the seam on the given residual fields, cohomological or not, and one BV
pushforward integrates these out afterwards.

## Main results

* `FieldTheoryResults.BVBFV.GivenFields.isSeriesSeamPairing_segment`: the pairing with the segment glued on.
* `FieldTheoryResults.BVBFV.GivenFields.exists_pairing_pushforward`: any residual fields on a segment.
* `FieldTheoryResults.BVBFV.GivenFields.exists_pairing_fields`: the residual fields `t` and `dt`.
-/

open Set
open scoped Manifold ContDiff
open BVBFV FieldTheoryResults.BVBFV IntervalModel IntervalPropagator QuantisationTheory.BVBFV
  QuantisationTheory.BVBFV.SegmentGluing

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV.GivenFields

variable (c₀ : ResidualBases mixedGauge)

/-- Two copies of the field at the right end give zero. -/
theorem apply_replicate_eq_zero {ρ : Type} {deg : ρ → ℕ} {f : List (SegmentPoint deg) → StateRing}
    (hf : f ∈ formalFunctionals _ StateRing) (pre : List (SegmentPoint deg)) {k : ℕ} (hk : 2 ≤ k) :
    f (pre ++ List.replicate k rightPoint) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact eq_zero_of_odd_twice hf pre _ (x := rightPoint) ⟨-1, rfl⟩

/-- The state of the segment without residual fields on copies of the field at the right end. -/
theorem segmentState_replicate (k : ℕ) : segmentState c₀ (List.replicate k rightPoint) =
    if k = 0 then 1 else 0 := by
  match k with
  | 0 => exact (segmentSeries_nil c₀ c₀).trans (if_pos rfl).symm
  | 1 => exact (segmentState_single c₀ false rightField).trans (if_neg one_ne_zero).symm
  | k + 2 => exact (apply_replicate_eq_zero (deg := c₀.gaugeData.deg) (segmentState_mem c₀) []
      (Nat.le_add_left 2 k)).trans (if_neg (by omega)).symm

/-- The same with a field at the left end. -/
theorem segmentState_cons_replicate (k : ℕ) :
    segmentState c₀ (leftPoint :: List.replicate k rightPoint) =
      if k = 1 then PowerSeries.C (hbarMonomial (-Complex.I) (-1)) else 0 := by
  match k with
  | 0 => exact (segmentState_single c₀ true leftField).trans (if_neg zero_ne_one).symm
  | 1 =>
    refine PowerSeries.ext fun K => ?_
    rw [if_pos rfl, PowerSeries.coeff_C]
    rcases K with _ | K
    · refine (coeff_segmentState_pair c₀ rightField leftField).trans ?_
      rw [if_pos rfl]
      refine congrArg (hbarMonomial · (-1)) ?_
      show -Complex.I * (((1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ)) = -Complex.I
      simp
    · exact FreeModel.coeff_feynmanState_succ _ _ _ _ _ K
  | k + 2 => exact (apply_replicate_eq_zero (deg := c₀.gaugeData.deg) (segmentState_mem c₀)
      [leftPoint] (Nat.le_add_left 2 k)).trans (if_neg (by omega)).symm

variable {ρ : Type} {deg : ρ → ℕ} {Ψ : List (SegmentPoint deg) → StateRing}
  (hΨ : Ψ ∈ formalFunctionals _ StateRing) (hw : ∀ l, (∃ x ∈ l, IsLongWord x) → Ψ l = 0)
include hΨ hw

/-- **A segment glued on is not seen:** the integral over the fields at the seam moves a field at
the right end of the second segment to the right end of the first. -/
theorem apply_append_sameField [IsEmpty c₀.gaugeData.Res] (a : List (SegmentPoint deg))
    (c : List (SegmentPoint c₀.gaugeData.deg)) (hc : ∀ x ∈ c, IsRightField x) :
    Ψ (a ++ c.map sameField) = Ψ a * segmentState c₀ c + PowerSeries.C (hbarMonomial (Complex.I *
      (((GradedSpace.listDegree _ a).negOnePow : ℤˣ) : ℤ)) 1) *
        (Ψ (rightPoint :: a) * segmentState c₀ (leftPoint :: c)) := by
  have hw₀ : ∀ l, (∃ x ∈ l, IsLongWord x) → segmentState c₀ l = 0 := fun l hl =>
    eq_zero_of_isLongWord (isWordSymmetric_feynmanState_gaugeData c₀ _) hl
  have h0 : ∀ x ∈ c.map (sameField (deg := deg)), IsRightField x := fun x hx => by
    obtain ⟨⟨z | z, α⟩, hz, rfl⟩ := List.mem_map.1 hx
    · exact isEmptyElim z.2.2
    · exact hc _ hz
  have h1 := apply_append_of_isRightField hΨ hw _ h0 a
  have h2 := apply_append_of_isRightField (deg := c₀.gaugeData.deg) (segmentState_mem c₀) hw₀ c hc
    []
  have h3 := apply_append_of_isRightField (deg := c₀.gaugeData.deg) (segmentState_mem c₀) hw₀ c hc
    [leftPoint]
  have h4 : (c.map (sameField (deg := deg))).map endValue = c.map endValue := by
    rw [List.map_map]
    refine List.map_congr_left fun x _ => ?_
    obtain ⟨z | z, α⟩ := x
    · exact isEmptyElim z.2.2
    · rfl
  rw [h4, List.length_map] at h1
  have h5 : segmentState c₀ c = (c.map endValue).prod • (if c.length = 0 then 1 else 0) :=
    h2.trans (congrArg _ (segmentState_replicate c₀ _))
  have h6 : segmentState c₀ (leftPoint :: c) = (c.map endValue).prod •
      (if c.length = 1 then PowerSeries.C (hbarMonomial (-Complex.I) (-1)) else 0) :=
    h3.trans (congrArg _ (segmentState_cons_replicate c₀ _))
  rw [h1, h5, h6, mul_smul_comm, mul_smul_comm, mul_smul_comm, ← smul_add]
  refine congrArg _ ?_
  match c.length with
  | 0 => simp
  | 1 =>
    have h7 := formalFunctionals_perm_cons hΨ a [] rightPoint
    rw [List.append_nil] at h7
    have h8 : koszulSign StateRing (GradedSpace.listDegree _ a) (GradedSpace.degree _ (rightPoint
        (deg := deg)).1) = PowerSeries.C (hbarMonomial
          (((GradedSpace.listDegree _ a).negOnePow : ℤˣ) : ℤ) 0) := by
      show ((((GradedSpace.listDegree _ a * -1).negOnePow : ℤˣ) : ℤ) : StateRing) = _
      rw [mul_neg_one, Int.negOnePow_neg, hbarMonomial, LaurentPolynomial.T_zero, mul_one,
        map_intCast, map_intCast]
    rw [if_neg one_ne_zero, if_pos rfl, mul_zero, zero_add, mul_left_comm, ← map_mul,
      hbarMonomial_mul, mul_comm]
    refine h7.trans ?_
    rw [h8]
    refine congrArg (fun z => PowerSeries.C (hbarMonomial z 0) * _) ?_
    linear_combination (((GradedSpace.listDegree _ a).negOnePow : ℤˣ) : ℤ) * Complex.I_sq
  | k + 2 =>
    rw [apply_replicate_eq_zero hΨ a (Nat.le_add_left 2 k)]
    simp

omit hΨ hw

section Variables

variable {τ : Type} [IsEmpty τ] {degτ : τ → ℕ}

/-- Values of a form at one point of a manifold of dimension zero. -/
theorem form_congr {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) N]
    {q : ℕ} (η : (z : N) → TangentSpace (𝓡 0) z [⋀^Fin q]→L[ℝ] ℝ) {z z' : N} (h : z = z')
    (v : Fin q → TangentSpace (𝓡 0) z) (v' : Fin q → TangentSpace (𝓡 0) z') : η z v = η z' v' := by
  subst h
  exact congrArg _ (Subsingleton.elim (α := Fin q → EuclideanSpace ℝ (Fin 0)) _ _)

variable {G : BoundaryGluing (interval leftEnd) (interval leftEnd) (interval leftEnd)} {y : G.S}
  (h₁ : G.seam₁ y = (Sum.inr 0 : Ends)) (h₂ : G.seam₂ y = (Sum.inl 0 : Ends))
  (ho₁ : G.outer (Sum.inl 0 : Ends) = Sum.inl (Sum.inl 0 : Ends))
  (ho₂ : G.outer (Sum.inr 0 : Ends) = Sum.inr (Sum.inr 0 : Ends))
include ho₁ ho₂

include h₁ in
/-- A variable of the first segment is the same on the whole. -/
theorem dropEmpty_leftOuter {x : SegmentPoint deg} (hx : IsOffSeam G.seam₁ x) :
    dropEmpty (leftOuter (deg₁ := degτ) G x) = x := by
  obtain ⟨⟨b, i, r⟩ | ⟨inA, I, q⟩, α⟩ := x
  · rfl
  · refine congrArg (Sigma.mk (Sum.inr (inA, I, q))) (Subtype.ext (funext fun z =>
      ContinuousAlternatingMap.ext fun v => ?_))
    change sideForms 0 Ends (bif inA then leftEnd else leftEndᶜ) q at α
    refine (Manifold.pullback_apply ..).trans ?_
    rcases z with z | z <;> obtain rfl := Subsingleton.elim z 0
    · exact form_congr _ ho₁ _ _
    · have h : α.1 (Sum.inr 0) = 0 := h₁ ▸ hx y
      exact (form_congr _ ho₂ _ v).trans (congrArg
        (fun β : EuclideanSpace ℝ (Fin 0) [⋀^Fin q]→L[ℝ] ℝ => β v) h).symm

include h₂ in
/-- A field of the second segment is the same on the whole. -/
theorem dropEmpty_rightOuter {x : SegmentPoint degτ} (hx : IsOffSeam G.seam₂ x) :
    dropEmpty (deg := deg) (rightOuter (deg₂ := deg) G x) = sameField x := by
  obtain ⟨⟨b, i, r⟩ | ⟨inA, I, q⟩, α⟩ := x
  · exact isEmptyElim r
  · refine congrArg (Sigma.mk (Sum.inr (inA, I, q))) (Subtype.ext (funext fun z =>
      ContinuousAlternatingMap.ext fun v => ?_))
    change sideForms 0 Ends (bif inA then leftEnd else leftEndᶜ) q at α
    refine (Manifold.pullback_apply ..).trans ?_
    rcases z with z | z <;> obtain rfl := Subsingleton.elim z 0
    · have h : α.1 (Sum.inl 0) = 0 := h₂ ▸ hx y
      exact (form_congr _ ho₁ _ v).trans (congrArg
        (fun β : EuclideanSpace ℝ (Fin 0) [⋀^Fin q]→L[ℝ] ℝ => β v) h).symm
    · exact form_congr _ ho₂ _ _

end Variables

section Pairing

variable [IsEmpty c₀.gaugeData.Res]
  {G : BoundaryGluing (interval leftEnd) (interval leftEnd) (interval leftEnd)} [Subsingleton G.S]
  {y : G.S} (h₁ : G.seam₁ y = (Sum.inr 0 : Ends)) (h₂ : G.seam₂ y = (Sum.inl 0 : Ends))
  (hsign : pointSign G.seamOrientation y = 1)
  (ho₁ : G.outer (Sum.inl 0 : Ends) = Sum.inl (Sum.inl 0 : Ends))
  (ho₂ : G.outer (Sum.inr 0 : Ends) = Sum.inr (Sum.inr 0 : Ends))
include hΨ hw h₁ h₂ hsign ho₁ ho₂

/-- **A segment without residual fields glued to the right end changes nothing**: the pairing of a
functional with its state is the functional. -/
theorem isSeriesSeamPairing_segment : IsSeriesSeamPairing (deg₁ := c₀.gaugeData.deg) G Ψ
    (segmentState c₀) fun l => Ψ (l.map dropEmpty) := by
  refine isSeriesSeamPairing_iff_outer.2 ⟨comp_dropEmpty_mem hΨ, fun a c ha hc => ?_⟩
  have hl : (a.map (leftOuter G) ++ c.map (rightOuter G)).map dropEmpty = a ++ c.map sameField := by
    refine (List.map_append ..).trans (congrArg₂ _ ?_ ?_)
    · exact (List.map_map ..).trans ((List.map_congr_left fun x hx =>
        dropEmpty_leftOuter h₁ ho₁ ho₂ (ha x hx)).trans (List.map_id a))
    · exact (List.map_map ..).trans (List.map_congr_left fun x hx =>
        dropEmpty_rightOuter h₂ ho₁ ho₂ (hc x hx))
  have hc' : ∀ x ∈ c, IsRightField x := fun x hx => by
    have h := hc x hx
    obtain ⟨⟨b, i, r⟩ | ⟨inA, I, q⟩, α⟩ := x
    · exact isEmptyElim r
    · change sideForms 0 Ends (bif inA then leftEnd else leftEndᶜ) q at α
      have h' : α.1 (Sum.inl 0) = 0 := h₂ ▸ h y
      exact h'
  have h := isSeamIntegral_point y hΨ (segmentState_mem c₀) (b := rightField) (b' := leftField)
    (fun z hz => rightField_eq_zero fun h => hz ⟨y, h₁.trans h.symm⟩) (rightField_apply h₁)
    (fun z hz => leftField_eq_zero fun h => hz ⟨y, h₂.trans h.symm⟩) (leftField_apply h₂) a c
  rw [hsign, Complex.ofReal_one, one_mul] at h
  exact ((congrArg Ψ hl).trans (apply_append_sameField c₀ hΨ hw a c hc')).symm ▸ h

end Pairing

section Example

open GluedIntervals

variable {V : BFLikeTheory 0 (interval leftEnd).M (1 : Unit → ℤ)}
  (hV : V.toInteraction = FreeModel.freeFamily 0 Unit (interval leftEnd))
  (W : ResidualSpace (interval leftEnd)) {s : Set Ends} (hs : s = leftEnd)
  (G : BoundaryGluing (interval leftEnd) (interval leftEnd) (interval s)) [Subsingleton G.S]
  {gf : GaugeFixing (interval s)} (c : ResidualBases gf)
  {y : G.S} (h₁ : G.seam₁ y = (Sum.inr 0 : Ends)) (h₂ : G.seam₂ y = (Sum.inl 0 : Ends))
  (hsign : pointSign G.seamOrientation y = 1)
  (ho₁ : G.outer (Sum.inl 0 : Ends) = Sum.inl (Sum.inl 0 : Ends))
  (ho₂ : G.outer (Sum.inr 0 : Ends) = Sum.inr (Sum.inr 0 : Ends))

include hV hs h₁ h₂ hsign ho₁ ho₂ in
/-- **Given residual fields are paired first and integrated out afterwards.**  The state of a
segment on any residual fields is paired with that of a segment glued to its right end.  On residual
fields the pairing has the values of the given state, and one BV pushforward gives the state of the
whole segment: one without fields and `-i/ħ` times the values on a field at either end. -/
theorem exists_pairing_pushforward : ∃ Ψ F M L Φ, W.IsState V Ψ ∧
    IsSeriesSeamPairing (deg₁ := c₀.gaugeData.deg) G Ψ (segmentSeries c₀ c₀) F ∧
    (∀ l : List (Bool × Unit × W.Res),
      F (l.map fun x => ⟨Sum.inl (x.1, x.2.1, Sum.inl x.2.2), (1 : ℝ)⟩) =
        Ψ (l.map fun x => ⟨Sum.inl x, (1 : ℝ)⟩)) ∧
    IsSeriesPushforward 0 (interval s).aPart (Sum.elim W.deg c₀.gaugeData.deg) c.gaugeData.deg M L F
      Φ ∧
    Φ [] = 1 ∧ ∀ (α : sideForms 0 (interval s).N s 0) (β : sideForms 0 (interval s).N sᶜ 0),
      Φ [boundaryField c.gaugeData true α, boundaryField c.gaugeData false β] =
        PowerSeries.C (hbarMonomial (-Complex.I *
          ((α.1 (Sum.inl 0 : Ends) ![] : ℂ) * (β.1 (Sum.inr 0 : Ends) ![] : ℂ))) (-1)) := by
  subst hs
  have := isEmpty_res c₀
  obtain ⟨-, -, Ψ₀, hΨ₀, -⟩ := exists_isPushforward_segment c₀ hV W
  obtain ⟨z, e, hκ, -⟩ := isState_iff.1 hΨ₀
  obtain ⟨R, K, Ψ, Φ, hΨ, hΦ⟩ :=
    StatementNotions.BVBFV.exists_isPushforward_componentSubspace (isUnimodular_free hV) hκ c
  obtain rfl := isPushforward_componentSubspace_eq c₀ c hV hΨ hΦ
  have hw : ∀ l, (∃ x ∈ l, IsLongWord x) → Ψ l = 0 := fun l hl => by
    obtain ⟨z, e, -, rfl⟩ := isState_iff.1 hΨ
    rw [Pi.smul_apply, state_eq_zero_of_isLongWord W hl, smul_zero]
  have hF := isSeriesSeamPairing_segment c₀ hΦ.2.1 hw h₁ h₂ hsign ho₁ ho₂
  refine ⟨Ψ, _, _, _, _, hΨ, ?_, fun l => ?_, isSeriesPushforward_dropEmpty hΦ.2,
    segmentSeries_nil c₀ c, fun α β => ?_⟩
  · have h : segmentSeries c₀ c₀ = segmentState c₀ := funext fun l => by
      refine congrArg (segmentState c₀) ((List.map_congr_left fun x _ => ?_).trans (List.map_id l))
      obtain ⟨x | a, v⟩ := x
      exacts [isEmptyElim x.2.2, rfl]
    rwa [h]
  · exact congrArg Ψ (List.map_map ..)
  · refine PowerSeries.ext fun k => ?_
    rw [PowerSeries.coeff_C]
    rcases k with _ | k
    · exact (coeff_segmentState_pair c₀ β α).trans (if_pos rfl).symm
    · exact (coeff_segmentSeries_succ c₀ c _ k).trans (if_neg k.succ_ne_zero).symm

open FreeInterval

/-- The state of a segment with the residual fields `t` and `dt` depends on them. -/
theorem state_coordinates_ne_zero {Ψ} (h : fields.IsState (free _) Ψ) : Ψ coordinates ≠ 0 := by
  have h1 (a : (fields.fields Unit).Point) : fields.freeAction Unit [a] = 0 := by
    rcases a with ⟨x | x, v⟩ <;> rfl
  have h2 : fields.freeAction Unit coordinates = PowerSeries.C (hbarMonomial Complex.I (-1)) := by
    refine (congrArg (fun t : ℝ => PowerSeries.C
      (hbarMonomial (Complex.I * (1 * 1 * t : ℝ)) (-1))) actionCoefficient_coordinates).trans ?_
    simp
  obtain ⟨T, hT, rfl⟩ := h
  obtain ⟨z, e, rfl, hκ⟩ := hasTorsion_iff.1 hT
  rw [Fintype.card_unit, pow_one, Pi.smul_apply, coordinates, mul_exponential_pair _ h1,
    ← coordinates, graphSum_coordinates, h2, graphSum_nil, mul_one, zero_add, smul_eq_mul,
    ← map_mul, hbarMonomial_mul]
  intro h0
  have h3 := congrArg (fun p : StateRing => (PowerSeries.coeff 0 p).coeff (e + -1)) h0
  have h4 := Supplements.ResidualTorsion.ne_zero_of_isTorsionFactor hκ
  simp [coeff_hbarMonomial, h4] at h3

/-- **Example:** the state of a segment with the residual fields `t` and `dt`, which are not
cohomological, is paired with that of a segment glued to its right end.  The pairing depends on `t`
and `dt`, and one BV pushforward integrates them out: the result is one without fields and `-i/ħ`
times the values on a field at either end, as is the state of the whole segment. -/
theorem exists_pairing_fields {gf : GaugeFixing (interval (gluedPart leftEnd leftEnd))}
    (c : ResidualBases gf) : ∃ Ψ₂ Ψ₁ F M L Φ,
      fields.IsState (free _) Ψ₂ ∧ nothing.IsState (free _) Ψ₁ ∧
      IsSeriesSeamPairing (deg₂ := fields.deg) (deg₁ := nothing.deg)
        QuantisationTheory.CutInterval.cutInterval Ψ₂ Ψ₁ F ∧
      F [⟨Sum.inl (true, (), Sum.inl (0 : Fin 2)), (1 : ℝ)⟩,
        ⟨Sum.inl (false, (), Sum.inl (1 : Fin 2)), (1 : ℝ)⟩] ≠ 0 ∧
      IsSeriesPushforward 0 (interval (gluedPart leftEnd leftEnd)).aPart
        (Sum.elim fields.deg nothing.deg) c.gaugeData.deg M L F Φ ∧
      Φ [] = 1 ∧ ∀ (α : sideForms 0 (interval (gluedPart leftEnd leftEnd)).N
          (gluedPart leftEnd leftEnd) 0)
        (β : sideForms 0 (interval (gluedPart leftEnd leftEnd)).N (gluedPart leftEnd leftEnd)ᶜ 0),
        Φ [boundaryField c.gaugeData true α, boundaryField c.gaugeData false β] =
          PowerSeries.C (hbarMonomial (-Complex.I *
            ((α.1 (Sum.inl 0 : Ends) ![] : ℂ) * (β.1 (Sum.inr 0 : Ends) ![] : ℂ))) (-1)) := by
  have : Subsingleton QuantisationTheory.CutInterval.cutInterval.S :=
    inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
  obtain ⟨Ψ, F, M, L, Φ, hΨ, hF, h, hΦ, h1, h2⟩ := exists_pairing_pushforward
    IntervalWitness.acyclicBases (V := free _) rfl fields gluedPart_leftEnd
    QuantisationTheory.CutInterval.cutInterval c (y := (0 : EuclideanSpace ℝ (Fin 0))) rfl rfl
    (pointSign_euclidean _) rfl rfl
  exact ⟨Ψ, _, F, M, L, Φ, hΨ, (isState_segment_iff _ rfl).2 rfl, hF, fun h0 =>
    state_coordinates_ne_zero hΨ ((h [(true, (), (0 : Fin 2)), (false, (), (1 : Fin 2))]).symm.trans
      h0), hΦ, h1, h2⟩

end Example

end FieldTheoryResults.BVBFV.GivenFields
