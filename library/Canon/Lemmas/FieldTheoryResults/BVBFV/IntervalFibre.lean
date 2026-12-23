/-
Fibre integrals between the residual fields of the interval in two coordinates.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.FreeTheory
import Canon.Lemmas.FieldTheoryResults.BVBFV.IntervalReduction
import Canon.Lemmas.FieldTheory.BVBFV.PeriodsAgree

/-!
# Changing the coordinate of the interval

Passing from the coordinate of the constant one to that of `a` is a reduction whose fibre
integral restricts and has the factor `|a|⁻¹`; so the torsion factor of the residual fields in the
coordinate of one is the phase, through every reduction.

## Main results

* `FieldTheoryResults.BVBFV.IntervalWitness.isFibreIntegral_scaling`
* `FieldTheoryResults.BVBFV.IntervalWitness.fibreFactor_eq`
* `FieldTheoryResults.BVBFV.IntervalWitness.isTorsionFactor_space_unique`
-/

open scoped Manifold ContDiff Classical
open Module Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV.IntervalWitness

open _root_.BVBFV IntervalModel IntervalEdge

/-- The restriction of a functional to the coordinate of `a`. -/
def scaledRestriction (a : ℝˣ)
    (F : List (compositeSpace 0 (interval ∅).N Unit (space 1).Res (interval ∅).aPart (space 1).deg).Point →
      StateRing)
    (l : List (compositeSpace 0 (interval ∅).N Unit (bases a).gaugeData.Res (interval ∅).aPart
      (bases a).gaugeData.deg).Point) : StateRing :=
  comap (fibreMap 0 (interval ∅).aPart (space 1).deg (bases a).gaugeData.deg
    (fun i : Fin 0 => i.elim0) (fun i => i.elim0) (componentMatrix Unit (scaling a))) F
      (l.map fun x => ⟨Sum.inl x.1, x.2⟩)

/-- Without lines the quadratic exponent is zero. -/
theorem seriesQuadratic_noLines (de : Fin 0 → ℤ) (q : Matrix (Fin 0) (Fin 0) ℝ)
    (W : GradedSpace.{0}) : seriesQuadratic de q W = 0 := funext fun l => by
  match l with
  | [] => simp [seriesQuadratic]
  | [_] => simp [seriesQuadratic]
  | [⟨Sum.inr r, _⟩, _] => exact r.elim0
  | [⟨Sum.inl _, _⟩, _] => simp [seriesQuadratic]
  | _ :: _ :: _ :: _ => simp [seriesQuadratic]

/-- A change of the coordinate is a reduction. -/
theorem isResidualReduction_scaling (a : ℝˣ) :
    IsResidualReduction (space 1) (space a) (scaling a) := by
  refine ⟨fun b t r h => absurd ((deg_point _ r).trans (deg_point _ t).symm) h, fun t t' => ?_,
    fun t s => ?_, fun u s => ?_, fun q c β' β hc h => ?_, fun q c β' β hc h => ?_⟩
  · rw [sum_res, Subsingleton.elim t' t, if_pos rfl]
    exact (Units.val_mul a a⁻¹).symm.trans (by rw [mul_inv_cancel, Units.val_one])
  · exact (Finset.sum_eq_zero fun r _ => mul_zero _).trans
      (Finset.sum_eq_zero fun r _ => zero_mul _).symm
  · exact (Finset.sum_eq_zero fun r _ => mul_zero _).trans
      (Finset.sum_eq_zero fun r _ => zero_mul _).symm
  · refine congrArg _ (Subtype.ext (Subtype.ext (funext fun x =>
      ContinuousAlternatingMap.ext fun w => ?_)))
    rw [(h x w).1, (h x w).2, sum_res, sum_res, sum_res]
    rcases eq_or_ne q 0 with rfl | hq
    · exact (mul_assoc _ _ _).trans (congrArg (c _ * ·) (chi_scaled a x w).symm)
    · simp [hc (point a) (by rw [deg_point]; exact hq.symm)]
  · refine congrArg _ (Subtype.ext (Subtype.ext (funext fun x =>
      ContinuousAlternatingMap.ext fun w => ?_)))
    rw [(h x w).1, (h x w).2, sum_res, sum_res, sum_res]
    rcases eq_or_ne q 1 with rfl | hq
    · exact (mul_assoc _ _ _).trans (congrArg (c _ * ·) (chiDual_scaled a x w).symm)
    · simp [hc (point a) (by rw [deg_point]; exact hq.symm)]

/-- The Berezinian of a change of the coordinate. -/
theorem berezinian_scaling (a : ℝˣ) :
    frameBerezinian (space a).deg (fun i : Fin 0 => i.elim0) (scalingFrame a)
      (componentMatrix Unit (scaling a)) (fun i => i.elim0) (fun i => i.elim0) =
        |(a : ℝ)|⁻¹ / |(a : ℝ)| := by
  let x : Bool → (Bool × Unit × (space a).Res) ⊕ Fin 0 ⊕ Fin 0 := fun b =>
    Sum.inl (b, (), point a)
  have hx : ∀ y : (Bool × Unit × (space a).Res) ⊕ Fin 0 ⊕ Fin 0, y = x false ∨ y = x true := by
    rintro (⟨b, u, r⟩ | i | i)
    · rw [Subsingleton.elim r (point a)]; cases b <;> simp [x]
    · exact i.elim0
    · exact i.elim0
  let fd := frameDegree (ι := Unit) (space a).deg (fun i : Fin 0 => i.elim0)
  have v0 : fd (x false) = -2 := rfl
  have v1 : fd (x true) = 1 := rfl
  have hE : ∀ y : {y // Even (fd y)}, y.1 = x false := fun y => (hx y.1).resolve_right fun e => by
    have := y.2; rw [e, v1] at this; simp at this
  have hO : ∀ y : {y // Odd (fd y)}, y.1 = x true := fun y => (hx y.1).resolve_left fun e => by
    have := y.2; rw [e, v0] at this; simp [Int.odd_iff] at this
  have : Subsingleton {y // Even (fd y)} :=
    ⟨fun y z => Subtype.ext ((hE y).trans (hE z).symm)⟩
  have : Subsingleton {y // Odd (fd y)} := ⟨fun y z => Subtype.ext ((hO y).trans (hO z).symm)⟩
  have key : ∀ {α : Type} {i₁ : Fintype α} {i₂ : DecidableEq α} [Subsingleton α] (A : Matrix α α ℝ)
      (k : α) (c : ℝ), A k k = c → @Matrix.det α i₂ i₁ ℝ _ A = c :=
    fun A k c h => (Matrix.det_eq_elem_of_subsingleton A k).trans h
  rw [frameBerezinian,
    key _ ⟨x false, (by show Even (fd (x false)); rw [v0]; decide)⟩ ((a⁻¹ : ℝˣ) : ℝ),
    key _ ⟨x true, (by show Odd (fd (x true)); rw [v1]; decide)⟩ (a : ℝ)]
  · simp [abs_inv]
  · simp [x, scalingFrame, componentMatrix, scaling]
  · simp [x, scalingFrame, componentMatrix, scaling]

/-- A change of the coordinate has a fibre integral with factor `|a|⁻¹`. -/
theorem isFibreIntegral_scaling (a : ℝˣ)
    {F : List (compositeSpace 0 (interval ∅).N Unit (space 1).Res (interval ∅).aPart (space 1).deg).Point → StateRing}
    (hF : F ∈ formalFunctionals _ StateRing) :
    ∃ L, IsFibreIntegral 0 (interval ∅).aPart (space 1).deg (bases a).gaugeData.deg
      (componentMatrix Unit (scaling a)) L F (scaledRestriction a F)
      (HahnSeries.single 0 ((|(a : ℝ)|⁻¹ : ℝ) : ℂ)) := by
  refine ⟨_, 0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, scalingFrame a,
    Matrix.of fun i => i.elim0,
    comap (fibreMap 0 (interval ∅).aPart (space 1).deg (bases a).gaugeData.deg
      (fun i : Fin 0 => i.elim0) (fun i => i.elim0) (componentMatrix Unit (scaling a))) F, rfl,
    fun r => r.elim0, fun r => r.elim0, fun r => r.elim0, ?_, ?_, ?_, fun r => r.elim0,
    by simp [Matrix.det_isEmpty], ?_, fun r => r.elim0, ?_,
    FreeModel.isSeriesExpectation_noLines _ _ _ _, ?_⟩
  · rw [eq_top_iff, ← (Pi.basisFun ℝ (Bool × Unit × (space 1).Res)).span_eq, Submodule.span_le]
    rintro _ ⟨⟨b, u, r⟩, rfl⟩
    rw [Pi.basisFun_apply, Subsingleton.elim r (point 1)]
    have hc : (if b then (a : ℝ) else ((a⁻¹ : ℝˣ) : ℝ)) ≠ 0 := by split <;> exact Units.ne_zero _
    refine (Submodule.smul_mem_iff _ hc).1 (Submodule.subset_span (Or.inl (Or.inl
      ⟨(b, u, point a), funext fun y => ?_⟩)))
    obtain ⟨b', u', r'⟩ := y
    rw [Subsingleton.elim r' (point 1)]
    by_cases hb : b = b'
    · subst hb; simp [componentMatrix, scaling]
    · simp [componentMatrix, hb, Ne.symm hb]
  · rintro (⟨b, u, r⟩ | i | i)
    · obtain rfl : r = point a := Subsingleton.elim (α := (space a).Res) _ _
      cases b <;> exact Iff.rfl
    · exact i.elim0
    · exact i.elim0
  · simp [Fintype.card_eq_zero]
  · exact comap_mem _ hF
  · rw [seriesQuadratic_noLines, exp_zero, one_mul']
  · have h : |(a : ℝ)|⁻¹ / |(a : ℝ)| = (|(a : ℝ)|⁻¹) ^ 2 := by rw [div_eq_mul_inv, sq]
    refine ((congrArg (gaussianFactor _ _) ((berezinian_scaling a).trans h)).trans ?_).symm
    rw [gaussianFactor, Real.sqrt_sq (inv_nonneg.2 (abs_nonneg _))]
    simp [gaussianNormalisation, Matrix.signature, Matrix.posInertia, Matrix.negInertia,
      Matrix.charpoly, Matrix.det_isEmpty]

/-- **A fibre integral from the coordinate of one to one coordinate, `r` times as large, has the
factor `|r|⁻¹` and keeps the constant term.** -/
theorem fibreFactor_eq {gf : GaugeFixing (interval ∅)} {c : ResidualBases gf}
    {M : Bool → c.gaugeData.Res → (space 1).Res → ℝ} [Subsingleton c.gaugeData.Res]
    (P₀ : c.gaugeData.Res) (hP₀ : c.gaugeData.deg P₀ = 0) {r : ℝ}
    (hA : M true P₀ (point 1) = r) (hB : M false P₀ (point 1) = r⁻¹)
    {F : List (compositeSpace 0 (interval ∅).N Unit (space 1).Res (interval ∅).aPart (space 1).deg).Point → StateRing}
    {Ψ₀ : List (compositeSpace 0 (interval ∅).N Unit c.gaugeData.Res (interval ∅).aPart
      c.gaugeData.deg).Point → StateRing} {κ₀ : LaurentSeries ℂ}
    (hF : ∃ L, IsFibreIntegral 0 (interval ∅).aPart (space 1).deg c.gaugeData.deg
      (componentMatrix Unit M) L F Ψ₀ κ₀) :
    κ₀ = HahnSeries.single 0 ((|r|⁻¹ : ℝ) : ℂ) ∧ Ψ₀ [] = F [] := by
  obtain ⟨_, m, de, e, f, σ, q, g, -, -, -, -, -, hσ, -, -, -, -, -, hF, hexp, hκ₀⟩ := hF
  obtain rfl : m = 0 := by
    have := Fintype.card_congr σ
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
      show Fintype.card c.gaugeData.Res = 1 from
        (Fintype.card_eq_one_iff).2 ⟨P₀, fun y => Subsingleton.elim y P₀⟩,
      show Fintype.card (space 1).Res = 1 from
        (Fintype.card_eq_one_iff).2 ⟨point 1, fun y => Subsingleton.elim y _⟩] at this
    simp at this
    omega
  have hfix : ∀ (bb : Bool) (u : Unit) (y : c.gaugeData.Res),
      σ (Sum.inl (bb, u, y)) = (bb, (), point 1) := by
    intro bb u y
    rcases hz : σ (Sum.inl (bb, u, y)) with ⟨b', u', y'⟩
    rw [Subsingleton.elim y' (point 1)] at hz ⊢
    have hd : ∀ b'' : Bool, coordinateDegree (ι := Unit) (space 1).deg (b'', (), point 1) =
        if b'' then 1 else -2 := fun b'' => by cases b'' <;> rfl
    have hd' : frameDegree (ι := Unit) c.gaugeData.deg de (Sum.inl (bb, u, y)) =
        if bb then 1 else -2 := by
      rw [Subsingleton.elim y P₀]
      cases bb <;> simp [frameDegree, coordinateDegree, hP₀]
    have hp := hσ (Sum.inl (bb, u, y))
    rw [hz, hd', hd] at hp
    cases bb <;> cases b' <;> first | rfl | exact absurd hp (by decide)
  have hBer : frameBerezinian c.gaugeData.deg de σ (componentMatrix Unit M) e f =
      |r|⁻¹ / |r| := by
    let fd := frameDegree (ι := Unit) c.gaugeData.deg de
    have v : fd (Sum.inl (false, (), P₀)) = -2 ∧ fd (Sum.inl (true, (), P₀)) = 1 := by
      simp [fd, frameDegree, coordinateDegree, hP₀]
    have hall : ∀ y : (Bool × Unit × c.gaugeData.Res) ⊕ Fin 0 ⊕ Fin 0,
        y = Sum.inl (false, (), P₀) ∨ y = Sum.inl (true, (), P₀) := by
      rintro (⟨bb, u, y⟩ | i | i)
      · rw [Subsingleton.elim y P₀]; cases bb <;> simp
      · exact i.elim0
      · exact i.elim0
    have hE : ∀ y : {y // Even (fd y)}, y.1 = Sum.inl (false, (), P₀) := fun y =>
      (hall y.1).resolve_right fun h => by
        have := y.2; rw [h, v.2] at this; simp at this
    have hO : ∀ y : {y // Odd (fd y)}, y.1 = Sum.inl (true, (), P₀) := fun y =>
      (hall y.1).resolve_left fun h => by
        have := y.2; rw [h, v.1] at this; simp [Int.odd_iff] at this
    have : Subsingleton {y // Even (fd y)} :=
      ⟨fun y z => Subtype.ext ((hE y).trans (hE z).symm)⟩
    have : Subsingleton {y // Odd (fd y)} :=
      ⟨fun y z => Subtype.ext ((hO y).trans (hO z).symm)⟩
    have key : ∀ {α : Type} {i₁ : Fintype α} {i₂ : DecidableEq α} [Subsingleton α]
        (A : Matrix α α ℝ) (l : α) (d : ℝ), A l l = d → @Matrix.det α i₂ i₁ ℝ _ A = d :=
      fun A l d h => (Matrix.det_eq_elem_of_subsingleton A l).trans h
    rw [frameBerezinian,
      key _ ⟨Sum.inl (false, (), P₀),
        (by show Even (fd _); rw [v.1]; decide)⟩ r⁻¹,
      key _ ⟨Sum.inl (true, (), P₀),
        (by show Odd (fd _); rw [v.2]; decide)⟩ r]
    · rw [abs_inv]
    · simp [hfix, componentMatrix, hA]
    · simp [hfix, componentMatrix, hB]
  refine ⟨?_, ?_⟩
  have hk : κ₀ = HahnSeries.single 0 ((|r|⁻¹ : ℝ) : ℂ) := by
    have h : |r|⁻¹ / |r| = |r|⁻¹ ^ 2 := by rw [div_eq_mul_inv, sq]
    refine hκ₀.trans ((congrArg (gaussianFactor _ _) (hBer.trans h)).trans ?_)
    rw [gaussianFactor, Real.sqrt_sq (inv_nonneg.2 (abs_nonneg _))]
    simp [gaussianNormalisation, Matrix.signature, Matrix.posInertia, Matrix.negInertia,
      Matrix.charpoly, Matrix.det_isEmpty]
  · exact hk
  have hg : g [] = F [] := by
    have e := congrFun hF []
    rw [seriesQuadratic_noLines, exp_zero, one_mul'] at e
    exact e.symm.trans (by simp [comap, GradedMap.choices])
  refine PowerSeries.ext fun K => ?_
  rw [(hexp [] K).2, finsum_eq_single _ 0 fun j hj => ?_]
  · simp [hg, hbarMonomial]
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    simp [Function.iterate_succ_apply', seriesContraction]

/-- With the factor `|a|⁻¹` the phase becomes the torsion factor in the coordinate of `a`. -/
theorem isTorsionFactor_bases (a : ℝˣ) :
    FieldTheoryResults.BVBFV.IsTorsionFactor (bases a) (Fintype.card Unit)
      (HahnSeries.single 0 (phase 1 1 bettiNone) *
        HahnSeries.single 0 ((|(a : ℝ)|⁻¹ : ℝ) : ℂ)) := by
  refine ⟨bettiNone, basesNone a.ne_zero, |(a : ℝ)|⁻¹, bases_match a,
    isRelativeTorsion a.ne_zero, ?_⟩
  refine HahnSeries.single_mul_single.trans ?_
  simp [torsionOrder, Finset.sum_range_succ, bettiNone]

/-- The phase is the torsion factor in the coordinate of one, through every coordinate. -/
theorem isTorsionFactor_space (a : ℝˣ) :
    (space 1).IsTorsionFactor Unit (HahnSeries.single 0 (phase 1 1 bettiNone)) := by
  refine ⟨IntervalModel.gauge, bases a, scaling a, scaledRestriction a one,
    HahnSeries.single 0 ((|(a : ℝ)|⁻¹ : ℝ) : ℂ), ?_, ?_, ?_⟩
  · exact isResidualReduction_scaling a
  · rw [residualAction_space, exp_zero]
    exact isFibreIntegral_scaling a one_mem
  · exact isTorsionFactor_bases a

/-- The torsion factor of the interval does not depend on the reduction. -/
theorem isTorsionFactor_space_unique {κ : LaurentSeries ℂ}
    (H : (space 1).IsTorsionFactor Unit κ) : κ = HahnSeries.single 0 (phase 1 1 bettiNone) := by
  obtain ⟨gf, c, M, Ψ₀, κ₀, hR, hF, k, b, t, hb, ht, hκ⟩ := H
  obtain rfl : k = bettiNone := funext fun p => by
    simpa using Fintype.card_congr ((b p).indexEquiv (basesNone one_ne_zero p))
  obtain ⟨r, hr⟩ := (IntervalForms.bijective_smul_classOne (s := (∅ : Set Ends)) rfl).2
    (b 0 ⟨0, Nat.one_pos⟩)
  replace hr : r • oneClass = b 0 ⟨0, Nat.one_pos⟩ := hr
  have r_ne : r ≠ 0 := fun h0 => (b 0).ne_zero _ (by rw [← hr, h0, zero_smul])
  obtain rfl : b = basesNone r_ne := by
    funext p
    refine Basis.eq_of_apply_eq fun j => ?_
    rcases p with _ | _ | p
    · rw [@Subsingleton.elim (Fin 1) _ j ⟨0, Nat.one_pos⟩]
      exact hr.symm.trans (basesNone_apply r_ne _).symm
    all_goals exact j.elim0
  obtain rfl := ht.unique (isRelativeTorsion r_ne)
  obtain ⟨e₀, he₀⟩ := hb 0
  obtain ⟨e₁, -⟩ := hb 1
  let P₀ : c.gaugeData.Res := ⟨0, Fin.cast e₀ ⟨0, Nat.one_pos⟩⟩
  have hres : ∀ y : c.gaugeData.Res, y = P₀ := by
    rintro ⟨p, i⟩
    fin_cases p
    · have h1 : (i : ℕ) = 0 := Nat.lt_one_iff.1 (show (i : ℕ) < 1 from (Fin.cast e₀.symm i).2)
      exact congrArg (Sigma.mk _) (Fin.ext h1)
    · exact (show Fin 0 from Fin.cast e₁.symm i).elim0
  have : Subsingleton c.gaugeData.Res := ⟨fun y z => (hres y).trans (hres z).symm⟩
  have hsum : ∀ f : c.gaugeData.Res → ℝ, ∑ y, f y = f P₀ := fun f =>
    Fintype.sum_subsingleton f _
  have hA : M true P₀ (point 1) = r := by
    set m := M true P₀ (point 1) with hm
    let v : (interval ∅).cohomologyA 0 := c.basisA 0 (Fin.cast e₀ ⟨0, Nat.one_pos⟩)
    have hw : ∀ x (w : Fin 0 → EuclideanSpace ℝ (Fin 1)),
        wedgeValue [⟨(ResidualSpace.ofBases c).deg P₀,
          ((ResidualSpace.ofBases c).chi P₀).1 x⟩] w = (gf.repA 0 v).1.1 x w :=
      fun x w => wedgeValue_singleton_apply _ _
    have e := hR.2.2.2.2.1 0 (fun _ => (1 : ℝ)) (gf.repA 0 v) (m • gauge.repA 0 unitClass)
      (fun y hy => absurd (by rw [hres y]; rfl) hy) fun x w => by
        refine ⟨?_, ?_⟩
        · refine Eq.trans ?_ (hsum _).symm
          refine Eq.trans ?_ (one_mul _).symm
          exact (hw x w).symm
        · refine (smul_repA_apply m x w).trans ?_
          refine Eq.trans ?_ (sum_res 1 _).symm
          refine congrArg₂ (· * ·) ?_ (wedgeValue_chi_one x w).symm
          exact ((hsum _).trans (one_mul _)).symm
    have hv : v = r • oneClass :=
      (he₀ ⟨0, Nat.one_pos⟩).symm.trans (basesNone_apply r_ne _)
    have hu : unitClass = oneClass := by
      refine ((Basis.unitsSMul_apply (v := IntervalModel.basisA 0) (w := fun _ => (1 : ℝˣ))
        _).trans (one_smul _ _)).trans (IntervalWitness.basisA_eq _)
    have e2 : m • oneClass = r • oneClass := by
      rw [← hu]; exact ((classA_smul m).symm.trans (e.trans (gf.classA_repA 0 v))).trans
        (hv.trans (by rw [hu]))
    exact (IntervalForms.bijective_smul_classOne (s := (∅ : Set Ends)) rfl).1 e2
  have hB : M false P₀ (point 1) = r⁻¹ := by
    have h2 : M true P₀ (point 1) * M false P₀ (point 1) = 1 :=
      (sum_res 1 _).symm.trans ((hR.2.1 P₀ P₀).trans (if_pos rfl))
    rw [hA] at h2
    exact eq_inv_of_mul_eq_one_right h2
  have hk := (fibreFactor_eq P₀ rfl hA hB hF).1
  rw [hk] at hκ
  refine mul_right_cancel₀ (b := HahnSeries.single (0 : ℤ) ((|r|⁻¹ : ℝ) : ℂ))
    (HahnSeries.single_ne_zero (Complex.ofReal_ne_zero.2 (inv_ne_zero (abs_ne_zero.2 r_ne))))
    (hκ.trans ?_)
  refine Eq.trans ?_ HahnSeries.single_mul_single.symm
  simp [torsionOrder, Finset.sum_range_succ, bettiNone]

end FieldTheoryResults.BVBFV.IntervalWitness
