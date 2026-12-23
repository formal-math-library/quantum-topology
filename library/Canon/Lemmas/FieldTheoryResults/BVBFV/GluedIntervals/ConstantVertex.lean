/-
A segment with a constant vertex, glued to one without.
-/
import Canon.Lemmas.Gauge.ChernSimons.Complex
import Canon.Lemmas.Supplements.BVBFV.SplitWeight
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.ClosedSplit
import Canon.Lemmas.QuantisationTheory.BVBFV.MasterEquationFree
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleStateDegree
import Canon.Lemmas.QuantisationTheory.BVBFV.TwoVertexThree.PointPair
import Canon.Lemmas.FieldTheoryResults.BVBFV.GluedIntervals.SegmentStates

/-!
# A segment with a constant vertex

The sum over the graphs of the interaction `∫ dt` on the unit interval is `exp (i/ħ)`, in which `K`
vertices count with `(i/ħ) ^ K / K!`.  It keeps this value when the segment is glued to another one.

## Main results

* `FieldTheoryResults.BVBFV.GluedIntervals.coeff_constantVertex`
* `FieldTheoryResults.BVBFV.GluedIntervals.exists_series_constantVertex`
* `FieldTheoryResults.BVBFV.GluedIntervals.series_constantVertex_eq`

This file contains lemmas and auxiliary definitions only.
-/

open Set Module Manifold.IntervalForms
open scoped Manifold ContDiff
open BVBFV FieldTheoryResults.BVBFV IntervalModel IntervalPropagator QuantisationTheory.BVBFV
  QuantisationTheory.BVBFV.SegmentGluing

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV.GluedIntervals

/-- The interaction `∫ dt` on the unit interval, without fields. -/
def constantVertex : Interaction 0 (interval leftEnd).M Unit where
  Monomial := Unit
  fintypeMonomial := inferInstance
  arity _ := 0
  field _ := Fin.elim0
  coeffDegree _ := 1
  coeff _ := dt
  degree_eq _ := by simp
  isSmooth _ := isSmoothForm_dt
  closed _ := extDeriv_dt

variable {gf : GaugeFixing (interval leftEnd)} (c : ResidualBases gf)

theorem isEmpty_halfEdge {K : ℕ} (τ : Fin K → constantVertex.Monomial) :
    IsEmpty (HalfEdge constantVertex c.gaugeData τ []) := by
  refine ⟨?_⟩
  rintro (⟨v, p⟩ | ⟨b, _⟩)
  · exact Fin.elim0 p
  · exact Fin.elim0 (show Fin 0 from b)

/-- The graph of constant vertices, which has no half-edges. -/
def noEdges {K : ℕ} (τ : Fin K → constantVertex.Monomial)
    (h : HalfEdge constantVertex c.gaugeData τ []) :
    HalfEdge constantVertex c.gaugeData τ [] ⊕
      Fin ([] : List (c.gaugeData.variables Unit).Point).length :=
  ((isEmpty_halfEdge c τ).false h).elim

theorem eq_noEdges {K : ℕ} {τ : Fin K → constantVertex.Monomial} (Γ) : Γ = noEdges c τ :=
  funext fun h => ((isEmpty_halfEdge c τ).false h).elim

theorem isGraph_constantVertex {K : ℕ} (τ : Fin K → constantVertex.Monomial) (Γ) :
    IsGraph constantVertex c.gaugeData τ [] Γ :=
  ⟨fun h => ((isEmpty_halfEdge c τ).false h).elim, fun h => ((isEmpty_halfEdge c τ).false h).elim,
    fun a => a.elim0⟩

/-- The sum over the graphs of constant vertices. -/
abbrev constantState : List (c.gaugeData.variables Unit).Point → StateRing :=
  feynmanState constantVertex c.gaugeData (interval leftEnd).orientation
    (interval leftEnd).boundaryOrientation

/-- The weight of the graph of `K` constant vertices. -/
def constantWeight (K : ℕ) : LaurentPolynomial ℂ :=
  _root_.BVBFV.graphWeight constantVertex c.gaugeData (interval leftEnd).orientation
    (interval leftEnd).boundaryOrientation (fun _ : Fin K => ()) [] (noEdges c _)

theorem coeff_constantState (K : ℕ) : PowerSeries.coeff K (constantState c []) =
    (K.factorial : ℂ)⁻¹ • constantWeight c K := by
  classical
  rw [constantState, feynmanState, PowerSeries.coeff_mk]
  let : Unique (Fin K → constantVertex.Monomial) := inferInstanceAs (Unique (Fin K → Unit))
  rw [Fintype.sum_unique]
  congr 1
  rw [Finset.sum_eq_single (noEdges c _) (fun P _ hP => absurd (eq_noEdges c P) hP)
    (fun h => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, isGraph_constantVertex c _ _⟩) h)]
  rfl

theorem constantWeight_add (a o : ℕ) :
    constantWeight c (a + o) = constantWeight c a * constantWeight c o := by
  have h := Supplements.graphWeight_splitGraph (V := constantVertex)
    (G := c.gaugeData) (closedSplit []) (finSumFinEquiv : Fin a ⊕ Fin o ≃ Fin (a + o))
    (τ := fun _ => ()) (Q₁ := noEdges c _) (Q₂ := noEdges c _)
    (fun r => (ResidualSpace.ofBases c).deg_le r) (.inr (inferInstanceAs (IsEmpty (Fin 0))))
    (isGraph_constantVertex c _ _) (isGraph_constantVertex c _ _)
    (feynmanStateConverges_gaugeData _ _ _ c _ _ _ _ (isGraph_constantVertex c _ _))
    (feynmanStateConverges_gaugeData _ _ _ c _ _ _ _ (isGraph_constantVertex c _ _))
  rw [Supplements.splittingSign_eq_one (closedSplit _) fun _ j => j.elim0, Units.val_one,
    Int.cast_one, one_mul] at h
  exact (congrArg (_root_.BVBFV.graphWeight constantVertex c.gaugeData _ _ _ [])
    (eq_noEdges c _)).symm.trans h

/-- The form `dt` with complex values. -/
def complexDt (x : (interval leftEnd).M) : TangentSpace (𝓡∂ (0 + 1)) x [⋀^Fin (0 + 1)]→L[ℝ] ℂ :=
  Complex.ofRealCLM.compContinuousAlternatingMap (dt x)

/-- The form of one vertex. -/
theorem graphIntegrand_constantVertex : _root_.BVBFV.graphIntegrand constantVertex
    c.gaugeData (fun _ : Fin 1 => ()) [] (noEdges c _) =
      fun x _ w => complexDt (x 0) fun a => (w (Fin.cast (by simp) a)).1 0 := by
  funext x y w
  refine (congrArg (fun z : ℤˣ => ((z : ℤ) : ℂ) * _) (show _ = (1 : ℤˣ) from rfl)).trans ?_
  rw [Units.val_one, Int.cast_one, one_mul]
  exact congrArg Complex.ofReal (wedgeValue_singleton_apply _ _)

/-- The weight of one vertex is `i/ħ` times the length. -/
theorem constantWeight_one : constantWeight c 1 = hbarMonomial Complex.I (-1) := by
  have : IsEmpty (HalfEdge constantVertex c.gaugeData
    (fun _ : Fin 1 => ()) []) := isEmpty_halfEdge c _
  have he : edgeCount constantVertex c.gaugeData (fun _ : Fin 1 => ()) [] (noEdges c _) = 0 := by
    unfold edgeCount
    rw [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty]
  have hI : configurationIntegral (interval leftEnd).orientation
      (interval leftEnd).boundaryOrientation (_root_.BVBFV.graphIntegrand constantVertex
        c.gaugeData (fun _ : Fin 1 => ()) [] (noEdges c _)) = 1 := by
    have hc := feynmanStateConverges_gaugeData _ constantVertex _ c 1 (fun _ => ()) _ _
      (isGraph_constantVertex c (fun _ => ()) (noEdges c _))
    rw [graphIntegrand_constantVertex] at hc ⊢
    refine (TwoVertexThree.configurationIntegral_oneBulkPoint (P := interval leftEnd) complexDt
      hc).trans ((Manifold.integral_ofRealCLM_comp _ _).trans ?_)
    exact (congrArg Complex.ofReal integral_dt).trans Complex.ofReal_one
  unfold constantWeight _root_.BVBFV.graphWeight
  rw [he, hI]
  have : IsEmpty (Fin (boundaryCount c.gaugeData ([] : List (c.gaugeData.variables Unit).Point))) :=
    inferInstanceAs (IsEmpty (Fin 0))
  simp

/-- **Every vertex counts with `i/ħ`**: the sum over graphs is `exp (i/ħ)`. -/
theorem coeff_constantVertex (K : ℕ) : PowerSeries.coeff K (constantState c []) =
    hbarMonomial (Complex.I ^ K / K.factorial) (-K) := by
  have h0 : constantWeight c 0 = 1 := by
    have h := coeff_constantState c 0
    rw [coeff_zero_feynmanState_empty] at h
    simpa using h.symm
  have h : ∀ K : ℕ, constantWeight c K = hbarMonomial (Complex.I ^ K) (-K) := by
    intro K
    induction K with
    | zero => simp [h0, hbarMonomial]
    | succ K ih =>
      rw [constantWeight_add, ih, constantWeight_one, hbarMonomial_mul, pow_succ]
      congr 1
      push_cast
      ring
  rw [coeff_constantState, h, hbarMonomial, hbarMonomial, ← smul_mul_assoc,
    LaurentPolynomial.smul_eq_C_mul, ← map_mul, div_eq_inv_mul]

/-- It is a formal functional. -/
theorem constantState_mem : constantState c ∈ formalFunctionals _ StateRing :=
  feynmanState_gaugeData_mem_formalFunctionals c constantVertex
    (feynmanStateConverges_gaugeData _ _ _ c)

/-- It is a state of the segment, whose torsion is one. -/
theorem isState_constantVertex (c₀ : ResidualBases mixedGauge)
    {V : BFLikeTheory 0 (interval leftEnd).M (1 : Unit → ℤ)}
    (hV : V.toInteraction = constantVertex) :
    (ResidualSpace.ofBases c₀).IsState V (constantState c₀) := by
  refine isState_iff.2 ⟨1, 0, (isTorsionFactor_segment_iff c₀).2 HahnSeries.single_zero_one, ?_⟩
  rw [C_hbarMonomial_eq_one HahnSeries.single_zero_one, one_smul, hV,
    MasterEquationFree.state_eq_feynmanState _ _ fun _ _ => rfl]
  rfl

section Gluing

variable {s : Set Ends} (G : BoundaryGluing (interval leftEnd) (interval leftEnd) (interval s))
  [Subsingleton G.S] (y : G.S)

include y in
/-- Two series that vanish on one seam field are multiplied on no fields. -/
theorem coeff_pairing_nil_eq {gf₂ gf₁ : GaugeFixing (interval leftEnd)} {c₂ : ResidualBases gf₂}
    {c₁ : ResidualBases gf₁} {f₂ : List (c₂.gaugeData.variables Unit).Point → StateRing}
    {f₁ : List (c₁.gaugeData.variables Unit).Point → StateRing}
    (h₂ : f₂ ∈ formalFunctionals _ StateRing) (h₁ : f₁ ∈ formalFunctionals _ StateRing)
    (h : ∀ β : formsOn (interval leftEnd) (range G.seam₁) 0, f₂ [seamVariableB G () β] = 0)
    (h' : ∀ α : formsOn (interval leftEnd) (range G.seam₂) 0, f₁ [seamVariableA G () α] = 0)
    {F : List (gluedVariables c₂ c₁ G Unit).Point → StateRing}
    (hF : IsCompositeSeamPairing G f₂ f₁ F) : F [] = f₂ [] * f₁ [] := by
  obtain ⟨-, r₁, r₂, -, hl⟩ := hF
  obtain ⟨w, hw, -, he⟩ := hl []
  have hc := hw ([], [], 1) (by simp [splits]) ⟨by simp, by simp⟩
  rw [show F [] = w [] [] by rw [he]; simp [splits]]
  refine PowerSeries.ext fun K => LaurentPolynomial.ext fun e => ?_
  have h1 : ∀ (i : Fin 1 → Unit) K₁ K₂ e₁ e₂,
      seamTerm G f₂ f₁ [] [] i K₁ K₂ e₁ e₂ = 0 := fun i K₁ K₂ e₁ e₂ => by
    rw [seamTerm_point_one G y i (z₁ := 0) (z₂ := 0)
      (fun β => by rw [h]; simp) (fun α => by rw [h']; simp), zero_mul, mul_zero]
  rw [coeff_contraction c₂ c₁ G h₂ h₁ hc K e y, contractionCoeff, Finset.sum_range_succ,
    Finset.sum_range_one, FieldTheoryResults.BVBFV.EmptyStateModel.coeff_coeff_mul, Fintype.sum_unique,
    Fintype.sum_unique]
  simp only [h1, List.filterMap_nil, seamTerm_point_zero G y, finsum_zero,
    Finset.sum_const_zero, mul_zero, add_zero]
  simp

variable (c₀ : ResidualBases mixedGauge) {gf₂ gf₁ : GaugeFixing (interval leftEnd)}
  (c₂ : ResidualBases gf₂) (c₁ : ResidualBases gf₁) (hs : s = leftEnd)
  {gf' : GaugeFixing (interval s)} (c' : ResidualBases gf')
  (M : Bool × Unit × c'.gaugeData.Res → Bool × Unit × (c₂.gaugeData.Res ⊕ c₁.gaugeData.Res) → ℝ)

include hs y in
/-- Glued to a segment without interaction, `K` constant vertices count as before. -/
theorem series_constantVertex_eq {F L Ψ}
    (hF : IsSeriesSeamPairing (deg₁ := c₁.gaugeData.deg) (deg₂ := c₂.gaugeData.deg) G
      (constantState c₂) (segmentSeries c₀ c₁) F)
    (hI : IsSeriesPushforward 0 (interval s).aPart (Sum.elim c₂.gaugeData.deg c₁.gaugeData.deg)
      c'.gaugeData.deg M L F Ψ) (K : ℕ) :
    PowerSeries.coeff K (Ψ []) = hbarMonomial (Complex.I ^ K / K.factorial) (-K) := by
  subst hs
  have := isEmpty_res c₂
  have := isEmpty_res c₁
  have := isEmpty_res c'
  have m₂ := constantState_mem c₂
  have m₁ := segmentSeries_mem c₀ c₁
  replace hF := (isSeriesSeamPairing_iff (seamContractible_point G y m₂ m₁) m₂ m₁).1 hF
  obtain rfl := (isSeriesPushforward_noCoordinates_iff hF.1).1 hI
  refine (congrArg (PowerSeries.coeff K) ((coeff_pairing_nil_eq G y m₂ m₁ (fun β => ?_)
    (fun α => segmentSeries_single c₀ c₁ true (seamSideA G α)) hF).trans ?_)).trans
      (coeff_constantVertex c₂ K)
  · exact hasDegree_feynmanState _ _ (fun r => (ResidualSpace.ofBases c₂).deg_le r) _
      (show (-1 : ℤ) ≠ 0 by decide)
  · rw [segmentSeries_nil, mul_one]

include hs y in
/-- They can be glued. -/
theorem exists_series_constantVertex : ∃ F Ψ,
    IsSeriesSeamPairing (deg₁ := c₁.gaugeData.deg) (deg₂ := c₂.gaugeData.deg) G
      (constantState c₂) (segmentSeries c₀ c₁) F ∧
    ∀ L, IsSeriesPushforward 0 (interval s).aPart (Sum.elim c₂.gaugeData.deg c₁.gaugeData.deg)
      c'.gaugeData.deg M L F Ψ := by
  subst hs
  have := isEmpty_res c₂
  have := isEmpty_res c₁
  have := isEmpty_res c'
  have m₂ := constantState_mem c₂
  have m₁ := segmentSeries_mem c₀ c₁
  have hs := seamContractible_point G y m₂ m₁
  obtain ⟨F, hF⟩ := exists_isCompositeSeamPairing_of_contractible hs m₂ m₁
  exact ⟨F, _, (isSeriesSeamPairing_iff hs m₂ m₁).2 hF,
    fun _ => (isSeriesPushforward_noCoordinates_iff hF.1).2 rfl⟩

end Gluing

end FieldTheoryResults.BVBFV.GluedIntervals

end
