/-
Lemmas only: the value of a function of curves at the curves of area zero.
-/
import Canon.Lemmas.BareCurves.BorderedCurve
import Canon.Lemmas.BareCurves.Linear.SignExists
import Canon.Lemmas.BareCurves.NearlyTame
import Canon.Lemmas.BareCurves.Value.AreaClass
import Canon.Lemmas.BareCurves.Value.EmptySign
import Canon.Lemmas.BareCurves.Value.OpenFamily
import Canon.Lemmas.BareCurves.Value.Regular
import Canon.Lemmas.BareCurves.Value.SeriesValue
import Canon.Lemmas.FurtherProofs.SkeinCount.ExactPair

/-!
# The empty curve

Holomorphic curves have positive area.  So the only curve of area zero is the empty one; it has the
sign one.

## Main results

* `BareCurves.IsNearlyHolomorphic.area_pos`: curves have positive area.
* `BareCurves.hasSignFor_one_of_isEmpty`: the sign of an empty curve.
* `BareCurves.IsSeriesValueIn.eq_of_isEmpty`: the value for curves of area zero.
-/

open AlgebraicTopology Filter Manifold Set SkeinCount StatementNotions.CurveArea
open FurtherProofs.OoguriVafa (integral_pos_of_nonneg)
open scoped ContDiff LaurentSeries

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}

/-- **Nearly holomorphic curves have positive area**, if they are not empty. -/
theorem IsNearlyHolomorphic.area_pos {L : Set X} {u : BareMap L} (hu : IsNearlyHolomorphic σ J u)
    (hJ : IsAlmostComplexStructure J) (ht : σ.IsTamed J) (p : u.carrier) : 0 < area u σ := by
  let a (q : u.carrier) (j : Fin 2) : TangentSpace 𝓘(ℝ, E) (u.toFun q) :=
    mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun q (EuclideanSpace.single j (1 : ℝ))
  have h0 (q : u.carrier) (v : TangentSpace 𝓘(ℝ, E) (u.toFun q)) :
      0 ≤ σ.toFun (u.toFun q) ![v, J _ v] := apply_nonneg_of_isTamed σ ht _ v
  have h1 (q : u.carrier) : σ.toFun (u.toFun q) ![a q 0, J _ (a q 0)] +
      σ.toFun (u.toFun q) ![a q 1, J _ (a q 1)] ≤ 14 * areaDensity σ u q := hu.add_le hJ ht q
  obtain ⟨q, j, hq⟩ : ∃ q j, a q j ≠ 0 := by
    by_contra! hall
    have hd (q : u.carrier) : mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun q = 0 := by
      refine ContinuousLinearMap.coe_injective
        ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.ext fun i => ?_)
      rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
      exact hall q i
    obtain ⟨q, hq, hne⟩ := u.isBare p
    exact hne ((isLocallyConstant_of_mfderiv_eq_zero hu.1 hd).apply_eq_of_isPreconnected
      isPreconnected_connectedComponent hq mem_connectedComponent)
  have h2 : ContinuousInCharts (𝓡∂ 2) (pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, E) u.toFun σ.toFun) :=
    fun c v => IsSmoothForm.continuousInCharts _
      ((isSmoothForm_and_extDeriv_eq_zero σ).1.pullback hu.1) c v
  refine integral_pos_of_nonneg h2 (fun q => ?_) (p := q) ?_
  · show 0 ≤ areaDensity σ u q
    linarith [h1 q, h0 q (a q 0), h0 q (a q 1)]
  · show 0 < areaDensity σ u q
    have h3 := ht (u.toFun q) _ hq
    fin_cases j
    · linarith [h1 q, h0 q (a q 1), show 0 < σ.toFun (u.toFun q) ![a q 0, J _ (a q 0)] from h3]
    · linarith [h1 q, h0 q (a q 0), show 0 < σ.toFun (u.toFun q) ![a q 1, J _ (a q 1)] from h3]

/-- An empty map has area zero. -/
theorem area_of_isEmpty {L : Set X} (u : BareMap L) [IsEmpty u.carrier] : area u σ = 0 := by
  rw [area, integral]
  split_ifs
  · exact finsum_of_isEmpty _
  · rfl

/-- The empty bare map. -/
def emptyMap (L : Set X) : BareMap L where
  carrier := Empty
  chartedSpace := ChartedSpace.empty _ _
  borderedRiemannSurface :=
    { __ := ChartedSpace.empty (EuclideanHalfSpace 2) Empty
      isHolomorphicInside := fun e => isEmptyElim (e.symm 0)
      compatible := fun {e} => isEmptyElim (e.symm 0) }
  toFun := Empty.elim
  continuous_toFun := continuous_of_discreteTopology
  mapsTo_boundary p := p.elim
  isBare p := p.elim

variable [FiniteDimensional ℝ E] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M}
  {closes : C(Circle, OrientedFrameBundle o) → Prop} {i : M → X}

/-- **An empty curve** has the sign one. -/
theorem hasSignFor_one_of_isEmpty (hcl : IsSpinTest closes) (hi : σ.IsLagrangianEmbedding (𝓡 3) i)
    (hσ : σ.IsTamed J) (u : BareMap (range i)) [IsEmpty u.carrier] :
    HasSignFor J i closes u.toFun 1 := by
  have hu : u.IsHolomorphic fun _ => J := ⟨fun p => isEmptyElim p, fun p => isEmptyElim p⟩
  obtain ⟨ε, hε⟩ := exists_hasSignFor (isBorderedCurve_of_isHolomorphic hi hσ.1 hσ hu fun p =>
    isEmptyElim p) hcl (Ω := 0) ⟨fun _ _ p => isEmptyElim p, fun p => isEmptyElim p,
      fun p => isEmptyElim p, fun p => isEmptyElim p⟩ fun _ _ _ _ p => isEmptyElim p
  exact hε.one_of_isEmpty

/-- **The value for curves of area zero** is that at the empty curves. -/
theorem IsSeriesValueIn.eq_of_isEmpty (h : IsAdmissiblePath closes σ (fun _ => J) i)
    (hX : IsSmoothRetract 𝓘(ℝ, E) X) (hM : IsSmoothRetract (𝓡 3) M) {U : Set X} (hU : IsOpen U)
    {F : BareMap (range i) → ℚ⸨X⸩} {x y : ℚ⸨X⸩} (hx : IsSeriesValueIn closes σ J i U 0 F x)
    (hF : ∀ u : BareMap (range i), IsEmpty u.carrier → F u = y) : x = y := by
  obtain ⟨X', _, _, _, M', _, _, _, o', closes', σ', J', i', φ, ψ, hφ, hp⟩ :=
    exists_isOpenPart_of_isOpen h hU
  have hJ : IsAlmostComplexStructure J := by
    obtain ⟨O, hO, h1, -⟩ := h.isSmoothFamily 0
    exact h1 0 (mem_of_mem_nhds hO)
  have hJ' : IsAlmostComplexStructure (J' 0) := by
    rw [funext (hp 0).eq_pullField_structure]
    exact isAlmostComplexStructure_pullField (hp 0).isLocalDiffeomorph hJ
  have hσ' := (hp 0).isTamed (h.isTamed 0)
  -- the empty map to the open part
  let v := emptyMap (range i')
  have hv : IsEmpty v.carrier := inferInstanceAs (IsEmpty Empty)
  have hv' : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ v.toFun := fun p => isEmptyElim p
  refine eq_of_forall_mkQ_seriesTail fun m => ?_
  obtain ⟨n, h1, hn⟩ := ((hx m).and (eventually_le_atBot (eulerCharacteristic v.carrier))).exists
  have h2 : IsEmpty ((hp 0).push v).carrier := hv
  have h3 := IsValue.eq_sum hJ' hσ' (u := fun _ : Fin 1 => v) (ε := fun _ => 1)
    ⟨fun _ => ⟨⟨hv', fun p => isEmptyElim p⟩, hn, ?_⟩, fun w hw => ?_⟩
      (fun _ => ⟨hv', fun p => isEmptyElim p, fun p => isEmptyElim p, fun p => isEmptyElim p⟩)
      (fun _ => ?_) (h1 (hp 0) hφ)
  · simpa [hF _ h2] using h3
  · obtain ⟨A, hA, -⟩ := existsUnique_hasClass ((hp 0).push v).continuous_toFun
      ((hp 0).push v).mapsTo_boundary
    refine ((hp 0).exists_mem_areaClass_iff (fun u v hu hv A =>
      area_eq_of_hasClass hX hM h.isLagrangianEmbedding hu hv) 0 hv').2 ⟨A, fun w hw hwA => ?_, hA⟩
    rw [area_eq_of_hasClass hX hM h.isLagrangianEmbedding hw (fun p => isEmptyElim p) hwA hA,
      area_of_isEmpty]
  · obtain ⟨hw, -, A, hA, hwA⟩ := hw
    have h4 : IsEmpty w.carrier := not_nonempty_iff.1 fun ⟨p⟩ => by
      have h5 : IsNearlyHolomorphic σ' (J' 0) w := isNearlyHolomorphic_of_isWithin hσ' le_rfl
        (by norm_num) (fun p v w => by simp; positivity) hw (fun _ => hJ'.comp_self _)
          fun p => isWithin_self hσ' 0 _ _
      exact (h5.area_pos hJ' hσ' p).ne' (hA w hw.1 hwA)
    exact ⟨0, ⟨emptyDiffeomorph, isBiholomorphism_emptyDiffeomorph, Subsingleton.elim _ _⟩,
      fun _ _ => Subsingleton.elim _ _⟩
  · exact ((hp 0).hasSignFor_comp_iff hJ' hJ (hp 0).structure_eq).1
      (hasSignFor_one_of_isEmpty h.isSpinTest h.isLagrangianEmbedding (h.isTamed 0) ((hp 0).push v))

end BareCurves
