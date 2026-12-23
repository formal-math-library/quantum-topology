/-
The integral over one boundary point and the other points of a configuration.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.SeamMonomial
import Canon.Lemmas.FieldTheory.BVBFV.OneBoundaryPoint
import Canon.Lemmas.FieldTheory.BVBFV.State.BlockWedge
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ConfigurationStokes
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.Slots
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.SortingDeterminant
import Canon.Lemmas.FieldTheory.BVBFV.TopForm

/-!
# The first boundary point of a configuration

A form of top degree on the first boundary point times one on the other points integrates to the
product of the integrals, with the sign of moving the point behind the other boundary points.  In
positive dimension configurations in which the point meets another one are negligible; in
dimension zero they are left out.

## Main definitions

* `BVBFV.configurationTail`: forgetting the first boundary point.
* `BVBFV.configurationSplit`: the first boundary point and the others.

## Main results

* `BVBFV.configurationIntegral_firstPoint`
* `BVBFV.configurationIntegral_firstPoint_of_dim_zero`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n o m : ℕ}

/-- Forgetting the first boundary point. -/
def configurationTail (n o m : ℕ) :
    ConfigurationVector n o (m + 1) →L[ℝ] ConfigurationVector n o m :=
  (ContinuousLinearMap.fst ℝ _ _).prod
    (ContinuousLinearMap.pi fun b =>
      (ContinuousLinearMap.proj b.succ).comp (ContinuousLinearMap.snd ℝ _ _))

/-- The coordinates of the first boundary point and those of the other points. -/
def configurationSplit (n o m : ℕ) :
    ConfigurationVector n o (m + 1) ≃ᵐ EuclideanSpace ℝ (Fin n) × ConfigurationVector n o m :=
  ((MeasurableEquiv.refl _).prodCongr
      (MeasurableEquiv.piFinSuccAbove (fun _ => EuclideanSpace ℝ (Fin n)) 0)).trans
    ((MeasurableEquiv.prodAssoc.symm.trans
      ((MeasurableEquiv.prodComm).prodCongr (MeasurableEquiv.refl _))).trans
        MeasurableEquiv.prodAssoc)

/-- The parts of a configuration. -/
theorem configurationSplit_apply (u : ConfigurationVector n o (m + 1)) :
    configurationSplit n o m u = (u.2 0, configurationTail n o m u) := by
  refine Prod.ext rfl (Prod.ext rfl (funext fun b => ?_))
  show Fin.removeNth 0 u.2 b = u.2 b.succ
  simp [Fin.removeNth]

/-- Taking off the first boundary point keeps the measure. -/
theorem measurePreserving_configurationSplit :
    MeasurePreserving (configurationSplit n o m) := by
  have h1 := (MeasurePreserving.id
    (volume : Measure (Fin o → EuclideanSpace ℝ (Fin (n + 1))))).prod
      (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => EuclideanSpace ℝ (Fin n)) 0)
  have h2 := (measurePreserving_prodAssoc
    (volume : Measure (Fin o → EuclideanSpace ℝ (Fin (n + 1))))
    (volume : Measure (EuclideanSpace ℝ (Fin n)))
    (volume : Measure (Fin m → EuclideanSpace ℝ (Fin n)))).symm MeasurableEquiv.prodAssoc
  have h3 := (Measure.measurePreserving_swap
    (μ := (volume : Measure (Fin o → EuclideanSpace ℝ (Fin (n + 1)))))
    (ν := (volume : Measure (EuclideanSpace ℝ (Fin n))))).prod
      (MeasurePreserving.id (volume : Measure (Fin m → EuclideanSpace ℝ (Fin n))))
  have h4 := measurePreserving_prodAssoc
    (volume : Measure (EuclideanSpace ℝ (Fin n)))
    (volume : Measure (Fin o → EuclideanSpace ℝ (Fin (n + 1))))
    (volume : Measure (Fin m → EuclideanSpace ℝ (Fin n)))
  exact h4.comp (h3.comp (h2.comp h1))

/-- A coordinate of the other points among those of all. -/
def laterCoordinate : (Fin o × Fin (n + 1)) ⊕ (Fin m × Fin n) →
    (Fin o × Fin (n + 1)) ⊕ (Fin (m + 1) × Fin n) :=
  Sum.map id (Prod.map Fin.succ id)

/-- The order of the points with the first boundary point last has the sign of one exchange. -/
theorem sortingSign_firstLast :
    sortingSign (keyed (pointDimension n) pointKey
      (((List.finRange o).map Sum.inl ++ (List.finRange m).map (fun b => Sum.inr b.succ) ++
        [Sum.inr 0]) : List (Fin o ⊕ Fin (m + 1)))) = ((m * n * n : ℕ) : ℤ).negOnePow := by
  simp only [keyed, List.map_append, List.map_map, List.append_assoc, List.map_cons, List.map_nil]
  rw [← List.append_nil [(pointDimension n (Sum.inr (0 : Fin (m + 1)) : Fin o ⊕ Fin (m + 1)),
    pointKey (Sum.inr (0 : Fin (m + 1)) : Fin o ⊕ Fin (m + 1)))]]
  rw [sortingSign_swap_blocks]
  · rw [sortingSign_eq_one, mul_one]
    · congr 1
      simp [degreeTotal, pointDimension, Function.comp_def]
    · refine List.pairwise_append.2 ⟨?_, List.pairwise_append.2 ⟨by simp, ?_, ?_⟩, ?_⟩
      · exact List.pairwise_map.2 ((List.pairwise_le_finRange o).imp fun h => h)
      · rw [List.append_nil]
        exact List.pairwise_map.2 ((List.pairwise_le_finRange m).imp fun h => by
          simpa [pointKey] using h)
      · intro x hx y hy
        simp only [List.mem_singleton, List.append_nil, List.mem_map] at hx hy
        obtain ⟨b, -, rfl⟩ := hy
        subst hx
        simp [pointKey]
      · intro x hx y hy
        simp only [List.mem_map, List.mem_append, List.mem_singleton, List.append_nil] at hx hy
        obtain ⟨v, -, rfl⟩ := hx
        rcases hy with rfl | ⟨b, -, rfl⟩ <;> simp [pointKey]
        omega
  · intro x hx y hy
    simp only [List.mem_singleton, List.mem_map] at hx hy
    obtain ⟨b, -, rfl⟩ := hx
    subst hy
    simp [pointKey]

/-- **A product over the first boundary point and the others**, on the coordinate vectors of
configurations transformed point by point. -/
theorem wedgeValue_firstPoint
    (φ : ConfigurationVector n o m [⋀^Fin (o * (n + 1) + m * n)]→L[ℝ] ℝ)
    (s : EuclideanSpace ℝ (Fin n) [⋀^Fin n]→L[ℝ] ℝ)
    (T : ConfigurationVector n o (m + 1) →L[ℝ] ConfigurationVector n o (m + 1))
    (T' : ConfigurationVector n o m →L[ℝ] ConfigurationVector n o m)
    (t : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hT' : ∀ u, configurationTail n o m (T u) = T' (configurationTail n o m u))
    (ht : ∀ u, (T u).2 0 = t (u.2 0)) :
    wedgeValue [(⟨_, φ.compContinuousLinearMap (configurationTail n o m)⟩ :
          HomForm (ConfigurationVector n o (m + 1))),
        ⟨n, s.compContinuousLinearMap (boundaryProjection n 0)⟩]
        (T ∘ configurationBasis n o (m + 1)) =
      (-1) ^ (m * n * n) *
        (φ (T' ∘ configurationBasis n o m) * s fun a => t (EuclideanSpace.single a 1)) := by
  set J : ConfigurationVector n o (m + 1) →L[ℝ]
      ConfigurationVector n o m × EuclideanSpace ℝ (Fin n) :=
    (configurationTail n o m).prod (boundaryProjection n 0) with hJ
  set l : List (HomForm (ConfigurationVector n o m × EuclideanSpace ℝ (Fin n))) :=
    [(⟨_, φ.compContinuousLinearMap (ContinuousLinearMap.fst ℝ _ _)⟩ : HomForm _),
      ⟨n, s.compContinuousLinearMap (ContinuousLinearMap.snd ℝ _ _)⟩] with hl
  have hN : o * (n + 1) + (m + 1) * n = o * (n + 1) + m * n + n := by ring
  set Ω : ConfigurationVector n o (m + 1) [⋀^Fin (o * (n + 1) + (m + 1) * n)]→L[ℝ] ℝ :=
    (wedgeForm (o * (n + 1) + (m + 1) * n) l).compContinuousLinearMap (J.comp T) with hΩ
  have hΩb : Ω (configurationBasis n o (m + 1)) =
      wedgeValue [(⟨_, φ.compContinuousLinearMap (configurationTail n o m)⟩ :
          HomForm (ConfigurationVector n o (m + 1))),
        ⟨n, s.compContinuousLinearMap (boundaryProjection n 0)⟩]
        (T ∘ configurationBasis n o (m + 1)) := by
    rw [hΩ, ContinuousAlternatingMap.compContinuousLinearMap_apply, wedgeForm_apply]
    exact (wedgeValue_map_comp l J (T ∘ configurationBasis n o (m + 1))).symm
  -- the coordinate vectors, those of the first boundary point last
  let v : Fin (o * (n + 1) + (m + 1) * n) → ConfigurationVector n o (m + 1) :=
    Fin.append
      (fun i => coordinateVector (laterCoordinate (coordinateIndex n o m i)))
      (fun a => coordinateVector (Sum.inr (0, a))) ∘ Fin.cast hN
  let P : List (Fin o ⊕ Fin (m + 1)) :=
    (List.finRange o).map Sum.inl ++ (List.finRange m).map (fun b => Sum.inr b.succ) ++
      [Sum.inr 0]
  have hP : P.Nodup := by
    refine List.Nodup.append (List.Nodup.append
      ((List.nodup_finRange o).map Sum.inl_injective)
      ((List.nodup_finRange m).map fun a b h => Fin.succ_injective _ (Sum.inr_injective h)) ?_)
      (List.nodup_singleton _) ?_
    · intro x hx hy
      simp only [List.mem_map] at hx hy
      obtain ⟨a, -, rfl⟩ := hx
      obtain ⟨b, -, hb⟩ := hy
      cases hb
    · intro x hx hy
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hx hy
      subst hy
      rcases hx with ⟨a, -, ha⟩ | ⟨b, -, hb⟩
      · cases ha
      · exact Fin.succ_ne_zero b (Sum.inr_injective hb)
  have hidx : (List.ofFn fun i => coordinateIndex n o m i) =
      (((List.finRange o).map Sum.inl ++ (List.finRange m).map Sum.inr) :
        List (Fin o ⊕ Fin m)).flatMap (pointCoordinates n) := by
    have hinj : Function.Injective (coordinateVector (n := n) (k := o) (m := m)) := fun a b h =>
      (coordinateIndex n o m).symm.injective ((configurationBasis n o m).injective h)
    refine List.map_injective_iff.2 hinj ?_
    rw [← ofFn_configurationBasis, List.map_ofFn]
    congr 1
    funext i
    simp [coordinateVector]
  have hv : List.ofFn v = (P.flatMap (pointCoordinates n)).map coordinateVector := by
    rw [show List.ofFn v = List.ofFn (Fin.append
        (fun i => coordinateVector (laterCoordinate (coordinateIndex n o m i)))
        (fun a => coordinateVector (k := o) (m := m + 1) (Sum.inr (0, a)))) by
      rw [List.ofFn_congr hN]; rfl,
      List.ofFn_fin_append]
    rw [show (List.ofFn fun i => coordinateVector (laterCoordinate (coordinateIndex n o m i))) =
        (List.ofFn fun i => coordinateIndex n o m i).map (coordinateVector ∘ laterCoordinate) from
      (List.map_ofFn ..).symm ▸ rfl, hidx]
    simp only [P, List.flatMap_append, List.map_append, List.flatMap_map, List.map_flatMap,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ ?_) ?_
    · exact List.flatMap_congr fun b _ => by
        simp [pointCoordinates, laterCoordinate, Function.comp_def]
    · exact List.flatMap_congr fun b _ => by
        simp [pointCoordinates, laterCoordinate, Function.comp_def]
    · simp [pointCoordinates, List.ofFn_eq_map, Function.comp_def]
  have hdet : (configurationBasis n o (m + 1)).det v = (-1) ^ (m * n * n) := by
    rw [det_configurationBasis_of_list (nodup_flatMap_pointCoordinates hP) hv,
      sortingSign_pointCoordinates P hP, sortingSign_firstLast, signValue_negOnePow]
  have hΩv : Ω v = (-1) ^ (m * n * n) * Ω (configurationBasis n o (m + 1)) := by
    have h := congrArg (fun f => f v)
      ((Ω.toAlternatingMap).eq_smul_basis_det (configurationBasis n o (m + 1)))
    rw [← hdet]
    refine Eq.trans h ?_
    simp only [AlternatingMap.smul_apply, smul_eq_mul,
      ContinuousAlternatingMap.coe_toAlternatingMap]
    ring
  -- the product on these vectors
  have hlater : ∀ i, configurationTail n o m
      (coordinateVector (laterCoordinate (coordinateIndex n o m i))) =
        configurationBasis n o m i ∧
      (coordinateVector (laterCoordinate (coordinateIndex n o m i))).2 0 = 0 := by
    intro i
    rw [configurationBasis_apply]
    rcases coordinateIndex n o m i with ⟨b, a⟩ | ⟨b, a⟩
    · refine ⟨?_, by simp [laterCoordinate, coordinateVector_eq]⟩
      simp only [laterCoordinate, Sum.map_inl, coordinateVector_eq, id_eq]
      exact Prod.ext rfl (funext fun _ => rfl)
    · refine ⟨?_, ?_⟩
      · simp only [laterCoordinate, Sum.map_inr, coordinateVector_eq, Prod.map_apply, id_eq]
        refine Prod.ext rfl (funext fun b' => ?_)
        show (Pi.single b.succ _ : Fin (m + 1) → EuclideanSpace ℝ (Fin n)) b'.succ = _
        simp [Pi.single_apply]
      · simp only [laterCoordinate, Sum.map_inr, coordinateVector_eq, Prod.map_apply, id_eq]
        exact Pi.single_eq_of_ne (Fin.succ_ne_zero b).symm _
  have hfirst : ∀ a, configurationTail n o m (coordinateVector (Sum.inr (0, a))) = 0 ∧
      (coordinateVector (k := o) (m := m + 1) (Sum.inr (0, a))).2 0 =
        EuclideanSpace.single a 1 := by
    intro a
    simp only [coordinateVector_eq, Pi.single_eq_same, and_true]
    refine Prod.ext rfl (funext fun b' => ?_)
    show (Pi.single 0 (EuclideanSpace.single a (1 : ℝ)) : Fin (m + 1) → EuclideanSpace ℝ (Fin n))
      b'.succ = 0
    simp
  have hval : Ω v = φ (T' ∘ configurationBasis n o m) *
      s fun a => t (EuclideanSpace.single a 1) := by
    rw [hΩ, ContinuousAlternatingMap.compContinuousLinearMap_apply, wedgeForm_apply,
      wedgeValue_congr_cast _ hN.symm]
    have hJv : ((J.comp T) ∘ v) ∘ Fin.cast hN.symm =
        Fin.append (fun i => ((T' ∘ configurationBasis n o m) i, (0 : EuclideanSpace ℝ (Fin n))))
          fun a => ((0 : ConfigurationVector n o m), t (EuclideanSpace.single a 1)) := by
      funext i
      refine Fin.addCases (fun i => ?_) (fun a => ?_) i
      · simp only [v, Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self, Fin.append_left,
          hJ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, hT',
          (hlater i).1]
        exact Prod.ext rfl ((ht _).trans ((congrArg t (hlater i).2).trans (map_zero t)))
      · simp only [v, Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self, Fin.append_right,
          hJ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, hT',
          (hfirst a).1, map_zero]
        exact Prod.ext rfl ((ht _).trans (congrArg t (hfirst a).2))
    rw [hJv]
    exact (wedgeValue_fst_snd [(⟨_, φ⟩ : HomForm (ConfigurationVector n o m))] [⟨n, s⟩]
      (by simp [degreeSum]) (by simp [degreeSum]) _ _).trans
      (congrArg₂ (· * ·) (wedgeValue_singleton_apply φ _) (wedgeValue_singleton_apply s _))
  rw [← hΩb, ← hval, hΩv, ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, one_mul]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
  (oM : Manifold.Orientation (𝓡∂ (n + 1)) M) (oN : Manifold.Orientation (𝓡 n) N)

/-- The weighted coefficient of a form on one boundary point in the chart at `e`. -/
def firstPointCoefficient (σ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin n]→L[ℝ] ℝ) (e : N)
    (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let y := (extChartAt (𝓡 n) e).symm z
  (Manifold.chartPartition (𝓡 n) N).1 e y *
    Manifold.frameSign (oN.toFun y) (fun a => tangentCoordChange (𝓡 n) e y y
      (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1)) *
    σ y (fun a => tangentCoordChange (𝓡 n) e y y (EuclideanSpace.single a 1))

/-- The integral over one boundary point, chart by chart. -/
theorem integral_eq_finsum_firstPointCoefficient
    (σ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin n]→L[ℝ] ℝ) :
    Manifold.integral (𝓡 n) oN σ =
      ∑ᶠ e : N, ∫ z in (extChartAt (𝓡 n) e).target, firstPointCoefficient oN σ e z := by
  have h : n = finrank ℝ (EuclideanSpace ℝ (Fin n)) := finrank_euclideanSpace_fin.symm
  have hR : Manifold.integral (𝓡 n) oN σ = Manifold.chartSum (𝓡 n) oN σ h (stdBasis n)
      (stdBasis n).addHaar (fun c => ⇑((Manifold.chartPartition (𝓡 n) N).1 c)) id := by
    rw [Manifold.chartSum_basis _ _ _ _ (finBasis ℝ _) (stdBasis n)]
    unfold Manifold.integral
    rw [dif_pos h]
    rfl
  rw [hR, stdBasis_addHaar]
  unfold Manifold.chartSum
  refine finsum_congr fun e => ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [firstPointCoefficient, smul_eq_mul, id_eq, stdBasis_apply]
  congr 2

/-- The weighted coefficient of a continuous form on one boundary point is integrable. -/
theorem integrableOn_firstPointCoefficient
    {σ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin n]→L[ℝ] ℝ}
    (hσ : Manifold.ContinuousInCharts (𝓡 n) σ) (e : N) :
    IntegrableOn (firstPointCoefficient oN σ e) (extChartAt (𝓡 n) e).target := by
  have h := Supplements.integrableOn_formCoefficient (𝓡 n) oN hσ finrank_euclideanSpace_fin.symm
    (stdBasis n) e
  rw [stdBasis_addHaar] at h
  refine h.congr (Filter.Eventually.of_forall fun z => ?_)
  simp only [firstPointCoefficient, smul_eq_mul, stdBasis_apply]
  congr 2

variable (Φ : (Fin o → M) → (Fin m → N) →
    ConfigurationVector n o m [⋀^Fin (o * (n + 1) + m * n)]→L[ℝ] ℝ)
  (σ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin n]→L[ℝ] ℝ)

/-- The product on the configurations with one more boundary point. -/
def firstPointProduct (x : Fin o → M) (y : Fin (m + 1) → N)
    (w : Fin (o * (n + 1) + (m + 1) * n) → ConfigurationVector n o (m + 1)) : ℂ :=
  ((wedgeValue
    [(⟨_, (Φ x (Fin.tail y)).compContinuousLinearMap (configurationTail n o m)⟩ :
        HomForm (ConfigurationVector n o (m + 1))),
      ⟨n, (show EuclideanSpace ℝ (Fin n) [⋀^Fin n]→L[ℝ] ℝ from σ (y 0)).compContinuousLinearMap
        (boundaryProjection n 0)⟩] w : ℝ) : ℂ)

/-- **The weighted coefficient of the product** in a product of charts. -/
theorem configurationIntegrand_firstPointProduct (c : Fin o → M) (e₀ : N) (e : Fin m → N)
    (u : ConfigurationVector n o (m + 1)) :
    configurationIntegrand oM oN (firstPointProduct Φ σ) c (Fin.cons e₀ e) u =
      (-1 : ℂ) ^ (m * n * n) * ((firstPointCoefficient oN σ e₀ (u.2 0) : ℂ) *
        configurationIntegrand oM oN (fun x ys w => (Φ x ys w : ℂ)) c e
          (configurationTail n o m u)) := by
  set x := configurationBulkPoint c u with hx
  set y := configurationBoundaryPoint (Fin.cons e₀ e : Fin (m + 1) → N) u with hy
  set u' := configurationTail n o m u
  have hy0 : y 0 = (extChartAt (𝓡 n) e₀).symm (u.2 0) := by
    simp [hy, configurationBoundaryPoint]
  have htail : Fin.tail y = configurationBoundaryPoint e u' := funext fun b => by
    simp [hy, Fin.tail, configurationBoundaryPoint, u', configurationTail]
  have hframe : configurationFrame c x (Fin.cons e₀ e) y =
      chartTangent c (Fin.cons e₀ e) u ∘ configurationBasis n o (m + 1) := funext fun i =>
    (configurationFrame_eq_chartTangent c (Fin.cons e₀ e) u i).trans
      (congrArg (chartTangent c (Fin.cons e₀ e) u) (configurationBasis_apply _).symm)
  have hframe' : configurationFrame c x e (configurationBoundaryPoint e u') =
      chartTangent c e u' ∘ configurationBasis n o m := funext fun i =>
    (configurationFrame_eq_chartTangent c e u' i).trans
      (congrArg (chartTangent c e u') (configurationBasis_apply _).symm)
  have hval := wedgeValue_firstPoint (Φ x (Fin.tail y))
    (show EuclideanSpace ℝ (Fin n) [⋀^Fin n]→L[ℝ] ℝ from σ (y 0))
    (chartTangent c (Fin.cons e₀ e) u) (chartTangent c e u')
    (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
      tangentCoordChange (𝓡 n) e₀ (y 0) (y 0))
    (fun v => Prod.ext rfl (funext fun b => by
      simp [chartTangent, configurationTail, configurationBoundaryPoint, u']))
    (fun v => by
      simp [chartTangent, hy])
  have key : ∀ (A F : ℂ) (φ' σ' pM p₀ pT sM s₀ sT : ℝ), F = A * (φ' : ℂ) * (σ' : ℂ) →
      ((pM * (p₀ * pT) * (sM * (s₀ * sT)) : ℝ) : ℂ) * F =
        A * (((p₀ * s₀ * σ' : ℝ) : ℂ) * (((pM * pT * (sM * sT) : ℝ) : ℂ) * (φ' : ℂ))) := by
    intro A F φ' σ' pM p₀ pT sM s₀ sT hF
    rw [hF]
    push_cast
    ring
  have hF : firstPointProduct Φ σ x y (configurationFrame c x (Fin.cons e₀ e) y) =
      (-1 : ℂ) ^ (m * n * n) *
        (((Φ x (configurationBoundaryPoint e u'))
            (configurationFrame c x e (configurationBoundaryPoint e u')) : ℝ) : ℂ) *
        ((σ (y 0) fun a => tangentCoordChange (𝓡 n) e₀ (y 0) (y 0)
          (EuclideanSpace.single a 1) : ℝ) : ℂ) := by
    rw [firstPointProduct, hframe, hval, hframe', htail]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
    exact (mul_assoc _ _ _).symm
  rw [hy0] at hF
  simp only [configurationIntegrand, configurationSign, firstPointCoefficient,
    Fin.prod_univ_succ]
  exact key _ _ _ _ _ _ _ _ _ _ hF

variable {Φ σ} in
/-- The product of a continuous form on the first boundary point with an integrable form on the
others is integrable. -/
theorem isConfigurationIntegrable_firstPointProduct (hσ : Manifold.ContinuousInCharts (𝓡 n) σ)
    (hΦ : IsConfigurationIntegrable oM oN fun x ys w => (Φ x ys w : ℂ)) :
    IsConfigurationIntegrable oM oN (firstPointProduct Φ σ) := by
  refine ⟨(Supplements.isTopForm_wedgeValue _).isConfigurationForm, fun c e' => ?_⟩
  obtain ⟨e₀, e, rfl⟩ : ∃ e₀ e, e' = Fin.cons e₀ e := ⟨_, _, (Fin.cons_self_tail e').symm⟩
  have hpi : ∀ k d : ℕ, SigmaFinite (volume : Measure (Fin k → EuclideanSpace ℝ (Fin d))) :=
    fun k d => by
      rw [volume_pi]
      infer_instance
  have := hpi o (n + 1)
  have := hpi m n
  have : SFinite (volume : Measure (ConfigurationVector n o m)) :=
    inferInstanceAs (SFinite ((volume : Measure (Fin o → EuclideanSpace ℝ (Fin (n + 1)))).prod
      (volume : Measure (Fin m → EuclideanSpace ℝ (Fin n)))))
  have h := (integrableOn_firstPointCoefficient oN hσ e₀).ofReal (𝕜 := ℂ) |>.mul_prod (hΦ.2 c e)
  rw [Measure.prod_restrict] at h
  refine ((((measurePreserving_configurationSplit (n := n) (o := o) (m := m)
    ).integrableOn_comp_preimage (configurationSplit n o m).measurableEmbedding).2 h).mono_set
      (t := configurationSplit n o m ⁻¹' _) fun u hu => ?_).const_mul ((-1 : ℂ) ^ (m * n * n))
        |>.congr (Filter.Eventually.of_forall fun u => ?_)
  · rw [mem_preimage, configurationSplit_apply]
    exact ⟨hu.2.1 0, hu.1, fun b => hu.2.1 b.succ, hu.2.2.1, fun a b hab =>
      Fin.succ_injective _ (@hu.2.2.2 a.succ b.succ hab)⟩
  · simp only [Function.comp_apply, configurationSplit_apply]
    exact (configurationIntegrand_firstPointProduct oM oN Φ σ c e₀ e u).symm

/-- Finitely many charts carry the coefficient of a form on one boundary point. -/
theorem exists_finset_firstPointCoefficient :
    ∃ S : Finset N, ∀ e ∉ S, ∀ (σ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin n]→L[ℝ] ℝ) z,
      firstPointCoefficient oN σ e z = 0 := by
  classical
  refine ⟨((Manifold.chartPartition (𝓡 n) N).1.locallyFinite.finite_nonempty_of_compact).toFinset,
    fun e he σ z => ?_⟩
  have h0 : (Manifold.chartPartition (𝓡 n) N).1 e ((extChartAt (𝓡 n) e).symm z) = 0 := by
    by_contra h
    exact he ((Set.Finite.mem_toFinset _).2 ⟨_, h⟩)
  simp only [firstPointCoefficient, h0, zero_mul]

/-- The integral in one product of charts, the first point not meeting the others. -/
theorem setIntegral_firstPointProduct (c : Fin o → M) (e₀ : N) (e : Fin m → N)
    (h : ∀ᵐ u ∂(volume : Measure (ConfigurationVector n o (m + 1))),
      u ∈ configurationBox c (Fin.cons e₀ e : Fin (m + 1) → N) →
      configurationTail n o m u ∈ configurationTarget c e →
        ∀ b, configurationBoundaryPoint e (configurationTail n o m u) b ≠
          (extChartAt (𝓡 n) e₀).symm (u.2 0)) :
    ∫ u in configurationTarget c (Fin.cons e₀ e : Fin (m + 1) → N),
        configurationIntegrand oM oN (firstPointProduct Φ σ) c (Fin.cons e₀ e) u =
      (-1 : ℂ) ^ (m * n * n) *
        ((((∫ z in (extChartAt (𝓡 n) e₀).target, firstPointCoefficient oN σ e₀ z : ℝ)) : ℂ) *
          ∫ u in configurationTarget c e,
            configurationIntegrand oM oN (fun x ys w => (Φ x ys w : ℂ)) c e u) := by
  have hset : (configurationTarget c (Fin.cons e₀ e : Fin (m + 1) → N)) =ᵐ[volume]
      configurationSplit n o m ⁻¹'
        ((extChartAt (𝓡 n) e₀).target ×ˢ configurationTarget c e) := by
    rw [Filter.eventuallyEq_set]
    filter_upwards [h] with u hu
    rw [mem_preimage, configurationSplit_apply, mem_prod]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨h2 0, h1, fun b => h2 b.succ, h3, fun a b hab => ?_⟩
      exact Fin.succ_injective _ (@h4 a.succ b.succ hab)
    · rintro ⟨h0, hT⟩
      obtain ⟨h1, h2, h3, h4⟩ := id hT
      have hbox : ∀ b, u.2 b ∈ (extChartAt (𝓡 n) ((Fin.cons e₀ e : Fin (m + 1) → N) b)).target :=
        Fin.cases h0 h2
      refine ⟨h1, hbox, h3, ?_⟩
      have hne := hu ⟨h1, hbox⟩ hT
      intro a b hab
      induction a using Fin.cases with
      | zero =>
        induction b using Fin.cases with
        | zero => rfl
        | succ b => exact absurd hab.symm (hne b)
      | succ a =>
        induction b using Fin.cases with
        | zero => exact absurd hab (hne a)
        | succ b => exact congrArg Fin.succ (h4 hab)
  have hint : ∀ u : ConfigurationVector n o (m + 1),
      configurationIntegrand oM oN (firstPointProduct Φ σ) c (Fin.cons e₀ e) u =
      (fun p : EuclideanSpace ℝ (Fin n) × ConfigurationVector n o m =>
        (-1 : ℂ) ^ (m * n * n) * ((firstPointCoefficient oN σ e₀ p.1 : ℂ) *
          configurationIntegrand oM oN (fun x ys w => (Φ x ys w : ℂ)) c e p.2))
        (configurationSplit n o m u) := fun u => by
    rw [configurationSplit_apply]
    exact configurationIntegrand_firstPointProduct oM oN Φ σ c e₀ e u
  have hsplit := (measurePreserving_configurationSplit (n := n) (o := o) (m := m)
    ).setIntegral_preimage_emb (configurationSplit n o m).measurableEmbedding
      (fun p : EuclideanSpace ℝ (Fin n) × ConfigurationVector n o m =>
        (-1 : ℂ) ^ (m * n * n) * ((firstPointCoefficient oN σ e₀ p.1 : ℂ) *
          configurationIntegrand oM oN (fun x ys w => (Φ x ys w : ℂ)) c e p.2))
      ((extChartAt (𝓡 n) e₀).target ×ˢ configurationTarget c e)
  calc _ = _ := setIntegral_congr_set hset
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall hint)
    _ = _ := hsplit
    _ = _ := integral_const_mul _ _
    _ = _ := by
      refine congrArg (_ * ·) ?_
      rw [← integral_complex_ofReal]
      have hpi : ∀ k d : ℕ,
          SigmaFinite (volume : Measure (Fin k → EuclideanSpace ℝ (Fin d))) := fun k d => by
        rw [volume_pi]
        infer_instance
      have := hpi o (n + 1)
      have := hpi m n
      have : SFinite (volume : Measure (ConfigurationVector n o m)) :=
        inferInstanceAs (SFinite ((volume : Measure (Fin o → EuclideanSpace ℝ (Fin (n + 1)))).prod
          (volume : Measure (Fin m → EuclideanSpace ℝ (Fin n)))))
      rw [Measure.volume_eq_prod]
      exact setIntegral_prod_mul (fun z => (firstPointCoefficient oN σ e₀ z : ℂ))
        (fun v => configurationIntegrand oM oN (fun x ys w => (Φ x ys w : ℂ)) c e v) _ _

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] [IsManifold (𝓡 n) ∞ N]
  [T2Space N] [CompactSpace N] in
/-- The charts of the first point and of the others. -/
def firstPointCharts : N × ((Fin o → M) × (Fin m → N)) ≃ (Fin o → M) × (Fin (m + 1) → N) where
  toFun p := (p.2.1, Fin.cons p.1 p.2.2)
  invFun q := (q.2 0, q.1, Fin.tail q.2)
  left_inv p := by simp
  right_inv q := by simp

/-- The integral over configurations as a sum over the charts of the first point and of the
others. -/
theorem configurationIntegral_firstPointProduct_eq_sum
    (hint : IsConfigurationIntegrable oM oN (firstPointProduct Φ σ))
    {B : N → (Fin o → M) × (Fin m → N) → ℂ}
    (hterm : ∀ e₀ ce, ∫ u in configurationTarget ce.1 (Fin.cons e₀ ce.2 : Fin (m + 1) → N),
        configurationIntegrand oM oN (firstPointProduct Φ σ) ce.1 (Fin.cons e₀ ce.2) u =
      ((∫ z in (extChartAt (𝓡 n) e₀).target, firstPointCoefficient oN σ e₀ z : ℝ) : ℂ) *
        B e₀ ce)
    {S : Finset ((Fin o → M) × (Fin m → N))} (hS : ∀ e₀, ∀ ce ∉ S, B e₀ ce = 0) :
    configurationIntegral oM oN (firstPointProduct Φ σ) =
      ∑ᶠ e₀ : N, ((∫ z in (extChartAt (𝓡 n) e₀).target, firstPointCoefficient oN σ e₀ z : ℝ) : ℂ) *
        ∑ ce ∈ S, B e₀ ce := by
  classical
  obtain ⟨S₀, hS₀⟩ := exists_finset_firstPointCoefficient (n := n) oN
  have hA : ∀ e₀ ∉ S₀,
      (∫ z in (extChartAt (𝓡 n) e₀).target, firstPointCoefficient oN σ e₀ z : ℝ) = 0 :=
    fun e₀ he => by simp [hS₀ e₀ he]
  rw [Supplements.configurationIntegral_eq_finsum hint]
  refine (finsum_comp_equiv (firstPointCharts (o := o) (m := m))).symm.trans ?_
  refine (finsum_congr (g := fun p : N × ((Fin o → M) × (Fin m → N)) =>
    ((∫ z in (extChartAt (𝓡 n) p.1).target, firstPointCoefficient oN σ p.1 z : ℝ) : ℂ) *
      B p.1 p.2) fun p => hterm p.1 p.2).trans ?_
  rw [finsum_eq_sum_of_support_subset _ (s := S₀ ×ˢ S) (fun p hp => ?_),
    finsum_eq_sum_of_support_subset _ (s := S₀) (fun e₀ he => ?_), Finset.sum_product]
  · simp only [Finset.mul_sum]
  · by_contra h
    exact he (by simp only [hA e₀ h, Complex.ofReal_zero, zero_mul])
  · by_contra h
    simp only [Finset.coe_product, mem_prod, SetLike.mem_coe, not_and_or] at h
    rcases h with h | h
    · exact hp (by simp only [hA _ h, Complex.ofReal_zero, zero_mul])
    · exact hp (by simp only [hS _ _ h, mul_zero])

/-- The terms of an integral over configurations outside finitely many products of charts. -/
theorem exists_finset_configurationIntegral :
    ∃ S : Finset ((Fin o → M) × (Fin m → N)), ∀ F : (Fin o → M) → (Fin m → N) →
        (Fin (o * (n + 1) + m * n) → ConfigurationVector n o m) → ℂ,
      (∀ ce ∉ S, ∀ u, configurationIntegrand oM oN F ce.1 ce.2 u = 0) ∧
      (IsConfigurationIntegrable oM oN F → configurationIntegral oM oN F = ∑ ce ∈ S,
        ∫ u in configurationTarget ce.1 ce.2, configurationIntegrand oM oN F ce.1 ce.2 u) := by
  obtain ⟨S, hS, -⟩ := exists_finset_partitionWeight n o m M N
  exact ⟨S, fun F => ⟨fun ce hce => configurationIntegrand_eq_zero (hS ce hce), fun hF =>
    configurationIntegral_eq_sum hF hS⟩⟩

/-- **The first boundary point splits off** in positive dimension. -/
theorem configurationIntegral_firstPoint (hn : n ≠ 0)
    {Φ : (Fin o → M) → (Fin m → N) →
      ConfigurationVector n o m [⋀^Fin (o * (n + 1) + m * n)]→L[ℝ] ℝ}
    {σ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin n]→L[ℝ] ℝ}
    (hΦ : IsConfigurationIntegrable oM oN fun x ys w => (Φ x ys w : ℂ))
    (hint : IsConfigurationIntegrable oM oN (firstPointProduct Φ σ)) :
    configurationIntegral (k := o) (m := m + 1) oM oN (fun x y w =>
      ((wedgeValue
        [(⟨_, (Φ x (Fin.tail y)).compContinuousLinearMap (configurationTail n o m)⟩ :
            HomForm (ConfigurationVector n o (m + 1))),
          ⟨n, (show EuclideanSpace ℝ (Fin n) [⋀^Fin n]→L[ℝ] ℝ from σ (y 0)).compContinuousLinearMap
            (boundaryProjection n 0)⟩] w : ℝ) : ℂ)) =
      (-1 : ℂ) ^ (m * n * n) * ((Manifold.integral (𝓡 n) oN σ : ℝ) : ℂ) *
        configurationIntegral oM oN (fun x ys w => (Φ x ys w : ℂ)) := by
  obtain ⟨S, hS⟩ := exists_finset_configurationIntegral (o := o) (m := m) oM oN
  obtain ⟨h0, hsum⟩ := hS fun x ys w => (Φ x ys w : ℂ)
  refine (configurationIntegral_firstPointProduct_eq_sum oM oN Φ σ hint
    (B := fun _ ce => (-1 : ℂ) ^ (m * n * n) * ∫ u in configurationTarget ce.1 ce.2,
      configurationIntegrand oM oN (fun x ys w => (Φ x ys w : ℂ)) ce.1 ce.2 u)
    (fun e₀ ce => ?_) (S := S) fun _ ce hce => by simp [h0 ce hce]).trans ?_
  · rw [setIntegral_firstPointProduct oM oN Φ σ ce.1 e₀ ce.2, mul_left_comm]
    filter_upwards [ae_injective_boundaryPoint (n := n) ce.1 (Fin.cons e₀ ce.2)] with u hu hbox _
      b hb
    have hinj := @hu hn hbox b.succ 0 (by
      exact hb)
    exact Fin.succ_ne_zero b hinj
  · rw [hsum hΦ, integral_eq_finsum_firstPointCoefficient]
    obtain ⟨S₀, hS₀⟩ := exists_finset_firstPointCoefficient (n := n) oN
    rw [finsum_eq_sum_of_support_subset _ (s := S₀) (fun e he => by
        by_contra h; exact he (by simp [hS₀ e h])),
      finsum_eq_sum_of_support_subset _ (s := S₀) (fun e he => by
        by_contra h; exact he (by simp [hS₀ e h])),
      Complex.ofReal_sum]
    simp only [← Finset.mul_sum]
    rw [← Finset.sum_mul]
    ring

open Classical in
/-- **The first boundary point splits off** in dimension zero, away from the others. -/
theorem configurationIntegral_firstPoint_of_dim_zero (hn : n = 0)
    {Φ : (Fin o → M) → (Fin m → N) →
      ConfigurationVector n o m [⋀^Fin (o * (n + 1) + m * n)]→L[ℝ] ℝ}
    {σ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin n]→L[ℝ] ℝ}
    (hΦ : IsConfigurationIntegrable oM oN fun x ys w => (Φ x ys w : ℂ))
    (hint : IsConfigurationIntegrable oM oN (firstPointProduct Φ σ)) :
    configurationIntegral (k := o) (m := m + 1) oM oN (fun x y w =>
      ((wedgeValue
        [(⟨_, (Φ x (Fin.tail y)).compContinuousLinearMap (configurationTail n o m)⟩ :
            HomForm (ConfigurationVector n o (m + 1))),
          ⟨n, (show EuclideanSpace ℝ (Fin n) [⋀^Fin n]→L[ℝ] ℝ from σ (y 0)).compContinuousLinearMap
            (boundaryProjection n 0)⟩] w : ℝ) : ℂ)) =
      ∑ᶠ y : N,
        ((Manifold.integral (𝓡 n) oN (fun z => if z = y then σ z else 0) : ℝ) : ℂ) *
          configurationIntegral oM oN (fun x ys w => if y ∈ range ys then 0 else (Φ x ys w : ℂ)) := by
  subst hn
  have hpt : ∀ (e : N) (z : EuclideanSpace ℝ (Fin 0)), (extChartAt (𝓡 0) e).symm z = e := fun e z =>
    Subsingleton.elim (extChartAt (𝓡 0) e e) z ▸ (extChartAt (𝓡 0) e).left_inv
      (mem_extChartAt_source e)
  have hpts : ∀ (e : Fin m → N) (u : ConfigurationVector 0 o m) b,
      configurationBoundaryPoint e u b = e b := fun e u b => hpt _ _
  obtain ⟨S, hS⟩ := exists_finset_configurationIntegral (o := o) (m := m) oM oN
  refine (configurationIntegral_firstPointProduct_eq_sum oM oN Φ σ hint
    (B := fun e₀ ce => ∫ u in configurationTarget ce.1 ce.2,
      configurationIntegrand oM oN (fun x ys w => if e₀ ∈ range ys then 0 else (Φ x ys w : ℂ))
        ce.1 ce.2 u)
    (fun e₀ ce => ?_) (S := S) fun e₀ ce hce => by simp [(hS _).1 ce hce]).trans ?_
  · by_cases hmem : e₀ ∈ range ce.2
    · obtain ⟨b, hb⟩ := hmem
      have hempty : configurationTarget (n := 0) ce.1 (Fin.cons e₀ ce.2 : Fin (m + 1) → N) = ∅ := by
        refine eq_empty_of_forall_notMem fun u hu => Fin.succ_ne_zero b (hu.2.2.2 ?_)
        exact ((hpt _ _).trans hb).trans (hpt e₀ _).symm
      rw [hempty, setIntegral_empty]
      refine (mul_eq_zero_of_right _ (setIntegral_eq_zero_of_forall_eq_zero fun u _ => ?_)).symm
      refine mul_eq_zero_of_right _ ?_
      exact if_pos ⟨b, (hpts ce.2 u b).trans hb⟩
    · rw [setIntegral_firstPointProduct oM oN Φ σ ce.1 e₀ ce.2
        (Filter.Eventually.of_forall fun u _ _ b hb =>
          hmem ⟨b, (hpts ce.2 _ b).symm.trans (hb.trans (hpt _ _))⟩)]
      simp only [Nat.mul_zero, pow_zero, one_mul]
      refine congrArg (_ * ·) (integral_congr_ae (Filter.Eventually.of_forall fun u => ?_))
      refine congrArg (_ * ·) (if_neg ?_).symm
      rintro ⟨b, hb⟩
      exact hmem ⟨b, (hpts ce.2 u b).symm.trans hb⟩
  · refine finsum_congr fun e₀ => ?_
    have hint : IsConfigurationIntegrable oM oN fun x ys w =>
        if e₀ ∈ range ys then 0 else (Φ x ys w : ℂ) := by
      refine ⟨(hΦ.1.mul fun _ ys => if e₀ ∈ range ys then 0 else 1).congr fun x ys _ _ _ w => by
        split_ifs <;> simp, fun c e => ?_⟩
      refine ((hΦ.2 c e).const_mul (if e₀ ∈ range e then 0 else 1)).congr
        (Filter.Eventually.of_forall fun u => ?_)
      have he : e₀ ∈ range (configurationBoundaryPoint e u) ↔ e₀ ∈ range e := by
        rw [funext (hpts e u)]
      show _ * (_ * _) = _ * ite (e₀ ∈ range (configurationBoundaryPoint e u)) _ _
      simp only [he]
      split_ifs <;> simp
    rw [← (hS _).2 hint, integral_eq_finsum_firstPointCoefficient, finsum_eq_single _ e₀]
    · simp only [firstPointCoefficient, hpt, if_true]
    · intro e he
      refine setIntegral_eq_zero_of_forall_eq_zero fun z _ => mul_eq_zero_of_right _ ?_
      exact DFunLike.congr_fun (if_neg fun h => he ((hpt e z).symm.trans h)) _

end BVBFV
