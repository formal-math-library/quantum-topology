/-
The differential of the integrand of a graph in a product of charts.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ChartTangent
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.Slots
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.WedgeListDeriv

/-!
# The differential of the integrand

In a product of charts, at coordinates with the bulk points off the boundary and joined points
distinct, the product of the factors of a graph is smooth and its exterior derivative is the sum
over the slots of the product with that factor replaced by its differential, with the sign of the
degrees before it.

## Main definitions

* `BVBFV.slotReading`: a factor in a product of charts.
* `BVBFV.GraphRegularAt`: the forms of the factors are smooth where they are evaluated.

## Main results

* `BVBFV.extDeriv_slotReading`
* `BVBFV.extDeriv_graphReading`: the Leibniz rule for the integrand.
* `BVBFV.contDiffAt_graphReading`: its smoothness.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Manifold
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}
  {k : ℕ} {τ : Fin k → V.Monomial} {l : List (G.variables ι).Point}

/-- The factor at a slot read in a product of charts. -/
def slotReading (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) (c : Fin k → M)
    (e : Fin (boundaryCount G l) → N) (s : GraphSlot V G τ l) :
    FormField (ConfigurationVector n k (boundaryCount G l)) :=
  ⟨slotDegree P s, fun u =>
    (slotFormAt P (configurationBulkPoint c u) (configurationBoundaryPoint e u) s
      ).compContinuousLinearMap (chartTangent c e u)⟩

/-- The differential of a factor read in a product of charts, at given coordinates. -/
def slotDifferentialReading (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length)
    (c : Fin k → M) (e : Fin (boundaryCount G l) → N)
    (u : ConfigurationVector n k (boundaryCount G l)) (s : GraphSlot V G τ l) :
    HomForm (ConfigurationVector n k (boundaryCount G l)) :=
  ⟨slotDegree P s + 1,
    (slotDifferentialAt P (configurationBulkPoint c u) (configurationBoundaryPoint e u) s
      ).compContinuousLinearMap (chartTangent c e u)⟩

/-- The forms of the factors are smooth where they are evaluated: the boundary map, the residual
fields at the leaves and the propagator at the pairs of joined points. -/
structure GraphRegularAt (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) (x : Fin k → M)
    (y : Fin (boundaryCount G l) → N) : Prop where
  /-- The boundary map is smooth. -/
  incl : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ G.incl
  /-- The residual fields are smooth. -/
  residual : ∀ h a, P h = Sum.inr a →
    IsSmoothForm (𝓡∂ (n + 1)) (residualFieldForm (G := G) a)
  /-- The propagator is smooth at the pairs of joined points. -/
  pair : ∀ h h', P h = Sum.inl h' → h.field.isLeft →
    ContDiffWithinAt ℝ ∞
      (formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (h.point x y, h'.point x y) G.eta)
      (range ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))))
      (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (h.point x y, h'.point x y)
        (h.point x y, h'.point x y))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The form of a composite variable is smooth. -/
theorem isSmoothForm_castDegree_boundaryForm (a : Fin l.length) {q : ℕ}
    (h : ∀ y, (boundaryForm (G := G) a y).1 = q) :
    IsSmoothForm (𝓡 n) fun y => show EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ from
      castDegree (h y) (boundaryForm (G := G) a y).2 := by
  suffices key : ∀ (f : N → HomForm (EuclideanSpace ℝ (Fin n))) (hf : ∀ y, (f y).1 = q),
      (f = fun y => boundaryForm (G := G) a y) →
      IsSmoothForm (𝓡 n) fun y => show EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ from
        castDegree (hf y) (f y).2 from key _ h rfl
  intro f hf he
  by_cases hN : Nonempty N
  · rcases hl : l.get a with ⟨(z | ⟨inA, I, q'⟩), α⟩
    · have hf0 : f = fun _ => (⟨0, 0⟩ : HomForm (EuclideanSpace ℝ (Fin n))) := by
        rw [he]; funext y; unfold boundaryForm; rw [hl]
      subst hf0
      obtain rfl : 0 = q := hf hN.some
      exact isSmoothForm_zero
    · have hf1 : f = fun y => (⟨q', show EuclideanSpace ℝ (Fin n) [⋀^Fin q']→L[ℝ] ℝ from
          (show sideForms n N (bif inA then G.aPart else G.aPartᶜ) q' from α).1 y⟩ :
            HomForm (EuclideanSpace ℝ (Fin n))) := by
        rw [he]; funext y; unfold boundaryForm; rw [hl]
      subst hf1
      obtain rfl : q' = q := hf hN.some
      exact (show sideForms n N (bif inA then G.aPart else G.aPartᶜ) q' from α).2.1
  · intro x
    exact absurd ⟨x⟩ hN

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A boundary field is smooth. -/
theorem isSmoothForm_boundaryFieldForm (b : Fin (boundaryCount G l)) :
    IsSmoothForm (𝓡 n) (boundaryFieldForm (G := G) (l := l) b) :=
  isSmoothForm_castDegree_boundaryForm _
    (boundaryForm_degree (isSome_block_boundaryPositions (G := G) (l := l) b))

/-- The point of an insertion as a function of the coordinates, with its differential. -/
theorem hasMFDerivAt_point {c : Fin k → M} {e : Fin (boundaryCount G l) → N}
    {u : ConfigurationVector n k (boundaryCount G l)} (hu : IsInteriorCoordinate c e u)
    (hincl : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ G.incl) (h : HalfEdge V G τ l) :
    HasMFDerivAt 𝓘(ℝ, ConfigurationVector n k (boundaryCount G l)) (𝓡∂ (n + 1))
      (fun u => h.point (configurationBulkPoint c u) (configurationBoundaryPoint e u)) u
      ((h.pointDeriv (configurationBoundaryPoint e u)).comp (chartTangent c e u)) := by
  rcases h with ⟨v, p⟩ | ⟨b, p⟩
  · exact hasMFDerivAt_configurationBulkPoint hu v
  · have h2 := hasMFDerivAt_configurationBoundaryPoint hu b
    have h1 := ((hincl (configurationBoundaryPoint e u b)).mdifferentiableAt
      (by simp)).hasMFDerivAt
    exact (HasMFDerivAt.comp (f := fun u => configurationBoundaryPoint e u b) (g := G.incl)
      u h1 h2).congr_mfderiv rfl

/-- The point of an insertion depends smoothly on the coordinates. -/
theorem eventually_contMDiffAt_point {c : Fin k → M} {e : Fin (boundaryCount G l) → N}
    {u : ConfigurationVector n k (boundaryCount G l)} (hu : IsInteriorCoordinate c e u)
    (hincl : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ G.incl) (h : HalfEdge V G τ l) :
    ∀ᶠ u' in 𝓝 u, ContMDiffAt 𝓘(ℝ, ConfigurationVector n k (boundaryCount G l)) (𝓡∂ (n + 1)) ∞
      (fun u => h.point (configurationBulkPoint c u) (configurationBoundaryPoint e u)) u' := by
  filter_upwards [eventually_isInteriorCoordinate hu] with u' hu'
  rcases h with ⟨v, p⟩ | ⟨b, p⟩
  · exact contMDiffAt_configurationBulkPoint hu' v
  · exact (hincl _).comp u' (contMDiffAt_configurationBoundaryPoint hu' b)

section Coordinates

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] {q : ℕ}

/-- A field which near a point is the pull-back of a smooth form along a smooth map is smooth
there, and its differential is the pull-back of the differential of the form. -/
theorem contDiffAt_and_extDeriv_of_eventually_pullback {a : W → W [⋀^Fin q]→L[ℝ] ℝ} {f : W → X}
    {u : W} (df : W → W →L[ℝ] E) (hf : ∀ᶠ u' in 𝓝 u, ContMDiffAt 𝓘(ℝ, W) I ∞ f u')
    (hdf : ∀ᶠ u' in 𝓝 u, HasMFDerivAt 𝓘(ℝ, W) I f u' (df u'))
    {η : (y : X) → TangentSpace I y [⋀^Fin q]→L[ℝ] ℝ}
    (hη : ContDiffWithinAt ℝ ∞ (formInChartB I (f u) η) (range I) (extChartAt I (f u) (f u)))
    (ha : ∀ᶠ u' in 𝓝 u,
      a u' = (show E [⋀^Fin q]→L[ℝ] ℝ from η (f u')).compContinuousLinearMap (df u')) :
    ContDiffAt ℝ ∞ a u ∧ _root_.extDeriv a u =
      (show E [⋀^Fin (q + 1)]→L[ℝ] ℝ from
        Manifold.extDeriv I η (f u)).compContinuousLinearMap (df u) := by
  have e : ∀ᶠ u' in 𝓝 u,
      a u' = (show W [⋀^Fin q]→L[ℝ] ℝ from pullback 𝓘(ℝ, W) I f η u') := by
    filter_upwards [hdf, ha] with u' hd h'
    refine h'.trans (ContinuousAlternatingMap.ext fun w => ?_)
    refine Eq.trans ?_ (pullback_apply f η u' w).symm
    rw [hd.mfderiv]
    rfl
  have h := contDiffWithinAt_formInChart_pullback hf hη
  simp only [formInChart_modelSpace, modelWithCornersSelf_coe, range_id,
    modelWithCornersSelf_coe_symm, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq] at h
  refine ⟨ContDiffAt.congr_of_eventuallyEq h e, ?_⟩
  rw [Filter.EventuallyEq.extDeriv_eq e]
  refine (extDeriv_pullback_coordinates hf (hη.differentiableWithinAt (by simp))).trans
    (ContinuousAlternatingMap.ext fun w => ?_)
  refine (pullback_apply f (Manifold.extDeriv I η) u w).trans ?_
  rw [hdf.self_of_nhds.mfderiv]
  rfl

end Coordinates

/-- **The differential of a factor** in a product of charts, and its smoothness. -/
theorem extDeriv_slotReading {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}
    {c : Fin k → M} {e : Fin (boundaryCount G l) → N}
    {u : ConfigurationVector n k (boundaryCount G l)} (hu : IsInteriorCoordinate c e u)
    (hreg : GraphRegularAt P (configurationBulkPoint c u) (configurationBoundaryPoint e u))
    {s : GraphSlot V G τ l} (hs : s ∈ graphSlots V G τ l P) :
    ContDiffAt ℝ ∞ (slotReading P c e s).2 u ∧
      (⟨slotDegree P s + 1, _root_.extDeriv (slotReading P c e s).2 u⟩ :
        HomForm (ConfigurationVector n k (boundaryCount G l))) =
          slotDifferentialReading P c e u s := by
  rcases s with (v | b) | h
  · have hmain := contDiffAt_and_extDeriv_of_eventually_pullback
      (a := (slotReading P c e (Sum.inl (Sum.inl v))).2) (fun u' => (bulkProjection n v).comp
        (chartTangent c e u'))
      ((eventually_isInteriorCoordinate hu).mono fun u' hu' =>
        contMDiffAt_configurationBulkPoint hu' v)
      ((eventually_isInteriorCoordinate hu).mono fun u' hu' =>
        hasMFDerivAt_configurationBulkPoint hu' v)
      (η := V.coeff (τ v))
      ((V.isSmooth (τ v)).contDiffWithinAt (configurationBulkPoint c u v))
      (Eventually.of_forall fun u' => rfl)
    refine ⟨hmain.1, congrArg (Sigma.mk (V.coeffDegree (τ v) + 1)) (hmain.2.trans ?_)⟩
    refine ContinuousAlternatingMap.ext fun w => ?_
    have h0 : Manifold.extDeriv (𝓡∂ (n + 1)) (V.coeff (τ v)) (configurationBulkPoint c u v) = 0 :=
      congrFun (V.closed (τ v)) _
    exact DFunLike.congr_fun (show (show EuclideanSpace ℝ (Fin (n + 1))
      [⋀^Fin (V.coeffDegree (τ v) + 1)]→L[ℝ] ℝ from
        Manifold.extDeriv (𝓡∂ (n + 1)) (V.coeff (τ v)) (configurationBulkPoint c u v)) = 0
      from h0) _
  · have hmain := contDiffAt_and_extDeriv_of_eventually_pullback
      (a := (slotReading P c e (Sum.inl (Sum.inr b))).2) (fun u' => (boundaryProjection n b).comp
        (chartTangent c e u'))
      ((eventually_isInteriorCoordinate hu).mono fun u' hu' =>
        contMDiffAt_configurationBoundaryPoint hu' b)
      ((eventually_isInteriorCoordinate hu).mono fun u' hu' =>
        hasMFDerivAt_configurationBoundaryPoint hu' b)
      (η := boundaryFieldForm (G := G) (l := l) b)
      ((isSmoothForm_boundaryFieldForm (G := G) (l := l) b).contDiffWithinAt
        (configurationBoundaryPoint e u b))
      (Eventually.of_forall fun u' => rfl)
    exact ⟨hmain.1, congrArg (Sigma.mk _) hmain.2⟩
  · have hfac : HalfEdge.hasFactor P h = true := by
      simp only [graphSlots, List.mem_append, List.mem_map] at hs
      rcases hs with (⟨_, _, e1⟩ | ⟨_, _, e1⟩) | ⟨h', hh', e1⟩
      · cases e1
      · cases e1
      · cases e1; exact (List.mem_filter.mp hh').2
    suffices key : ∀ q, P h = q →
        ContDiffAt ℝ ∞ (fun u => (insertionFormAt (configurationBulkPoint c u)
          (configurationBoundaryPoint e u) h q).compContinuousLinearMap (chartTangent c e u)) u ∧
        _root_.extDeriv (fun u => (insertionFormAt (configurationBulkPoint c u)
          (configurationBoundaryPoint e u) h q).compContinuousLinearMap (chartTangent c e u)) u =
          (insertionDifferentialAt (configurationBulkPoint c u) (configurationBoundaryPoint e u)
            h q).compContinuousLinearMap (chartTangent c e u) from
      ⟨(key _ rfl).1, congrArg (Sigma.mk (insertionDegree (P h) + 1)) (key _ rfl).2⟩
    rintro (h' | a) hq
    · have hleft : h.field.isLeft = true := by
        simpa [HalfEdge.hasFactor, hq, Sum.not_isRight] using hfac
      have hmain := contDiffAt_and_extDeriv_of_eventually_pullback
        (a := fun u => (insertionFormAt (configurationBulkPoint c u)
          (configurationBoundaryPoint e u) h (Sum.inl h')).compContinuousLinearMap
            (chartTangent c e u))
        (fun u' => ((h.pointDeriv (configurationBoundaryPoint e u')).prod
          (h'.pointDeriv (configurationBoundaryPoint e u'))).comp (chartTangent c e u'))
        (((eventually_contMDiffAt_point hu hreg.incl h).and
          (eventually_contMDiffAt_point hu hreg.incl h')).mono fun u' hu' => hu'.1.prodMk hu'.2)
        ((eventually_isInteriorCoordinate hu).mono fun u' hu' =>
          (hasMFDerivAt_point hu' hreg.incl h).prodMk (hasMFDerivAt_point hu' hreg.incl h'))
        (η := G.eta) (hreg.pair h h' hq hleft) (Eventually.of_forall fun u' => rfl)
      exact hmain
    · exact contDiffAt_and_extDeriv_of_eventually_pullback
        (a := fun u => (insertionFormAt (configurationBulkPoint c u)
          (configurationBoundaryPoint e u) h (Sum.inr a)).compContinuousLinearMap
            (chartTangent c e u))
        (fun u' => (h.pointDeriv (configurationBoundaryPoint e u')).comp (chartTangent c e u'))
        (eventually_contMDiffAt_point hu hreg.incl h)
        ((eventually_isInteriorCoordinate hu).mono fun u' hu' =>
          hasMFDerivAt_point hu' hreg.incl h)
        (η := residualFieldForm (G := G) a)
        ((hreg.residual h a hq).contDiffWithinAt
          (h.point (configurationBulkPoint c u) (configurationBoundaryPoint e u)))
        (Eventually.of_forall fun u' => rfl)

/-- The product of the factors read in a product of charts. -/
def graphReading (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) (c : Fin k → M)
    (e : Fin (boundaryCount G l) → N) (q : ℕ) :
    ConfigurationVector n k (boundaryCount G l) →
      ConfigurationVector n k (boundaryCount G l) [⋀^Fin q]→L[ℝ] ℝ :=
  fun u => (wedgeForm q ((graphSlots V G τ l P).map fun s =>
    (⟨slotDegree P s,
      slotFormAt P (configurationBulkPoint c u) (configurationBoundaryPoint e u) s⟩ :
        HomForm (ConfigurationVector n k (boundaryCount G l))))).compContinuousLinearMap
    (chartTangent c e u)

/-- The product of the factors in charts is the product of the factors read in charts. -/
theorem graphReading_eq
    (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) (c : Fin k → M)
    (e : Fin (boundaryCount G l) → N) (q : ℕ) (u : ConfigurationVector n k (boundaryCount G l)) :
    graphReading P c e q u =
      wedgeForm q (((graphSlots V G τ l P).map (slotReading P c e)).map fun a => a.at' u) := by
  ext w
  rw [graphReading, ContinuousAlternatingMap.compContinuousLinearMap_apply, wedgeForm_apply,
    wedgeForm_apply, ← wedgeValue_map_comp, List.map_map, List.map_map]
  rfl

/-- The sum of the degrees of the slots. -/
def slotDegreeSum (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length)
    (L : List (GraphSlot V G τ l)) : ℕ :=
  (L.map (slotDegree P)).sum

/-- The product of the factors is smooth in a product of charts. -/
theorem contDiffAt_graphReading {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}
    {c : Fin k → M} {e : Fin (boundaryCount G l) → N}
    {u : ConfigurationVector n k (boundaryCount G l)} (hu : IsInteriorCoordinate c e u)
    (hreg : GraphRegularAt P (configurationBulkPoint c u) (configurationBoundaryPoint e u))
    (q : ℕ) : ContDiffAt ℝ ∞ (graphReading P c e q) u := by
  rw [show graphReading P c e q = fun u => wedgeForm q
      
    (((graphSlots V G τ l P).map (slotReading P c e)).map fun a => a.at' u) from
    funext (graphReading_eq P c e q)]
  refine contDiffAt_wedgeForm _ (fun a ha => ?_) q
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
  exact (extDeriv_slotReading hu hreg hs).1

/-- **The Leibniz rule for the integrand of a graph** in a product of charts. -/
theorem extDeriv_graphReading {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}
    {c : Fin k → M} {e : Fin (boundaryCount G l) → N}
    {u : ConfigurationVector n k (boundaryCount G l)} (hu : IsInteriorCoordinate c e u)
    (hreg : GraphRegularAt P (configurationBulkPoint c u) (configurationBoundaryPoint e u))
    {q : ℕ} (hq : slotDegreeSum P (graphSlots V G τ l P) = q)
    (w : Fin (q + 1) → ConfigurationVector n k (boundaryCount G l)) :
    _root_.extDeriv (graphReading P c e q) u w =
      ∑ i : Fin (graphSlots V G τ l P).length,
        (-1 : ℝ) ^ slotDegreeSum P ((graphSlots V G τ l P).take i) *
          wedgeValue
            (((graphSlots V G τ l P).map fun s =>
              (⟨slotDegree P s, slotFormAt P (configurationBulkPoint c u)
                (configurationBoundaryPoint e u) s⟩ :
                  HomForm (ConfigurationVector n k (boundaryCount G l)))).set i
              ⟨slotDegree P ((graphSlots V G τ l P).get i) + 1,
                slotDifferentialAt P (configurationBulkPoint c u) (configurationBoundaryPoint e u)
                  ((graphSlots V G τ l P).get i)⟩)
            (chartTangent c e u ∘ w) := by
  have htot : ∀ L' : List (GraphSlot V G τ l),
      totalDegree (L'.map (slotReading P c e)) = slotDegreeSum P L' := fun L' => by
    simp [totalDegree, slotDegreeSum, slotReading, Function.comp_def]
  rw [show graphReading P c e q = fun u => wedgeForm q 
    (((graphSlots V G τ l P).map (slotReading P c e)).map fun a => a.at' u) from
    funext (graphReading_eq P c e q), ← extDerivWithin_univ,
    extDerivWithin_wedgeForm _ uniqueDiffWithinAt_univ ?_ ((htot _).trans hq)]
  · have hlen : ((graphSlots V G τ l P).map (slotReading P c e)).length =
        (graphSlots V G τ l P).length := by simp
    refine Fintype.sum_equiv (finCongr hlen) _ _ fun i => ?_
    have hget : ((graphSlots V G τ l P).map (slotReading P c e)).get i =
        slotReading P c e ((graphSlots V G τ l P).get (finCongr hlen i)) := by simp
    rw [hget, ← List.map_take, htot]
    congr 1
    rw [← wedgeValue_map_comp, List.map_set, List.map_set, List.map_map, List.map_map]
    refine congrArg₂ (fun (L' : List (HomForm (ConfigurationVector n k (boundaryCount G l)))) a =>
      wedgeValue (L'.set i a) w) rfl ?_
    refine Eq.trans ?_ (extDeriv_slotReading hu hreg (List.get_mem _ (finCongr hlen i))).2
    exact congrArg (Sigma.mk (β := fun q' =>
      ConfigurationVector n k (boundaryCount G l) [⋀^Fin q']→L[ℝ] ℝ) _)
        (congrFun (extDerivWithin_univ _) u)
  · intro a ha
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
    exact ((extDeriv_slotReading hu hreg hs).1.differentiableAt (by simp)).differentiableWithinAt

end BVBFV
