import Canon.Lemmas.DerivedGeometry.SmoothPoints.EdgeMap
import Canon.Lemmas.DerivedGeometry.SmoothPoints.SingularityFibrePullback
import Canon.Lemmas.DerivedGeometry.SmoothPoints.SingularityFibreSupport

/-!
# The singularities of a stack over a point with a chart

Let the affines smooth over a prestack be quasi-smooth of finite type, and let a dg point `w` pass
through one of them. A point of the singularities over `w` is then given by its functionals on the
charts through `w` alone, and its inverse images and the subsets in which it lies are read on these.

See more: Arinkin and Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, 8.1.5.

## Main results

* `DerivedGeometry.Prestack.bijective_onCharts`
* `DerivedGeometry.Prestack.liesInCondition_iff_onCharts`
-/

noncomputable section

universe u

open CategoryTheory SSet Simplicial Opposite CommDGAlgCat InfinityCat

namespace DerivedGeometry.DG

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} [Fact (IsSemifree R)] {K K' : Type u}
  [CommRing K] [IsDomain K] [CommRing K'] [IsDomain K'] {v : zeroHomology R →+* K}
  {v' : zeroHomology R →+* K'} {γ : K →+* K'}

/-- A functional followed by an injective map of values has the same point. -/
theorem functionalPoint_eq_of_injective (hγ : Function.Injective γ) (hv : ∀ r, γ (v r) = v' r)
    {Λ : singularityFunctionals v} {Λ' : singularityFunctionals v'}
    (h : ∀ ξ, Λ'.1 ξ = γ (Λ.1 ξ)) : functionalPoint v' Λ' = functionalPoint v Λ := by
  have e (x : SingularityRing R) :
      letI := v.toAlgebra
      letI := v'.toAlgebra
      SymmetricAlgebra.lift ({ toFun := Λ'.1, map_add' := map_add Λ'.1, map_smul' := Λ'.2 } :
          DegreeTwoClass R →ₗ[zeroHomology R] K') x =
        γ (SymmetricAlgebra.lift ({ toFun := Λ.1, map_add' := map_add Λ.1, map_smul' := Λ.2 } :
          DegreeTwoClass R →ₗ[zeroHomology R] K) x) := by
    let := v.toAlgebra
    let := v'.toAlgebra
    induction x using SymmetricAlgebra.induction with
    | algebraMap a => rw [AlgHom.commutes, AlgHom.commutes]; exact (hv a).symm
    | ι ξ => rw [SymmetricAlgebra.lift_ι_apply, SymmetricAlgebra.lift_ι_apply]; exact h ξ
    | mul a b ha hb => rw [map_mul, map_mul, map_mul, ha, hb]
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  exact PrimeSpectrum.ext (Ideal.ext fun x =>
    (iff_of_eq (congrArg (· = 0) (e x))).trans (map_eq_zero_iff γ hγ))

end DerivedGeometry.DG

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}

omit [Algebra ℚ k] in
/-- The algebra of a dg point is semifree. -/
local instance fact_isSemifree_algebraOf (w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    Fact (IsSemifree (algebraOf ((dgPoints.algebra Y).app _ w)).1) :=
  ⟨(algebraOf ((dgPoints.algebra Y).app _ w)).2⟩

/-- Along the identity edge the maps of `H₀` are the identity. -/
theorem zeroHomologyMap_apply_of_id {w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    {ψ : (algebraOf ((dgPoints.algebra Y).app _ w)).1 ⟶
      (algebraOf ((dgPoints.algebra Y).app _ w)).1}
    (hψ : (algebraEdge ψ).edge = (dgPoints.algebra Y).app _ (Edge.id w).edge) (x) :
    zeroHomologyMap ψ x = x :=
  have h := algebraEdge_id_dgPoints w
  have hid : zeroHomologyMap (𝟙 (algebraOf ((dgPoints.algebra Y).app _ w)).1) = AlgHom.id k _ :=
    zeroHomologyMap_id
  (zeroHomologyMap_apply_of_triangle (.idComp (.id w)) h h hψ x).trans
    ((DFunLike.congr_fun hid _).trans (DFunLike.congr_fun hid x))

/-- A class is related to itself along the identity. -/
theorem isRelatedClass_self (R : CommDGAlgCat.{u} k) [Fact (IsSemifree R)]
    (ξ : DG.DegreeTwoClass R) : DG.IsRelatedClass (𝟙 R) ξ ξ := by
  obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective ξ
  exact isRelatedClass_of_cycles (𝟙 R) f f (zero_mem _) fun a => (add_zero _).symm

section Pullback

variable {w w' w'' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {K K' K'' : Type u} [CommRing K]
  [CommRing K'] [CommRing K'']
  {ev : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →+* K}
  {ev' : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w')).1 →+* K'}
  {ev'' : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w'')).1 →+* K''}
  {g : Edge w w'} {γ : K →+* K'}

/-- The inverse image of an inverse image is the inverse image along the composite. -/
theorem IsChartPullback.comp {g' : Edge w' w''} {h : Edge w w''}
    (t : Nonempty (Edge.CompStruct g g' h)) {γ' : K' →+* K''} {A : chartFunctionals Y w ev}
    {A' : chartFunctionals Y w' ev'} {A'' : chartFunctionals Y w'' ev''}
    (hA : IsChartPullback g γ A A') (hA' : IsChartPullback g' γ' A' A'') :
    IsChartPullback h (γ'.comp γ) A A'' := by
  have := quasicategory_dgPoints Y
  obtain ⟨φ, hφ⟩ := exists_algebraMap_of_edge g
  obtain ⟨φ', hφ'⟩ := exists_algebraMap_of_edge g'
  refine ⟨fun ψ hψ x => ?_, fun c d ψ hψ td ξ => ?_⟩
  · exact (congrArg γ' (hA.1 φ hφ x)).trans ((hA'.1 φ' hφ' (zeroHomologyMap φ x)).trans
      (congrArg ev'' (zeroHomologyMap_apply_of_triangle t.some hφ hφ' hψ x).symm))
  · refine (exists_pushChart c g).elim fun e hx => hx.elim fun χ hx => ?_
    refine (hA'.2 ⟨c.chart, e, χ, hx.1⟩ d ψ hψ ?_ ξ).trans (congrArg γ' (hA.2 c e χ hx.1 hx.2 ξ))
    refine (TwoCells.nonempty_compStruct_iff _ _ _).2 ?_
    rw [← (TwoCells.nonempty_compStruct_iff _ _ _).1 hx.2, Category.assoc,
      (TwoCells.nonempty_compStruct_iff _ _ _).1 t, (TwoCells.nonempty_compStruct_iff _ _ _).1 td]

omit [Algebra ℚ k] in
/-- The functionals of an inverse image agree with those of the point. -/
theorem IsChartPullback.agreeAlong {A : chartFunctionals Y w ev} {A' : chartFunctionals Y w' ev'}
    (h : IsChartPullback g γ A A') : AgreeAlong g γ A.1 A'.1 :=
  agreeAlong_iff.2 fun c c' e d ψ t t' he ξ ξ' hξ => (exists_algebraMap_of_edge d).elim fun φ hφ =>
    (apply_eq_of_isRelatedClass ev' A' (c := ⟨c.chart, d, φ, hφ⟩) (D := c') e t' he ξ ξ' hξ).trans
      (h.2 c d φ hφ t ξ)

/-- Functionals that agree along an edge are inverse images. -/
theorem AgreeAlong.isChartPullback {A : chartFunctionals Y w ev} {A' : chartFunctionals Y w' ev'}
    (hev : CarriesEvaluation g γ ev ev') (h : AgreeAlong g γ A.1 A'.1) : IsChartPullback g γ A A' :=
  ⟨carriesEvaluation_iff.1 hev, fun c d φ hφ t ξ =>
    agreeAlong_iff.1 h c ⟨c.chart, d, φ, hφ⟩ (.id c.chart) d (𝟙 _) t ⟨.idComp _⟩
      (algebraEdge_id_dgPoints c.chart.1) ξ ξ (isRelatedClass_self _ ξ)⟩

/-- Along the identity the functionals are their own inverse images. -/
theorem isChartPullback_id (B : chartFunctionals Y w ev) {γ : K →+* K} (hγ : ∀ x, γ x = x) :
    IsChartPullback (.id w) γ B B := by
  obtain rfl : γ = RingHom.id K := RingHom.ext hγ
  exact AgreeAlong.isChartPullback (carriesEvaluation_iff.2 fun ψ hψ x =>
    congrArg ev (zeroHomologyMap_apply_of_id hψ x).symm) B.2

end Pullback

variable {w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {K : Type u} [CommRing K]
  {ev : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →+* K}

/-- Functionals that agree along the identity are equal. -/
theorem eq_of_agreeAlong_id {B B' : ∀ c : SmoothChartAt Y w, DG.singularityFunctionals (c.eval ev)}
    {δ : K →+* K} (hδ : ∀ x, δ x = x) (h : AgreeAlong (.id w) δ B B') : B' = B :=
  funext fun c => Subtype.ext (AddMonoidHom.ext fun ξ =>
    (agreeAlong_iff.1 h c c (.id c.chart) c.edge (𝟙 _) ⟨.compId _⟩ ⟨.idComp _⟩
      (algebraEdge_id_dgPoints c.chart.1) ξ ξ (isRelatedClass_self _ ξ)).trans (hδ _))

/-- Evaluation is carried to itself along the identity. -/
theorem carriesEvaluation_id {δ : K →+* K} (hδ : ∀ x, δ x = x) :
    CarriesEvaluation (.id w) δ ev ev := fun x => (hδ _).trans
  (congrArg ev (zeroHomologyMap_apply_of_id (algebraEdge_edgeMap _) x).symm)

omit [Algebra ℚ k] in
/-- A point over `ev` lies over `ev`. -/
theorem PointAbove.over (v : PointAbove Y w ev) :
    CarriesEvaluation v.edge (algebraMap K v.value) ev v.eval := v.2.2.2.2

/-- The functionals on the charts through a point over `ev`. -/
def functionalsAt (u : PointAbove Y w ev) (A : singularityFibre Y w ev) :
    chartFunctionals Y u.point u.eval :=
  ⟨A.1 u, A.2 u u (.id _) (AlgHom.id K _) ⟨.compId _⟩ (carriesEvaluation_id fun _ => rfl)⟩

/-- They are given by the values there. -/
theorem functionalsAt_eq {u : PointAbove Y w ev} {A : singularityFibre Y w ev}
    {B : chartFunctionals Y u.point u.eval} (h : A.1 u = B.1) : functionalsAt u A = B :=
  Subtype.ext h

/-- Along a map of points over `ev` the functionals are inverse images. -/
theorem isChartPullback_functionalsAt (A : singularityFibre Y w ev) {u u' : PointAbove Y w ev}
    {g : Edge u.point u'.point} {γ : u.value →+* u'.value}
    (hγ : ∀ x : K, γ (algebraMap K u.value x) = algebraMap K u'.value x)
    (t : Nonempty (Edge.CompStruct u.edge g u'.edge))
    (hev : CarriesEvaluation g γ u.eval u'.eval) :
    IsChartPullback g γ (functionalsAt u A) (functionalsAt u' A) :=
  AgreeAlong.isChartPullback hev (A.2 u u' g { γ with commutes' := hγ } t hev)

/-- The functionals of a point in `N` are in `N`. -/
theorem LiesInCondition.functionalsAt {N : SupportCondition Y} {A : singularityFibre Y w ev}
    (h : LiesInCondition Y w ev N A) (u : PointAbove Y w ev) [IsDomain u.value] :
    LiesInOnCharts Y u.point u.eval N (Prestack.functionalsAt u A) := fun c => h u c

/-- The point `ev` of `w` itself. -/
abbrev PointAbove.self (ev : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →+* K) :
    PointAbove Y w ev :=
  ⟨.of K K, w, .id w, ev, carriesEvaluation_id fun _ => rfl⟩

/-- The functionals of a point of the singularities on the charts through `w`. -/
def onCharts (A : singularityFibre Y w ev) : chartFunctionals Y w ev := by
  with_reducible exact functionalsAt (.self ev) A

/-- The functionals at a point are additive. -/
theorem functionalsAt_add (u : PointAbove Y w ev) (A B : singularityFibre Y w ev) :
    functionalsAt u (A + B) = functionalsAt u A + functionalsAt u B := rfl

/-- The functionals at a point are linear. -/
theorem functionalsAt_smul (u : PointAbove Y w ev) (r : K) (A : singularityFibre Y w ev) :
    functionalsAt u (r • A) = r • functionalsAt u A := rfl

/-- A point with values in a domain that lies in `N` does so on each chart. -/
theorem LiesInCondition.onCharts [IsDomain K] {N : SupportCondition Y} {A : singularityFibre Y w ev}
    (h : LiesInCondition Y w ev N A) : LiesInOnCharts Y w ev N (Prestack.onCharts A) := by
  have : IsDomain (PointAbove.self ev).value := ‹IsDomain K›
  delta Prestack.onCharts
  with_reducible exact h.functionalsAt (.self ev)

/-- The functionals at a point over `ev` are the inverse images of those at `ev`. -/
theorem isChartPullback_onCharts (A : singularityFibre Y w ev) (u : PointAbove Y w ev) :
    IsChartPullback u.edge (algebraMap K u.value) (onCharts A) (functionalsAt u A) := by
  delta onCharts
  with_reducible
    exact isChartPullback_functionalsAt A (u := .self ev) (u' := u) (g := u.edge)
      (γ := algebraMap K u.value) (fun _ => rfl) ⟨.idComp _⟩ u.over

section Bijective

variable [IsNoetherianRing k] (hT : InfinityCat.IsEquivalence (toAnimated k))
  (hft : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌, Algebra.FiniteType k
    (zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1))
  (hqs : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌,
    DG.IsQuasiSmoothAlgebra (algebraOf ((smoothPoints.algebra Y).app _ y)))
  (hw : Nonempty (SmoothChartAt Y w))
include hT hft hqs hw

set_option maxHeartbeats 1000000 in
/-- An inverse image agrees along a further edge with the only inverse image along the composite. -/
private theorem agreeAlong_of_isChartPullback {w' w'' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    {K' K'' : Type u} [CommRing K'] [CommRing K'']
    {ev' : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w')).1 →+* K'}
    {ev'' : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w'')).1 →+* K''}
    {g : Edge w w'} {g' : Edge w' w''} {h : Edge w w''}
    {γ : K →+* K'} {γ' : K' →+* K''} {δ : K →+* K''}
    (t : Nonempty (Edge.CompStruct g g' h)) (hev : CarriesEvaluation g' γ' ev' ev'')
    (hδ : γ'.comp γ = δ) {B : chartFunctionals Y w ev} {A' : chartFunctionals Y w' ev'}
    {A'' : chartFunctionals Y w'' ev''} (hA' : IsChartPullback g γ B A')
    (hA'' : ∀ C : chartFunctionals Y w'' ev'', IsChartPullback h δ B C → C = A'') :
    AgreeAlong g' γ' A'.1 A''.1 := by
  have := quasicategory_dgPoints Y
  subst hδ
  have hu : Nonempty (SmoothChartAt Y w') := hw.elim fun c =>
    (exists_pushChart c g).elim fun d hd => hd.elim fun φ hφ => ⟨⟨c.chart, d, φ, hφ.1⟩⟩
  refine (existsUnique_isPullbackFunctional hT hft hqs (carriesEvaluation_iff.1 hev) hu
    A').exists.elim fun B' (hB' : IsChartPullback g' γ' A' B') => ?_
  have hB : B' = A'' := hA'' B' (hA'.comp t hB')
  subst hB
  exact hB'.agreeAlong

set_option maxHeartbeats 1000000 in
/-- The inverse images of functionals at `ev` are those of a point of the singularities. -/
private theorem exists_functionalsAt_eq {B : chartFunctionals Y w ev}
    {A : ∀ u : PointAbove Y w ev, chartFunctionals Y u.point u.eval}
    (hA : ∀ u : PointAbove Y w ev, IsChartPullback u.edge (algebraMap K u.value) B (A u))
    (hA' : ∀ (u : PointAbove Y w ev) (C : chartFunctionals Y u.point u.eval),
      IsChartPullback u.edge (algebraMap K u.value) B C → C = A u) :
    ∃ F : singularityFibre Y w ev, ∀ u : PointAbove Y w ev, functionalsAt u F = A u := by
  refine ⟨⟨fun u => (A u).1, fun u u' g γ t hev => ?_⟩, fun u => functionalsAt_eq rfl⟩
  have H := agreeAlong_of_isChartPullback hT hft hqs hw t hev γ.comp_algebraMap (hA u) (hA' u')
  exact H

set_option maxHeartbeats 1000000 in
/-- Functionals at `ev` with unique inverse images are those of a point of the singularities. -/
private theorem exists_onCharts_eq {B : chartFunctionals Y w ev}
    {A : ∀ u : PointAbove Y w ev, chartFunctionals Y u.point u.eval}
    (hA : ∀ u : PointAbove Y w ev, IsChartPullback u.edge (algebraMap K u.value) B (A u))
    (hA' : ∀ (u : PointAbove Y w ev) (C : chartFunctionals Y u.point u.eval),
      IsChartPullback u.edge (algebraMap K u.value) B C → C = A u) :
    ∃ F : singularityFibre Y w ev, onCharts F = B := by
  refine (exists_functionalsAt_eq hT hft hqs hw hA hA').elim fun F hF => ⟨F, ?_⟩
  delta onCharts
  have hid : ∀ x : K, algebraMap K (PointAbove.self ev).value x = x := fun _ => rfl
  with_reducible
    exact (hF (.self ev)).trans (hA' (.self ev) B (isChartPullback_id B hid)).symm

set_option maxHeartbeats 1000000 in
/-- **A point of the singularities over a point with a chart is given by its functionals on the
charts there.** -/
theorem bijective_onCharts : Function.Bijective (onCharts (Y := Y) (w := w) (ev := ev)) := by
  have := quasicategory_dgPoints Y
  refine ⟨fun A A' h => singularityFibre.ext (funext fun u => ?_), fun B => ?_⟩
  · have hA := isChartPullback_onCharts A u
    have hA' := isChartPullback_onCharts A' u
    rw [← h] at hA'
    exact congrArg Subtype.val
      ((existsUnique_isPullbackFunctional hT hft hqs hA.1 hw _).unique hA hA')
  have hex : ∀ u : PointAbove Y w ev, ∃! A' : chartFunctionals Y u.point u.eval,
      IsChartPullback u.edge (algebraMap K u.value) B A' := fun u =>
    existsUnique_isPullbackFunctional hT hft hqs (carriesEvaluation_iff.1 u.over) hw B
  choose A hA hA' using hex
  exact exists_onCharts_eq hT hft hqs hw hA hA'

/-- A description of the functionals on the charts at `w` is one of the singularities. -/
theorem exists_linearEquiv_onCharts {S : Type*} [AddCommMonoid S] [Module K S]
    (Φ : S ≃ₗ[K] chartFunctionals Y w ev) :
    ∃ Φ' : S ≃ₗ[K] singularityFibre Y w ev, ∀ s, onCharts (Φ' s) = Φ s :=
  let Ψ : singularityFibre Y w ev →ₗ[K] chartFunctionals Y w ev :=
    { toFun := onCharts
      map_add' := fun A B => by
        delta onCharts
        with_reducible exact functionalsAt_add (.self ev) A B
      map_smul' := fun r A => by
        delta onCharts
        with_reducible_and_instances exact functionalsAt_smul (.self ev) r A }
  let Ψ' := LinearEquiv.ofBijective Ψ (bijective_onCharts hT hft hqs hw)
  ⟨Φ.trans Ψ'.symm, fun s => Ψ'.apply_symm_apply (Φ s)⟩

omit hw in
/-- **Over a point with a chart and values in a field the subsets in which a point of the
singularities lies are read on the charts there.** -/
theorem liesInCondition_iff_onCharts [IsDomain K] (hK : IsField K)
    (hw : Nonempty (SmoothChartAt Y w)) {N : SupportCondition Y} {A : singularityFibre Y w ev}
    {B : chartFunctionals Y w ev} (hB : onCharts A = B) :
    LiesInCondition Y w ev N A ↔ LiesInOnCharts Y w ev N B := by
  subst hB
  refine ⟨fun h => h.onCharts, fun h u _ c => ?_⟩
  obtain ⟨c₀⟩ := hw
  obtain ⟨d, φ, hφ, t⟩ := exists_pushChart c₀ u.edge
  have hA := isChartPullback_onCharts A u
  refine (liesInCondition_iff_functionalPoint_mem hft hqs u.eval hT (functionalsAt u A)
    ⟨c₀.chart, d, φ, hφ⟩).2 ?_ c
  let := hK.toField
  rw [DG.functionalPoint_eq_of_injective (algebraMap K u.value).injective
    (apply_eval_eq_of_push hA.1 hφ t) (hA.2 c₀ d φ hφ t)]
  exact h c₀

end Bijective

end DerivedGeometry.Prestack

end
