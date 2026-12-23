import Canon.Lemmas.DerivedGeometry.SmoothPoints.ChartCodifferential

/-!
# Inverse images of points of the singularities along maps of points

Along a map of points of a prestack, over a map of values, a point of the singularities has exactly
one inverse image: its functionals at a point over the target are those at the same point over the
source. Where the affines smooth over the prestack are quasi-smooth of finite type, this is the
inverse image under the singular codifferential of the identity.

See more: Arinkin and Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, 8.1.5.

## Main definitions and results

* `DerivedGeometry.Prestack.IsInverseImage`: the functionals agree along the maps of points;
* `DerivedGeometry.Prestack.inverseImage`: the inverse image;
* `DerivedGeometry.Prestack.isInverseImage_inverseImage`,
  `DerivedGeometry.Prestack.IsInverseImage.eq_inverseImage`: it is the only one;
* `DerivedGeometry.Prestack.isPullbackFunctional_iff_isInverseImage`: it is given by the singular
  codifferential;
* `DerivedGeometry.Prestack.isPullbackFunctional_iff_onCharts`: over a point with a chart it is read
  on the charts there.
-/

noncomputable section

universe u

open CategoryTheory SSet Simplicial Opposite CommDGAlgCat InfinityCat
open SSet (edgeClass)

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}
  {w w' w'' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {K K' K'' : Type u} [CommRing K] [CommRing K']
  [CommRing K'']
  {ev : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →+* K}
  {ev' : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w')).1 →+* K'}
  {ev'' : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w'')).1 →+* K''}
  {g : Edge w w'} {γ : K →+* K'}

/-- The composite of two edges. -/
theorem exists_composite_edge (g : Edge w w') (g' : Edge w' w'') :
    ∃ d : Edge w w'', Nonempty (Edge.CompStruct g g' d) := by
  have := quasicategory_dgPoints Y
  obtain ⟨d, hd⟩ := TwoCells.exists_homMk_eq (E := (dgPoints Y : SSet.{u + 1}))
    (edgeClass g ≫ edgeClass g')
  exact ⟨d, (TwoCells.nonempty_compStruct_iff _ _ _).2 hd.symm⟩

/-- Composites of edges are associative. -/
theorem nonempty_compStruct_assoc {x x' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {e : Edge w' x}
    {f : Edge x x'} {e' : Edge w' x'} {d : Edge w x} {d' : Edge w x'}
    (t : Nonempty (Edge.CompStruct e f e')) (h : Nonempty (Edge.CompStruct g e d))
    (h' : Nonempty (Edge.CompStruct g e' d')) : Nonempty (Edge.CompStruct d f d') := by
  have := quasicategory_dgPoints Y
  rw [TwoCells.nonempty_compStruct_iff] at t h h' ⊢
  rw [← h, Category.assoc, t, h']

/-- A triangle whose long edge is another edge after the identity. -/
theorem nonempty_compStruct_of_id {x x' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {e : Edge w x}
    {f : Edge x x'} {e' d : Edge w x'} (t : Nonempty (Edge.CompStruct e f d))
    (t' : Nonempty (Edge.CompStruct (.id w) e' d)) : Nonempty (Edge.CompStruct e f e') := by
  have := quasicategory_dgPoints Y
  refine (TwoCells.nonempty_compStruct_iff _ _ _).2
    (((TwoCells.nonempty_compStruct_iff _ _ _).1 t).trans
      (((TwoCells.nonempty_compStruct_iff _ _ _).1 t').symm.trans ?_))
  exact (congrArg (· ≫ _) (Truncated.HomotopyCategory.homMk_id _)).trans (Category.id_comp _)

/-- A composite with a composite edge. -/
theorem nonempty_compStruct_along {g' : Edge w' w''} {h : Edge w w''}
    (t : Nonempty (Edge.CompStruct g g' h)) {x : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {b : Edge w'' x}
    {e : Edge w' x} {d : Edge w x} (s : Nonempty (Edge.CompStruct g' b e))
    (s' : Nonempty (Edge.CompStruct h b d)) : Nonempty (Edge.CompStruct g e d) := by
  have := quasicategory_dgPoints Y
  rw [TwoCells.nonempty_compStruct_iff] at t s s' ⊢
  rw [← s, ← Category.assoc, t, s']

/-- Evaluations carried along two maps are carried along the composite. -/
theorem CarriesEvaluation.comp {g' : Edge w' w''} {γ' : K' →+* K''} {d : Edge w w''}
    (t : Nonempty (Edge.CompStruct g g' d)) (h : CarriesEvaluation g γ ev ev')
    (h' : CarriesEvaluation g' γ' ev' ev'') : CarriesEvaluation d (γ'.comp γ) ev ev'' :=
  fun x => (congrArg γ' (h x)).trans ((h' _).trans (congrArg ev''
    (zeroHomologyMap_apply_of_triangle t.some (algebraEdge_edgeMap g) (algebraEdge_edgeMap g')
      (algebraEdge_edgeMap d) x).symm))

/-- A point over `ev'`, as a point over `ev`. -/
def PointAbove.along (hev : CarriesEvaluation g γ ev ev') (v : PointAbove Y w' ev') :
    PointAbove Y w ev :=
  ⟨letI := ((algebraMap K' v.value).comp γ).toAlgebra; .of K v.value, v.point,
    (exists_composite_edge g v.edge).choose, v.eval,
      hev.comp (exists_composite_edge g v.edge).choose_spec v.over⟩

/-- The triangle of its edge. -/
theorem PointAbove.along_triangle (hev : CarriesEvaluation g γ ev ev') (v : PointAbove Y w' ev') :
    Nonempty (Edge.CompStruct g v.edge (v.along hev).edge) :=
  (exists_composite_edge g v.edge).choose_spec

/-- A map from a point over `ev` to one over `ev'` is one to the latter as a point over `ev`. -/
theorem PointAbove.triangle_along (hev : CarriesEvaluation g γ ev ev')
    {x : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    {b : Edge w x} {v : PointAbove Y w' ev'} {f : Edge x v.point} {d : Edge w v.point}
    (t : Nonempty (Edge.CompStruct b f d)) (t' : Nonempty (Edge.CompStruct g v.edge d)) :
    Nonempty (Edge.CompStruct b f (v.along hev).edge) := by
  have := quasicategory_dgPoints Y
  exact (TwoCells.nonempty_compStruct_iff _ _ _).2
    (((TwoCells.nonempty_compStruct_iff _ _ _).1 t).trans
      (((TwoCells.nonempty_compStruct_iff _ _ _).1 t').symm.trans
        ((TwoCells.nonempty_compStruct_iff _ _ _).1 (v.along_triangle hev))))

/-- The functionals of `A'` agree with those of `A` along the maps of points over `g` and `γ`. -/
def IsInverseImage (g : Edge w w') (γ : K →+* K') (A : singularityFibre Y w ev)
    (A' : singularityFibre Y w' ev') : Prop :=
  CarriesEvaluation g γ ev ev' ∧
  ∀ (v : PointAbove Y w ev) (v' : PointAbove Y w' ev') (f : Edge v.point v'.point)
    (δ : v.value →+* v'.value) (d : Edge w v'.point),
    Nonempty (Edge.CompStruct v.edge f d) → Nonempty (Edge.CompStruct g v'.edge d) →
      (∀ x, δ (algebraMap K v.value x) = algebraMap K' v'.value (γ x)) →
        CarriesEvaluation f δ v.eval v'.eval → AgreeAlong f δ (A.1 v) (A'.1 v')

/-- **A point of the singularities has an inverse image along each map of points.** -/
def inverseImage (hev : CarriesEvaluation g γ ev ev') (A : singularityFibre Y w ev) :
    singularityFibre Y w' ev' :=
  ⟨fun v => A.1 (v.along hev), fun v v' f δ t h => A.2 (v.along hev) (v'.along hev) f
    { (δ : v.value →+* v'.value) with commutes' := fun x => δ.commutes (γ x) }
      (nonempty_compStruct_assoc t (v.along_triangle hev) (v'.along_triangle hev)) h⟩

/-- It is the inverse image. -/
theorem isInverseImage_inverseImage (hev : CarriesEvaluation g γ ev ev')
    (A : singularityFibre Y w ev) : IsInverseImage g γ A (inverseImage hev A) :=
  ⟨hev, fun v v' f δ _ t t' hδ h => A.2 v (v'.along hev) f { δ with commutes' := hδ }
    (v'.triangle_along hev t t') h⟩

/-- It is the only one. -/
theorem IsInverseImage.eq_inverseImage {A : singularityFibre Y w ev}
    {A' : singularityFibre Y w' ev'} (h : IsInverseImage g γ A A') :
    A' = inverseImage h.1 A :=
  singularityFibre.ext (funext fun v => eq_of_agreeAlong_id (δ := RingHom.id v.value) (fun _ => rfl)
    (h.2 (v.along h.1) v (.id v.point) (RingHom.id v.value) (v.along h.1).edge ⟨.compId _⟩
      (v.along_triangle h.1) (fun _ => rfl) (carriesEvaluation_id fun _ => rfl)))

/-- The functionals of an inverse image at a point over the target are the inverse images of those
of the point over the source. -/
theorem IsInverseImage.functionalsAt {w' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {K' : Type u}
    [CommRing K'] {ev' : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w')).1 →+* K'}
    {g : Edge w w'} {γ : K →+* K'} {A : singularityFibre Y w ev} {A' : singularityFibre Y w' ev'}
    (h : IsInverseImage g γ A A') {u : PointAbove Y w ev} {u' : PointAbove Y w' ev'}
    {f : Edge u.point u'.point} {δ : u.value →+* u'.value} {d : Edge w u'.point}
    (t : Nonempty (Edge.CompStruct u.edge f d)) (t' : Nonempty (Edge.CompStruct g u'.edge d))
    (hδ : ∀ x, δ (algebraMap K u.value x) = algebraMap K' u'.value (γ x))
    (hev : CarriesEvaluation f δ u.eval u'.eval) :
    IsChartPullback f δ (Prestack.functionalsAt u A) (Prestack.functionalsAt u' A') :=
  AgreeAlong.isChartPullback hev (h.2 u u' f δ d t t' hδ hev)

section Codifferential

variable {A : singularityFibre Y w ev} {A' : singularityFibre Y w' ev'}

omit [Algebra ℚ k] in
/-- The singular codifferential of the identity, on the charts of the prestack itself. -/
theorem isPullbackFunctional_iff : IsPullbackFunctional g γ A A' ↔ CarriesEvaluation g γ ev ev' ∧
    ∀ (v : PointAbove Y w ev) (v' : PointAbove Y w' ev') (f : Edge v.point v'.point)
      (δ : v.value →+* v'.value) (d : Edge w v'.point), Nonempty (Edge.CompStruct v.edge f d) →
        Nonempty (Edge.CompStruct g v'.edge d) →
          (∀ x, δ (algebraMap K v.value x) = algebraMap K' v'.value (γ x)) →
            CarriesEvaluation f δ v.eval v'.eval →
      ∀ (c : SmoothChartAt Y v.point) (c' : SmoothChartAt Y v'.point)
        (e : Edge c.chart.1 c'.chart.1) (d' : Edge c.chart.1 v'.point),
        Nonempty (Edge.CompStruct c.edge f d') → Nonempty (Edge.CompStruct e c'.edge d') →
          DG.IsCodifferentialValue (edgeMap e) δ (A.1 v c) (A'.1 v' c') := Iff.rfl

omit [Algebra ℚ k] in
/-- Its values are inverse images. -/
theorem IsPullbackFunctional.isInverseImage (h : IsPullbackFunctional g γ A A') :
    IsInverseImage g γ A A' :=
  ⟨h.1, fun v v' f δ d t t' hδ hev c c' e d' s s' _ _ hξ =>
    ((isPullbackFunctional_iff.1 h).2 v v' f δ d t t' hδ hev c c' (e.map (smoothPoints Y).ι) d' s
      s').apply_eq hξ⟩

variable [IsNoetherianRing k] (hT : InfinityCat.IsEquivalence (toAnimated k))
  (hft : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌, Algebra.FiniteType k
    (zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1))
  (hqs : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌,
    DG.IsQuasiSmoothAlgebra (algebraOf ((smoothPoints.algebra Y).app _ y)))
include hT hft hqs

/-- **Inverse images are the values of the singular codifferential of the identity.** -/
theorem isPullbackFunctional_iff_isInverseImage :
    IsPullbackFunctional g γ A A' ↔ IsInverseImage g γ A A' := by
  refine ⟨fun h => h.isInverseImage, fun H => isPullbackFunctional_iff.2 ⟨H.1,
    fun v v' f δ d t t' hδ h c c' e d' s s' => ?_⟩⟩
  exact AgreeAlong.isCodifferentialValue hT hft hqs (A := functionalsAt v' A')
    (H.2 v v' f δ d t t' hδ h) s s'

/-- **Over a point with a chart inverse images are read on the charts there.** -/
theorem isPullbackFunctional_iff_onCharts (hw : Nonempty (SmoothChartAt Y w))
    {B : chartFunctionals Y w ev} {B' : chartFunctionals Y w' ev'} (hB : onCharts A = B)
    (hB' : onCharts A' = B') : IsPullbackFunctional g γ A A' ↔ IsChartPullback g γ B B' := by
  subst hB hB'
  have := quasicategory_dgPoints Y
  refine (isPullbackFunctional_iff_isInverseImage hT hft hqs).trans ⟨fun h => ?_, fun h =>
    ⟨carriesEvaluation_iff.2 h.1, fun u u' f δ d t t' hδ hev => ?_⟩⟩
  · have hγ : ∀ x : K, γ (algebraMap K (PointAbove.self ev).value x) =
        algebraMap K' (PointAbove.self ev').value (γ x) := fun _ => rfl
    have h₁ := h.1
    delta onCharts
    with_reducible
      exact h.functionalsAt (u := .self ev) (u' := .self ev') (f := g) (δ := γ) (d := g) ⟨.idComp _⟩
        ⟨.compId _⟩ hγ h₁
  have hu : Nonempty (SmoothChartAt Y u.point) := hw.elim fun c =>
    (exists_pushChart c u.edge).elim fun d hd => hd.elim fun φ hφ => ⟨⟨c.chart, d, φ, hφ.1⟩⟩
  obtain ⟨B', hB', -⟩ := existsUnique_isPullbackFunctional hT hft hqs
    (carriesEvaluation_iff.1 hev) hu (functionalsAt u A)
  have h₁ := (isChartPullback_onCharts A u).comp t hB'
  have h₂ := h.comp t' (isChartPullback_onCharts A' u')
  rw [show δ.comp (algebraMap K u.value) = (algebraMap K' u'.value).comp γ from
    RingHom.ext hδ] at h₁
  have hB := (existsUnique_isPullbackFunctional hT hft hqs h₁.1 hw _).unique h₁ h₂
  rw [hB] at hB'
  exact hB'.agreeAlong

end Codifferential

end DerivedGeometry.Prestack

end
