import Canon.DerivedGeometry.SingularityPullback.Sanity
import Canon.Lemmas.DerivedGeometry.SingularSupport.AnnihilatesImageSmooth

/-!
# The points of the stack of singularities

The points of a stack are its points with values in fields, two being equal if they become so over a
larger field.  For a quasi-smooth stack `Y` with affine diagonal those of the stack `Sing(Y)` of
singularities are the elements of `Singularities Y`.  A point of `Sing(Y)` with values in a field
`K` is one of `Y` with an element of `singularityFibre` over it.

## Main definitions and results

* `DerivedGeometry.Prestack.SingularFieldPoint Y`: the points of `Sing(Y)` with values in fields;
* `DerivedGeometry.Prestack.exists_equiv_singularFieldPoint`: their classes are `Singularities Y`;
* `DerivedGeometry.Prestack.nonempty_homology_cotangentSpace_equiv`: those over a point of `Y` are
  `H⁻¹` of the cotangent space there.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat CommDGAlgCat DerivedGeometry
open DerivedGeometry.DG
open SSet (edgeClass)
open SingularityFunctionalSanity (ringPoint ringPoint_algebraMap ringPoint_ι)

namespace DerivedGeometry.Prestack

/-- A point of the stack of singularities of `Y` with values in a field. -/
structure SingularFieldPoint {k : Type u} [CommRing k] (Y : Prestack k) where
  /-- The field. -/
  field : Type u
  /-- It is a field. -/
  [isField : Field field]
  /-- An affine over `Y`. -/
  point : (dgPoints Y : SSet.{u + 1}) _⦋0⦌
  /-- A point of the affine with values in the field. -/
  eval : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ point)).1 →+* field
  /-- A point of the singularities over its image in `Y`. -/
  value : singularityFibre Y point eval

attribute [instance] SingularFieldPoint.isField

/-- The point `Q` is `P` with values in a larger field. -/
def SingularFieldPoint.IsExtension {k : Type u} [CommRing k] {Y : Prestack k}
    (P Q : SingularFieldPoint Y) : Prop :=
  ∃ (g : SSet.Edge P.point Q.point) (γ : P.field →+* Q.field),
    IsPullbackFunctional g γ P.value Q.value

section Classes

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}
  {w w' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {K K' : Type u} [Field K] [Field K']
  {ev : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →+* K}
  {ev' : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w')).1 →+* K'}

/-- A point with values in a field lies in a subset of the singularities exactly when it does so
over a larger field. -/
theorem liesInCondition_iff_of_isPullbackFunctional {g : SSet.Edge w w'} {γ : K →+* K'}
    {N : SupportCondition Y} {A : singularityFibre Y w ev} {A' : singularityFibre Y w' ev'}
    (h : IsPullbackFunctional g γ A A') :
    LiesInCondition Y w' ev' N A' ↔ LiesInCondition Y w ev N A := by
  refine ⟨fun hA u hu c => ?_,
    SingularityPullbackSanity.liesInCondition_of_isPullbackFunctional h⟩
  let F := FractionRing u.value
  let a : K →+* F := (algebraMap u.value F).comp (algebraMap K u.value)
  obtain ⟨L, _, i, i', hi⟩ := RingHom.exists_field_comp_eq_comp a γ
    (((RingHom.injective_iff_ker_eq_bot a).1 a.injective).trans
      ((RingHom.injective_iff_ker_eq_bot γ).1 γ.injective).symm)
  have h' := h.isInverseImage
  obtain ⟨x, b, ε, hx, hb⟩ := exists_isValuePoint ev' i'
  obtain ⟨d, td⟩ := exists_composite_edge g b
  have hd : CarriesEvaluation d (i'.comp γ) ev ε := h'.1.comp td hb
  let j : u.value →+* L := i.comp (algebraMap u.value F)
  have hj : Function.Injective j := i.injective.comp (IsFractionRing.injective u.value F)
  have ha : CarriesEvaluation u.edge (i'.comp γ) ev (j.comp u.eval) := fun r =>
    (DFunLike.congr_fun hi (ev r)).symm.trans (congrArg j (u.over r))
  obtain ⟨t, s, ht⟩ := hx.exists_edge ha hd
  let v : PointAbove Y w' ev' := ⟨letI := i'.toAlgebra; .of K' L, x, b, ε, hb⟩
  have hp := h'.functionalsAt (u := u) (u' := v) (f := t) (δ := j) (d := d) s td
    (fun r => DFunLike.congr_fun hi r) (fun r => ht r)
  obtain ⟨e, φ, hφ, te⟩ := exists_pushChart c t
  have : IsDomain v.value := inferInstanceAs (IsDomain L)
  have key := DG.functionalPoint_eq_of_injective (γ := j) hj (apply_eval_eq_of_push hp.1 hφ te)
    (hp.2 c e φ hφ te)
  exact (congrArg (· ∈ N c.chart) key).mp (hA v ⟨c.chart, e, φ, hφ⟩)

omit [Algebra ℚ k] in
/-- A prime over the kernel of a map to a field gives a point with values in a larger field. -/
private theorem exists_field_of_comap_eq {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C]
    [CommRing D] (v : A →+* K) (E : A ≃+* B) (e : B →+* C) (g : A →+* D) (t : D →+* C)
    (h : ∀ r, t (g r) = e (E r)) (Q : PrimeSpectrum C)
    (hQ : ∀ b, e b ∈ Q.asIdeal ↔ v (E.symm b) = 0) :
    ∃ (L : Type u) (_ : Field L) (γ : K →+* L) (η : D →+* L), ∀ r, γ (v r) = η (g r) := by
  obtain ⟨L, _, γ, γ', hγ⟩ := RingHom.exists_field_comp_eq_comp v
    ((algebraMap C Q.asIdeal.ResidueField).comp (e.comp E.toRingHom)) (Ideal.ext fun r => by
      have hr := hQ (E r)
      rw [E.symm_apply_apply] at hr
      exact hr.symm.trans Ideal.algebraMap_residueField_eq_zero.symm)
  exact ⟨L, inferInstance, γ, γ'.comp ((algebraMap C Q.asIdeal.ResidueField).comp t), fun r =>
    (DFunLike.congr_fun hγ r).trans
      (congrArg (fun c => γ' (algebraMap C Q.asIdeal.ResidueField c)) (h r).symm)⟩

/-- Along an edge to a dg model of a point the rings of the points map as `H₀` does. -/
private theorem exists_ringHom_of_model {v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {z : Y.points _⦋0⦌}
    {e : SSet.Edge ((dgPoints.point Y).app _ w) z} {j : SSet.Edge z ((dgPoints.point Y).app _ v)}
    (hj : InfinityCat.IsInvertibleEdge j) (g : SSet.Edge w v)
    (hg : Nonempty (SSet.Edge.CompStruct e j (g.map (dgPoints.point Y)))) :
    ∃ t : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ v)).1 →+*
        pointRing (animatedAlgebras.piZero k) Y.proj z,
      ∀ r, t (zeroHomologyMap (edgeMap g) r) =
        (pointMap (animatedAlgebras.piZero k) Y.proj e).hom (dgPoints.pointRingEquiv w r) := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory Y.points := quasicategory_of_leftFibrations Y.2
  obtain ⟨j', -, hj'⟩ := exists_inverse_edge hj
  have hs : Nonempty (SSet.Edge.CompStruct (g.map (dgPoints.point Y)) j' e) := by
    have hiso : IsIso (edgeClass j) := (SSet.isInvertibleEdge_iff_isIso_homMk j).1
      ((InfinityCat.isInvertibleEdge_iff_edge j).1 hj)
    rw [TwoCells.nonempty_compStruct_iff] at hg ⊢
    exact (cancel_mono (edgeClass j)).1 ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) hj').trans ((Category.comp_id _).trans hg.symm)))
  have hcomp : pointMap (animatedAlgebras.piZero k) Y.proj (g.map (dgPoints.point Y)) ≫
      pointMap (animatedAlgebras.piZero k) Y.proj j' =
        pointMap (animatedAlgebras.piZero k) Y.proj e :=
    hs.elim fun s => AffineOpenPoints.pointMap_comp _ _ s
  refine ⟨(pointMap (animatedAlgebras.piZero k) Y.proj j').hom.toRingHom.comp
    (dgPoints.pointRingEquiv v).toAlgHom.toRingHom, fun r => ?_⟩
  change (pointMap (animatedAlgebras.piZero k) Y.proj j').hom
    (dgPoints.pointRingEquiv v (zeroHomologyMap (edgeMap g) r)) = _
  rw [← dgPoints.pointMap_pointRingEquiv g (algebraEdge_edgeMap g).symm r, ← hcomp]
  rfl

/-- **Every point with values in a field passes through a smooth affine over a larger field**, on an
Artin stack with affine diagonal. -/
theorem exists_isPullbackFunctional_smoothChartAt [IsNoetherianRing k] (hY : IsQuasiSmoothStack Y)
    (hd : HasAffineDiagonal Y.proj) (A : singularityFibre Y w ev) :
    ∃ (L : Type u) (_ : Field L) (v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) (g : SSet.Edge w v)
      (γ : K →+* L) (η : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ v)).1 →+* L)
      (B : singularityFibre Y v η), IsPullbackFunctional g γ A B ∧
        Nonempty (SmoothChartAt Y v) := by
  have hT := SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k
  obtain ⟨-, -, ι, -, u, hu⟩ := hY.isArtinStack hd
  obtain ⟨i, z, e, d, Q, hQ⟩ := hu.2 ((dgPoints.point Y).app _ w)
    (PrimeSpectrum.comap (dgPoints.pointRingEquiv w).symm.toRingEquiv.toRingHom
      ⟨RingHom.ker ev, RingHom.ker_isPrime ev⟩)
  obtain ⟨v, j, hj⟩ := exists_dgPoint_model hT z
  obtain ⟨g, hg⟩ := (isEquivalence_dgPoints_fst hT Y).exists_edge_lift e j
  obtain ⟨t, ht⟩ := exists_ringHom_of_model hj g hg
  obtain ⟨L, _, γ, η, hη⟩ := exists_field_of_comap_eq ev (dgPoints.pointRingEquiv w).toRingEquiv
    (pointMap (animatedAlgebras.piZero k) Y.proj e).hom.toRingHom
    (zeroHomologyMap (edgeMap g)).toRingHom t ht Q
    (SetLike.ext_iff.1 (congrArg PrimeSpectrum.asIdeal hQ))
  have hev : CarriesEvaluation g γ ev η := hη
  exact ⟨L, inferInstance, v, g, γ, η, inverseImage hev A,
    (isPullbackFunctional_iff_isInverseImage hT (finiteType_zeroHomology_smoothPoints hY.2.1)
      hY.isQuasiSmoothAlgebra).2 (isInverseImage_inverseImage hev A),
    LanglandsSpectral.nonempty_smoothChartAt hT (hu.1 i) (edgeClass d ≫ edgeClass j)⟩

section Values

variable {R : CommDGAlgCat.{u} k} [Fact (IsSemifree R)] {v : zeroHomology R →+* K}

omit [Algebra ℚ k] in
/-- The functional of a map on functions has that map. -/
private theorem ringPoint_eq {B : singularityFunctionals v} {π : SingularityRing R →+* K}
    (h₀ : ∀ r, π (algebraMap _ _ r) = v r) (h₁ : ∀ ξ, π (SymmetricAlgebra.ι _ _ ξ) = B.1 ξ) :
    ringPoint v B = π := RingHom.ext fun s => by
  induction s using SymmetricAlgebra.induction with
  | algebraMap r => rw [ringPoint_algebraMap, h₀]
  | ι ξ => rw [ringPoint_ι, h₁]
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

omit [Algebra ℚ k] in
/-- Every map on functions is that of a functional. -/
private theorem exists_ringPoint_eq {π : SingularityRing R →+* K}
    (h₀ : ∀ r, π (algebraMap _ _ r) = v r) : ∃ B : singularityFunctionals v, ringPoint v B = π :=
  ⟨⟨AddMonoidHom.mk' (fun ξ => π (SymmetricAlgebra.ι _ _ ξ)) fun ξ η => by rw [map_add, map_add],
    fun r ξ => by
      change π (SymmetricAlgebra.ι _ _ (r • ξ)) = v r * π (SymmetricAlgebra.ι _ _ ξ)
      rw [map_smul, Algebra.smul_def, map_mul, h₀]⟩, ringPoint_eq h₀ fun _ => rfl⟩

end Values

/-- An affine smooth over `Y`, as a chart at itself. -/
private abbrev selfChart (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) : SmoothChartAt Y y.1 :=
  ⟨y, .id y.1, 𝟙 _, algebraEdge_id_dgPoints y.1⟩

variable [IsNoetherianRing k] (hY : IsQuasiSmoothStack Y)
include hY

/-- A point of the singularities with given functions on a chart. -/
private theorem exists_value (c : SmoothChartAt Y w)
    {π : SingularityRing (algebraOf ((dgPoints.algebra Y).app _ c.chart.1)).1 →+* K}
    (h : ∀ r, π (algebraMap _ _ r) = c.eval ev r) :
    ∃ A : singularityFibre Y w ev, ringPoint (c.eval ev) ((onCharts A).1 c) = π := by
  have hT := SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k
  have hft := finiteType_zeroHomology_smoothPoints hY.2.1
  obtain ⟨B, hB⟩ := exists_ringPoint_eq h
  obtain ⟨F, rfl⟩ := (bijective_singularityFibre_chart hT hft hY.isQuasiSmoothAlgebra ev c).2 B
  obtain ⟨A, rfl⟩ := (bijective_onCharts hT hft hY.isQuasiSmoothAlgebra ⟨c⟩).2 F
  exact ⟨A, hB⟩

/-- A point with values in a field is an extension of another if their functions on one chart
correspond. -/
private theorem isPullbackFunctional_of_chart {g : SSet.Edge w w'} {γ : K →+* K'}
    (hev : CarriesEvaluation g γ ev ev') (c : SmoothChartAt Y w) {d : SSet.Edge c.chart.1 w'}
    {φ : (algebraOf ((dgPoints.algebra Y).app _ c.chart.1)).1 ⟶
      (algebraOf ((dgPoints.algebra Y).app _ w')).1}
    (hφ : (algebraEdge φ).edge = (dgPoints.algebra Y).app _ d.edge)
    (t : Nonempty (SSet.Edge.CompStruct c.edge g d)) {A : singularityFibre Y w ev}
    {A' : singularityFibre Y w' ev'}
    (h : ringPoint _ ((onCharts A').1 ⟨c.chart, d, φ, hφ⟩) =
      γ.comp (ringPoint _ ((onCharts A).1 c))) : IsPullbackFunctional g γ A A' := by
  have hT := SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k
  have hft := finiteType_zeroHomology_smoothPoints hY.2.1
  have h₁ (ξ) : ((onCharts A').1 ⟨c.chart, d, φ, hφ⟩).1 ξ = γ (((onCharts A).1 c).1 ξ) := by
    have := DFunLike.congr_fun h (SymmetricAlgebra.ι _ _ ξ)
    rwa [RingHom.comp_apply, ringPoint_ι, ringPoint_ι] at this
  refine (isPullbackFunctional_iff_onCharts hT hft hY.isQuasiSmoothAlgebra ⟨c⟩ rfl rfl).2 ?_
  obtain ⟨B, hB, -⟩ := existsUnique_isPullbackFunctional hT hft hY.isQuasiSmoothAlgebra
    (carriesEvaluation_iff.1 hev) ⟨c⟩ (onCharts A)
  have hB' : B = onCharts A' :=
    (bijective_singularityFibre_chart hT hft hY.isQuasiSmoothAlgebra ev' ⟨c.chart, d, φ, hφ⟩).1
      (Subtype.ext (AddMonoidHom.ext fun ξ => (hB.2 c d φ hφ t ξ).trans (h₁ ξ).symm))
  exact hB' ▸ hB

/-- The functionals on two charts correspond along a map between them. -/
private theorem apply_eq_of_isCodifferentialValue {c c' : SmoothChartAt Y w}
    {e : SSet.Edge c.chart.1 c'.chart.1} (s : Nonempty (SSet.Edge.CompStruct e c'.edge c.edge))
    (A : singularityFibre Y w ev) {B : singularityFunctionals (c'.eval ev)}
    (hB : IsCodifferentialValue (Prestack.edgeMap e) (RingHom.id K) ((onCharts A).1 c) B) :
    (onCharts A).1 c' = B := by
  have hT := SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k
  have hft := finiteType_zeroHomology_smoothPoints hY.2.1
  have hqs := hY.isQuasiSmoothAlgebra
  obtain ⟨F, rfl⟩ := (bijective_singularityFibre_chart hT hft hqs ev c').2 B
  obtain ⟨A', rfl⟩ := (bijective_onCharts hT hft hqs ⟨c⟩).2 F
  have key : IsPullbackFunctional (SSet.Edge.id w) (RingHom.id K) A A' :=
    (SingularityPullbackSanity.isPullbackFunctional_iff_isCodifferentialValue hY hY
      (carriesEvaluation_id fun _ => rfl) (f := 𝟙 Y) (c := c) (c' := c') (e := e) (d := c.edge)
        ⟨.compId _⟩ s).2 hB
  rw [SingularityPullbackSanity.eq_of_isPullbackFunctional_id (fun y => ⟨hft y, hqs y⟩) key]

set_option maxHeartbeats 2000000 in
/-- A point with values in a field and one of a chart have the same class if their functions there
have the same kernel. -/
private theorem mk_eq_mk_of_ker (c : SmoothChartAt Y w) (A : singularityFibre Y w ev)
    {v : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ c.chart.1)).1 →+* K'}
    (B : singularityFibre Y c.chart.1 v)
    (h : RingHom.ker (ringPoint (c.eval ev) ((onCharts A).1 c)) =
      RingHom.ker (ringPoint ((selfChart c.chart).eval v) ((onCharts B).1 (selfChart c.chart)))) :
    Quot.mk SingularFieldPoint.IsExtension (⟨K, w, ev, A⟩ : SingularFieldPoint Y) =
      Quot.mk _ ⟨K', c.chart.1, v, B⟩ := by
  obtain ⟨L, _, i, i', hi⟩ := RingHom.exists_field_comp_eq_comp _ _ h
  obtain ⟨F, hF⟩ := exists_value hY c (ev := i.comp ev)
    (π := i.comp (ringPoint (c.eval ev) ((onCharts A).1 c)))
      fun r => congrArg i (ringPoint_algebraMap _ _ r)
  have h₁ : IsPullbackFunctional (SSet.Edge.id w) i A F :=
    isPullbackFunctional_of_chart hY (carriesEvaluation_iff.2 fun _ hψ r =>
      congrArg (i.comp ev) (zeroHomologyMap_apply_of_id hψ r).symm) c c.map_edge ⟨.compId _⟩ hF
  have hev : CarriesEvaluation c.edge i' v (i.comp ev) := carriesEvaluation_iff.2 fun ψ hψ r => by
    have hr := DFunLike.congr_fun hi (algebraMap _ _ r)
    rw [RingHom.comp_apply, RingHom.comp_apply, ringPoint_algebraMap, ringPoint_algebraMap] at hr
    rw [eq_edgeMap hψ, ← eq_edgeMap c.map_edge]
    exact (congrArg (fun s => i' (v s)) (zeroHomologyMap_apply_of_id
      (algebraEdge_id_dgPoints c.chart.1) r)).symm.trans hr.symm
  have h₂ : IsPullbackFunctional c.edge i' B F :=
    isPullbackFunctional_of_chart hY hev (selfChart c.chart) c.map_edge ⟨.idComp _⟩ (hF.trans hi)
  exact (Quot.sound (⟨_, i, h₁⟩ : SingularFieldPoint.IsExtension ⟨K, w, ev, A⟩
    ⟨L, w, i.comp ev, F⟩)).trans (Quot.sound (⟨_, i', h₂⟩ :
      SingularFieldPoint.IsExtension ⟨K', c.chart.1, v, B⟩ ⟨L, w, i.comp ev, F⟩)).symm

/-- A point of the singularities of a chart has one with values in its residue field. -/
private theorem exists_residueValue (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌)
    (p : PrimeSpectrum (SingularityRing (algebraOf ((dgPoints.algebra Y).app _ y.1)).1)) :
    ∃ A : singularityFibre Y y.1 ((algebraMap
        (SingularityRing (algebraOf ((dgPoints.algebra Y).app _ y.1)).1)
          p.asIdeal.ResidueField).comp (algebraMap (zeroHomology
            (algebraOf ((dgPoints.algebra Y).app _ y.1)).1) _)),
      ringPoint _ ((onCharts A).1 (selfChart y)) = algebraMap _ p.asIdeal.ResidueField :=
  exists_value hY (selfChart y) fun r => congrArg (fun s => algebraMap _ p.asIdeal.ResidueField
    (algebraMap (zeroHomology (algebraOf ((dgPoints.algebra Y).app _ y.1)).1)
      (SingularityRing (algebraOf ((dgPoints.algebra Y).app _ y.1)).1) s))
        (zeroHomologyMap_apply_of_id (algebraEdge_id_dgPoints y.1) r).symm

/-- A point of the singularities of a chart, with values in its residue field. -/
private def residuePoint (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌)
    (p : PrimeSpectrum (SingularityRing (algebraOf ((dgPoints.algebra Y).app _ y.1)).1)) :
    SingularFieldPoint Y :=
  ⟨p.asIdeal.ResidueField, y.1, _, (exists_residueValue hY y p).choose⟩

/-- The class of a point with values in a field is given by its functional on one chart. -/
private theorem mk_eq_mk_residuePoint (c : SmoothChartAt Y w) (A : singularityFibre Y w ev)
    {p : PrimeSpectrum (SingularityRing (algebraOf ((dgPoints.algebra Y).app _ c.chart.1)).1)}
    (h : RingHom.ker (ringPoint (c.eval ev) ((onCharts A).1 c)) = p.asIdeal) :
    Quot.mk SingularFieldPoint.IsExtension (⟨K, w, ev, A⟩ : SingularFieldPoint Y) =
      Quot.mk _ (residuePoint hY c.chart p) :=
  mk_eq_mk_of_ker hY c A _ (h.trans ((Ideal.ker_algebraMap_residueField p.asIdeal).symm.trans
    (congrArg RingHom.ker (exists_residueValue hY c.chart p).choose_spec.symm)))

omit [Algebra ℚ k] [IsNoetherianRing k] hY in
private theorem ker_algebraMap_comp {S T : Type u} [CommRing S] [CommRing T] (x : PrimeSpectrum S)
    (f : T →+* S) : RingHom.ker ((algebraMap S x.asIdeal.ResidueField).comp f) =
      (PrimeSpectrum.comap f x).asIdeal :=
  Ideal.ext fun _ => Ideal.algebraMap_residueField_eq_zero

set_option maxHeartbeats 2000000 in
/-- The points of the singularities of two affines that are the images of one point along a map of
these affines have the same class. -/
private theorem mk_residuePoint_eq {y y' : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌}
    (e : SSet.Edge y.1 y'.1) {φ : (algebraOf ((dgPoints.algebra Y).app _ y.1)).1 ⟶
      (algebraOf ((dgPoints.algebra Y).app _ y'.1)).1}
    (hφ : (algebraEdge φ).edge = (dgPoints.algebra Y).app _ e.edge)
    (x : PrimeSpectrum (SingularityRingAlong φ)) :
    Quot.mk SingularFieldPoint.IsExtension
        (residuePoint hY y (PrimeSpectrum.comap (DG.singularityProjection φ) x)) =
      Quot.mk _ (residuePoint hY y'
        (PrimeSpectrum.comap (DG.singularCodifferential φ).toRingHom x)) := by
  let ρ := algebraMap (SingularityRingAlong φ) x.asIdeal.ResidueField
  let v : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ y'.1)).1 →+* x.asIdeal.ResidueField :=
    ρ.comp (algebraMap _ (SingularityRingAlong φ))
  let c : SmoothChartAt Y y'.1 := ⟨y, e, φ, hφ⟩
  have hs (r) : (selfChart y').eval v r = v r :=
    congrArg v (zeroHomologyMap_apply_of_id (algebraEdge_id_dgPoints y'.1) r)
  obtain ⟨A, hA⟩ := exists_value hY c (ev := v) (π := ρ.comp (DG.singularityProjection φ))
    fun r => congrArg ρ (DG.singularityProjection_algebraMap φ r)
  obtain ⟨B, hB⟩ := exists_ringPoint_eq (v := (selfChart y').eval v)
    (π := ρ.comp (DG.singularCodifferential φ).toRingHom) fun r =>
      (congrArg ρ ((DG.singularCodifferential φ).commutes r)).trans (hs r).symm
  obtain rfl : φ = Prestack.edgeMap e := eq_edgeMap hφ
  have hAB : (onCharts A).1 (selfChart y') = B := by
    refine apply_eq_of_isCodifferentialValue hY (c := c) (c' := selfChart y') (e := e)
      ⟨.compId _⟩ A ⟨ρ, fun r => (hs r).symm, fun ξ => ?_, fun ξ => ?_⟩
    · exact (DFunLike.congr_fun hA (SymmetricAlgebra.ι _ _ ξ)).symm.trans (ringPoint_ι _ _ ξ)
    · exact (DFunLike.congr_fun hB (SymmetricAlgebra.ι _ _ ξ)).symm.trans (ringPoint_ι _ _ ξ)
  have h₁ := mk_eq_mk_residuePoint hY c A
    ((congrArg RingHom.ker hA).trans (ker_algebraMap_comp x (DG.singularityProjection _)))
  have h₂ := mk_eq_mk_residuePoint hY (selfChart y') A ((congrArg RingHom.ker
    ((congrArg (ringPoint _) hAB).trans hB)).trans (ker_algebraMap_comp x _))
  exact h₁.symm.trans h₂

end Classes

set_option maxHeartbeats 2000000 in
/-- The point with values in its residue field of a point of the singularities of a chart lies in
the subsets that contain this point. -/
private theorem liesInCondition_residueValue_iff {k : Type u} [Field k] [CharZero k]
    {Y : Prestack k} (hY : IsQuasiSmoothStack Y) (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌)
    (p : PrimeSpectrum (SingularityRing (algebraOf ((dgPoints.algebra Y).app _ y.1)).1))
    (N : SupportCondition Y) :
    LiesInCondition Y y.1 _ N (exists_residueValue hY y p).choose ↔ p ∈ N y := by
  have h := (exists_residueValue hY y p).choose_spec
  refine (SingularityFunctionalSanity.liesInCondition_iff_forall_prime
    (finiteType_zeroHomology_smoothPoints hY.2.1) hY.isQuasiSmoothAlgebra N _ _
      (selfChart y)).trans ?_
  have hp (q : PrimeSpectrum p.asIdeal.ResidueField) : PrimeSpectrum.comap
      (ringPoint _ ((onCharts (exists_residueValue hY y p).choose).1 (selfChart y))) q = p := by
    rw [h, Subsingleton.elim q ⊥]
    exact PrimeSpectrum.ext (Ideal.ext fun r => Ideal.algebraMap_residueField_eq_zero)
  exact ⟨fun H => (congrArg (· ∈ N y) (hp ⊥)).mp (H ⊥),
    fun H q => (congrArg (· ∈ N y) (hp q)).mpr H⟩

set_option maxHeartbeats 2000000 in
/-- **The points of the stack of singularities** of a quasi-smooth stack `Y` with affine diagonal
over a field of characteristic zero are the elements of `Singularities Y`: these are the classes of
points with values in fields, two being equal if they become so over a larger field.  On each affine
smooth over `Y` through which a point passes, its image is the point that its functional gives.

See more: arinkin-gaitsgory-singular-support p.76
Convention: the points of Sing(Y) with values in K over one of Y are those of `singularityFibre`, by descent from the affines smooth over Y. -/
theorem exists_equiv_singularFieldPoint {k : Type u} [Field k] [CharZero k] {Y : Prestack k}
    (hY : IsQuasiSmoothStack Y) (hd : HasAffineDiagonal Y.proj) :
    ∃ Φ : Quot (SingularFieldPoint.IsExtension (Y := Y)) ≃ Singularities Y,
      ∀ (P : SingularFieldPoint Y) (c : SmoothChartAt Y P.point),
        Φ (Quot.mk _ P) =
          chartPoint c.chart (functionalPoint (c.eval P.eval) (P.value.1 (.self P.eval) c)) := by
  let Ψ : Singularities Y → Quot (SingularFieldPoint.IsExtension (Y := Y)) :=
    Quot.lift (fun a => Quot.mk _ (residuePoint hY a.1 a.2)) fun a b ⟨e, _, hφ, x, hq, hp⟩ =>
      (congrArg (fun p => Quot.mk _ (residuePoint hY a.1 p)) hp).symm.trans
        ((mk_residuePoint_eq hY (e.map (smoothPoints Y).ι) hφ x).trans
          (congrArg (fun q => Quot.mk _ (residuePoint hY b.1 q)) hq))
  let S : Quot (SingularFieldPoint.IsExtension (Y := Y)) → Set (SupportCondition Y) :=
    Quot.lift (fun P => {N | LiesInCondition Y P.point P.eval N P.value})
      fun _ _ ⟨_, _, h⟩ => Set.ext fun _ => (liesInCondition_iff_of_isPullbackFunctional h).symm
  have hS (x : Singularities Y) (N : SupportCondition Y) : N ∈ S (Ψ x) ↔ x ∈ N.points := by
    obtain ⟨⟨y, p⟩, rfl⟩ := Quot.exists_rep x
    exact liesInCondition_residueValue_iff hY y p N
  have hΨ : Function.Bijective Ψ := by
    refine ⟨fun x x' h => ?_, fun P => ?_⟩
    · exact ((hS x' ⟨{x}⟩).1 (h ▸ (hS x ⟨{x}⟩).2 rfl)).symm
    · obtain ⟨P, rfl⟩ := Quot.exists_rep P
      obtain ⟨L, _, v, g, γ, η, B, hB, ⟨c⟩⟩ :=
        exists_isPullbackFunctional_smoothChartAt hY hd P.value
      exact ⟨chartPoint c.chart (functionalPoint (c.eval η) ((onCharts B).1 c)),
        ((Quot.sound ⟨g, γ, hB⟩).trans
        (mk_eq_mk_residuePoint hY c B rfl)).symm⟩
  exact ⟨(Equiv.ofBijective Ψ hΨ).symm, fun P c =>
    (Equiv.symm_apply_eq _).2 (mk_eq_mk_residuePoint hY c P.value rfl)⟩

/-- **The points of the singularities over a point of the stack** are `H⁻¹` of the cotangent space
there.  Here `σ` is a point of a quasi-smooth stack `Y` with values in a field `K`, and `w` an
affine through which it is given and which has a smooth chart, as every point has over a larger field
(`exists_isPullbackFunctional_smoothChartAt`).

See more: arinkin-gaitsgory-singular-support p.76 -/
theorem nonempty_homology_cotangentSpace_equiv {k : Type u} [Field k] [CharZero k] {Y : Prestack k}
    (hY : IsQuasiSmoothStack Y) {K : CommAlgCat.{u} k} (hK : IsField K) {σ : Y.points _⦋0⦌}
    {L : ChainComplex (ModuleCat.{u} K) ℤ} (hL : IsCotangentSpace K Y σ L)
    {w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (hw : Nonempty (SmoothChartAt Y w))
    {a : SSet.hoObj w.1.1 ⟶ SSet.hoObj σ}
    {θ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →ₐ[k] K}
    (ha : dgPoints.IsEvaluationAlong a θ) :
    Nonempty (L.homology 1 ≃ₗ[K] singularityFibre Y w (θ : _ →+* K)) :=
  have hT := SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k
  have hft := finiteType_zeroHomology_smoothPoints hY.2.1
  (nonempty_linearEquiv_singularityFibre hK hL ha hT hft hY.isQuasiSmoothAlgebra hw).elim fun Φ =>
    (exists_linearEquiv_onCharts hT hft hY.isQuasiSmoothAlgebra hw Φ).elim fun Φ' _ => ⟨Φ'⟩

end DerivedGeometry.Prestack
