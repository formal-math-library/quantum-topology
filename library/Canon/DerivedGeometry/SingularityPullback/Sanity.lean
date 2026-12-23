import Canon.DerivedGeometry.DG.ModuleObjects.Sanity
import Canon.DerivedGeometry.DG.SingularityLocus.Sanity
import Canon.DerivedGeometry.Prestack.Sanity
import Canon.DerivedGeometry.SingularityFunctional.Sanity
import Canon.DerivedGeometry.SingularityFunctional.Sanity.Witnesses
import Canon.Lemmas.DerivedGeometry.DGExamples.OddQuasiSmooth
import Canon.Lemmas.DerivedGeometry.SmoothPoints.FiniteType
import Canon.Lemmas.DerivedGeometry.SmoothPoints.InverseImageAlong
import Canon.Lemmas.DerivedGeometry.SmoothPoints.SingularityFibreSpec
import Canon.Lemmas.DerivedGeometry.SmoothPoints.SingularityInverseImage
import Canon.Lemmas.DerivedGeometry.SupportConditions.TwoPointAlgebra

/-!
# Tests of the singular codifferential of a map of stacks

* The singular codifferential of every map is linear in the fibres, and followed by a base change it
  is that of the composite.
* Along every map of quasi-smooth stacks a point of the singularities has exactly one inverse image
  at each point of the source over it that affines smooth over the stacks reach, as they do over
  Artin stacks with affine diagonal; any one pair of affines over the map decides which, and along
  two maps inverse images compose.
* Along the identity of the stack a point has exactly one inverse image along each map of points if
  the affines smooth over the stack are quasi-smooth.  Along the identity of the point it is itself.
* On an affine smooth over a quasi-smooth stack a point of the singularities is a map from the
  singularity ring to `K`, and its inverse image is that map followed by `K → K'`.
* Inverse images respect membership in a subset of the singularities.
* Between the two points of the line no point is the inverse image of any.
* Along an injective map of values the inverse image determines the point.
* Over the crossing of two lines some point has a nonzero inverse image with values in the
  polynomials, and along the identity the double of some point is no inverse image of it.
* Along `ε ↦ c ε` on the derived self-intersection of the origin of a line the inverse image of a
  point is its `c`-fold.
-/

namespace DerivedGeometry.SingularityPullbackSanity

universe u

open CategoryTheory SSet Simplicial Opposite CommDGAlgCat DG Prestack InfinityCat

noncomputable section

section Affine

variable {k : Type u} [CommRing k] {R R' : CommDGAlgCat.{u} k} [Fact (IsSemifree R)]
  [Fact (IsSemifree R')] {φ : R ⟶ R'} {K K' : Type u} [CommRing K] [CommRing K'] {γ : K →+* K'}
  {v : zeroHomology R →+* K} {v' : zeroHomology R' →+* K'}

/-- The singular codifferential is additive in the fibres. -/
theorem isCodifferentialValue_add {B C : singularityFunctionals v}
    {B' C' : singularityFunctionals v'} (hB : IsCodifferentialValue φ γ B B')
    (hC : IsCodifferentialValue φ γ C C') : IsCodifferentialValue φ γ (B + C) (B' + C') := by
  obtain ⟨l, hl, h, h'⟩ := isCodifferentialValue_iff.1 hB
  obtain ⟨m, hm, i, i'⟩ := isCodifferentialValue_iff.1 hC
  exact isCodifferentialValue_iff.2 ⟨l + m,
    fun r ζ => (congrArg₂ (· + ·) (hl r ζ) (hm r ζ)).trans (mul_add _ _ _).symm,
    fun ξ => (congrArg₂ (· + ·) (h ξ) (i ξ)).trans (map_add γ _ _).symm,
    fun ξ => congrArg₂ (· + ·) (h' ξ) (i' ξ)⟩

/-- It goes along with the multiplication of the values. -/
theorem isCodifferentialValue_smul (r : K) {B : singularityFunctionals v}
    {B' : singularityFunctionals v'} (hB : IsCodifferentialValue φ γ B B') :
    IsCodifferentialValue φ γ (r • B) (γ r • B') := by
  obtain ⟨l, hl, h, h'⟩ := isCodifferentialValue_iff.1 hB
  exact isCodifferentialValue_iff.2 ⟨γ r • l,
    fun s ζ => (congrArg (γ r * ·) (hl s ζ)).trans (mul_left_comm _ _ _),
    fun ξ => (congrArg (γ r * ·) (h ξ)).trans (map_mul γ _ _).symm,
    fun ξ => congrArg (γ r * ·) (h' ξ)⟩

/-- It takes the zero section to the zero section. -/
theorem isCodifferentialValue_zero :
    IsCodifferentialValue φ γ (0 : singularityFunctionals v) (0 : singularityFunctionals v') :=
  isCodifferentialValue_iff.2 ⟨0, fun _ _ => (mul_zero _).symm, fun _ => (map_zero γ).symm,
    fun _ => rfl⟩

end Affine

section Linear

variable {k : Type u} [CommRing k] {Y Z : Prestack k} {w y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
  {w' : (dgPoints Z : SSet.{u + 1}) _⦋0⦌} {K K' : Type u} [CommRing K] [CommRing K']
  {ev : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →+* K}
  {ev' : zeroHomology (algebraOf ((dgPoints.algebra Z).app _ w')).1 →+* K'} {g : Edge w y}
  {γ : K →+* K'} {A B : singularityFibre Y w ev} {A' B' : singularityFibre Z w' ev'} {f : Z ⟶ Y}
  {hf : y = (dgPointsMap f).app _ w'}

/-- Sums of inverse images are inverse images of sums. -/
theorem isPullbackFunctional_add (hA : IsPullbackFunctional g γ A A' f hf)
    (hB : IsPullbackFunctional g γ B B' f hf) :
    IsPullbackFunctional g γ (A + B) (A' + B') f hf :=
  ⟨hA.1, fun v v' h δ d t t' hδ hev c c' e d' s s' => isCodifferentialValue_add
    (hA.2 v v' h δ d t t' hδ hev c c' e d' s s') (hB.2 v v' h δ d t t' hδ hev c c' e d' s s')⟩

/-- Multiples of inverse images go along with the map of values. -/
theorem isPullbackFunctional_smul (r : K) (hA : IsPullbackFunctional g γ A A' f hf) :
    IsPullbackFunctional g γ (r • A) (γ r • A') f hf :=
  ⟨hA.1, fun v v' h δ d t t' hδ hev c c' e d' s s' => by
    have key := isCodifferentialValue_smul (algebraMap K v.value r)
      (hA.2 v v' h δ d t t' hδ hev c c' e d' s s')
    rw [hδ r] at key
    have h₁ : (r • A).1 v c = algebraMap K v.value r • A.1 v c :=
      (algebraMap_smul v.value r (A.1 v c)).symm
    have h₂ : (γ r • A').1 v' c' = algebraMap K' v'.value (γ r) • A'.1 v' c' :=
      (algebraMap_smul v'.value (γ r) (A'.1 v' c')).symm
    exact h₁ ▸ h₂ ▸ key⟩

/-- The inverse image of zero is zero when the evaluations correspond. -/
theorem isPullbackFunctional_zero (h : CarriesEvaluation (g.ofEq rfl hf) γ ev ev') :
    IsPullbackFunctional g γ (0 : singularityFibre Y w ev) (0 : singularityFibre Z w' ev') f hf :=
  ⟨h, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => isCodifferentialValue_zero⟩

end Linear

end

noncomputable section

/-- Evaluation of `H₀` of the algebra with two points, at the doubled point. -/
abbrev evalAtPoint (a : ℚ) (ha : a * a - a = 0) :
    zeroHomology (algebraOf ((dgPoints.algebra (doubledSpec twoPointAlgebra)).app _
      (doubledPoint twoPointAlgebra true))).1 →+* ℚ :=
  twoPointEval a ha

/-- Non-example: along the identity no point at `1` is the inverse image of a point at `0`. -/
theorem not_isPullbackFunctional_twoPoint
    (A : singularityFibre (doubledSpec twoPointAlgebra) (doubledPoint twoPointAlgebra true)
      (evalAtPoint 0 (by norm_num)))
    (A' : singularityFibre (doubledSpec twoPointAlgebra) (doubledPoint twoPointAlgebra true)
      (evalAtPoint 1 (by norm_num))) :
    ¬ IsPullbackFunctional (Edge.id (doubledPoint twoPointAlgebra true)) (RingHom.id ℚ) A A' :=
  fun h => by
  have e := carriesEvaluation_iff.1 h.1 (𝟙 twoPointAlgebra.1)
    (algebraEdge_id_doubledPoint twoPointAlgebra true)
    (algebraMap (Polynomial ℚ) (zeroHomology twoPointAlgebra.1) Polynomial.X)
  replace e := e.trans (congrArg (evalAtPoint 1 _) (DFunLike.congr_fun
    (zeroHomologyMap_id (A := twoPointAlgebra.1)) _))
  rw [RingHom.id_apply, AlgHom.id_apply] at e
  replace e := ((twoPointEval_algebraMap 0 (by norm_num) Polynomial.X).symm.trans e).trans
    (twoPointEval_algebraMap 1 (by norm_num) Polynomial.X)
  simp at e

/-- Example: at the point `1` of the line zero is its own inverse image. -/
theorem isPullbackFunctional_twoPoint {A : singularityFibre (doubledSpec twoPointAlgebra)
    (doubledPoint twoPointAlgebra true) (evalAtPoint 1 (by norm_num))} (hA : A = 0) :
    IsPullbackFunctional (Edge.id (doubledPoint twoPointAlgebra true)) (RingHom.id ℚ) A A :=
  hA ▸ isPullbackFunctional_zero (carriesEvaluation_id fun _ => rfl)

end

noncomputable section

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}
  {w w' w'' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {K K' K'' : Type u} [CommRing K] [CommRing K']
  [CommRing K'']
  {ev : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →+* K}
  {ev' : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w')).1 →+* K'}
  {ev'' : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w'')).1 →+* K''}
  {g : Edge w w'} {γ : K →+* K'}

/-- **On every prestack a point of the singularities has at most one inverse image along each map of
points.** -/
theorem eq_of_isPullbackFunctional_of_eq {A : singularityFibre Y w ev}
    {A' B' : singularityFibre Y w' ev'} (h : IsPullbackFunctional g γ A A')
    (h' : IsPullbackFunctional g γ A B') : A' = B' :=
  h.isInverseImage.eq_inverseImage.trans h'.isInverseImage.eq_inverseImage.symm

section QuasiSmooth

variable [IsNoetherianRing k] (hY : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌,
    Algebra.FiniteType k (zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1) ∧
      IsQuasiSmoothAlgebra (algebraOf ((smoothPoints.algebra Y).app _ y)))
include hY

/-- **Where the affines smooth over the prestack are quasi-smooth a point of the singularities has
exactly one inverse image along each map of points.** -/
theorem existsUnique_isPullbackFunctional (hev : CarriesEvaluation g γ ev ev')
    (A : singularityFibre Y w ev) :
    ∃! A' : singularityFibre Y w' ev', IsPullbackFunctional g γ A A' :=
  ⟨inverseImage hev A, (isPullbackFunctional_iff_isInverseImage
    (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) (fun y => (hY y).1)
      fun y => (hY y).2).2 (isInverseImage_inverseImage hev A),
    fun _ h => h.isInverseImage.eq_inverseImage⟩

/-- Along the identity a point is its own inverse image. -/
theorem isPullbackFunctional_id (A : singularityFibre Y w ev) :
    IsPullbackFunctional (Edge.id w) (RingHom.id K) A A :=
  (isPullbackFunctional_iff_isInverseImage
    (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) (fun y => (hY y).1)
      fun y => (hY y).2).2 ⟨carriesEvaluation_id fun _ => rfl,
    fun _ _ f δ _ t t' hδ h => A.2 _ _ f { δ with commutes' := hδ }
      (nonempty_compStruct_of_id t t') h⟩

/-- Along the identity it is the only inverse image. -/
theorem eq_of_isPullbackFunctional_id {A A' : singularityFibre Y w ev}
    (h : IsPullbackFunctional (Edge.id w) (RingHom.id K) A A') : A' = A :=
  eq_of_isPullbackFunctional_of_eq h (isPullbackFunctional_id hY A)

end QuasiSmooth

/-- The inverse image of a point of a subset of the singularities is one. -/
theorem liesInCondition_of_isPullbackFunctional {N : SupportCondition Y}
    {A : singularityFibre Y w ev} {A' : singularityFibre Y w' ev'}
    (h : IsPullbackFunctional g γ A A') (hA : LiesInCondition Y w ev N A) :
    LiesInCondition Y w' ev' N A' := by
  rw [h.isInverseImage.eq_inverseImage]
  intro v _ c
  have : IsDomain (v.along h.1).value := ‹IsDomain v.value›
  exact hA (v.along h.1) c

end

noncomputable section

open SingularityFunctionalSanity (algebraAt)

variable {k : Type u} [CommRing k] {Y Z : Prestack k}

/-- The image of a dg point along a map of prestacks. -/
abbrev imagePoint (f : Z ⟶ Y) (w' : (dgPoints Z : SSet.{u + 1}) _⦋0⦌) :
    (dgPoints Y : SSet.{u + 1}) _⦋0⦌ := (dgPointsMap f).app _ w'

/-- A map of prestacks keeps the maps of dg algebras. -/
theorem edgeMap_map_dgPointsMap {f : Z ⟶ Y} {w' w'' : (dgPoints Z : SSet.{u + 1}) _⦋0⦌}
    (g' : Edge w' w'') : Prestack.edgeMap (g'.map (dgPointsMap f)) = Prestack.edgeMap g' :=
  (eq_edgeMap (g := g'.map (dgPointsMap f)) (algebraEdge_edgeMap g')).symm

variable [Algebra ℚ k] {f : Z ⟶ Y} {w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
  {w' w'' : (dgPoints Z : SSet.{u + 1}) _⦋0⦌} {K K' K'' : Type u} [CommRing K] [CommRing K']
  [CommRing K''] {ev : zeroHomology (algebraAt w) →+* K} {ev' : zeroHomology (algebraAt w') →+* K'}
  {ev'' : zeroHomology (algebraAt w'') →+* K''} {g : Edge w (imagePoint f w')} {γ : K →+* K'}
  {A : singularityFibre Y w ev} {A' : singularityFibre Z w' ev'}

/-- The singular codifferential followed by the base change along a map of points is that at the
composite. -/
theorem isPullbackFunctional_comp {g' : Edge w' w''} {d : Edge w (imagePoint f w'')}
    (t : Nonempty (Edge.CompStruct g (g'.map (dgPointsMap f)) d)) {γ' : K' →+* K''}
    {A'' : singularityFibre Z w'' ev''} (hA : IsPullbackFunctional g γ A A' f)
    (hA' : IsPullbackFunctional g' γ' A' A'') : IsPullbackFunctional d (γ'.comp γ) A A'' f := by
  have h' := hA'.isInverseImage
  refine ⟨hA.1.comp t fun x => ?_, fun v v'' h δ d₁ s s' hδ hev c c'' e d' r r' => ?_⟩
  · rw [edgeMap_map_dgPointsMap]
    exact h'.1 x
  · rw [h'.eq_inverseImage]
    exact hA.2 v (v''.along h'.1) h δ d₁ s (nonempty_compStruct_along t
      ((v''.along_triangle h'.1).map fun σ => σ.map (dgPointsMap f)) s') hδ hev c c'' e d' r r'

section QuasiSmooth

variable [IsNoetherianRing k] (hY : IsQuasiSmoothStack Y) (hZ : IsQuasiSmoothStack Z)
include hY hZ

/-- **Along every map of quasi-smooth stacks, smooth or not, a point of the singularities has
exactly one inverse image at each point of the source over it.** -/
theorem existsUnique_isPullbackFunctional_map (hev : CarriesEvaluation g γ ev ev')
    (hw : Nonempty (SmoothChartAt Y w)) (hw' : Nonempty (SmoothChartAt Z w'))
    (A : singularityFibre Y w ev) :
    ∃! A' : singularityFibre Z w' ev', IsPullbackFunctional g γ A A' f :=
  Prestack.existsUnique_isPullbackFunctional_map
    (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k)
    (finiteType_zeroHomology_smoothPoints hY.2.1) hY.isQuasiSmoothAlgebra
    (finiteType_zeroHomology_smoothPoints hZ.2.1) hZ.isQuasiSmoothAlgebra hw hw' hev A

/-- One pair of affines smooth over the two stacks, with a map over `f`, decides which point is the
inverse image: the value of the singular codifferential of their map. -/
theorem isPullbackFunctional_iff_isCodifferentialValue (hev : CarriesEvaluation g γ ev ev')
    {c : SmoothChartAt Y w} {c' : SmoothChartAt Z w'} {e : Edge c.chart.1 (imagePoint f c'.chart.1)}
    {d : Edge c.chart.1 (imagePoint f w')} (s : Nonempty (Edge.CompStruct c.edge g d))
    (s' : Nonempty (Edge.CompStruct e (c'.edge.map (dgPointsMap f)) d)) :
    IsPullbackFunctional g γ A A' f ↔ IsCodifferentialValue (Prestack.edgeMap e) γ
      ((onCharts A).1 c) ((onCharts A').1 c') :=
  isPullbackFunctional_iff_of_charts (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k)
    (finiteType_zeroHomology_smoothPoints hY.2.1) hY.isQuasiSmoothAlgebra
    (finiteType_zeroHomology_smoothPoints hZ.2.1) hZ.isQuasiSmoothAlgebra hev s s'

omit hZ in
/-- **Inverse images compose**: that along `f` and then along `f'` is that along the composite. -/
theorem isPullbackFunctional_map_comp {X : Prestack k} (hX : IsQuasiSmoothStack X)
    (hZ : IsQuasiSmoothStack Z) {f' : X ⟶ Z} {x : (dgPoints X : SSet.{u + 1}) _⦋0⦌}
    {v : zeroHomology (algebraAt x) →+* K}
    {A : singularityFibre Y (imagePoint f (imagePoint f' x)) v}
    {A' : singularityFibre Z (imagePoint f' x) v} {A'' : singularityFibre X x v}
    (hw : Nonempty (SmoothChartAt Y (imagePoint f (imagePoint f' x))))
    (hw' : Nonempty (SmoothChartAt Z (imagePoint f' x))) (hx : Nonempty (SmoothChartAt X x))
    (hA : IsPullbackFunctional (Edge.id (imagePoint f (imagePoint f' x))) (RingHom.id K) A A' f)
    (hA' : IsPullbackFunctional (Edge.id (imagePoint f' x)) (RingHom.id K) A' A'' f') :
    IsPullbackFunctional (Edge.id (imagePoint f (imagePoint f' x))) (RingHom.id K) A A''
      (f' ≫ f) := by
  obtain ⟨c⟩ := hw
  obtain ⟨D, e, s⟩ := exists_chart_over_map
    (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) f c hw'.some
  obtain ⟨E, e', s'⟩ := exists_chart_over_map
    (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) f' D hx.some
  obtain ⟨e'', he⟩ := exists_composite_edge e (e'.map (dgPointsMap f))
  have : Algebra.FiniteType k (zeroHomology (algebraAt c.chart.1)) :=
    finiteType_zeroHomology_smoothPoints hY.2.1 c.chart
  have : Algebra.FiniteType k (zeroHomology (algebraAt (imagePoint f D.chart.1))) :=
    finiteType_zeroHomology_smoothPoints hZ.2.1 D.chart
  have h := hA.isCodifferentialValue ⟨.compId c.edge⟩ s
  have h' := hA'.isCodifferentialValue ⟨.compId D.edge⟩ s'
  have hev : CarriesEvaluation (Edge.id (imagePoint f (imagePoint f' x))) (RingHom.id K) v v :=
    carriesEvaluation_id fun _ => rfl
  refine (isPullbackFunctional_iff_isCodifferentialValue (f := f' ≫ f) hY hX hev (c := c) (c' := E)
    (e := e'') (d := c.edge) ⟨.compId c.edge⟩
      (nonempty_compStruct_assoc (s'.map fun σ => σ.map (dgPointsMap f)) he s)).2 ?_
  exact h.long (nonempty_compStruct_algebraEdge he (algebraEdge_edgeMap e) (algebraEdge_edgeMap e')
    (algebraEdge_edgeMap e'')) (hY.isQuasiSmoothAlgebra c.chart) (hZ.isQuasiSmoothAlgebra D.chart)
      (fun r => eval_eq_of_chartMap (algebraEdge_edgeMap e) s r)
      (fun r => eval_eq_of_chartMap (algebraEdge_edgeMap e') s' r) h'

end QuasiSmooth

end

section AffineDiagonal

open SingularityFunctionalSanity (algebraAt nonempty_chart_of_isArtinStack)

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {Y Z : Prestack k}

/-- **Over stacks with affine diagonal no affines are missing**: over an algebraically closed field
a point of the singularities has exactly one inverse image at each point of the source over it. -/
theorem existsUnique_isPullbackFunctional_of_hasAffineDiagonal (hY : IsQuasiSmoothStack Y)
    (hZ : IsQuasiSmoothStack Z) (dY : HasAffineDiagonal Y.proj) (dZ : HasAffineDiagonal Z.proj)
    {σ : Y.points _⦋0⦌} {τ : Z.points _⦋0⦌}
    (hσ : Y.proj.app _ σ = (animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (constantSimplicialAlgebra (.of k k))))
    (hτ : Z.proj.app _ τ = (animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (constantSimplicialAlgebra (.of k k))))
    {w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {w' : (dgPoints Z : SSet.{u + 1}) _⦋0⦌}
    (a : SSet.hoObj w.1.1 ≅ SSet.hoObj σ) (b : SSet.hoObj w'.1.1 ≅ SSet.hoObj τ) {f : Z ⟶ Y}
    {g : Edge w (imagePoint f w')} {K K' : Type u} [CommRing K] [CommRing K'] {γ : K →+* K'}
    {ev : zeroHomology (algebraAt w) →+* K} {ev' : zeroHomology (algebraAt w') →+* K'}
    (hev : CarriesEvaluation g γ ev ev') (A : singularityFibre Y w ev) :
    ∃! A' : singularityFibre Z w' ev', IsPullbackFunctional g γ A A' f :=
  existsUnique_isPullbackFunctional_map hY hZ hev
    (nonempty_chart_of_isArtinStack (hY.isArtinStack dY) hσ w a)
    (nonempty_chart_of_isArtinStack (hZ.isArtinStack dZ) hτ w' b) A

end AffineDiagonal

noncomputable section

open SingularityFunctionalSanity (algebraAt ringPoint ringPoint_eq_comp_iff)

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}
  {w w' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {K K' : Type u} [CommRing K] [CommRing K']
  {ev : zeroHomology (algebraAt w) →+* K} {ev' : zeroHomology (algebraAt w') →+* K'}
  {g : Edge w w'} {γ : K →+* K'}

/-- The affine of a chart through `w`, as a chart through `w'` along a map of dg points. -/
abbrev chartAlong (c : SmoothChartAt Y w) (d : Edge c.chart.1 w') : SmoothChartAt Y w' :=
  ⟨c.chart, d, Prestack.edgeMap d, algebraEdge_edgeMap d⟩

/-- **The inverse image is the composite with the map of values.**  On each affine smooth over a
quasi-smooth stack through which the point passes, a point of the singularities is a map from the
singularity ring to `K`, and its inverse image is that map followed by `K → K'`. -/
theorem isPullbackFunctional_iff_ringPoint [IsNoetherianRing k] (hY : IsQuasiSmoothStack Y)
    (hw : Nonempty (SmoothChartAt Y w)) (hev : CarriesEvaluation g γ ev ev')
    {A : singularityFibre Y w ev} {A' : singularityFibre Y w' ev'} :
    IsPullbackFunctional g γ A A' ↔
      ∀ (c : SmoothChartAt Y w) (d : Edge c.chart.1 w'), Nonempty (Edge.CompStruct c.edge g d) →
        ringPoint _ ((onCharts A').1 (chartAlong c d)) =
          γ.comp (ringPoint _ ((onCharts A).1 c)) := by
  have hev' := carriesEvaluation_iff.1 hev
  have key (c : SmoothChartAt Y w) (d : Edge c.chart.1 w')
      (t : Nonempty (Edge.CompStruct c.edge g d)) := ringPoint_eq_comp_iff
    (apply_eval_eq_of_push hev' (algebraEdge_edgeMap d) t) ((onCharts A).1 c)
      ((onCharts A').1 ⟨c.chart, d, Prestack.edgeMap d, algebraEdge_edgeMap d⟩)
  refine (isPullbackFunctional_iff_onCharts
    (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k)
    (finiteType_zeroHomology_smoothPoints hY.2.1) hY.isQuasiSmoothAlgebra hw rfl rfl).trans
    ⟨fun h c d t => ?_, fun h => ⟨hev', fun c d φ hφ t => ?_⟩⟩
  · exact (key c d t).2 (h.2 c d (Prestack.edgeMap d) (algebraEdge_edgeMap d) t)
  · obtain rfl : φ = Prestack.edgeMap d := eq_edgeMap hφ
    exact (key c d t).1 (h c d t)

/-- Along an injective map of values the inverse image determines the point, if the affines smooth
over the prestack are quasi-smooth of finite type. -/
theorem eq_of_isPullbackFunctional [IsNoetherianRing k]
    (h : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌,
      Algebra.FiniteType k (zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1) ∧
        IsQuasiSmoothAlgebra (algebraOf ((smoothPoints.algebra Y).app _ y)))
    (hw : Nonempty (SmoothChartAt Y w)) (hγ : Function.Injective γ) {A B : singularityFibre Y w ev}
    {A' : singularityFibre Y w' ev'} (hA : IsPullbackFunctional g γ A A')
    (hB : IsPullbackFunctional g γ B A') : A = B := by
  have hT := SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k
  have hA := (isPullbackFunctional_iff_onCharts hT (fun y => (h y).1) (fun y => (h y).2) hw rfl
    rfl).1 hA
  have hB := (isPullbackFunctional_iff_onCharts hT (fun y => (h y).1) (fun y => (h y).2) hw rfl
    rfl).1 hB
  refine (bijective_onCharts hT (fun y => (h y).1) (fun y => (h y).2) hw).1 (Subtype.ext
    (funext fun c => Subtype.ext (AddMonoidHom.ext fun ξ => hγ ?_)))
  obtain ⟨d, φ, hφ, t⟩ := exists_pushChart c g
  exact (hA.2 c d φ hφ t ξ).symm.trans (hB.2 c d φ hφ t ξ)

end

noncomputable section

open DGExamples

/-- The affines smooth over the crossing of two lines are quasi-smooth of finite type. -/
theorem isQuasiSmooth_smoothPoints_crossing
    (y : (smoothPoints (Spec ((toAnimated ℚ).app _ (algebraVertex (zeroLocus (crossing ℚ))))) :
      SSet.{1}) _⦋0⦌) :
    Algebra.FiniteType ℚ (zeroHomology (algebraOf ((smoothPoints.algebra _).app _ y)).1) ∧
      IsQuasiSmoothAlgebra (algebraOf ((smoothPoints.algebra _).app _ y)) :=
  finiteType_isQuasiSmooth_smoothPoints_spec
    ⟨Algebra.FiniteType.of_surjective _ (Koszul.classMap_surjective (crossing ℚ)),
      isQuasiSmoothAlgebra_zeroLocus _⟩ y

/-- Example: over the crossing of two lines some point has an inverse image with values in the
polynomials that is not zero. -/
theorem exists_isPullbackFunctional_ne_zero :
    ∃ (φ : (zeroLocus (crossing ℚ)).1 ⟶ (groundSemifree ℚ).1)
      (A : singularityFibre _ (Spec.algebraPoint φ) (Spec.atAlgebraPoint φ (groundValue ℚ)))
      (A' : singularityFibre _ (Spec.algebraPoint φ)
        (Spec.atAlgebraPoint φ (Polynomial.C.comp (groundValue ℚ)))),
      IsPullbackFunctional (Edge.id _) Polynomial.C A A' ∧ A' ≠ 0 := by
  obtain ⟨φ, A, hA⟩ := exists_singularityFibre_crossing_ne_zero ℚ
  have hev : CarriesEvaluation (Edge.id _) Polynomial.C (Spec.atAlgebraPoint φ (groundValue ℚ))
      (Spec.atAlgebraPoint φ (Polynomial.C.comp (groundValue ℚ))) :=
    carriesEvaluation_iff.2 fun _ hψ x => congrArg (Polynomial.C.comp (groundValue ℚ))
      (zeroHomologyMap_apply_of_id hψ x).symm
  obtain ⟨A', hA', -⟩ :=
    existsUnique_isPullbackFunctional isQuasiSmooth_smoothPoints_crossing hev A
  refine ⟨φ, A, A', hA', fun h => hA ?_⟩
  exact eq_of_isPullbackFunctional isQuasiSmooth_smoothPoints_crossing ⟨Spec.mapChart φ⟩
    Polynomial.C_injective hA' (h ▸ isPullbackFunctional_zero hev)

/-- Non-example: over the crossing of two lines some point is not zero, and along the identity twice
that point is no inverse image of it. -/
theorem exists_not_isPullbackFunctional_double :
    ∃ (φ : (zeroLocus (crossing ℚ)).1 ⟶ (groundSemifree ℚ).1)
      (A : singularityFibre _ (Spec.algebraPoint φ) (Spec.atAlgebraPoint φ (groundValue ℚ))),
      IsPullbackFunctional (Edge.id _) (RingHom.id ℚ) A A ∧
        ¬ IsPullbackFunctional (Edge.id _) (RingHom.id ℚ) A (A + A) :=
  (exists_singularityFibre_crossing_ne_zero ℚ).imp fun _ h => h.imp fun A hA =>
    ⟨isPullbackFunctional_id isQuasiSmooth_smoothPoints_crossing A, fun h => hA (left_eq_add.1
      (eq_of_isPullbackFunctional_id isQuasiSmooth_smoothPoints_crossing h).symm)⟩

end

noncomputable section

open DGExamples
open SingularityFunctionalSanity (algebraAt)
open SingularityLocusSanity (scale tangentClassMap_scale zeroHomologyMap_eq)

/-- The algebra `ℚ[ε]`, `|ε| = 1`, of the derived self-intersection of the origin of a line. -/
abbrev oddLine : {R : CommDGAlgCat.{0} ℚ // IsSemifree R} :=
  ⟨closedOddDual, isSemifree_closedOddDual⟩

/-- The derived self-intersection `Z` of the origin of a line. -/
abbrev selfIntersection : Prestack.{0} ℚ :=
  Spec ((toAnimated ℚ).app _ (algebraVertex oddLine))

/-- The affine `Z` itself, as its point. -/
abbrev selfIntersectionPoint : (dgPoints selfIntersection : SSet.{1}) _⦋0⦌ :=
  Spec.dgIdentityPoint (algebraVertex oddLine)

/-- The affine `Z` itself, as a chart at its point. -/
def selfIntersectionChart : SmoothChartAt selfIntersection selfIntersectionPoint :=
  ⟨⟨_, Spec.dgIdentityPoint_mem_smoothPoints _⟩, .id _, 𝟙 _, algebraEdge_id_dgPoints _⟩

/-- The point of `Z` given by `ε ↦ c ε`. -/
abbrev scalePoint (c : ℚ) : (dgPoints selfIntersection : SSet.{1}) _⦋0⦌ :=
  Spec.algebraPoint (R := oddLine) (S := oddLine) (scale c)

/-- The map `ε ↦ c ε` of points. -/
abbrev scaleEdge (c : ℚ) : Edge selfIntersectionPoint (scalePoint c) :=
  Spec.algebraPointEdge (R := oddLine) (S := oddLine) (scale c)

/-- The endomorphism `ε ↦ c ε` of `Z`. -/
theorem exists_scale (c : ℚ) : ∃ f : selfIntersection ⟶ selfIntersection,
    scalePoint c = imagePoint f selfIntersectionPoint := by
  obtain ⟨f, hf⟩ := PrestackSanity.exists_hom_spec selfIntersection (scalePoint c).1.1
    (SSet.yonedaEquiv_const _)
  exact ⟨f, Subtype.ext (Prod.ext hf.symm rfl)⟩

variable {K : Type} [CommRing K] {v : zeroHomology closedOddDual →+* K}

/-- Along `ε ↦ c ε` the singular codifferential takes a functional to its `c`-fold. -/
theorem apply_eq_of_isCodifferentialValue_scale {c : ℚ} {v' : zeroHomology closedOddDual →+* K}
    {B : singularityFunctionals v} {B' : singularityFunctionals v'}
    (h : IsCodifferentialValue (scale c) (RingHom.id K) B B') (ξ) :
    B'.1 ξ = v (algebraMap ℚ _ c) * B.1 ξ := by
  obtain ⟨l, -, hB, hB'⟩ := isCodifferentialValue_iff.1 h
  rw [← hB', tangentClassMap_scale, hB, B.2]
  rfl

/-- Evaluation at a point of `Z` with values in `K`. -/
abbrev selfIntersectionEval (v : zeroHomology closedOddDual →+* K) :
    zeroHomology (algebraAt selfIntersectionPoint) →+* K :=
  v

variable {A A' : singularityFibre selfIntersection selfIntersectionPoint (selfIntersectionEval v)}

/-- A point of the singularities of `Z` is given by its functional on `Z` itself. -/
theorem eq_of_apply_selfIntersectionChart
    (h : (onCharts A).1 selfIntersectionChart = (onCharts A').1 selfIntersectionChart) :
    A = A' := by
  have hT := SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated ℚ
  have hq := finiteType_isQuasiSmooth_smoothPoints_spec (R := oddLine) isQuasiSmooth_closedOdd
  exact (bijective_onCharts hT (fun y => (hq y).1) (fun y => (hq y).2) ⟨selfIntersectionChart⟩).1
    ((bijective_singularityFibre_chart hT (fun y => (hq y).1) (fun y => (hq y).2) _ _).1 h)

/-- **Along `ε ↦ c ε` the inverse image of a point of the singularities is its `c`-fold.** -/
theorem isPullbackFunctional_scale_iff {c : ℚ} {f : selfIntersection ⟶ selfIntersection}
    {hf : scalePoint c = imagePoint f selfIntersectionPoint} :
    IsPullbackFunctional (scaleEdge c) (RingHom.id K) A A' f hf ↔
      A' = v (algebraMap ℚ _ c) • A := by
  have hp := SatakeTheory.AnimatedEquivalence.isStronglyInitial_dgIdentityPoint
    (algebraVertex oddLine)
  have hT := SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated ℚ
  have hq := finiteType_isQuasiSmooth_smoothPoints_spec (R := oddLine) isQuasiSmooth_closedOdd
  have hc : Nonempty (SmoothChartAt selfIntersection selfIntersectionPoint) :=
    ⟨selfIntersectionChart⟩
  let g := (scaleEdge c).ofEq rfl hf
  have key {B : singularityFibre selfIntersection selfIntersectionPoint (selfIntersectionEval v)}
      (h : IsPullbackFunctional (scaleEdge c) (RingHom.id K) A B f hf) :
      B = v (algebraMap ℚ _ c) • A := by
    have h₁ := h.2 (.self _) (.self _) g (RingHom.id K) g (hp.nonempty_compStruct _ _ _)
      (hp.nonempty_compStruct _ _ _) (fun _ => rfl) h.1 selfIntersectionChart selfIntersectionChart
      g g (hp.nonempty_compStruct _ _ _) (hp.nonempty_compStruct _ _ _)
    have h₂ : Prestack.edgeMap g = scale c := (eq_edgeMap (g := g) rfl).symm
    refine eq_of_apply_selfIntersectionChart (Subtype.ext (AddMonoidHom.ext fun ξ => ?_))
    exact apply_eq_of_isCodifferentialValue_scale (h₂ ▸ h₁) ξ
  refine ⟨key, ?_⟩
  rintro rfl
  obtain ⟨B, hB, -⟩ := Prestack.existsUnique_isPullbackFunctional_map hT (fun y => (hq y).1)
    (fun y => (hq y).2) (fun y => (hq y).1) (fun y => (hq y).2) hc hc (f := f) (g := g)
    (γ := RingHom.id K) (ev' := selfIntersectionEval v)
    (fun r => congrArg v (zeroHomologyMap_eq _ r).symm) A
  exact key hB ▸ hB

end

end DerivedGeometry.SingularityPullbackSanity
