import Canon.Bridge.Proofs.DerivedGeometry.FibreProductArtin
import Canon.DerivedGeometry.SingularityFunctional
import Canon.Lemmas.LanglandsSpectral.LS.Proofs.ParabolicClause

/-!
# All affines smooth over a stack

The source glues the singularities of a stack, and tests coherent sheaves on it, from all affines
smooth over the stack.  The library uses those whose fibre products over the stack with affines are
affine.  Here the notions of the source are formed from all affines smooth over the stack, and shown
to be those of the library on every derived stack with affine diagonal.  The stacks in the steps of
geometric Langlands are of this kind: the local systems for a connected reductive group and for its
parabolic subgroups, and the fibre products in the step on support conditions.

## Main definitions

* `DerivedGeometry.Prestack.allSmoothPoints Y`: all affines smooth over `Y`, with smooth maps.
* `DerivedGeometry.Prestack.SingularitiesFrom S`, `DerivedGeometry.Prestack.supportedCoherentFrom`,
  `DerivedGeometry.Prestack.singularityFibreFrom S w ev`: the singularities of `Y`, the coherent
  sheaves with support in a set of them and the points of the singularities, all formed from the
  affines in `S`.
* `DerivedGeometry.Prestack.IsFormedFromAllSmooth Y`: for `Y` the notions of the library are those
  formed from all affines smooth over `Y`.

## Main results

* `DerivedGeometry.Prestack.isFormedFromAllSmooth_of_hasAffineDiagonal`: affine diagonal suffices.
* `LanglandsSpectral.isFormedFromAllSmooth_localSystems`,
  `LanglandsSpectral.isFormedFromAllSmooth_localSystems_parabolic`,
  `DerivedGeometry.Prestack.isFormedFromAllSmooth_pathFibreProduct`: the stacks of the steps.
-/

noncomputable section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] (Y : Prestack k)

/-- All affines smooth over `Y`, with the smooth maps between them: the base changes of the map to
`Y` are Artin stacks smooth over the affines, and need not be affine.

See more: arinkin-gaitsgory-singular-support p.77
Convention: presented by semifree dg algebras; Y is any prestack over any commutative ring. -/
def allSmoothPoints : (dgPoints Y : SSet.{u + 1}).Subcomplex :=
  InfinityCat.edgeSubcomplex (dgPoints Y) {e |
    IsSmoothOver Y ((dgPoints.point Y).app _ ((dgPoints Y : SSet.{u + 1}).δ 1 e)) ∧
      IsSmoothOver Y ((dgPoints.point Y).app _ ((dgPoints Y : SSet.{u + 1}).δ 0 e)) ∧
      animatedAlgebras.IsSmooth ((dgPoints.point Y ≫ Y.proj).app _ e)}

variable {Y} (S : (dgPoints Y : SSet.{u + 1}).Subcomplex)

/-- The points of the singularities glued from those of the affines in `S` along the maps in `S`. -/
def SingularitiesFrom : Type (u + 1) :=
  Quot fun a b : Σ y : (S : SSet.{u + 1}) _⦋0⦌,
      PrimeSpectrum (DG.SingularityRing (algebraOf ((dgPoints.algebra Y).app _ y.1)).1) =>
    ∃ (e : SSet.Edge a.1 b.1)
      (φ : (algebraOf ((dgPoints.algebra Y).app _ a.1.1)).1 ⟶
        (algebraOf ((dgPoints.algebra Y).app _ b.1.1)).1),
      (algebraEdge φ).edge = (dgPoints.algebra Y).app _ e.edge.1 ∧ DG.LiesOver φ b.2 a.2

/-- The coherent sheaves on `Y` whose restriction to each affine in `S` is coherent with singular
support in the inverse image of the set `N` of singularities. -/
def supportedCoherentFrom [Algebra ℚ k] (N : Set (SingularitiesFrom S)) :
    (QCoh Y : SSet.{u + 1}).Subcomplex :=
  InfinityCat.fullSubcomplex (QCoh Y) {F | ∀ y : (S : SSet.{u + 1}) _⦋0⦌,
    IsCoherentWithSupport (algebraOf ((dgPoints.algebra Y).app _ y.1))
      {p | (Quot.mk _ ⟨y, p⟩ : SingularitiesFrom S) ∈ N} (sectionValue Y F y.1)}

/-- The ways in which the point `w` passes through an affine in `S`. -/
structure ChartFrom (w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) where
  /-- The affine. -/
  chart : (dgPoints Y : SSet.{u + 1}) _⦋0⦌
  /-- It is in `S`. -/
  mem : chart ∈ S.obj (op ⦋0⦌)
  /-- The edge to the point. -/
  edge : SSet.Edge chart w
  /-- The map of dg algebras. -/
  map : (algebraOf ((dgPoints.algebra Y).app _ chart)).1 ⟶
    (algebraOf ((dgPoints.algebra Y).app _ w)).1
  /-- It is the map of the edge. -/
  map_edge : (algebraEdge map).edge = (dgPoints.algebra Y).app _ edge.edge

variable {S} in
/-- Evaluation at the point of the affine through which `w` passes. -/
def ChartFrom.eval {w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {K : Type u} [CommRing K]
    (ev : CommDGAlgCat.zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →+* K)
    (c : ChartFrom S w) :
    CommDGAlgCat.zeroHomology (algebraOf ((dgPoints.algebra Y).app _ c.chart)).1 →+* K :=
  ev.comp (CommDGAlgCat.zeroHomologyMap c.map).toRingHom

/-- The points with values in `K` of the singularities over the point `ev` of `w`, by descent from
the affines in `S`: compatible families of functionals on the classes of degree two. -/
def singularityFibreFrom (w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) {K : Type u} [CommRing K]
    (ev : CommDGAlgCat.zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →+* K) :
    Submodule K (∀ (v : PointAbove Y w ev) (c : ChartFrom S v.point),
      DG.singularityFunctionals (c.eval v.eval)) where
  carrier := {A | ∀ (v v' : PointAbove Y w ev) (g : SSet.Edge v.point v'.point)
    (γ : v.value →ₐ[K] v'.value), Nonempty (SSet.Edge.CompStruct v.edge g v'.edge) →
      CarriesEvaluation g γ v.eval v'.eval →
    ∀ (c : ChartFrom S v.point) (c' : ChartFrom S v'.point)
      (e : SSet.Edge (X := (S : SSet.{u + 1})) ⟨c.chart, c.mem⟩ ⟨c'.chart, c'.mem⟩)
      (d : SSet.Edge c.chart v'.point),
      let f : SSet.Edge c.chart c'.chart := e.map S.ι
      Nonempty (SSet.Edge.CompStruct c.edge g d) → Nonempty (SSet.Edge.CompStruct f c'.edge d) →
        ∀ ξ ξ', DG.singularCodifferential (edgeMap f) (SymmetricAlgebra.ι _ _ ξ') =
            DG.singularityProjection (edgeMap f) (SymmetricAlgebra.ι _ _ ξ) →
          (A v' c').1 ξ' = γ ((A v c).1 ξ)}
  add_mem' hA hB v v' g γ t h c c' e d t₁ t₂ ξ ξ' hξ :=
    (congrArg₂ (· + ·) (hA v v' g γ t h c c' e d t₁ t₂ ξ ξ' hξ)
      (hB v v' g γ t h c c' e d t₁ t₂ ξ ξ' hξ)).trans (map_add γ _ _).symm
  zero_mem' _ _ _ γ _ _ _ _ _ _ _ _ _ _ _ := (map_zero γ).symm
  smul_mem' r _ hA v v' g γ t h c c' e d t₁ t₂ ξ ξ' hξ :=
    (congrArg (r • ·) (hA v v' g γ t h c c' e d t₁ t₂ ξ ξ' hξ)).trans (map_smul γ r _).symm

variable {S} in
/-- A way of passing through an affine used by the library, when that affine is in `S`. -/
def ChartFrom.ofSmooth {w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (c : SmoothChartAt Y w)
    (h : c.chart.1 ∈ S.obj (op ⦋0⦌)) : ChartFrom S w where
  chart := c.chart.1
  mem := h
  edge := c.edge
  map := c.map
  map_edge := c.map_edge

/-- A way of passing through an affine used by the library, as such. -/
def ChartFrom.toSmooth {w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (c : ChartFrom (smoothPoints Y) w) :
    SmoothChartAt Y w where
  chart := ⟨c.chart, c.mem⟩
  edge := c.edge
  map := c.map
  map_edge := c.map_edge

variable (Y) in
/-- The notions of the library for `Y` are those formed from all affines smooth over `Y`: the
affines, the singularities, the coherent sheaves with prescribed support and the points of the
singularities. -/
structure IsFormedFromAllSmooth [Algebra ℚ k] : Prop where
  /-- The affines used are all affines smooth over `Y`. -/
  smoothPoints_eq : smoothPoints Y = allSmoothPoints Y
  /-- The singularities are the same, and so are the coherent sheaves with support in a set of
  them. -/
  singularities : ∃ Φ : Singularities Y ≃ SingularitiesFrom (allSmoothPoints Y),
    (∀ (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) (hy : y ∈ (smoothPoints Y).obj (op ⦋0⦌))
      (hy' : y ∈ (allSmoothPoints Y).obj (op ⦋0⦌)) (p : ChartSingularities Y ⟨y, hy⟩),
        Φ (chartPoint ⟨y, hy⟩ p) = Quot.mk _ ⟨⟨y, hy'⟩, p⟩) ∧
    ∀ N : SupportCondition Y,
      supportedCoherent Y N = supportedCoherentFrom (allSmoothPoints Y) (Φ '' N.points)
  /-- The points of the singularities are the same. -/
  fibres : ∀ (w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) (K : Type u) [CommRing K]
    (ev : CommDGAlgCat.zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →+* K),
    ∃ Φ : singularityFibre Y w ev ≃ₗ[K] singularityFibreFrom (allSmoothPoints Y) w ev,
      ∀ (A : singularityFibre Y w ev) (v : PointAbove Y w ev) (c : SmoothChartAt Y v.point)
        (h : c.chart.1 ∈ (allSmoothPoints Y).obj (op ⦋0⦌))
        (ξ : DG.DegreeTwoClass (algebraOf ((dgPoints.algebra Y).app _ c.chart.1)).1),
        ((Φ A).1 v (.ofSmooth c h)).1 ξ = (A.1 v c).1 ξ

/-- Over a derived stack with affine diagonal the library uses all affines smooth over it. -/
theorem smoothPoints_eq_allSmoothPoints (hY : IsDerivedStack Y.obj)
    (hd : HasAffineDiagonal Y.proj) : smoothPoints Y = allSmoothPoints Y := by
  have h (y : Y.points _⦋0⦌) : IsSmoothOver Y y ↔ IsSmoothPoint Y y :=
    ⟨fun ⟨_, n, _, hy⟩ => (isSmoothOfLevel_iff_isSmoothPoint (n := n + 1) hd).1 hy,
      IsSmoothPoint.isSmoothOver hY⟩
  simp only [smoothPoints, allSmoothPoints, h]

set_option maxHeartbeats 3000000 in
/-- **Over a derived stack with affine diagonal** the notions of the library are those formed from
all affines smooth over the stack, as in the source. -/
theorem isFormedFromAllSmooth_of_hasAffineDiagonal [Algebra ℚ k] (hY : IsDerivedStack Y.obj)
    (hd : HasAffineDiagonal Y.proj) : IsFormedFromAllSmooth Y := by
  have h := smoothPoints_eq_allSmoothPoints hY hd
  refine ⟨h, ?_, fun w K _ ev => ?_⟩
  · rw [← h]
    exact ⟨Equiv.refl _, fun _ _ _ _ => rfl, fun N =>
      (congrArg (supportedCoherentFrom (smoothPoints Y)) (Set.image_id N.points)).symm⟩
  · rw [← h]
    let F (A : singularityFibre Y w ev) (v : PointAbove Y w ev)
        (c : ChartFrom (smoothPoints Y) v.point) : DG.singularityFunctionals (c.eval v.eval) :=
      A.1 v c.toSmooth
    let G (A : singularityFibreFrom (smoothPoints Y) w ev) : FunctionalsAbove Y w ev := fun v c =>
      A.1 v (.ofSmooth c c.chart.2)
    have hF (A) : F A ∈ singularityFibreFrom (smoothPoints Y) w ev := by
      intro v v' g γ t hγ c c' e d f t₁ t₂ ξ ξ' hξ
      exact A.2 v v' g γ t hγ c.toSmooth c'.toSmooth e d t₁ t₂ ξ ξ' hξ
    have hG (A) : G A ∈ compatibleFunctionals Y w ev := by
      intro v v' g γ t hγ c c' e d f t₁ t₂ ξ ξ' hξ
      exact A.2 v v' g γ t hγ (.ofSmooth c c.chart.2) (.ofSmooth c' c'.chart.2) e d t₁ t₂ ξ ξ' hξ
    exact ⟨{ toFun := fun A => ⟨F A, hF A⟩
             map_add' := fun _ _ => rfl
             map_smul' := fun _ _ => rfl
             invFun := fun A => ⟨G A, hG A⟩
             left_inv := fun _ => rfl
             right_inv := fun _ => rfl }, fun _ _ _ _ _ => rfl⟩

/-- **The step on support conditions**: its stack is the fibre product of Artin stacks with affine
diagonal, and for it the notions of the library are those formed from all affines smooth over it. -/
theorem isFormedFromAllSmooth_pathFibreProduct {k : Type u} [Field k] [CharZero k]
    {X U V : Prestack k} (hX : IsArtinStack X) (hU : IsArtinStack U) (hV : IsArtinStack V)
    (s : X ⟶ V) (g : U ⟶ V) (Y : Prestack k)
    (hY : Y.obj = InfinityCat.pathFibreProduct s.hom g.hom) : IsFormedFromAllSmooth Y := by
  obtain rfl : Y = fibreProduct s g := ObjectProperty.FullSubcategory.ext hY
  have h := isArtinStack_fibreProduct s g hX hU hV
  exact isFormedFromAllSmooth_of_hasAffineDiagonal h.1 h.2.1

end DerivedGeometry.Prestack

namespace LanglandsSpectral

open AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  ClassicalLanglands

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]
  (hG : HopfAlgebra.IsReductive k H)

include hG

/-- **The stack of local systems** for a connected reductive group: the notions of the library for
it are those formed from all affines smooth over it, as in the source. -/
theorem isFormedFromAllSmooth_localSystems (BG : Prestack k) (η : classifyingPoints k H ⟶ BG.obj)
    (hη : IsClassifyingStack k H η) : IsFormedFromAllSmooth (localSystems X BG) := by
  have h := isArtinStack_localSystems X hG BG η hη
  exact isFormedFromAllSmooth_of_hasAffineDiagonal h.1 h.2.1

/-- **The stack of local systems for a parabolic subgroup**, which enters the global nilpotent cone:
the notions of the library for it are those formed from all affines smooth over it. -/
theorem isFormedFromAllSmooth_localSystems_parabolic {H' : Type u} [CommRing H'] [HopfAlgebra k H']
    {π : H →ₐc[k] H'} (hπ : HopfAlgebra.IsParabolic π) (Z : Prestack k)
    (η : classifyingPoints k H' ⟶ Z.obj) (hη : IsClassifyingStack k H' η) :
    IsFormedFromAllSmooth (localSystems X Z) := by
  have : Algebra.Smooth k H := hG.1
  have : Algebra.FiniteType k H := inferInstance
  have := hπ.finiteType
  have := hπ.smooth
  obtain ⟨μ, hμ⟩ := hG.exists_isNormalizedIntegral
  obtain ⟨R, _, _, _, P, hP, hfields⟩ := exists_bundleChart_of_closedSubgroup X π hπ.1 hμ
  have h := (localSystems_presentation_of_bundleChart P hη hP hfields).1.isArtinStack
  exact isFormedFromAllSmooth_of_hasAffineDiagonal h.1 h.2.1

end LanglandsSpectral

end
