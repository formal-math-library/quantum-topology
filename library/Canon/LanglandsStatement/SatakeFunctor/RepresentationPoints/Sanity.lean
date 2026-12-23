import Canon.LanglandsStatement.CentralTwist.Sanity
import Canon.LanglandsStatement.RanPrestack
import Canon.LanglandsStatement.SatakeFunctor.ClusterTuple.Sanity
import Canon.LanglandsStatement.SatakeFunctor.RepresentationPoints
import Canon.Lemmas.LanglandsTheory.GraphUnion.Incidence
import Canon.Lemmas.LanglandsTheory.RepresentationObject.FibreBijection
import Canon.Lemmas.LanglandsTheory.RanTuples.FiniteSubsets
import Canon.Lemmas.LanglandsTheory.RanTuples.Spread.Equivalence
import Canon.Lemmas.LanglandsTheory.RanTuples.Spread.RanCondition
import Canon.Lemmas.LanglandsTheory.RepresentationTests.TwistLaws
import Canon.Lemmas.LanglandsTheory.RepresentationTests.TwistLine
import Canon.Lemmas.LanglandsTheory.RepresentationTests.TwistPoints
import Canon.Lemmas.LanglandsTheory.RepresentationTests.TwistValue
import Canon.Lemmas.InfinityCat.ElementsVertexLifts
import Canon.Lemmas.InfinityCat.MappingFibrationEmpty
import Canon.Lemmas.LanglandsStatement.RepresentationFamilyFixtures
import Canon.Lemmas.LanglandsStatement.RepresentationPointsFixtures
import Canon.Lemmas.FurtherNotions.RanRepresentations.FixedOperation.ClusterColours
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Tests for the spaces of bundles on formal neighbourhoods over the operations

* With one cluster every tuple is allowed; two clusters allow two different points of the line
  and not two equal ones, nor two families that meet somewhere; over every operation rational points
  of the line are a tuple exactly when those in different clusters differ.
* Over every operation, with one input or several, the spaces are up to homotopy the maps to the
  target from the incidences over its tuples.
* Over the identity operation of a Hecke colour the tuples are the disjoint locus in a power of `X`,
  and the incidences and spaces are those over the Ran space, pulled back along the map that takes a
  tuple to its set of points; tuples with one cluster reach every point of the Ran space.
* A marked point is an incidence and so is a point glued from two of them, another point is not,
  and over a base output there is none, so a point there is its tuple; restrictions are composites.
* Tuples at whole colours up to diagonals are the non-empty finite sets of points, and the
  incidences depend on that set alone; over a reduced ring they are the points of the formal
  completion along the graphs.
* Over distinct rational points of the line the fibre is the product of one copy of the target
  for each point.
* The spaces over the tuples are left fibrations; over the identity operation of a whole colour
  they restrict to the prestack spread over the power of `X`, to which they are homotopy
  equivalent over the power, compatibly with its diagonals up to homotopy.
* The trivial action twists nothing, and a twisted bundle has at each point its value acted on by
  the value of the local system there: automorphisms multiply for the multiplicative group, its own
  centre, and values add for two elements and for the line acting by translation.
-/

namespace LanglandsStatement.RepresentationPointsSanity

universe u

open CategoryTheory Limits Opposite Simplicial DerivedGeometry InfinityCat AlgebraicGeometry
  ClassicalLanglands
open RepresentationPointsFixtures
open scoped MonoidalCategory

noncomputable section

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- With one cluster no disjointness is asked. -/
theorem isClusterDisjoint_whole (n : ℕ) (b : Bool) {R : CommAlgCat.{u} k}
    (x : (FactorisationColour.whole.{u + 1} n b).Label → (testScheme R ⟶ X)) :
    IsClusterDisjoint X (FactorisationColour.whole n b) x :=
  fun _ _ h => absurd trivial h

/-- On `Spec k` there is no tuple with two clusters, of Hecke or of base kind. -/
theorem isEmpty_tuple_two_clusters (b : Bool) :
    IsEmpty (OperationTuple (Over.mk (𝟙 (Spec (CommRingCat.of k))))
      (identityOperation { apart.{u} with isHecke := b }, CommAlgCat.of k k)) :=
  ⟨fun x => x.2 (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one (nonempty_point (k := k)).some PUnit.unit
    (by
      have e : x.1 (0 : Fin 2) = x.1 (1 : Fin 2) :=
        Over.OverMorphism.ext (((Category.comp_id _).symm.trans (Over.w _)).trans
          ((Category.comp_id _).symm.trans (Over.w _)).symm)
      simp [e])⟩

/-- The points `0` and `1` of the line, one in each of two clusters. -/
def apartTuple (k : Type u) [Field k] :
    OperationTuple (line k) (identityOperation apart.{u}, CommAlgCat.of k k) :=
  ⟨fun i => linePoint ((![0, 1] : Fin 2 → k) i), ClusterTupleSanity.isClusterDisjoint_line⟩

/-- So two clusters allow two different points. -/
theorem apartTuple_ne : (apartTuple k).1 (0 : Fin 2) ≠ (apartTuple k).1 (1 : Fin 2) := fun h =>
  zero_ne_one (linePoint_left_injective (congrArg (fun f => f.left) h :
    (linePoint (0 : k)).left = (linePoint (1 : k)).left))

/-- Over `k[t]` the families `0` and `t`, different maps that meet at one point of the base, are
not a tuple with two clusters. -/
theorem not_tuple_crossing :
    ¬ ∃ x : OperationTuple (line k)
        (identityOperation apart.{u}, CommAlgCat.of k (Polynomial k)),
      x.1 = fun i => (![ClusterTupleSanity.zeroPoint k, ClusterTupleSanity.movingPoint k] :
        Fin 2 → (testScheme (CommAlgCat.of k (Polynomial k)) ⟶ line k)) i :=
  fun ⟨x, hx⟩ => ClusterTupleSanity.apart_refuses_crossing
    ((congrArg (IsClusterDisjoint (line k) apart.{u}) hx :) ▸ x.2)

/-- The points of a tuple are over a reduced ring, `(π₀ A)_red`: the tuples are in de Rham form. -/
theorem tuple_ring_isReduced (z : (operationTuples X).left _⦋0⦌) :
    _root_.IsReduced (((pullback.snd (reducedChains (k := k))
      (nerveMap (CategoryOfElements.π (operationTupleFunctor X)))).app _ z :
        ComposableArrows (operationTupleFunctor X).Elements 0).obj 0).1.2 := by
  have h := congrArg (fun c : ComposableArrows (OperationWithAlgebra k) 0 => (c.obj 0).2)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := reducedChains (k := k))
      (g := nerveMap (CategoryOfElements.π (operationTupleFunctor X)))) (op ⦋0⦌)) z)
  refine (congrArg (fun R : CommAlgCat.{u} k => _root_.IsReduced R) h).mp ?_
  exact (Ideal.isRadical_iff_quotient_reduced (nilradical _)).mp (Ideal.radical_isRadical _)

/-- A marked point is an incidence. -/
theorem marked_is_incidence (ρ : FactorisationOperation.{u + 1})
    (hρ : (FactorisationOperation.colour ρ).isHecke = true) (R : CommAlgCat.{u} k)
    (x : OperationTuple X (ρ, R)) (i : (FactorisationOperation.colour ρ).Label) :
    operationIncidenceProperty X ⟨(ρ, R), ⟨(x, x.1 i)⟩⟩ :=
  ⟨hρ, fun _ => ⟨i, by simp⟩⟩

/-- The point `1` is no incidence over the constant tuple `0`. -/
theorem one_not_incidence (n : ℕ)
    (hx : IsClusterDisjoint (line k) (FactorisationColour.whole.{u + 1} n true)
      fun _ => linePoint 0) :
    ¬ operationIncidenceProperty (line k)
      ⟨(identityOperation (FactorisationColour.whole n true), CommAlgCat.of k k),
        ⟨(⟨fun _ => linePoint 0, hx⟩, linePoint 1)⟩⟩ := by
  intro h
  let t := (nonempty_point (k := k)).some
  obtain ⟨i, hi⟩ := h.2 t
  have := isIso_residue (k := k) t
  exact one_ne_zero (linePoint_left_injective (by simpa [cancel_epi] using hi :
    (linePoint (1 : k)).left = (linePoint (0 : k)).left))

/-- The point of the line with a given value in an algebra. -/
def valuePoint {R : CommAlgCat.{u} k} (e : R) : testScheme R ⟶ line k :=
  (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (Polynomial.aeval e)).op

/-- A point of the line with idempotent value lies in the graphs of the points `0` and `1`. -/
theorem liesInGraphs_valuePoint {R : CommAlgCat.{u} k} {e : R} (he : IsIdempotentElem e) :
    LiesInGraphs (fun i => (valuePoint ((![0, 1] : Fin 2 → R) i)).left) (𝟙 _)
      (valuePoint e).left := fun t => by
  obtain ⟨φ, hφ⟩ : ∃ φ : CommRingCat.of R ⟶ (testScheme R).left.residueField t,
      Spec.map φ = (testScheme R).left.fromSpecResidueField t :=
    ⟨Spec.preimage _, Spec.map_preimage _⟩
  have key (c : R) (hc : φ.hom e = φ.hom c) :
      Spec.map φ ≫ (valuePoint e).left = Spec.map φ ≫ (valuePoint c).left := by
    refine (Spec.map_comp _ _).symm.trans (Eq.trans (congrArg Spec.map ?_) (Spec.map_comp _ _))
    refine CommRingCat.hom_ext (Polynomial.ringHom_ext (fun a => ?_) ?_)
    · change φ.hom (Polynomial.aeval e (Polynomial.C a)) =
        φ.hom (Polynomial.aeval c (Polynomial.C a))
      rw [Polynomial.aeval_C, Polynomial.aeval_C]
    · change φ.hom (Polynomial.aeval e Polynomial.X) = φ.hom (Polynomial.aeval c Polynomial.X)
      rwa [Polynomial.aeval_X, Polynomial.aeval_X]
  obtain h | h := IsIdempotentElem.iff_eq_zero_or_one.1 (he.map φ.hom)
  · exact ⟨0, (hφ ▸ key 0 (by simpa using h)).trans (congrArg (_ ≫ ·) (Category.id_comp _).symm)⟩
  · exact ⟨1, (hφ ▸ key 1 (by simpa using h)).trans (congrArg (_ ≫ ·) (Category.id_comp _).symm)⟩

/-- Over two copies of `Spec k` the point that is `0` on one and `1` on the other is an incidence of
the constant tuple `(0, 1)`, of which it is no member: the graphs are united. -/
theorem glued_is_incidence :
    operationIncidenceProperty (line k)
      ⟨(identityOperation (FactorisationColour.whole.{u + 1} 1 true), CommAlgCat.of k (k × k)),
        ⟨(⟨fun i => (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom
              (Polynomial.aeval ((![0, 1] : Fin 2 → k × k) i))).op, fun _ _ h => absurd trivial h⟩,
          (algSpec (CommRingCat.of k)).map
            (CommAlgCat.ofHom (Polynomial.aeval ((0, 1) : k × k))).op)⟩⟩ :=
  ⟨rfl, liesInGraphs_valuePoint (R := .of k (k × k)) (by simp [IsIdempotentElem])⟩

/-- Over two clusters a rational point different from both points of the tuple is no incidence. -/
theorem not_incidence_apart (a : k) (h₀ : a ≠ 0) (h₁ : a ≠ 1) :
    ¬ operationIncidenceProperty (line k)
      ⟨(identityOperation apart.{u}, CommAlgCat.of k k), ⟨(apartTuple k, linePoint a)⟩⟩ := by
  intro h
  let t := (nonempty_point (k := k)).some
  obtain ⟨i, hi⟩ := h.2 t
  have := isIso_residue (k := k) t
  have e := linePoint_left_injective (by simpa [apartTuple, cancel_epi] using hi :
    (linePoint a).left = (linePoint ((![0, 1] : Fin 2 → k) i)).left)
  exact (show ∀ j : Fin 2, a ≠ (![0, 1] : Fin 2 → k) j from
    fun j => Fin.cases h₀ (fun l => by simpa [Fin.fin_one_eq_zero l] using h₁) j) i e

/-- Over a base output no part has an incidence, so a point there is just its tuple. -/
theorem not_incidence_part_base {ρ ρ' : FactorisationOperation.{u + 1}} (f : ρ ⟶ ρ')
    (hρ : (FactorisationOperation.colour ρ).isHecke = false) (R : CommAlgCat.{u} k)
    (x : OperationTuple X (ρ', R)) (y : testScheme R ⟶ X) :
    ¬ operationIncidenceProperty X ⟨(ρ', R), ⟨(x, y)⟩⟩ := fun h =>
  Bool.false_ne_true (hρ.symm.trans (f.post.hecke_of_meets f.map_root h.1))

/-- Over a base output a point is no more than its tuple, whatever `W` is. -/
theorem point_base_unique (W : Prestack k) (x y : (representationPoints X W).left _⦋0⦌)
    (h : (representationPoints X W).hom.app _ x = (representationPoints X W).hom.app _ y)
    (hx : (FactorisationOperation.colour (((representationPoints.toOperation X W).app _ x :
      ComposableArrows FactorisationOperation.{u + 1} 0).obj 0)).isHecke = false) : x = y := by
  obtain ⟨b, f⟩ := x
  obtain ⟨b', g⟩ := y
  obtain rfl : b = b' := SSet.yonedaEquiv.injective h
  refine congrArg (MappingSimplex.mk b) (Over.OverMorphism.ext (NatTrans.ext
    (funext fun m => ConcreteCategory.hom_ext _ _ fun w => ?_)))
  let t₀ : (SSet.stdSimplex.obj ⦋0⦌ : SSet.{u + 1}) _⦋0⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 _)
  have hempty := mappingFibration.isEmpty_arrowsOut b (N := operationIncidence X)
    (fun e t z h₀ h₁ => by
    let o : (operationTuples X).left ⟶ nerve FactorisationOperation.{u + 1} :=
      (operationTuples X).hom ≫ CartesianMonoidalCategory.fst _ _
    let c : ComposableArrows FactorisationOperation.{u + 1} 1 := o.app _ e
    obtain rfl : t = t₀ :=
      SSet.stdSimplex.objEquiv.injective (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)
    have hv : ∀ i : Fin 2, c.obj i = ((o.app _ (vertexOf e i) :
        ComposableArrows FactorisationOperation.{u + 1} 0).obj 0) := fun i =>
      (congrArg (fun q : ComposableArrows FactorisationOperation.{u + 1} 0 => q.obj 0)
        (NatTrans.naturality_apply o (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op e)).symm
    have c₀ : c.obj 0 = (((representationPoints.toOperation X W).app _
        (MappingSimplex.mk b f) : ComposableArrows FactorisationOperation.{u + 1} 0).obj 0) :=
      (hv 0).trans ((congrArg (fun s => (o.app _ s : ComposableArrows _ 0).obj 0) h₀).trans rfl)
    let w : ComposableArrows (operationIncidenceProperty X).FullSubcategory 0 :=
      (pullback.snd _ _ : (operationIncidence X).left ⟶ _).app _ z
    have e₁ : (operationIncidence X).hom ≫ (operationTuples X).hom = pullback.fst _ _ :=
      pullback.lift_fst _ _ _
    have c₁ : c.obj 1 = (w.obj 0).obj.1.1 :=
      ((hv 1).trans (congrArg (fun s => (o.app _ s : ComposableArrows _ 0).obj 0) h₁)).trans
        ((congrArg (fun q => (Prod.fst (q : (nerve FactorisationOperation.{u + 1} ⊗
          animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) : ComposableArrows _ 0).obj 0)
            (ConcreteCategory.congr_hom (NatTrans.congr_app e₁ _) z)).trans
          (congrArg (fun r : ComposableArrows (OperationWithAlgebra k) 0 => (r.obj 0).1)
            (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
              (f := reducedChains (k := k)) (g := nerveMap ((operationIncidenceProperty X).ι ⋙
                CategoryOfElements.π (operationPairFunctor X)))) _) z)))
    have f₀ : c.obj 0 ⟶ c.obj 1 := c.hom
    rw [c₁] at f₀
    have hh := f₀.post.hecke_of_meets f₀.map_root (w.obj 0).property.1
    exact Bool.false_ne_true (((congrArg (fun ρ => (FactorisationOperation.colour ρ).isHecke)
      c₀).trans hx).symm.trans hh)) t₀ m
  rw [show SSet.yonedaEquiv.symm (b.app _ t₀) = b from
    SSet.yonedaEquiv.symm_apply_apply b] at hempty
  exact hempty.elim w

/-- A restricted tuple is read through the labels of the part. -/
theorem map_apply {ρ ρ' : FactorisationOperation.{u + 1}} {R R' : CommAlgCat.{u} k}
    (f : (ρ, R) ⟶ (ρ', R')) (x : OperationTuple X (ρ, R))
    (i : (FactorisationOperation.colour ρ').Label) :
    ((operationTupleFunctor X).map f ⟨x⟩).down.1 i =
      (algSpec (CommRingCat.of k)).map f.2.op ≫ x.1 (f.1.post.label _ _ f.1.map_root i) :=
  rfl

/-- The spaces are left fibrations over the tuples. -/
theorem leftFibrations_representationPoints (W : Prestack k) :
    SSet.leftFibrations (representationPoints X W).hom := by
  have : SSet.Quasicategory (operationTuples X).left := by
    have := animatedAlgebras.quasicategory k
    have : SSet.Quasicategory (nerve FactorisationOperation.{u + 1} ⊗ animatedAlgebras k) :=
      { hornFilling' := fun _ _ σ₀ h0 hn => by
          obtain ⟨a, ha⟩ := SSet.Quasicategory.hornFilling h0 hn
            (σ₀ ≫ CartesianMonoidalCategory.fst _ _)
          obtain ⟨b, hb⟩ := SSet.Quasicategory.hornFilling h0 hn
            (σ₀ ≫ CartesianMonoidalCategory.snd _ _)
          exact ⟨CartesianMonoidalCategory.lift a b, CartesianMonoidalCategory.hom_ext _ _
            (by rw [Category.assoc, CartesianMonoidalCategory.lift_fst, ha])
            (by rw [Category.assoc, CartesianMonoidalCategory.lift_snd, hb])⟩ }
    have : SSet.InnerFibration (operationTuples X).hom := SSet.leftFibrations.innerFibration
      (leftFibrations_elementsOver (reducedChains (k := k)) (operationTupleFunctor X))
    exact SSet.quasicategory_of_innerFibration (operationTuples X).hom
  exact mappingFibration.leftFibrations_hom
    (MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.rlp) _ _ W.property)

/-! ## Vertices -/

/-- On `Spec k` two clusters, of Hecke or of base kind, have vertices over the zero ring alone. -/
theorem isEmpty_of_vertex_clusters (b : Bool)
    (s : (operationTuples (Over.mk (𝟙 (Spec (CommRingCat.of k))))).left _⦋0⦌)
    (h : (LanglandsTheory.IncidenceEdges.tupleElement s).1.1 =
      identityOperation { apart.{u} with isHecke := b }) :
    IsEmpty (testScheme (LanglandsTheory.IncidenceEdges.tupleElement s).1.2).left := by
  generalize LanglandsTheory.IncidenceEdges.tupleElement s = e at h
  obtain ⟨⟨ρ, R⟩, ⟨x⟩⟩ := e
  obtain rfl : ρ = _ := h
  refine ⟨fun t => x.2 (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one t PUnit.unit ?_⟩
  have e : x.1 (0 : Fin 2) = x.1 (1 : Fin 2) :=
    Over.OverMorphism.ext (((Category.comp_id _).symm.trans (Over.w _)).trans
      ((Category.comp_id _).symm.trans (Over.w _)).symm)
  simp [e]

/-- On `Spec k` two clusters have vertices over the zero ring alone. -/
theorem isEmpty_of_vertex_apart
    (s : (operationTuples (Over.mk (𝟙 (Spec (CommRingCat.of k))))).left _⦋0⦌)
    (h : (LanglandsTheory.IncidenceEdges.tupleElement s).1.1 = identityOperation apart.{u}) :
    IsEmpty (testScheme (LanglandsTheory.IncidenceEdges.tupleElement s).1.2).left :=
  isEmpty_of_vertex_clusters true s h

open LanglandsTheory.IncidenceEdges in
/-- The incidences over a vertex of the tuples are the points of `X` in the union of its graphs,
for an output of Hecke kind, and there are no others. -/
theorem incidence_vertex_iff (s : (operationTuples X).left _⦋0⦌)
    (y : testScheme (tupleElement s).1.2 ⟶ X) :
    (∃ z : (operationIncidence X).left _⦋0⦌, (operationIncidence X).hom.app _ z = s ∧
        (incidenceElement z).obj = ⟨(tupleElement s).1, ⟨((tupleElement s).2.down, y)⟩⟩) ↔
      (FactorisationOperation.colour (tupleElement s).1.1).isHecke = true ∧
        LiesInGraphs (fun i => ((tupleElement s).2.down.1 i).left) (𝟙 _) y.left := by
  refine ⟨fun ⟨z, _, e⟩ => ?_, fun h => ?_⟩
  · exact cast (congrArg (operationIncidenceProperty X) e) (incidenceElement z).property
  · obtain ⟨z, hz, hq⟩ := LanglandsTheory.MarkedDetermined.exists_incidence s
      ⟨⟨(tupleElement s).1, ⟨((tupleElement s).2.down, y)⟩⟩, h⟩ rfl
    exact ⟨z, hz, congrArg (fun q => q.obj) hq⟩

open LanglandsTheory.IncidenceEdges in
/-- `y` is the point of an incidence over the vertex `s` of the tuples. -/
def IsIncidenceAt (s : (operationTuples X).left _⦋0⦌)
    (y : testScheme (tupleElement s).1.2 ⟶ X) : Prop :=
  ∃ z : (operationIncidence X).left _⦋0⦌, (operationIncidence X).hom.app _ z = s ∧
    (incidenceElement z).obj = ⟨(tupleElement s).1, ⟨((tupleElement s).2.down, y)⟩⟩

/-- A value as a point of the line over an algebra. -/
def constantValue (R : CommAlgCat.{u} k) (c : k) : testScheme R ⟶ line k :=
  (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (Algebra.ofId k R)).op ≫ linePoint c

/-- At a point different values give different points of the line. -/
theorem constantValue_injective_at {R : CommAlgCat.{u} k} (t : (testScheme R).left) {b d : k}
    (h : (testScheme R).left.fromSpecResidueField t ≫ (constantValue R b).left =
      (testScheme R).left.fromSpecResidueField t ≫ (constantValue R d).left) : b = d := by
  obtain ⟨φ, hφ⟩ : ∃ φ : CommRingCat.of k ⟶ (testScheme R).left.residueField t,
      Spec.map φ = (testScheme R).left.fromSpecResidueField t ≫
        ((algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (Algebra.ofId k R)).op).left :=
    ⟨Spec.preimage _, Spec.map_preimage _⟩
  have e : Spec.map φ ≫ (linePoint b).left = Spec.map φ ≫ (linePoint d).left :=
    (congrArg (· ≫ (linePoint b).left) hφ).trans ((Category.assoc _ _ _).trans
      (h.trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (linePoint d).left) hφ).symm)))
  have e' : CommRingCat.ofHom (Polynomial.aeval b : Polynomial k →ₐ[k] k).toRingHom ≫ φ =
      CommRingCat.ofHom (Polynomial.aeval d : Polynomial k →ₐ[k] k).toRingHom ≫ φ :=
    Spec.map_injective ((Spec.map_comp _ _).trans (e.trans (Spec.map_comp _ _).symm))
  have hX := congrArg (fun ψ => ψ.hom (Polynomial.X : Polynomial k)) e'
  exact φ.hom.injective (by simpa using hX)

open LanglandsTheory.RepresentationObject LanglandsTheory.IncidenceEdges in
/-- Every tuple over the reduced ring of components of the animated algebra `k` is that of a vertex
of the tuples. -/
theorem exists_tupleElement_eq (ρ : FactorisationOperation.{u + 1})
    (x : OperationTuple X (ρ, groundResidue k)) :
    ∃ s : (operationTuples X).left _⦋0⦌, tupleElement s = ⟨(ρ, groundResidue k), ⟨x⟩⟩ :=
  let ⟨s, _, hs⟩ := exists_nerveElements_obj_eq (r := reducedChains (k := k))
    (F := operationTupleFunctor X) (σ := (ComposableArrows.mk₀ ρ, groundAlgebraVertex k))
    (e := ⟨(ρ, groundResidue k), ⟨x⟩⟩) (ComposableArrows.ext₀ rfl)
  ⟨s, hs⟩

open LanglandsTheory.IncidenceEdges in
/-- Rational points of the line, labelled by the output of an operation, are the tuple of a vertex
over this operation and a nonzero ring exactly when points in different clusters differ. -/
theorem exists_operationTuple_iff [CharZero k] (ρ : FactorisationOperation.{u + 1})
    (a : (FactorisationOperation.colour ρ).Label → k) :
    (∃ (s : (operationTuples (line k)).left _⦋0⦌) (R : CommAlgCat.{u} k)
        (x : OperationTuple (line k) (ρ, R)),
      tupleElement s = ⟨(ρ, R), ⟨x⟩⟩ ∧ Nontrivial R ∧ x.1 = fun i => constantValue R (a i)) ↔
      ∀ i j, ¬ (FactorisationOperation.colour ρ).cluster i j → a i ≠ a j := by
  refine ⟨fun ⟨_, R, x, _, _, hx⟩ i j hij e => ?_, fun h => ?_⟩
  · let t : (testScheme R).left := Classical.arbitrary (PrimeSpectrum R)
    have hi : x.1 i = constantValue R (a i) := congrFun hx i
    have hj : x.1 j = constantValue R (a j) := congrFun hx j
    exact x.2 i j hij t PUnit.unit (by simp [hi, hj, e])
  · obtain ⟨s, hs⟩ := exists_tupleElement_eq (line k) ρ
      ⟨fun i => constantValue _ (a i), fun i j hij t _ hh =>
        h i j hij (constantValue_injective_at t (by simpa using hh)).symm⟩
    exact ⟨s, _, _, hs, inferInstance, rfl⟩

open LanglandsTheory.IncidenceEdges in
/-- Rational points of the line, labelled by a colour, are the tuple of a vertex over a nonzero
ring exactly when points in different clusters differ.  So with one cluster all families occur,
those with repeated points too. -/
theorem exists_rationalTuple_iff [CharZero k] (c : FactorisationColour.{u + 1}) (a : c.Label → k) :
    (∃ (s : (operationTuples (line k)).left _⦋0⦌) (R : CommAlgCat.{u} k)
        (x : OperationTuple (line k) (identityOperation c, R)),
      tupleElement s = ⟨(identityOperation c, R), ⟨x⟩⟩ ∧ Nontrivial R ∧
        x.1 = fun i => constantValue R (a i)) ↔
      ∀ i j, ¬ c.cluster i j → a i ≠ a j :=
  exists_operationTuple_iff (identityOperation c) a

open LanglandsTheory.RepresentationObject LanglandsTheory.IncidenceEdges in
/-- Over a vertex with the points `0` and `1` in two clusters the incidences among the constant
points are these two alone. -/
theorem exists_incidence_apart [CharZero k] :
    ∃ s : (operationTuples (line k)).left _⦋0⦌,
      (tupleElement s).1.1 = identityOperation apart.{u} ∧
        ∀ c : k, IsIncidenceAt (line k) s (constantValue _ c) ↔ c = 0 ∨ c = 1 := by
  let R := groundResidue k
  let x : OperationTuple (line k) (identityOperation apart.{u}, R) :=
    ⟨fun i => constantValue R ((![0, 1] : Fin 2 → k) i), fun i j h t o hh =>
      ((apartTuple k).2 i j h).restrict
        ((algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (Algebra.ofId k R)).op).left t o hh⟩
  obtain ⟨s, he⟩ := exists_tupleElement_eq (line k) _ x
  refine ⟨s, congrArg (fun q => q.1.1) he, fun c =>
    (incidence_vertex_iff (line k) _ _).trans ?_⟩
  generalize tupleElement s = q at he
  subst he
  let t₀ : (testScheme R).left := Classical.arbitrary (PrimeSpectrum R)
  refine ⟨fun h => ?_, fun h => ⟨rfl, fun t => ?_⟩⟩
  · obtain ⟨i, hi⟩ := h.2 t₀
    have hc := constantValue_injective_at t₀ (b := c) (d := (![0, 1] : Fin 2 → k) i)
      (by simpa [x] using hi)
    exact (show ∀ j : Fin 2, c = (![0, 1] : Fin 2 → k) j → c = 0 ∨ c = 1 from
      fun j => Fin.cases Or.inl (fun l => by simpa [Fin.fin_one_eq_zero l] using Or.inr) j) i hc
  · obtain rfl | rfl := h
    · exact ⟨(0 : Fin 2), by simp [x, R]⟩
    · exact ⟨(1 : Fin 2), by simp [x, R]⟩

open CentralTwistFixtures in
/-- A reduced algebra lies in the reduced ring of components of its discrete animated algebra. -/
theorem toDiscreteReduction_injective (B : CommAlgCat.{u} k) [_root_.IsReduced B] :
    Function.Injective ((toDiscreteReduction k).app B).hom := by
  let e := (Functor.isoWhiskerRight (Functor.isoWhiskerRight (componentsLiftIso k)
    (AlgebraPresheaf.toAlgebra k) ≪≫ AlgebraPresheaf.toAlgebraPointsIso k).symm
      (CommAlgCat.nilradicalReduction k)).app B
  have h : Function.Injective ((CommAlgCat.toReduction k).app B).hom :=
    (RingHom.injective_iff_ker_eq_bot _).2 ((Ideal.Quotient.mkₐ_ker k _).trans
      (nilradical_eq_zero B))
  exact (ConcreteCategory.bijective_of_isIso e.hom).1.comp h

/-- Points with different values differ. -/
theorem valuePoint_injective {R : CommAlgCat.{u} k} :
    Function.Injective (valuePoint : R → (testScheme R ⟶ line k)) := fun a b h => by
  have e := congrArg (fun φ => φ.hom (Polynomial.X : Polynomial k))
    (Spec.map_injective (congrArg (fun f => f.left) h))
  exact (Polynomial.aeval_X a).symm.trans (e.trans (Polynomial.aeval_X b))

open LanglandsTheory.IncidenceEdges CentralTwistFixtures in
/-- Every tuple over the reduced ring of components of a discrete animated algebra is that of a
vertex of the tuples. -/
theorem exists_tupleElement_eq_discrete (B : CommAlgCat.{u} k) (ρ : FactorisationOperation.{u + 1})
    (x : OperationTuple X (ρ, (discreteReduction k).obj B)) :
    ∃ s : (operationTuples X).left _⦋0⦌,
      tupleElement s = ⟨(ρ, (discreteReduction k).obj B), ⟨x⟩⟩ := by
  have h : (animatedAlgebras.reducedPiZero k).app (op ⦋0⦌)
      ((animatedAlgebras.ofAlgebraFunctor k).app _ (ComposableArrows.mk₀ B)) =
        ComposableArrows.mk₀ ((discreteReduction k).obj B) :=
    (congrArg (fun φ => φ.app (op ⦋0⦌) (ComposableArrows.mk₀ B))
      (ofAlgebraFunctor_reducedPiZero k)).trans (nerveMap_app_mk₀ (discreteReduction k) _)
  obtain ⟨s, -, hs⟩ := exists_nerveElements_obj_eq (r := reducedChains (k := k))
    (F := operationTupleFunctor X) (σ := (ComposableArrows.mk₀ ρ,
      (animatedAlgebras.ofAlgebraFunctor k).app _ (ComposableArrows.mk₀ B)))
    (e := ⟨(ρ, (discreteReduction k).obj B), ⟨x⟩⟩)
    ((congrArg (fun z : ComposableArrows (CommAlgCat k) 0 => (ComposableArrows.mk₀ ρ).prod' z)
      h).trans (ComposableArrows.ext₀ rfl))
  exact ⟨s, hs⟩

/-- Over a ring with an idempotent besides `0` and `1` some point of the line is an incidence of the
tuple `(0, 1)` and none of its members. -/
theorem exists_incidence_of_idempotent {R : CommAlgCat.{u} k} {e : R} (he : IsIdempotentElem e)
    (h₀ : e ≠ 0) (h₁ : e ≠ 1) :
    ∃ x : OperationTuple (line k) (identityOperation (FactorisationColour.whole.{u + 1} 1 true), R),
      operationIncidenceProperty (line k) ⟨(_, R), ⟨(x, valuePoint e)⟩⟩ ∧
        ∀ i, valuePoint e ≠ x.1 i := by
  refine ⟨⟨fun i => valuePoint ((![0, 1] : Fin 2 → R) i), fun _ _ h => absurd trivial h⟩,
    ⟨rfl, liesInGraphs_valuePoint he⟩, fun i h => ?_⟩
  have key : ∀ j : Fin 2, e ≠ (![0, 1] : Fin 2 → R) j := by
    simpa [Fin.forall_fin_two] using ⟨h₀, h₁⟩
  exact key i (valuePoint_injective h)

open LanglandsTheory.IncidenceEdges CentralTwistFixtures in
/-- **The graphs are united.**  Some tuple of points of the line has an incidence that is none of
its members: one that is the point `0` on one part of the base and `1` on the other. -/
theorem exists_incidence_glued :
    ∃ (s : (operationTuples (line k)).left _⦋0⦌) (y : testScheme (tupleElement s).1.2 ⟶ line k),
      IsIncidenceAt (line k) s y ∧ ∀ i, y ≠ (tupleElement s).2.down.1 i := by
  let B := CommAlgCat.of k (k × k)
  have hφ := toDiscreteReduction_injective B
  have he : IsIdempotentElem ((0, 1) : k × k) := by simp [IsIdempotentElem]
  have h₀ : ((0, 1) : k × k) ≠ 0 := by simp
  have h₁ : ((0, 1) : k × k) ≠ 1 := by simp
  obtain ⟨x, hx, hx'⟩ := exists_incidence_of_idempotent
    (he.map ((toDiscreteReduction k).app B).hom) (fun h => h₀ (hφ (h.trans (map_zero _).symm)))
    fun h => h₁ (hφ (h.trans (map_one _).symm))
  obtain ⟨s, hs⟩ := exists_tupleElement_eq_discrete (line k) B _ x
  have key (q : (operationTupleFunctor (line k)).Elements) (hq : q = ⟨_, ⟨x⟩⟩) :
      ∃ y : testScheme q.1.2 ⟶ line k, ((FactorisationOperation.colour q.1.1).isHecke = true ∧
        LiesInGraphs (fun i => (q.2.down.1 i).left) (𝟙 _) y.left) ∧ ∀ i, y ≠ q.2.down.1 i := by
    subst hq
    exact ⟨_, hx, hx'⟩
  obtain ⟨y, hy, hy'⟩ := key _ hs
  exact ⟨s, y, (incidence_vertex_iff _ _ _).2 hy, hy'⟩

open LanglandsTheory.IncidenceEdges in
/-- A part of an operation with base output sees no incidence. -/
theorem not_incidence_base_part (s : (operationTuples X).left _⦋0⦌)
    {ρ : FactorisationOperation.{u + 1}} (f : ρ ⟶ (tupleElement s).1.1)
    (hρ : (FactorisationOperation.colour ρ).isHecke = false)
    (y : testScheme (tupleElement s).1.2 ⟶ X) : ¬ IsIncidenceAt X s y := fun h =>
  Bool.false_ne_true (hρ.symm.trans
    (f.post.hecke_of_meets f.map_root ((incidence_vertex_iff X s y).1 h).1))

open LanglandsTheory.IncidenceEdges in
/-- For separated `X` the incidences over a vertex with Hecke output are the points of the formal
completion along the graphs of its tuple. -/
theorem incidenceAt_iff_formalNeighbourhood [IsSeparated X.hom]
    (s : (operationTuples X).left _⦋0⦌)
    (hs : (FactorisationOperation.colour (tupleElement s).1.1).isHecke = true)
    [IsReduced (testScheme (tupleElement s).1.2).left]
    (y : testScheme (tupleElement s).1.2 ⟶ X) :
    IsIncidenceAt X s y ↔ ∃ m : ℕ, graphsIdeal (tupleElement s).2.down.1 ^ (m + 1) ≤
      (pullback.lift y.left (𝟙 _) ((Over.w y).trans (Category.id_comp _).symm) :
        (testScheme (tupleElement s).1.2).left ⟶
          pullback X.hom (testScheme (tupleElement s).1.2).hom).ker :=
  (incidence_vertex_iff X s y).trans (Iff.trans ⟨And.right, And.intro hs⟩
    (LanglandsTheory.GraphUnion.liesInGraphs_iff_exists_pow_le_ker (tupleElement s).2.down.1 y))

/-! ## The Ran space and the formal neighbourhood -/

/-- Two tuples come from one tuple along diagonals exactly when they have the same points. -/
theorem diagonals_iff_samePoints {n n' : ℕ} (R : CommAlgCat.{u} k)
    (y : OperationTuple X (LanglandsTheory.RanTuples.wholeOperation.{u} n, R))
    (y' : OperationTuple X (LanglandsTheory.RanTuples.wholeOperation.{u} n', R)) :
    (∃ (m : ℕ) (z : Fin (m + 1) → (testScheme R ⟶ X)) (φ : Fin (n + 1) → Fin (m + 1))
        (φ' : Fin (n' + 1) → Fin (m + 1)) (hφ : Function.Surjective φ)
        (hφ' : Function.Surjective φ'),
      OperationTuple.map X ((LanglandsTheory.RanTuples.diagonalPart φ hφ, 𝟙 R) :
          ((LanglandsTheory.RanTuples.diagonalOperation φ hφ, R) : OperationWithAlgebra k) ⟶
            (LanglandsTheory.RanTuples.wholeOperation n, R))
          ((LanglandsTheory.RanTuples.diagonalTupleEquiv X φ hφ R).symm z) = y ∧
      OperationTuple.map X ((LanglandsTheory.RanTuples.diagonalPart φ' hφ', 𝟙 R) :
          ((LanglandsTheory.RanTuples.diagonalOperation φ' hφ', R) : OperationWithAlgebra k) ⟶
            (LanglandsTheory.RanTuples.wholeOperation n', R))
          ((LanglandsTheory.RanTuples.diagonalTupleEquiv X φ' hφ' R).symm z) = y') ↔
      Set.range y.1 = Set.range y'.1 :=
  LanglandsTheory.RanTuples.exists_diagonals_iff_range_eq X R y y'

/-- Every non-empty finite set of points of `X` is that of a tuple, with distinct points. -/
theorem exists_tuple_points {R : CommAlgCat.{u} k} {s : Set (testScheme R ⟶ X)}
    (hs : s.Finite) (hne : s.Nonempty) :
    ∃ (n : ℕ) (y : OperationTuple X (LanglandsTheory.RanTuples.wholeOperation.{u} n, R)),
      Set.range y.1 = s ∧ Function.Injective y.1 :=
  LanglandsTheory.RanTuples.exists_wholeTuple_range_eq X hs hne

/-- A diagonal moves no incidence: the neighbourhood is that of the set of points. -/
theorem incidence_diagonal_iff {n m : ℕ} (φ : Fin (n + 1) → Fin (m + 1))
    (hφ : Function.Surjective φ) (R : CommAlgCat.{u} k)
    (y : OperationTuple X (LanglandsTheory.RanTuples.diagonalOperation.{u} φ hφ, R))
    (z : testScheme R ⟶ X) :
    operationIncidenceProperty X ⟨(LanglandsTheory.RanTuples.wholeOperation n, R),
      ⟨(OperationTuple.map X ((LanglandsTheory.RanTuples.diagonalPart φ hφ, 𝟙 R) :
        ((LanglandsTheory.RanTuples.diagonalOperation φ hφ, R) : OperationWithAlgebra k) ⟶
          (LanglandsTheory.RanTuples.wholeOperation n, R)) y, z)⟩⟩ ↔
    operationIncidenceProperty X ⟨(LanglandsTheory.RanTuples.diagonalOperation φ hφ, R),
      ⟨(y, z)⟩⟩ :=
  LanglandsTheory.RanTuples.operationIncidence_diagonalPart_iff X φ hφ R y z

/-- Over a reduced ring an incidence is a point of the formal completion along the graphs. -/
theorem incidence_iff_formalNeighbourhood [IsSeparated X.hom] (n : ℕ) (R : CommAlgCat.{u} k)
    [IsReduced (testScheme R).left] (x : Fin (n + 1) → (testScheme R ⟶ X))
    (y : testScheme R ⟶ X) :
    operationIncidenceProperty X
      ⟨(identityOperation (FactorisationColour.whole n true), R),
        ⟨(⟨x, isClusterDisjoint_whole X n true x⟩, y)⟩⟩ ↔
      ∃ m : ℕ, graphsIdeal x ^ (m + 1) ≤
        (pullback.lift y.left (𝟙 _) ((Over.w y).trans (Category.id_comp _).symm) :
          (testScheme R).left ⟶ pullback X.hom (testScheme R).hom).ker :=
  Iff.trans ⟨And.right, And.intro rfl⟩
    (LanglandsTheory.GraphUnion.liesInGraphs_iff_exists_pow_le_ker x y)

open LanglandsTheory.RepresentationObject in
/-- The points over a rational tuple with algebra `k`, for `W` the de Rham line. -/
def FibreOver {n : ℕ} [CharZero k] (a : Fin (n + 1) → k) : Type (u + 1) :=
  {p : SSet.stdSimplex.obj ⦋0⦌ ⟶ wholePartPoints (line k) (schemeDeRham (line k)) n //
    p ≫ pullback.fst _ _ = SSet.yonedaEquiv.symm (ComposableArrows.mk₀ (wholePart n)) ∧
    p ≫ wholePartPoints.algebra (line k) (schemeDeRham (line k)) n =
      SSet.yonedaEquiv.symm (algebraVertex (groundSemifree k)) ∧
    p ≫ wholePartPoints.point (line k) (schemeDeRham (line k)) n ≫
      (representationPoints (line k) (schemeDeRham (line k))).hom = rationalTupleVertex a}

/-- The values at the marked points of a point over the tuple. -/
def fibreValues {n : ℕ} [CharZero k] {a : Fin (n + 1) → k} (p : FibreOver a) (i : Fin (n + 1)) :
    (schemeDeRham (line k)).points _⦋0⦌ :=
  (markedValue (line k) (schemeDeRham (line k)) n i).app _ (SSet.yonedaEquiv p.1)

open LanglandsTheory.RepresentationObject in
/-- Over distinct rational points `(a₀, …, aₙ)` of the line the bundles at the points identify the
fibre with the product of one copy of `W(k)` for each point, here for `W` the de Rham line: they
are jointly injective. -/
theorem fibre_distinct_points [CharZero k] {n : ℕ} (a : Fin (n + 1) → k)
    (ha : Function.Injective a) : Function.Injective (fibreValues (a := a)) := fun p p' h =>
  (bijective_markedValue a ha).1 (funext fun i => Subtype.ext (congrFun h i))

open LanglandsTheory.RepresentationObject in
/-- And every family of points of `W(k)` occurs. -/
theorem fibre_distinct_points_surjective [CharZero k] {n : ℕ} (a : Fin (n + 1) → k)
    (ha : Function.Injective a) (b : Fin (n + 1) → {P : (schemeDeRham (line k)).points _⦋0⦌ //
      (schemeDeRham (line k)).proj.app _ P = groundAlgebraVertex k}) :
    ∃ p : FibreOver a, fibreValues p = fun i => (b i).1 := by
  obtain ⟨p, hp⟩ := (bijective_markedValue a ha).2 b
  exact ⟨p, funext fun i => congrArg Subtype.val (congrFun hp i)⟩

open LanglandsTheory.RepresentationObject in
/-- Over coincident points the neighbourhood is that of one point: the fibre over `(c, …, c)` is
one copy of `W(k)`, at whichever of the labels it is read. -/
theorem fibre_coincident_points [CharZero k] {n : ℕ} (c : k) :
    (∀ (p : FibreOver fun _ : Fin (n + 1) => c) (i : Fin (n + 1)),
        fibreValues p i = fibreValues p 0) ∧
      (Function.Injective fun p : FibreOver fun _ : Fin (n + 1) => c => fibreValues p 0) ∧
      ∀ b : k, ∃ p : FibreOver fun _ : Fin (n + 1) => c, fibreValues p 0 = deRhamPoint b := by
  have key : ∀ (p : FibreOver fun _ : Fin (n + 1) => c) (i : Fin (n + 1)),
      fibreValues p i = fibreValues p 0 := fun ⟨q, h₁, _, h₃⟩ i => by
    refine (SSet.yonedaEquiv_comp _ _).symm.trans
      (Eq.trans (congrArg SSet.yonedaEquiv ?_) (SSet.yonedaEquiv_comp _ _))
    refine markedValue_congr q i 0 (SSet.yonedaEquiv.injective (incidence_ext_point ?_ ?_))
    · refine (SSet.yonedaEquiv_comp _ _).symm.trans (Eq.trans ?_ (SSet.yonedaEquiv_comp _ _))
      exact congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).trans ((congrArg (q ≫ ·)
        ((pointMark_hom (line k) _ n i).trans (pointMark_hom (line k) _ n 0).symm)).trans
          (Category.assoc _ _ _).symm))
    · refine (SSet.yonedaEquiv_comp _ _).symm.trans (Eq.trans ?_ (SSet.yonedaEquiv_comp _ _))
      exact (congrArg SSet.yonedaEquiv (Category.assoc _ _ _)).trans
        ((markedPoint_eq _ q h₁ h₃ i).trans ((markedPoint_eq _ q h₁ h₃ 0).symm.trans
          (congrArg SSet.yonedaEquiv (Category.assoc _ _ _).symm)))
  refine ⟨key, fun p p' h => Subtype.ext (fibre_ext _ p.1 p'.1 p.2.1 p'.2.1
    (p.2.2.1.trans p'.2.2.1.symm) p.2.2.2 p'.2.2.2
      fun i => (key p i).trans (h.trans (key p' i).symm)), fun b => ?_⟩
  obtain ⟨g, hg⟩ := exists_markedValue_eq (fun _ : Fin (0 + 1) => c) (fun _ => b)
    fun i j _ => Subsingleton.elim (α := Fin 1) i j
  refine ⟨⟨rationalVertex g _, pullback.lift_fst _ _ _,
    (pullback.lift_snd_assoc _ _ _ _).trans (pullback.lift_snd _ _ _), rationalVertex_hom g _⟩, ?_⟩
  exact (markedValue_rationalVertex g _ 0).trans
    ((markedValue_rationalVertex g (fun _ : Fin (0 + 1) => c) 0).symm.trans (hg 0))

/-! ## Over the identity operation of a whole colour -/

/-- Over the identity operation the incidences are those over the power of `X`. -/
theorem incidence_whole_iff (n : ℕ) (R : CommAlgCat.{u} k)
    (x : Fin (n + 1) → (testScheme R ⟶ X)) (y : testScheme R ⟶ X) :
    operationIncidenceProperty X
      ⟨(identityOperation (FactorisationColour.whole n true), R),
        ⟨(⟨x, isClusterDisjoint_whole X n true x⟩, y)⟩⟩ ↔
      LiesInGraphs (fun i : ULift.{u} (Fin (n + 1)) => (x i.down).left) (𝟙 _) y.left :=
  ⟨fun h t => let ⟨i, hi⟩ := h.2 t; ⟨⟨i⟩, hi⟩,
    fun h => ⟨rfl, fun t => let ⟨i, hi⟩ := h t; ⟨i.down, hi⟩⟩⟩

/-- A map over a base that a homotopy over the base joins to the identity. -/
def IsHomotopicToId {S : SSet.{u + 1}} {P : Over S} (φ : P ⟶ P) : Prop :=
  ∃ h : Over.mk (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u + 1}) P.left ≫ P.hom) ⟶ P,
    CartesianMonoidalCategory.lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
      h.left = φ.left ∧
    CartesianMonoidalCategory.lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫
      h.left = 𝟙 _

open LanglandsTheory.RanTuples in
/-- Over the power with labels `I`, that is over the identity operation of one cluster, the spaces
are `W_{X^I}` up to homotopy over `(X^I)_dR`: the restriction has a section whose composite with
it is homotopic to the identity. -/
theorem spread_equivalence (W : Prestack k) (n : ℕ) :
    ∃ (f : (Over.pullback (powerSection X n)).obj (representationPoints X W) ⟶
        mappingFibration (incidenceDeRham X (Labels n)) (targetOverTuples X W (Labels n)))
      (g : mappingFibration (incidenceDeRham X (Labels n)) (targetOverTuples X W (Labels n)) ⟶
        (Over.pullback (powerSection X n)).obj (representationPoints X W)),
      g ≫ f = 𝟙 _ ∧ IsHomotopicToId (f ≫ g) :=
  ⟨spreadRestriction X W n, spreadExtension X W n, spreadExtension_restriction X W n,
    spreadHomotopy X W n, spreadHomotopy_start X W n, spreadHomotopy_end X W n⟩

section RanCondition

open LanglandsTheory.RanTuples

variable (W : Prestack k) {n m l : ℕ} (φ : Fin (n + 1) → Fin (m + 1))
  (hφ : Function.Surjective φ) (f : diagonalOperation.{u} φ hφ ⟶ wholeOperation l)

/-- The spaces over the edges from `x` to `x ∘ ψ`. -/
def overEdges : Over (tuplesDeRham X (Labels m)).points :=
  (Over.map (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u + 1}) _)).obj
    ((Over.pullback (pathTuples X φ hφ f)).obj (representationPoints X W))

/-- The starts of the edges. -/
def startLeg : pullback (representationPoints X W).hom (diagonalSection X φ hφ) ⟶
    (overEdges X W φ hφ f).left :=
  pullback.lift (pullback.fst _ _)
    (pullback.snd _ _ ≫ factorSection (SSet.stdSimplex.obj₀Equiv.symm 0))
    (by rw [Category.assoc, pathTuples_start]; exact pullback.condition)

/-- The ends of the edges. -/
def endLeg : pullback (representationPoints X W).hom
    (Prestack.Hom.points (tuplesDiagonal X (partLabels φ hφ f)) ≫ powerSection X l) ⟶
    (overEdges X W φ hφ f).left :=
  pullback.lift (pullback.fst _ _)
    (pullback.snd _ _ ≫ factorSection (SSet.stdSimplex.obj₀Equiv.symm 1))
    (by rw [Category.assoc, pathTuples_end]; exact pullback.condition)

/-- The ends as points over the power with labels `I`. -/
def endPoint : pullback (representationPoints X W).hom
    (Prestack.Hom.points (tuplesDiagonal X (partLabels φ hφ f)) ≫ powerSection X l) ⟶
    ((Over.pullback (powerSection X l)).obj (representationPoints X W)).left :=
  pullback.lift (pullback.fst _ _)
    (pullback.snd _ _ ≫ Prestack.Hom.points (tuplesDiagonal X (partLabels φ hφ f)))
    (by rw [Category.assoc]; exact pullback.condition)

variable (hψ : Function.Surjective (FactorisationOperation.labelMap f))

/-- The restriction to `W_{X^J}` at the starts. -/
def atStart : pullback (representationPoints X W).hom (diagonalSection X φ hφ) ⟶
    (mappingFibration (incidenceDeRham X (Labels m)) (powerTarget X W m)).left :=
  (mappingFibration.comap _ (incidenceAt X φ hφ f hψ 0 (pathTuples_start X φ hφ f)) _ ≫
    mappingFibration.postcomp _ (targetAt X W (diagonalSection_toAlgebras X φ hφ))).left

include hψ in
/-- Ran's condition: along a surjection `ψ : I → J` of labels one family of restrictions over the
edges from `x` to `x ∘ ψ` is at the starts the restriction to `W_{X^J}`, and at the ends, followed
by the diagonal `W_{X^J} ⟶ W_{X^I}`, the restriction to `W_{X^I}`. -/
theorem spread_ranCondition :
    ∃ r : overEdges X W φ hφ f ⟶
        mappingFibration (incidenceDeRham X (Labels m)) (powerTarget X W m),
      startLeg X W φ hφ f ≫ r.left = atStart X W φ hφ f hψ ∧
      endLeg X W φ hφ f ≫ r.left ≫
          Prestack.Hom.points (spreadDiagonal X W (partLabels φ hφ f)) =
        endPoint X W φ hφ f ≫ (spreadRestriction X W l).left :=
  ⟨pathRestriction X φ hφ f hψ W, pathRestriction_start X φ hφ f hψ W,
    pathRestriction_end X φ hφ f hψ W⟩

end RanCondition

/-! ## Over every operation -/

section Operations

open FurtherNotions

variable (ρ : FactorisationOperation.{u + 1})

/-- The tuples over one operation. -/
def tuplesOver : Prestack k :=
  ⟨(Over.pullback (atOperation ρ)).obj (operationTuples X),
    MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.rlp) _ _
      (leftFibrations_elementsOver reducedChains (operationTupleFunctor X))⟩

/-- They are tuples over the operations. -/
def tuplesOver.toTuples : (tuplesOver X ρ).points ⟶ (operationTuples X).left :=
  pullback.fst _ _

/-- **Over every operation,** with one input or several, the spaces are up to homotopy the maps to
`W` from the incidences over the tuples of this operation. -/
theorem representationPoints_operation (W : Prestack k) :
    ∃ (f : (Over.pullback (tuplesOver.toTuples X ρ)).obj (representationPoints X W) ⟶
        mappingFibration ((Over.pullback (tuplesOver.toTuples X ρ)).obj (operationIncidence X))
          ((Over.pullback (tuplesOver X ρ).proj).obj W.obj))
      (g : mappingFibration ((Over.pullback (tuplesOver.toTuples X ρ)).obj (operationIncidence X))
          ((Over.pullback (tuplesOver X ρ).proj).obj W.obj) ⟶
        (Over.pullback (tuplesOver.toTuples X ρ)).obj (representationPoints X W)),
      g ≫ f = 𝟙 _ ∧ IsHomotopicToId (f ≫ g) :=
  let T : TuplesAt X ρ := {
    tuples := tuplesOver X ρ
    incidence := (Over.pullback (tuplesOver.toTuples X ρ)).obj (operationIncidence X)
    toTuples := tuplesOver.toTuples X ρ
    toIncidence := pullback.fst _ _
    isPullback_toTuples := IsPullback.of_hasPullback _ _
    isPullback_toIncidence := IsPullback.of_hasPullback _ _ }
  ⟨T.restriction W, T.extension W, T.extension_restriction W, T.homotopy W, T.homotopy_start W,
    T.homotopy_end W⟩

end Operations

/-! ## The prestack over the Ran space -/

section RanSpace

open FurtherNotions LanglandsSpectral LanglandsTheory.RanTuples

variable {m : ℕ} (I : ClusterSet.{u} m)

/-- Over the identity operation of a Hecke colour the tuples are the locus of the power `(X^I)_dR`
where points in different clusters have disjoint graphs. -/
theorem isPullback_operationTuples :
    IsPullback (clusterTuplesAt I X).toTuples (clusterTuples X I).proj (operationTuples X).hom
      (atOperation I.identity) :=
  (clusterTuplesAt I X).isPullback_toTuples

/-- The set of points of a tuple, as a point of the Ran space. -/
abbrev tuplePoints : (clusterTuplesAt I X).tuples ⟶ Prestack.ranSpace X :=
  clusterTuples.toTuples X I ≫ tupleRange X (Labels I.last)

theorem toRan_eq : (clusterOverRan I X).toRan = tuplePoints X I :=
  clusterTuples.toDisjoint_union X I

/-- Every point of the Ran space is the set of points of a tuple with one cluster. -/
theorem exists_tuplePoints_eq (P : (Prestack.ranSpace X).points _⦋0⦌) :
    ∃ (I : ClusterSet.{u} 0) (s : (operationTuples X).left _⦋0⦌)
      (x : (clusterTuplesAt I X).tuples.points _⦋0⦌), (clusterTuplesAt I X).toTuples.app _ x = s ∧
        (Prestack.Hom.points (tuplePoints X I)).app _ x = P := by
  obtain ⟨⟨c, A⟩, h⟩ := P
  change ComposableArrows (finiteSubsets (Prestack.algebraPoints X)).Elements 0 at c
  let e : (finiteSubsets (Prestack.algebraPoints X)).Elements := c.obj 0
  obtain ⟨n, y, hy, -⟩ := exists_tuple_points X e.2.2.1 e.2.2.2
  let I : ClusterSet.{u} 0 := ⟨n, fun _ => 0, fun i => ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩⟩
  let x : (disjointMarks X I).toFunctor.Elements :=
    ⟨e.1, ⟨fun i => y.1 i.down, fun _ _ h => absurd rfl h⟩⟩
  refine ⟨I, _, ⟨(ComposableArrows.mk₀ x, A), ?_⟩, rfl, ?_⟩
  · refine Eq.trans ?_ h
    exact ComposableArrows.ext₀ rfl
  · rw [← toRan_eq]
    refine Subtype.ext (Prod.ext
      (ComposableArrows.ext₀ (Sigma.ext rfl (heq_of_eq (Subtype.ext ?_)))) rfl)
    refine Eq.trans (Set.ext fun y => ⟨fun h => ?_, ?_⟩) hy
    · obtain ⟨c, i, -, rfl⟩ := Set.mem_iUnion.1 h
      exact ⟨i.down, rfl⟩
    · rintro ⟨i, rfl⟩
      exact Set.mem_iUnion.2 ⟨⟨0⟩, ⟨i⟩, rfl, rfl⟩

/-- Over these tuples the incidences are those over the Ran space, pulled back along the map that
takes a tuple to its set of points. -/
theorem exists_iso_ranIncidence :
    Nonempty ((Over.pullback (clusterTuplesAt I X).toTuples).obj (operationIncidence X) ≅
      (Over.pullback (Prestack.Hom.points (tuplePoints X I))).obj (ranIncidence X)) := by
  generalize ht : tuplePoints X I = t
  obtain rfl : (clusterOverRan I X).toRan = t := (toRan_eq X I).trans ht
  exact ⟨Over.isoMk ((clusterTuplesAt I X).isPullback_toIncidence.isoPullback.symm ≪≫
      (isPullback_clusterIncidenceRan I X).isoPullback) ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (IsPullback.isoPullback_hom_snd _)).trans
          (IsPullback.isoPullback_inv_snd _)))⟩

/-- **The source's prestack over the Ran space.**  Over the identity operation of a Hecke colour the
spaces are, up to homotopy over the tuples, the prestack `W_Ran(X)` of finite sets `x` of points
with a map from `(D_x)_dR ×_{S_dR} S` to `W`, pulled back along the map that takes a tuple to its
set of points. -/
theorem representationPoints_ranSpace (W : Prestack k) :
    ∃ (f : (Over.pullback (clusterTuplesAt I X).toTuples).obj (representationPoints X W) ⟶
        (Over.pullback (Prestack.Hom.points (tuplePoints X I))).obj
          (mappingFibration (ranIncidence X)
            ((Over.pullback (Prestack.ranSpace X).proj).obj W.obj)))
      (g : (Over.pullback (Prestack.Hom.points (tuplePoints X I))).obj
          (mappingFibration (ranIncidence X)
            ((Over.pullback (Prestack.ranSpace X).proj).obj W.obj)) ⟶
        (Over.pullback (clusterTuplesAt I X).toTuples).obj (representationPoints X W)),
      g ≫ f = 𝟙 _ ∧ IsHomotopicToId (f ≫ g) := by
  generalize ht : tuplePoints X I = t
  obtain rfl : (clusterOverRan I X).toRan = t := (toRan_eq X I).trans ht
  let T := clusterTuplesAt I X
  let e : mappingFibration T.incidence (T.target W) ≅
      (Over.pullback (Prestack.Hom.points (clusterOverRan I X).toRan)).obj
        (mappingFibration (ranIncidence X)
          ((Over.pullback (Prestack.ranSpace X).proj).obj W.obj)) :=
    Over.isoMk ((clusterOverRan I X).isPullback_toRanSpread W).isoPullback
      (IsPullback.isoPullback_hom_snd _)
  refine ⟨T.restriction W ≫ e.hom, e.inv ≫ T.extension W, ?_, T.homotopy W, ?_, T.homotopy_end W⟩
  · rw [Category.assoc, ← Category.assoc (T.extension W), T.extension_restriction,
      Category.id_comp, e.inv_hom_id]
  · rw [Category.assoc, e.hom_inv_id_assoc]
    exact T.homotopy_start W

end RanSpace

/-- The trivial action twists nothing. -/
theorem representationTwist_fst (W V : Prestack k) (τ : schemeDeRham X ⟶ V) :
    representationTwist X (W := W) (Over.homMk (pullback.fst W.proj V.proj) rfl) τ = 𝟙 _ :=
  CentralTwistSanity.localSystemTwist_fst X _ _ _ _ τ

/-- A simplex of the spaces: a tuple with a map on its neighbourhood. -/
abbrev SpaceSimplex (W : Prestack k) (n : SimplexCategoryᵒᵖ) : Type (u + 1) :=
  MappingSimplex (operationIncidence X)
    ((Over.pullback (operationTuples.toAlgebras X)).obj W.obj) n

/-- The value in `W` of a point of the spaces at a point of its neighbourhood. -/
def bundleValue {W : Prestack k} {n : SimplexCategoryᵒᵖ} (x : SpaceSimplex X W n)
    (z : SSet.stdSimplex.obj n.unop ⟶ (operationIncidence X).left)
    (hz : z ≫ (operationIncidence X).hom = x.base) : W.points.obj n :=
  (pullback.fst W.proj (operationTuples.toAlgebras X)).app n
    (mappingFibration.evalSimplex x z hz)

/-- A value of `W` acted on by one of `V`. -/
def actedValue {W V : Prestack k} (m : Over.mk (pullback.fst W.proj V.proj ≫ W.proj) ⟶ W.obj)
    {n : SimplexCategoryᵒᵖ} (w : W.points.obj n) (v : SSet.stdSimplex.obj n.unop ⟶ V.points)
    (h : SSet.yonedaEquiv.symm w ≫ W.proj = v ≫ V.proj) : W.points.obj n :=
  m.left.app n (SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm w) v h))

/-- A twisted bundle has at each point of its neighbourhood its own value there, acted on once by
the value of the local system at the point of the curve. -/
theorem representationTwist_value {W V : Prestack k}
    (m : Over.mk (pullback.fst W.proj V.proj ≫ W.proj) ⟶ W.obj) (τ : schemeDeRham X ⟶ V)
    {n : SimplexCategoryᵒᵖ} (x : SpaceSimplex X W n)
    (z : SSet.stdSimplex.obj n.unop ⟶ (operationIncidence X).left)
    (hz : z ≫ (operationIncidence X).hom = x.base) :
    ∃ h, bundleValue X ((representationTwist X m τ).left.app n x) z hz =
      actedValue m (bundleValue X x z hz)
        (z ≫ operationIncidencePoint X ≫ Prestack.Hom.points τ) h :=
  LanglandsTheory.evalSimplex_representationTwist X m τ x z hz

/-- That point of the curve is the further point of the incidence, so it varies with it. -/
theorem incidencePoint_vertex (z : (operationIncidence X).left _⦋0⦌) :
    (((operationIncidencePoint X).app _ z).1.1.obj 0).2 =
      (((pullback.snd _ _ :
        (operationIncidence X).left ⟶ nerve (operationIncidenceProperty X).FullSubcategory).app _
          z :
          ComposableArrows (operationIncidenceProperty X).FullSubcategory 0).obj 0).obj.2.down.2 :=
  rfl

/-- Acting by the value of the local system: `(w, t) ↦ m (w, τ t)`. -/
def actionAt {W V : Prestack k} (m : Over.mk (pullback.fst W.proj V.proj ≫ W.proj) ⟶ W.obj)
    (τ : schemeDeRham X ⟶ V) : pullback W.proj (schemeDeRham X).proj ⟶ W.points :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ Prestack.Hom.points τ)
    (by rw [Category.assoc, Prestack.Hom.points_proj, pullback.condition]) ≫ m.left

/-- Acting by the value keeps the algebra. -/
theorem actionAt_proj {W V : Prestack k}
    (m : Over.mk (pullback.fst W.proj V.proj ≫ W.proj) ⟶ W.obj) (τ : schemeDeRham X ⟶ V) :
    actionAt X m τ ≫ W.proj = pullback.fst _ _ ≫ W.proj :=
  LanglandsTheory.actAt_proj m τ

/-- A local system that acts as nothing twists nothing, and twists compose as the actions of their
values do, as for a group acting on the target. -/
theorem representationTwist_laws {W V : Prestack k}
    (m : Over.mk (pullback.fst W.proj V.proj ≫ W.proj) ⟶ W.obj) (τ τ' τ'' : schemeDeRham X ⟶ V) :
    (actionAt X m τ = pullback.fst _ _ → representationTwist X m τ = 𝟙 _) ∧
      (pullback.lift (actionAt X m τ) (pullback.snd _ _)
          ((actionAt_proj X m τ).trans pullback.condition) ≫ actionAt X m τ' = actionAt X m τ'' →
        representationTwist X m τ ≫ representationTwist X m τ' = representationTwist X m τ'') :=
  ⟨LanglandsTheory.representationTwist_eq_id X m τ,
    LanglandsTheory.representationTwist_comp X m τ τ' τ''⟩

open CentralTwistFixtures in
/-- The group element along an edge of the classifying prestack, with its algebra. -/
def automorphismOf {H : Type u} [CommRing H] [HopfAlgebra k H]
    (w : (reducedClassifying k H).points _⦋1⦌) :
    Σ R : CommAlgCat.{u} k, HopfAlgebra.Points k H R :=
  let c : ComposableArrows (ActedFunctor.QuotientPoint
      (ActedFunctor.point (affineGroupFunctor k H))) 1 := w.1.1
  ⟨(c.obj 1).base, (c.map' 0 1).elem⟩

open CentralTwistFixtures LanglandsTheory.TwistAutomorphism in
theorem automorphismOf_eq {H : Type u} [CommRing H] [HopfAlgebra k H]
    (w : (reducedClassifying k H).points _⦋1⦌) :
    automorphismOf w = edgeElement (SSet.yonedaEquiv.symm w) := by
  have e := SSet.yonedaEquiv_comp (SSet.yonedaEquiv.symm w)
    (Subfunctor.ι _ ≫ CartesianMonoidalCategory.fst _ _)
  rw [Equiv.apply_symm_apply] at e
  exact congrArg chainElement e.symm

open CentralTwistFixtures in
/-- **The multiplicative group is its own centre, and twists by multiplication**: for the map that
is multiplication by the centre on trivial torsors, a twisted edge of bundles has at each point of
its neighbourhood the automorphism of the edge there times that of the local system. -/
theorem exists_twist_centre_multiplicative (X : Over (Spec (CommRingCat.of ℚ))) :
    ∃ (hi : IsCentreInclusion (BialgHom.id ℚ (AddMonoidAlgebra ℚ ℤ))) (m : _),
      classifyingPair (toReducedClassifying ℚ (AddMonoidAlgebra ℚ ℤ))
          (toReducedClassifying ℚ (AddMonoidAlgebra ℚ ℤ)) ≫ m.left =
        (ClassicalPrestack.animatedPointsMap (classifyingMap (centreMultiplication hi))).left ≫
          (toReducedClassifying ℚ (AddMonoidAlgebra ℚ ℤ)).left ∧
      ∀ (τ : schemeDeRham X ⟶ reducedClassifying ℚ (AddMonoidAlgebra ℚ ℤ))
        (x : SpaceSimplex X (reducedClassifying ℚ (AddMonoidAlgebra ℚ ℤ)) (op ⦋1⦌))
        (z : (Δ[1] : SSet.{1}) ⟶ (operationIncidence X).left)
        (hz : z ≫ (operationIncidence X).hom = x.base),
        ∃ (R : CommAlgCat.{0} ℚ) (g h : HopfAlgebra.Points ℚ (AddMonoidAlgebra ℚ ℤ) R),
          automorphismOf (bundleValue X x z hz) = ⟨R, g⟩ ∧
          automorphismOf (SSet.yonedaEquiv
            (z ≫ operationIncidencePoint X ≫ Prestack.Hom.points τ)) = ⟨R, h⟩ ∧
          automorphismOf (bundleValue X ((representationTwist X m τ).left.app _ x) z hz) =
            ⟨R, g * h⟩ := by
  refine ⟨CentralTwistSanity.isCentreInclusion_id, _,
    LanglandsTheory.CentralProduct.classifyingPair_productAction _, fun τ x z hz => ?_⟩
  simp only [automorphismOf_eq, Equiv.symm_apply_apply]
  exact LanglandsTheory.TwistPoints.exists_edgeElement_twist _ τ x z hz

open CentralTwistFixtures in
/-- The classifying stack of the multiplicative group, over reduced algebras. -/
abbrev multiplicativeStack : Prestack ℚ :=
  reducedClassifying ℚ (AddMonoidAlgebra ℚ ℤ)

open CentralTwistFixtures in
/-- On trivial torsors the map is multiplication by the centre. -/
def IsMultiplication (m : Over.mk (pullback.fst multiplicativeStack.proj multiplicativeStack.proj ≫
    multiplicativeStack.proj) ⟶ multiplicativeStack.obj) : Prop :=
  ∃ hi : IsCentreInclusion (BialgHom.id ℚ (AddMonoidAlgebra ℚ ℤ)),
    classifyingPair (toReducedClassifying ℚ (AddMonoidAlgebra ℚ ℤ))
        (toReducedClassifying ℚ (AddMonoidAlgebra ℚ ℤ)) ≫ m.left =
      (ClassicalPrestack.animatedPointsMap (classifyingMap (centreMultiplication hi))).left ≫
        (toReducedClassifying ℚ (AddMonoidAlgebra ℚ ℤ)).left

/-- At each point of the neighbourhood of an edge of bundles the automorphism is multiplied by that
of the local system. -/
def MultipliesBy {X : Over (Spec (CommRingCat.of ℚ))} (τ : schemeDeRham X ⟶ multiplicativeStack)
    (φ : representationPoints X multiplicativeStack ⟶ representationPoints X multiplicativeStack) :
    Prop :=
  ∀ (x y : SpaceSimplex X multiplicativeStack (op ⦋1⦌)) (_ : φ.left.app _ x = y)
    (z : (Δ[1] : SSet.{1}) ⟶ (operationIncidence X).left)
    (hx : z ≫ (operationIncidence X).hom = x.base) (hy : z ≫ (operationIncidence X).hom = y.base),
    ∃ (R : CommAlgCat.{0} ℚ) (g h : HopfAlgebra.Points ℚ (AddMonoidAlgebra ℚ ℤ) R),
      automorphismOf (bundleValue X x z hx) = ⟨R, g⟩ ∧
      automorphismOf (SSet.yonedaEquiv
        (z ≫ operationIncidencePoint X ≫ Prestack.Hom.points τ)) = ⟨R, h⟩ ∧
      automorphismOf (bundleValue X y z hy) = ⟨R, g * h⟩

/-- The twist for the multiplicative group, in short. -/
theorem exists_multipliesBy_twist (X : Over (Spec (CommRingCat.of ℚ))) :
    ∃ m, IsMultiplication m ∧ ∀ τ, MultipliesBy τ (representationTwist X m τ) :=
  let ⟨hi, m, hm, h⟩ := exists_twist_centre_multiplicative X
  ⟨m, ⟨hi, hm⟩, fun τ x _ e z hx _ => by subst e; exact h τ x z hx⟩

open CentralTwistFixtures in
/-- Some local system of the multiplicative group, its own centre, twists some bundle. -/
theorem exists_twist_centre_ne_id :
    ∃ (hi : IsCentreInclusion (BialgHom.id ℚ (AddMonoidAlgebra ℚ ℤ))) (m : _)
      (τ : schemeDeRham (spectrum ℚ) ⟶ reducedClassifying ℚ (AddMonoidAlgebra ℚ ℤ)),
      classifyingPair (toReducedClassifying ℚ (AddMonoidAlgebra ℚ ℤ))
          (toReducedClassifying ℚ (AddMonoidAlgebra ℚ ℤ)) ≫ m.left =
        (ClassicalPrestack.animatedPointsMap (classifyingMap (centreMultiplication hi))).left ≫
          (toReducedClassifying ℚ (AddMonoidAlgebra ℚ ℤ)).left ∧
      representationTwist (spectrum ℚ) m τ ≠ 𝟙 _ := by
  obtain ⟨τ, h⟩ := LanglandsTheory.TwistPoints.exists_representationTwist_ne_id
    fun R a b => IsCentreInclusion.commute CentralTwistSanity.isCentreInclusion_id R a b
  exact ⟨CentralTwistSanity.isCentreInclusion_id, _, τ,
    LanglandsTheory.CentralProduct.classifyingPair_productAction _, h⟩

open RepresentationFamilyFixtures CentralTwistFixtures in
/-- For the group of two elements translating itself the twist by the constant local system with the
nontrivial value exchanges the two constant bundles at every tuple. -/
theorem representationTwist_translation
    (σ : SSet.stdSimplex.obj ⦋0⦌ ⟶ (operationTuples (spectrum k)).left) (b : Bool) :
    (representationTwist (spectrum k) (W := twoPoints k) (V := twoPoints k) (swapAction k)
        (constantSystem k true)).left.app _
          (constantPoint (operationIncidence (spectrum k))
            (operationTuples.toAlgebras (spectrum k)) σ b) =
      constantPoint (operationIncidence (spectrum k)) (operationTuples.toAlgebras (spectrum k)) σ
        (!b) :=
  (localSystemTwist_constantPoint _ _ _ (operationIncidencePoint_proj (spectrum k)) σ b true).trans
    (congrArg _ (Bool.xor_true b))

open LanglandsTheory.RepresentationObject in
/-- Two marked points receive their own values of the local system: when the line acts on itself
by translation, the twist by the identity turns a bundle with one value `c` at two distinct points
`a`, `b` of the line into one with the different values `c + a` and `c + b` there. -/
theorem representationTwist_two_points [CharZero k] (c a b : k) (hab : a ≠ b) :
    ∃ p q : SSet.stdSimplex.obj ⦋0⦌ ⟶ wholePartPoints (line k) (schemeDeRham (line k)) 1,
      p ≫ wholePartPoints.point (line k) _ 1 ≫
          (representationTwist (line k) (LanglandsTheory.TwistLine.translationAction k) (𝟙 _)).left =
        q ≫ wholePartPoints.point (line k) _ 1 ∧
      (∀ i, (markedValue (line k) _ 1 i).app _ (SSet.yonedaEquiv p) = deRhamPoint c) ∧
      (markedValue (line k) _ 1 0).app _ (SSet.yonedaEquiv q) = deRhamPoint (c + a) ∧
      (markedValue (line k) _ 1 1).app _ (SSet.yonedaEquiv q) = deRhamPoint (c + b) ∧
      deRhamPoint (c + a) ≠ deRhamPoint (c + b) :=
  LanglandsTheory.TwistLine.representationTwist_separates c a b hab

/-- A point of the spaces over the pairs of points of the line, with values in the line. -/
abbrev PairBundle (k : Type u) [Field k] : Type (u + 1) :=
  SSet.stdSimplex.obj ⦋0⦌ ⟶ wholePartPoints (line k) (schemeDeRham (line k)) 1

/-- Its values at the two points. -/
def PairBundle.value (p : PairBundle k) (i : Fin 2) : (schemeDeRham (line k)).points _⦋0⦌ :=
  (markedValue (line k) _ 1 i).app _ (SSet.yonedaEquiv p)

/-- `q` is the image of `p`. -/
def PairBundle.MapsTo (p q : PairBundle k) (φ : representationPoints (line k)
    (schemeDeRham (line k)) ⟶ representationPoints (line k) (schemeDeRham (line k))) : Prop :=
  p ≫ wholePartPoints.point (line k) _ 1 ≫ φ.left = q ≫ wholePartPoints.point (line k) _ 1

open LanglandsTheory.RepresentationObject in
/-- The twist of the value `c` at two points `a` and `b` of the line, in short: when the line acts
by translation, the identity of the line makes it `c + a` at one and `c + b` at the other. -/
theorem exists_twist_pair [CharZero k] (c a b : k) (hab : a ≠ b) :
    ∃ p q : PairBundle k, p.MapsTo q
        (representationTwist (line k) (LanglandsTheory.TwistLine.translationAction k) (𝟙 _)) ∧
      (∀ i, p.value i = deRhamPoint c) ∧
      q.value 0 = deRhamPoint (c + a) ∧ q.value 1 = deRhamPoint (c + b) :=
  let ⟨p, q, h, hp, h₀, h₁, _⟩ := representationTwist_two_points c a b hab
  ⟨p, q, h, hp, h₀, h₁⟩

end

end LanglandsStatement.RepresentationPointsSanity
