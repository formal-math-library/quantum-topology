import Canon.DerivedGeometry.Ran
import Canon.DerivedGeometry.RanFunctor.Sanity
import Canon.Lemmas.DerivedGeometry.AffineLinePoints
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.DeRhamIdempotent
import Canon.Lemmas.DerivedGeometry.DualNumberReduction
import Canon.Lemmas.DerivedGeometry.IndProper.DiscreteTargets
import Canon.Lemmas.DerivedGeometry.Laft.FunctorDeRham
import Canon.Lemmas.DerivedGeometry.ReducedPiZeroDiscrete
import Canon.Lemmas.InfinityCat.DiscreteFibres
import Mathlib.Algebra.Field.ZMod
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests of the Ran space

* Over an animated algebra `A` the points of the Ran space are the non-empty finite subsets of the
  points of the scheme over `(π₀ A)_red`, a discrete space; a scheme without points there has none,
  and the affine line has at least two over a nonzero discrete algebra.
* Nilpotents are invisible: over the dual numbers of the field with two elements the Ran space
  of the affine line has three points, and its power by `I` has `2 ^ |I|`.
* The powers are the de Rham prestacks of the powers of the scheme over `k`, with the diagonal
  embeddings, and they are locally almost of finite type if the scheme is.
* The natural map of the Ran space to its de Rham prestack is an isomorphism.
* The cocone ends at the Ran space, and on the points over every animated algebra it is a colimit:
  every point is the set of entries of a tuple of which all other tuples with these entries are
  diagonals in exactly one way.
* The shape of the cocone is non-empty finite sets and surjections, reversed.
-/

namespace DerivedGeometry.RanSanity

universe u

open CategoryTheory Limits Simplicial MonoidalCategory Opposite SSet AlgebraicGeometry

noncomputable section

variable {k : Type u} [CommRing k] (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k)))
  (A : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌)

/-- The algebra `(π₀ A)_red`. -/
abbrev reducedAlgebra : CommAlgCat.{u} k :=
  ((animatedAlgebras.reducedPiZero k).app _ A).obj 0

/-- The points of a prestack over an animated algebra. -/
abbrev Fibre (Y : Prestack k) : Type (u + 1) :=
  {P : Y.points _⦋0⦌ // Y.proj.app _ P = A}

/-- The map of the points over `A` that a map of prestacks gives. -/
def fibreMap {Y Z : Prestack k} (f : Y ⟶ Z) (P : Fibre A Y) : Fibre A Z :=
  ⟨(Prestack.Hom.points f).app _ P.1, (by
    rw [← NatTrans.comp_app_apply, Prestack.Hom.points_proj] :
      Z.proj.app _ ((Prestack.Hom.points f).app _ P.1) = Y.proj.app _ P.1).trans P.2⟩

/-- The point over `A` given by a value of a functor at `(π₀ A)_red`. -/
def pointAt {F : CommAlgCat.{u} k ⥤ Type u} (t : F.obj (reducedAlgebra A)) :
    Fibre A (deRhamOfFunctor.obj F) :=
  ⟨⟨(ComposableArrows.mk₀ (⟨reducedAlgebra A, t⟩ : F.Elements), A), ComposableArrows.ext₀ rfl⟩,
    rfl⟩

theorem bijective_pointAt (F : CommAlgCat.{u} k ⥤ Type u) :
    Function.Bijective (pointAt A (F := F)) := by
  refine ⟨fun t t' h => ?_, fun P => ?_⟩
  · exact eq_of_heq (Sigma.mk.inj_iff.1 (congrArg (fun P : Fibre A (deRhamOfFunctor.obj F) =>
      (show ComposableArrows F.Elements 0 from P.1.1.1).obj 0) h)).2
  · have base : ((show ComposableArrows F.Elements 0 from P.1.1.1).obj 0).1 = reducedAlgebra A :=
      (congrArg (fun s : ComposableArrows (CommAlgCat.{u} k) 0 => s.obj 0) P.1.2).trans
        (congrArg (fun B => reducedAlgebra B) P.2)
    have key (s : F.Elements) {R : CommAlgCat.{u} k} (h : s.1 = R) :
        ∃ t : F.obj R, (⟨R, t⟩ : F.Elements) = s := by
      subst h
      exact ⟨s.2, rfl⟩
    obtain ⟨t, ht⟩ := key _ base
    exact ⟨t, Subtype.ext (Subtype.ext (Prod.ext (ComposableArrows.ext₀ ht) P.2.symm))⟩

/-! ### The Ran space -/

/-- The point of the Ran space over `A` of a non-empty finite set of points over `(π₀ A)_red`. -/
def pointOf (T : (finiteSubsets (Prestack.algebraPoints X)).obj (reducedAlgebra A)) :
    Fibre A (Prestack.ranSpace X) :=
  pointAt A T

/-- Every point over `A` is that of exactly one set. -/
theorem bijective_pointOf : Function.Bijective (pointOf X A) :=
  bijective_pointAt A _

/-- The space of points over `A` is discrete: no path joins two different sets. -/
theorem nonempty_discrete_iso_fibre :
    Nonempty ((SimplicialObject.const (Type (u + 1))).obj (Fibre A (Prestack.ranSpace X)) ≅
      (InfinityCat.fibre (Prestack.ranSpace X).proj A : SSet.{u + 1})) :=
  (Prestack.isDiscreteLeftFibration_functorDeRham _).nonempty_discrete_iso_fibre A

/-- If the scheme has no point over `(π₀ A)_red`, its Ran space has none over `A`. -/
theorem isEmpty_ranSpace [IsEmpty ((Prestack.algebraPoints X).obj (reducedAlgebra A))] :
    IsEmpty (Fibre A (Prestack.ranSpace X)) := by
  refine ⟨fun Z => ?_⟩
  obtain ⟨T, -⟩ := (bijective_pointOf X A).2 Z
  exact isEmptyElim T.2.2.choose

/-- The discrete animated algebra of an algebra. -/
abbrev discrete (R : CommAlgCat.{u} k) : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌ :=
  (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ R)

/-- The Ran space of the affine line has two different points over a nonzero discrete algebra. -/
theorem nontrivial_ranSpace_affineLine (R : CommAlgCat.{u} k) [Nontrivial R] :
    Nontrivial (Fibre (discrete R) (Prestack.ranSpace ((algSpec (CommRingCat.of k)).obj
      (op (CommAlgCat.of k (Polynomial k)))))) := by
  have : Nontrivial (reducedAlgebra (discrete R)) := nontrivial_reducedPiZero_discrete R
  obtain ⟨a, b, hab⟩ := DerivedGeometry.exists_ne_points_affineLine k (reducedAlgebra (discrete R))
  refine ⟨pointOf _ _ ⟨{a}, Set.finite_singleton a, Set.singleton_nonempty a⟩,
    pointOf _ _ ⟨{b}, Set.finite_singleton b, Set.singleton_nonempty b⟩, fun h => hab ?_⟩
  exact Set.singleton_injective (congrArg Subtype.val ((bijective_pointOf _ _).1 h))

/-- The dual numbers over the field with two elements. -/
abbrev dualTwo : CommAlgCat.{0} (ZMod 2) :=
  CommAlgCat.of (ZMod 2) (DualNumber (ZMod 2))

/-- The affine line over the field with two elements. -/
abbrev affineLineTwo : Over (Spec (CommRingCat.of (ZMod 2))) :=
  (algSpec (CommRingCat.of (ZMod 2))).obj
    (op (CommAlgCat.of (CommRingCat.of (ZMod 2)) (Polynomial (ZMod 2))))

/-- The affine line over the field with two elements has two points over the reduction of the
dual numbers. -/
theorem card_points_dualTwo :
    Nat.card ((Prestack.algebraPoints affineLineTwo).obj (reducedAlgebra (discrete dualTwo))) =
      2 := by
  obtain ⟨f⟩ := nonempty_points_affineLine_equiv (ZMod 2) (reducedAlgebra (discrete dualTwo))
  obtain ⟨e⟩ := nonempty_reducedPiZero_dualNumber_equiv (ZMod 2)
  exact (Nat.card_congr (f.trans e)).trans (Nat.card_zmod 2)

/-- A set with two elements has three non-empty finite subsets. -/
theorem card_finiteSubsets {α : Type} (h : Nat.card α = 2) :
    Nat.card {T : Set α // T.Finite ∧ T.Nonempty} = 3 := by
  classical
  have : Finite α := Nat.finite_of_card_ne_zero (by omega)
  have : Fintype α := Fintype.ofFinite α
  rw [Nat.card_congr (Equiv.subtypeEquivRight (q := fun T : Set α => T ≠ ∅) fun T =>
      (and_iff_right T.toFinite).trans Set.nonempty_iff_ne_empty), Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_set,
    ← Nat.card_eq_fintype_card, h]
  rfl

/-- Nilpotents are invisible: over the dual numbers there are three points. -/
theorem card_ranSpace_dualTwo :
    Nat.card (Fibre (discrete dualTwo) (Prestack.ranSpace affineLineTwo)) = 3 :=
  (Nat.card_eq_of_bijective _ (bijective_pointOf affineLineTwo _)).symm.trans
    (card_finiteSubsets card_points_dualTwo)

/-! ### The index category -/

/-- The index category is that of non-empty finite sets and surjections, reversed. -/
theorem isEquivalence_ranIndexForget :
    (Prestack.ranIndexForget : Prestack.RanIndex.{u} ⥤ FiniteSurjections.{u}ᵒᵖ).IsEquivalence := by
  have : (inducedFunctor (ULift.down : ULift.{u + 2} FiniteSurjections.{u}ᵒᵖ → _)).EssSurj :=
    ⟨fun Y => ⟨⟨Y⟩, ⟨Iso.refl _⟩⟩⟩
  have : (inducedFunctor (ULift.down : ULift.{u + 2} FiniteSurjections.{u}ᵒᵖ → _)).IsEquivalence :=
    {}
  exact inferInstanceAs (ULiftHom.equiv.inverse ⋙ inducedFunctor _).IsEquivalence

/-- The index of the power by a non-empty finite set. -/
def ranIndex (I : FiniteSurjections.{u}) : Prestack.RanIndex.{u} :=
  ULiftHom.objUp.{u + 2, u + 1} (ULift.up (op I))

/-- The map of indices of a surjection. -/
def ranIndexMap {I J : FiniteSurjections.{u}} (g : J ⟶ I) : ranIndex I ⟶ ranIndex J :=
  (ULiftHom.up (C := InducedCategory FiniteSurjections.{u}ᵒᵖ
    (ULift.down : ULift.{u + 2} FiniteSurjections.{u}ᵒᵖ → FiniteSurjections.{u}ᵒᵖ))).map
      (InducedCategory.homMk g.op)

/-- There is an index for every size, so powers by arbitrarily many indices occur. -/
theorem infinite_ranIndex : Infinite Prestack.RanIndex.{0} :=
  Infinite.of_injective (fun n : ℕ => ranIndex.{0} ⟨Fin (n + 1)⟩) fun m n h => by
    have hc := congrArg (fun I : Prestack.RanIndex.{0} =>
      Nat.card (Prestack.ranIndexForget.obj I).unop.carrier) h
    exact Nat.succ_injective ((Nat.card_fin _).symm.trans (hc.trans (Nat.card_fin _)))

/-- From an index with two elements to one with three there are six maps, the surjections of three
elements onto two, and there is none back. -/
theorem card_hom_two_three_and_isEmpty (I J : Prestack.RanIndex.{0})
    (hI : Nat.card (Prestack.ranIndexForget.obj I).unop.carrier = 2)
    (hJ : Nat.card (Prestack.ranIndexForget.obj J).unop.carrier = 3) :
    Nat.card (I ⟶ J) = 6 ∧ IsEmpty (J ⟶ I) := by
  have := isEquivalence_ranIndexForget.{0}
  let e (I J : Prestack.RanIndex.{0}) : (I ⟶ J) ≃
      {f : (Prestack.ranIndexForget.obj J).unop.carrier →
        (Prestack.ranIndexForget.obj I).unop.carrier // Function.Surjective f} :=
    ((Functor.FullyFaithful.ofFullyFaithful Prestack.ranIndexForget).homEquiv.trans
      (opEquiv _ _)).trans
      { toFun := fun g => ⟨g.toFun, g.surjective⟩
        invFun := fun f => ⟨f.1, f.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  refine ⟨?_, ⟨fun f => by have := Nat.card_le_card_of_surjective _ (e J I f).2; omega⟩⟩
  let a := Finite.equivFinOfCardEq hI
  let b := Finite.equivFinOfCardEq hJ
  have h6 : Nat.card {f : Fin 3 → Fin 2 // Function.Surjective f} = 6 := by
    rw [Nat.card_eq_fintype_card]
    decide
  refine (Nat.card_congr ((e I J).trans ((b.arrowCongr a).subtypeEquiv fun f => ?_))).trans h6
  exact (a.comp_surjective _).symm.trans (b.symm.surjective_comp _).symm

/-! ### The powers -/

/-- The powers are the de Rham prestacks of the powers of the scheme over `k`, and the map of a
surjection is that of the diagonal embedding. -/
theorem exists_deRhamPowers_iso :
    ∃ e : ∀ I : FiniteSurjections.{u}, (Prestack.deRhamPowers X).obj (ranIndex I) ≅
        deRhamOfFunctor.obj (Prestack.algebraPoints (∏ᶜ fun _ : I.carrier => X)),
      ∀ (I J : FiniteSurjections.{u}) (g : J ⟶ I),
        (Prestack.deRhamPowers X).map (ranIndexMap g) ≫ (e J).hom =
          (e I).hom ≫ deRhamOfFunctor.map ((Scheme.schemePoints (CommRingCat.of k)).map
            (Pi.lift fun j => Pi.π (fun _ : I.carrier => X) (g.toFun j))) := by
  obtain ⟨e, he⟩ := RanFunctorTests.exists_powers_yoneda_iso X
  let E := (algSpec (CommRingCat.of k)).rightOp
  let e' (I : FiniteSurjections.{u}) : (powers (Prestack.algebraPoints X)).obj (op I) ≅
      Prestack.algebraPoints (∏ᶜ fun _ : I.carrier => X) := Functor.isoWhiskerLeft E (e I)
  refine ⟨fun I => deRhamOfFunctor.mapIso (e' I), fun I J g => ?_⟩
  have h : (powers (Prestack.algebraPoints X)).map g.op ≫ (e' J).hom =
      (e' I).hom ≫ (Scheme.schemePoints (CommRingCat.of k)).map
        (Pi.lift fun j => Pi.π (fun _ : I.carrier => X) (g.toFun j)) :=
    congrArg (Functor.whiskerLeft E) (he I J g)
  exact (deRhamOfFunctor.map_comp ((powers (Prestack.algebraPoints X)).map g.op) _).symm.trans
    ((congrArg deRhamOfFunctor.map h).trans (deRhamOfFunctor.map_comp _ _))

/-- If the scheme is locally of finite presentation, the powers are locally almost of finite type. -/
theorem isLocallyAlmostOfFiniteType_deRhamPowers [LocallyOfFinitePresentation X.hom]
    (I : Prestack.RanIndex.{u}) :
    ((Prestack.deRhamPowers X).obj I).IsLocallyAlmostOfFiniteType :=
  isLocallyAlmostOfFiniteType_functorDeRham_powers X (Prestack.ranIndexForget.obj I)

/-- Over the dual numbers of the field with two elements, the power of the affine line by `I` has
`2 ^ |I|` points. -/
theorem card_deRhamPowers_dualTwo (I : FiniteSurjections.{0}) :
    Nat.card (Fibre (discrete dualTwo) ((Prestack.deRhamPowers affineLineTwo).obj (ranIndex I))) =
      2 ^ Nat.card I.carrier := by
  refine (Nat.card_eq_of_bijective _ (bijective_pointAt (discrete dualTwo)
    ((powers (Prestack.algebraPoints affineLineTwo)).obj (op I)))).symm.trans ?_
  exact Nat.card_fun.trans (congrArg (· ^ Nat.card I.carrier) card_points_dualTwo)

/-- All powers of the base are the point. -/
theorem nonempty_unique_deRhamPowers_base (I : FiniteSurjections.{u}) :
    Nonempty (Unique (Fibre A ((Prestack.deRhamPowers
      (Over.mk (𝟙 (Spec (CommRingCat.of k))))).obj (ranIndex I)))) := by
  let P := Prestack.algebraPoints (Over.mk (𝟙 (Spec (CommRingCat.of k))))
  have (R : CommAlgCat.{u} k) : Unique (P.obj R) :=
    ⟨⟨Over.mkIdTerminal.from _⟩, fun _ => Over.mkIdTerminal.hom_ext _ _⟩
  have : Unique (((powers P).obj (op I)).obj (reducedAlgebra A)) :=
    inferInstanceAs (Unique (I.carrier → P.obj _))
  exact ⟨(Equiv.ofBijective _ (bijective_pointAt A ((powers P).obj (op I)))).symm.unique⟩

/-! ### The cocone -/

/-- The edge of the cocone at the power by `I`. -/
abbrev coconeEdge (I : Prestack.RanIndex.{u}) :
    EnrichedFunctor SSet.{u + 1} (SimplicialThickening (ULift.{u + 1} (Fin 2))) (Prestack k) :=
  (Prestack.ranCocone X).app (op ⦋1⦌)
    (show (nerve Prestack.RanIndex.{u} ⊗ Δ[1] : SSet.{u + 2}).obj (op ⦋1⦌) from
      (ComposableArrows.mk₁ (𝟙 I), stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))

/-- The prestack at which the cocone ends. -/
abbrev coconeEnd : Prestack k :=
  (coconeEdge X (ranIndex ⟨PUnit.{u + 1}⟩)).obj ⟨⟨1⟩⟩

/-- The map of prestacks from the power by `I` to the end of the cocone. -/
def coconeLeg (I : Prestack.RanIndex.{u}) : (Prestack.deRhamPowers X).obj I ⟶ coconeEnd X :=
  (CoherentNerve.underlying (coconeEdge X I)).map
    (CoherentNerve.edgePath (⟨0⟩ : ULift.{u + 1} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)))

theorem coconeLeg_eq (I : Prestack.RanIndex.{u}) :
    coconeLeg X I = (Prestack.ranPrestackCocone X).ι.app I :=
  (CoherentNerve.underlying_ofOrderFunctor_map_edgePath _ _ _ _).trans rfl

/-- The leg sends a tuple to its set of entries. -/
theorem fibreMap_coconeLeg {I : Prestack.RanIndex.{u}}
    (t : ((powers (Prestack.algebraPoints X)).obj (Prestack.ranIndexForget.obj I)).obj
      (reducedAlgebra A)) :
    fibreMap A (coconeLeg X I) (pointAt A t) =
      pointOf X A ⟨Set.range t, Set.finite_range t, Set.range_nonempty t⟩ :=
  congrArg (fun f => fibreMap A f (pointAt A t)) (coconeLeg_eq X I)

/-- Every point of the end of the cocone is the image of a tuple of which all other tuples with this
image are diagonals, each in exactly one way.  So the cocone is a colimit on points, in sets as in
spaces. -/
theorem exists_universal_tuple (Z : Fibre A (coconeEnd X)) :
    ∃ (I : Prestack.RanIndex.{u}) (W : Fibre A ((Prestack.deRhamPowers X).obj I)),
      fibreMap A (coconeLeg X I) W = Z ∧
      ∀ (J : Prestack.RanIndex.{u}) (V : Fibre A ((Prestack.deRhamPowers X).obj J)),
        fibreMap A (coconeLeg X J) V = Z →
          ∃! g : I ⟶ J, fibreMap A ((Prestack.deRhamPowers X).map g) W = V := by
  obtain ⟨T, rfl⟩ := (bijective_pointOf X A).2 Z
  have := T.2.1.to_subtype
  have := T.2.2.to_subtype
  let t : T.1 → (Prestack.algebraPoints X).obj (reducedAlgebra A) := Subtype.val
  refine ⟨ranIndex ⟨T.1⟩, pointAt A (F := (powers (Prestack.algebraPoints X)).obj (op ⟨T.1⟩)) t,
    (fibreMap_coconeLeg X A (I := ranIndex ⟨T.1⟩) t).trans
      (congrArg (pointOf X A) (Subtype.ext Subtype.range_coe)), fun J V hV => ?_⟩
  obtain ⟨v, rfl⟩ := (bijective_pointAt A
    ((powers (Prestack.algebraPoints X)).obj (Prestack.ranIndexForget.obj J))).2 V
  have hv : Set.range v = T.1 := congrArg Subtype.val
    ((bijective_pointOf X A).1 ((fibreMap_coconeLeg X A v).symm.trans hV))
  have := isEquivalence_ranIndexForget.{u}
  have hT (j) : v j ∈ T.1 := hv ▸ ⟨j, rfl⟩
  obtain ⟨g, hg⟩ := Prestack.ranIndexForget.map_surjective (X := ranIndex ⟨T.1⟩) (Y := J)
    (Quiver.Hom.op (⟨fun j => ⟨v j, hT j⟩, fun ⟨s, hs⟩ => by
      obtain ⟨j, rfl⟩ : s ∈ Set.range v := hv ▸ hs
      exact ⟨j, rfl⟩⟩ : (Prestack.ranIndexForget.obj J).unop ⟶ (⟨T.1⟩ : FiniteSurjections.{u})))
  have h (g' : ranIndex ⟨T.1⟩ ⟶ J) :
      fibreMap A ((Prestack.deRhamPowers X).map g')
          (pointAt A (F := (powers (Prestack.algebraPoints X)).obj (op ⟨T.1⟩)) t) =
        pointAt A (F := (powers (Prestack.algebraPoints X)).obj (Prestack.ranIndexForget.obj J))
          (t ∘ (Prestack.ranIndexForget.map g').unop.toFun) := rfl
  refine ⟨g, (h g).trans (by rw [hg]; rfl), fun g' hg' => Prestack.ranIndexForget.map_injective ?_⟩
  have e := (bijective_pointAt A _).1 ((h g').symm.trans hg')
  rw [hg]
  exact Quiver.Hom.unop_inj (FiniteSurjections.Hom.ext
    (funext fun j => Subtype.ext (congrFun e j)))

/-- The points over `A`, as a functor on prestacks. -/
def pointsOver : Prestack k ⥤ Type (u + 1) where
  obj Y := Fibre A Y
  map f := ↾fibreMap A f

/-- The cocone of prestacks whose legs are those of `ranCocone`. -/
def legCocone : Cocone (Prestack.deRhamPowers X) where
  pt := coconeEnd X
  ι :=
    { app := coconeLeg X
      naturality := fun I J g => by
        rw [coconeLeg_eq, coconeLeg_eq]
        exact (Prestack.ranPrestackCocone X).ι.naturality g }

/-- On the points over every animated algebra the cocone is a colimit. -/
theorem nonempty_isColimit_legCocone :
    Nonempty (IsColimit ((pointsOver A).mapCocone (legCocone X))) := by
  choose I W hW hu using exists_universal_tuple X A
  refine ⟨{ desc := fun s => ↾fun Z => s.ι.app (I Z) (W Z), fac := fun s J => ?_,
            uniq := fun s m hm => ?_ }⟩
  · ext V
    obtain ⟨g, hg, -⟩ := hu _ J V rfl
    exact (ConcreteCategory.congr_hom (s.w g) _).symm.trans (congrArg (s.ι.app J)
      (hg : (Prestack.deRhamPowers X ⋙ pointsOver A).map g (W _) = V))
  · ext Z
    exact (congrArg m (hW Z)).symm.trans (ConcreteCategory.congr_hom (hm (I Z)) (W Z))

/-- The cocone starts with the diagram of the powers. -/
theorem ι₀_ranCocone :
    ι₀ ≫ Prestack.ranCocone X =
      nerveMap (Prestack.deRhamPowers X) ≫ CoherentNerve.ofNerve (Prestack k) := by
  unfold Prestack.ranCocone
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ CoherentNerve.ofNerve (Prestack k)) (InfinityCat.ι₀_nerveCocone _))

/-- The cocone ends at the Ran space. -/
theorem ι₁_ranCocone : ι₁ ≫ Prestack.ranCocone X = SSet.const (Prestack.ranVertex X) := by
  rw [Prestack.ranCocone, InfinityCat.ι₁_nerveCocone_assoc]
  exact SSet.const_comp _ _

/-- The prestack of an object of the infinity-category of prestacks. -/
abbrev prestackOf (V : (prestacks k) _⦋0⦌) : Prestack k :=
  (show EnrichedFunctor SSet.{u + 1} (SimplicialThickening (ULift.{u + 1} (Fin 1))) (Prestack k)
    from V).obj ⟨⟨0⟩⟩

/-- Over an animated algebra `A` the vertex has the non-empty finite subsets of the points of the
scheme over `(π₀ A)_red` as its points. -/
theorem nonempty_fibre_ranVertex_equiv :
    Nonempty (Fibre A (prestackOf (Prestack.ranVertex X)) ≃
      {T : Set ((Prestack.algebraPoints X).obj (reducedAlgebra A)) // T.Finite ∧ T.Nonempty}) :=
  ⟨(Equiv.ofBijective _ (bijective_pointOf X A)).symm⟩

/-- For the affine line the vertex has three points over the dual numbers of the field with two
elements. -/
theorem card_ranVertex_dualTwo :
    Nat.card (Fibre (discrete dualTwo) (prestackOf (Prestack.ranVertex affineLineTwo))) = 3 :=
  card_ranSpace_dualTwo

/-- The natural map of the Ran space to its de Rham prestack is an isomorphism. -/
theorem exists_isToDeRham_ranVertex :
    ∃ η : prestackOf (Prestack.ranVertex X) ⟶ Prestack.deRham (prestackOf (Prestack.ranVertex X)),
      Prestack.IsToDeRham η ∧ IsIso η :=
  let ⟨η, hη⟩ := Prestack.exists_isToDeRham (Prestack.ranSpace X)
  ⟨η, hη, Prestack.isIso_toDeRham _ hη⟩

end

end DerivedGeometry.RanSanity
