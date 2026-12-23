import Canon.FurtherNotions.IntervalBar
import Canon.InfinityCat.Equivalence.Sanity
import Canon.FactorizationHomology.Models.IntervalComponents
import Canon.Lemmas.ComparisonTheorems.RelativeTensor.BarOfEnds
import Canon.Lemmas.ComparisonTheorems.RelativeTensor.EndsCofinal
import Canon.Lemmas.FactorizationHomology.IntervalTruth
import Canon.Lemmas.InfinityCat.LocalizationEnlarge
import Canon.Lemmas.InfinityCat.Monadicity.EquivalentDiagrams
import Canon.Lemmas.InfinityCat.Presentable.ColimitApex
import Canon.Lemmas.InfinityCat.TruthValuesMonoidal
import Canon.Lemmas.FurtherNotions.GluedExcision.Ends
import Canon.Lemmas.FurtherNotions.GluedExcision.Models.GapLocalization
import Canon.Lemmas.FurtherNotions.IntervalBar.GapEdges
import Canon.Lemmas.FurtherNotions.IntervalBar.TruthTriple
import Canon.Models.FurtherNotions.IntervalBar.CellularModules
import Canon.Models.FurtherNotions.IntervalBar.GapIsotopy
import Canon.Models.FurtherNotions.IntervalBar.Pushforward
import Canon.Models.FurtherNotions.IntervalBar.TripleBar

/-!
# Tests for the two-sided bar construction and the gaps of disc-like sets

* The two-sided bar construction exists exactly for an algebra over `AssocRL` in a symmetric
  monoidal ∞-category, it is unique up to natural equivalence, and every simplicial object
  equivalent to it is one.  The relative tensor product is unique up to equivalence as well.
* The faces of the family `(M, A, N)` multiply neighbours in their order.
* In the sets with the cartesian product, the two-sided bar construction of a pointed set `P` with a
  right action and a pointed set `Q` with a left action of a monoid `A` is the simplicial set of the
  families `(p, a₁, …, aₙ, q)`, and the relative tensor product is the balanced product.  In the
  truth values with disjunction both are `M ∨ N`.
* Every algebra over `AssocRL` yields a pair of bimodules, an algebra over the cellular objects over
  `[2]`, with an equivalent family `(M, A, …, A, N)`, and the two-sided bar construction and the
  relative tensor products of the algebra are those of this pair.
* The diagram of values of a property of disc-like open subsets is that property, and its colimit
  says that some disc-like open subset has it.  The diagram of values of the functor of connected
  components consists of the sets of connected components of the disc-like open subsets.
* The disc-like open subsets that contain both end points are the complements of finite families of
  disjoint closed intervals of `(-1, 1)`, at least one of them.  The count of gaps sends such a set
  to the ordered set of these closed intervals, and it is the localization of the partially ordered
  set of these subsets at the isotopy equivalences.
-/

namespace ComparisonTheorems.IntervalModules.BarSanity

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet Simplicial
  InfinityCat FactorizationHomology FactorizationHomology.Bridge FurtherNotions.GluedExcision
  ComparisonTheorems.IntervalAlgebra

/-! ### The two-sided bar construction -/

section Bar

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} {E : assocRL.{u}.1 ⟶ V}
  {S S' : nerve (AsSmall.{u} SimplexCategoryᵒᵖ) ⟶ (underlying q : SSet.{u})}
  {X Y : (underlying q : SSet.{u}) _⦋0⦌}

/-- A two-sided bar construction exists exactly for an algebra over `AssocRL` in a symmetric
monoidal ∞-category. -/
theorem exists_isBarConstruction_iff : (∃ S, IsBarConstruction q E S) ↔
    InfinityCat.IsSymmetricMonoidal q ∧ IsOperadMap assocRL.2 q E :=
  ⟨fun ⟨_, h⟩ => ⟨h.1, h.2.1⟩, fun ⟨h, h'⟩ => exists_isBarConstruction h h'⟩

/-- The two-sided bar construction is unique up to natural equivalence, and every simplicial object
that is naturally equivalent to it is one. -/
theorem isBarConstruction_iff_areNaturallyEquivalent (h : IsBarConstruction q E S) :
    IsBarConstruction q E S' ↔ AreNaturallyEquivalent S S' :=
  h.iff_areNaturallyEquivalent

/-- The relative tensor product is unique up to equivalence, and every object that is equivalent to
it is one. -/
theorem isRelativeTensorProduct_iff_exists_edge (h : IsRelativeTensorProduct q E X) :
    IsRelativeTensorProduct q E Y ↔
      ∃ e : Edge Y X, (underlying q : SSet.{u}).IsInvertibleEdge e.edge := by
  obtain ⟨S, hS, k, rfl, hk⟩ := h
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have := hS.1.isCoCartesianFibration.1
  have : Quasicategory V := quasicategory_of_innerFibration q
  have : Quasicategory (underlying q : SSet.{u}) := quasicategory_fibre q _
  constructor
  · rintro ⟨S', hS', k', rfl, hk'⟩
    obtain ⟨k'', h₀, hk''⟩ := hk.exists_of_areNaturallyEquivalent_of_apex
      (hS.iff_areNaturallyEquivalent.1 hS')
    obtain ⟨e, he⟩ := hk'.exists_isInvertibleEdge hk'' h₀.symm
    exact ⟨e, (isInvertibleEdge_iff_edge e).1 he⟩
  · rintro ⟨e, he⟩
    obtain ⟨k', h₀, hk'⟩ := hk.exists_apex e he
    exact ⟨_, hS, k', h₀, hk'⟩

end Bar

/-- The family for `[1]` is `(M, A, N)`.  The face that leaves out `0` multiplies its first two
members and the face that leaves out `1` its last two, both in their order. -/
theorem barFunctor_faces :
    (barFunctor.{u}.obj (AsSmall.up.obj (op ⦋1⦌))).colour = ![.L, .M, .R] ∧
      (barFunctor.{u}.map (AsSmall.up.map (SimplexCategory.δ (n := 0) 0).op)).fibre =
        ![[(0 : Fin 3), (1 : Fin 3)], [(2 : Fin 3)]] ∧
      (barFunctor.{u}.map (AsSmall.up.map (SimplexCategory.δ (n := 0) 1).op)).fibre =
        ![[(0 : Fin 3)], [(1 : Fin 3), (2 : Fin 3)]] := by
  refine ⟨funext fun (i : Fin 3) => ?_, funext fun (i : Fin 2) => ?_,
    funext fun (i : Fin 2) => ?_⟩ <;> fin_cases i <;> rfl

section Actions

open AssocRL FoundationalLemmas

/-- A simplicial set, as a simplicial object of the ∞-category of sets. -/
noncomputable def ofSSet (X : SSet.{0}) :
    nerve (AsSmall.{1} SimplexCategoryᵒᵖ) ⟶ (underlying TypeProd.proj : SSet.{1}) :=
  (show nerve (AsSmall.{1} SimplexCategoryᵒᵖ) ⟶ nerve Type from
    { app := fun _ => ↾fun Y => ((AsSmall.down ⋙ X).mapComposableArrows _).obj Y }) ≫
      TypeProd.underlyingIso.hom

variable {A P Q : Type} [Monoid A] [MulAction Aᵐᵒᵖ P] [MulAction A Q] (p₀ : P) (q₀ : Q)

/-- In the sets with the cartesian product, a simplicial set is the two-sided bar construction of
a pointed set `P` with a right action and a pointed set `Q` with a left action of a monoid `A`
exactly when it is isomorphic to `B(P, A, Q)`, the simplicial set of the families
`(p, a₁, …, aₙ, q)`. -/
theorem isBarConstruction_triple_iff (X : SSet.{0}) :
    IsBarConstruction TypeProd.proj (nerveMap (Triples.functor (A := A) p₀ q₀)) (ofSSet X) ↔
      Nonempty (X ≅ actionBar A P Q) := by
  let F : SimplexCategoryᵒᵖ ⥤ (DeltaN.{1} 1)ᵒᵖ :=
    { obj := fun a => op (DeltaN.of fun _ => a.unop)
      map := fun f => Quiver.Hom.op (X := DeltaN.of _) (Y := DeltaN.of _) fun _ => f.unop }
  refine (isBarConstruction_triple p₀ q₀).iff_areNaturallyEquivalent.trans ?_
  refine (areNaturallyEquivalent_inv_comp_iff _ _ _).trans ?_
  refine (areNaturallyEquivalent_comp_isIso_iff _ (nerveMap (toSimplex ⋙ X))
    TypeProd.underlyingIso.hom).trans ?_
  refine EquivalenceSanity.areNaturallyEquivalent_nerveMap_iff.trans ?_
  exact ⟨fun ⟨i⟩ => ⟨(show F ⋙ toSimplex ⋙ X ≅ F ⋙ toSimplex ⋙ _ from
    Functor.isoWhiskerLeft F i.symm)⟩,
    fun ⟨i⟩ => ⟨Functor.isoWhiskerLeft toSimplex i.symm⟩⟩

/-- In the sets with the cartesian product, the relative tensor product of `P` and `Q` over `A` is
the balanced product, the set of the pairs `(p, q)` up to `(p a, q) ∼ (p, a q)`. -/
theorem isRelativeTensorProduct_triple_iff (X : Type) :
    IsRelativeTensorProduct TypeProd.proj (nerveMap (Triples.functor (A := A) p₀ q₀))
        (TypeProd.underlyingIso.hom.app (op ⦋0⦌) (nerveEquiv.symm X)) ↔
      Nonempty (X ≃ Balanced A P Q) := by
  refine Iff.trans ⟨?_, fun ⟨h, h₀, hh⟩ => ⟨_, isBarConstruction_triple p₀ q₀, h, h₀, hh⟩⟩
    (exists_isColimitCocone_actionBar_iff A P Q X)
  rintro ⟨S, hS, h, rfl, hh⟩
  have := hS.1.isCoCartesianFibration.1
  have : Quasicategory NFin.{1} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (underlying TypeProd.proj : SSet.{1}) := quasicategory_fibre TypeProd.proj _
  exact hh.exists_of_areNaturallyEquivalent_of_apex
    (hS.iff_areNaturallyEquivalent.1 (isBarConstruction_triple p₀ q₀))

end Actions

section TruthValues

open AssocRL PropFam

variable {P : Colour → Prop} (hP : ∀ c, P .M → P c)

/-- In the truth values with disjunction as tensor product, an algebra over `AssocRL` consists of a
truth value for every colour.  A simplicial truth value is its two-sided bar construction exactly
when all of its values are `M ∨ N`. -/
theorem isBarConstruction_truth_iff
    (S : nerve (AsSmall.{u} SimplexCategoryᵒᵖ) ⟶ (underlying proj.{u} : SSet.{u})) :
    IsBarConstruction proj (nerveMap (truthFunctor hP)) S ↔ ∀ a, val (S.app _ a) ↔ P .L ∨ P .R := by
  have hc (a : ℕ) (i : Fin (a + 2)) (hi : P (barColour i)) : P .L ∨ P .R := by
    unfold barColour at hi
    split_ifs at hi
    exacts [.inl hi, .inr hi, .inl (hP _ hi)]
  obtain ⟨G, h₀, h₁, hG⟩ := exists_homotopy_truth (F := barFunctor ⋙ truthFunctor hP)
    (c := P .L ∨ P .R) { app := fun X => ⟨fun _ => some (0 : Fin 1), fun i _ _ => hc _ i⟩ }
  have h : IsBarConstruction proj (nerveMap (truthFunctor hP)) _ :=
    ⟨inferInstance, isOperadMap_truthFunctor hP, G, h₀, h₁, fun I => by
      obtain ⟨X, e⟩ := hG I
      let a := (AsSmall.down.obj X).unop.len
      refine ⟨(congrArg (IsCoCartesianEdge proj) e).mpr (isCoCartesianEdge_of_forall_mem _ ?_),
        a + 2, (congrArg (proj.app (op ⦋1⦌)) e).trans (nerveMap_app_mk₁ index _)⟩
      rintro b (hb | hb)
      · exact ⟨(0 : Fin (a + 2)), congrArg some (Subsingleton.elim (α := Fin 1) _ _),
          (congrArg P (barColour_zero (a := a))).mpr hb⟩
      · exact ⟨Fin.last (a + 1), congrArg some (Subsingleton.elim (α := Fin 1) _ _),
          (congrArg P (barColour_last (a := a))).mpr hb⟩⟩
  refine h.iff_areNaturallyEquivalent.trans ⟨fun e a => ?_, fun e => ?_⟩
  · rw [← eq_of_areNaturallyEquivalent e]
    exact val_lift_app _ _ a
  · rw [hom_ext fun a => (val_lift_app (fun _ => P .L ∨ P .R) (fun _ => id) a).trans (e a).symm]
    exact EquivalenceSanity.areNaturallyEquivalent_refl S

/-- The relative tensor product of `M` and `N` is then `M ∨ N`. -/
theorem isRelativeTensorProduct_truth_iff (x : (underlying proj.{u} : SSet.{u}) _⦋0⦌) :
    IsRelativeTensorProduct proj (nerveMap (truthFunctor hP)) x ↔ (val x ↔ P .L ∨ P .R) := by
  have a : (nerve (AsSmall.{u} SimplexCategoryᵒᵖ)) _⦋0⦌ :=
    nerveEquiv.symm (AsSmall.up.obj (op ⦋0⦌))
  constructor
  · rintro ⟨S, hS, h⟩
    have hS := (isBarConstruction_truth_iff hP S).1 hS
    exact ((PropFam.exists_isColimitCocone_iff S x).1 h).trans
      ⟨fun ⟨k, hk⟩ => (hS k).1 hk, fun h => ⟨a, (hS a).2 h⟩⟩
  · intro hx
    let S : nerve (AsSmall.{u} SimplexCategoryᵒᵖ) ⟶ (underlying proj.{u} : SSet.{u}) :=
      PropFam.lift (fun _ => P .L ∨ P .R) fun _ => id
    have hS := val_lift_app (X := nerve (AsSmall.{u} SimplexCategoryᵒᵖ))
      (fun _ => P .L ∨ P .R) fun _ => id
    exact ⟨S, (isBarConstruction_truth_iff hP S).2 hS, (PropFam.exists_isColimitCocone_iff S x).2
      (hx.trans ⟨fun h => ⟨a, (hS a).2 h⟩, fun ⟨k, hk⟩ => (hS k).1 hk⟩)⟩

end TruthValues

/-! ### Pairs of bimodules -/

section Bimodules

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} [InfinityCat.IsSymmetricMonoidal q]
  {E : assocRL.{u}.1 ⟶ V} {B : NDelta.cellOver.{u} DeltaN.two ⟶ associativeMonoidalTotal q}

/-- Every algebra over `AssocRL` in a symmetric monoidal ∞-category yields a pair of bimodules over
its algebra `A` in the underlying monoidal ∞-category: an algebra over the cellular objects over
`[2]` whose families `(M, A, …, A, N)` are equivalent to those of the given one. -/
theorem exists_bimodules (hE : IsOperadMap assocRL.2 q E) :
    ∃ B : NDelta.cellOver.{u} DeltaN.two ⟶ associativeMonoidalTotal q,
      IsDeltaAlg (NDelta.cellOverProj DeltaN.two) (associativeMonoidal q) B ∧
        AreNaturallyEquivalent (simplexMap ≫ barFamilies ≫ E)
          (NDelta.bar ≫ B ≫ pullback.fst q (NDelta.cut 1)) :=
  exists_cellular_families hE

/-- For every such pair of bimodules, the two-sided bar constructions are the same: a simplicial
object is that of the algebra over `AssocRL` exactly when there is a transformation to it from the
families `(M, A, …, A, N)` of the bimodules, with coCartesian components over active morphisms. -/
theorem isBarConstruction_iff_bimodules (hE : IsOperadMap assocRL.2 q E)
    (hB : IsDeltaAlg (NDelta.cellOverProj DeltaN.two) (associativeMonoidal q) B)
    (h : AreNaturallyEquivalent (simplexMap ≫ barFamilies ≫ E)
      (NDelta.bar ≫ B ≫ pullback.fst q (NDelta.cut 1)))
    (S : nerve (AsSmall.{u} SimplexCategoryᵒᵖ) ⟶
      (deltaUnderlying 1 (associativeMonoidal q) : SSet.{u})) :
    IsBarConstruction q E (S ≫ associativeUnderlying q) ↔
      ∃ G : NDelta.{u} 1 ⊗ Δ[1] ⟶ associativeMonoidalTotal q,
        IsActivePushforward (associativeMonoidal q) G ∧ ι₀ ≫ G = NDelta.bar ≫ B ∧
          ι₁ ≫ G = simplexMap ≫ S ≫ (deltaUnderlying 1 (associativeMonoidal q)).ι :=
  isBarConstruction_iff_of_families hE hB h S

/-- For every such pair of bimodules, the relative tensor products over `A` are the same. -/
theorem isRelativeTensorProduct_iff_bimodules (hE : IsOperadMap assocRL.2 q E)
    (hB : IsDeltaAlg (NDelta.cellOverProj DeltaN.two) (associativeMonoidal q) B)
    (h : AreNaturallyEquivalent (simplexMap ≫ barFamilies ≫ E)
      (NDelta.bar ≫ B ≫ pullback.fst q (NDelta.cut 1)))
    (x : (deltaUnderlying 1 (associativeMonoidal q) : SSet.{u}) _⦋0⦌) :
    IsRelativeTensorProduct q E ((associativeUnderlying q).app _ x) ↔
      InfinityCat.IsRelativeTensorProduct (associativeMonoidal q) B x :=
  isRelativeTensorProduct_iff_of_families hE hB h x

end Bimodules

/-! ### The diagram of values -/

section Values

open PropFam

variable {J : Set ℝ} {φ : Set ℝ → Prop} (hφ : ∀ ⦃U V : Set ℝ⦄, U ⊆ V → φ U → φ V)
  (hadd : ∀ {k : ℕ} (I : Fin k → Set ℝ), φ (⋃ i, I i) → ∃ i, φ (I i))

/-- A property of sets that larger sets inherit and that a finite union has only if one of its
members has it is a symmetric monoidal functor from the disc-like open subsets to truth values.  Its
diagram of values has the truth value of the property of `U` at `U`. -/
theorem val_valueDiagram_iff (U : IntervalOp.Disc.{0} J) :
    val ((valueDiagram (IntervalOp.isSymMonFunctor_ofPred (J := J) φ hφ hadd)).app (op ⦋0⦌)
      (nerveEquiv.symm U)) ↔ φ U.down.1 :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨(0 : Fin 1), h⟩⟩

/-- The colimit of these values is the truth value of the assertion that some disc-like open subset
has the property. -/
theorem exists_isColimitCocone_valueDiagram_iff (x : (underlying proj.{1} : SSet.{1}) _⦋0⦌) :
    (∃ c, ι₀ ≫ c = valueDiagram (IntervalOp.isSymMonFunctor_ofPred (J := J) φ hφ hadd) ∧
      IsColimitCocone c x) ↔ (val x ↔ ∃ U, IntervalOp.IsDiscLike J U ∧ φ U) := by
  refine (PropFam.exists_isColimitCocone_iff _ x).trans
    (iff_congr Iff.rfl ⟨fun ⟨k, hk⟩ => ?_, fun ⟨U, hU, h⟩ => ?_⟩)
  · obtain ⟨U, rfl⟩ := nerveEquiv.symm.surjective k
    exact ⟨U.down.1, U.down.2, (val_valueDiagram_iff hφ hadd U).1 hk⟩
  · exact ⟨nerveEquiv.symm ⟨⟨U, hU⟩⟩, (val_valueDiagram_iff hφ hadd ⟨⟨U, hU⟩⟩).2 h⟩

end Values

/-- The values of the functor of connected components are the sets of connected components of the
disc-like open subsets, and an inclusion yields the map between these sets. -/
theorem valueDiagram_components (J : Set ℝ) :
    valueDiagram (IntervalOp.isSymMonFunctor_components J) ≫ (underlying _).ι =
      nerveMap (IntervalOp.Disc.componentsFunctor J ⋙ TypeFam.single) :=
  congrArg nerveMap (IntervalOp.Disc.single_comp_componentsFunctor J)

/-- The identity, as a symmetric monoidal functor, has the disc-like open subsets themselves as its
values, as families with one member. -/
theorem valueDiagram_id (J : Set ℝ) :
    valueDiagram (J := J) (T := 𝟙 (IntervalOp.{u} J).1) ⟨Category.id_comp _, fun _ h => h⟩ ≫
      (underlying _).ι = nerveMap (IntervalOp.Disc.single J) :=
  (Subcomplex.lift_ι _ _).trans (Category.comp_id _)

/-! ### Disc-like sets with both end points and their gaps -/

section Gaps

/-- The subset `U` of `[-1, 1]` *has the gaps* `[s 0, t 0]`, …, `[s a, t a]`: these are disjoint
closed intervals of `(-1, 1)` in increasing order, some of which may be points, and `U` is their
complement. -/
def HasGaps (U : Set ℝ) {a : ℕ} (s t : Fin (a + 1) → ℝ) : Prop :=
  (∀ i, -1 < s i ∧ s i ≤ t i ∧ t i < 1) ∧ (∀ i j, i < j → t i < s j) ∧
    U = Set.Icc (-1) 1 \ ⋃ i, Set.Icc (s i) (t i)

/-- The gaps of a subset, as a configuration of gaps. -/
def HasGaps.data {U : Set ℝ} {a : ℕ} {s t : Fin (a + 1) → ℝ} (h : HasGaps U s t) : GapData :=
  ⟨a, s, t, fun i => (h.1 i).2.1, fun i => (h.1 i).1, fun i => (h.1 i).2.2, h.2.1⟩

/-- The complement of a configuration of gaps. -/
theorem outside_eq (X : GapData) :
    X.outside = Set.Icc (-1) 1 \ ⋃ i, Set.Icc (X.start i) (X.stop i) := by
  ext x
  simp [GapData.outside, or_iff_not_imp_left]

/-- The complement of the gaps of `U` is `U`. -/
theorem HasGaps.outside_data {U : Set ℝ} {a : ℕ} {s t : Fin (a + 1) → ℝ} (h : HasGaps U s t) :
    h.data.outside = U :=
  (outside_eq h.data).trans h.2.2.symm

/-- The disc-like open subsets that contain both end points are those with `a + 1` gaps for some
`a`. -/
theorem bothEnds_iff {U : IntervalOp.Disc.{u} (Set.Icc (-1 : ℝ) 1)} :
    BothEnds U ↔ ∃ (a : ℕ) (s t : Fin (a + 1) → ℝ), HasGaps U.down.1 s t := by
  refine ⟨fun h => ?_, fun ⟨a, s, t, h⟩ => ?_⟩
  · let X := EndsDisc.data ⟨U, h⟩
    exact ⟨X.deg, X.start, X.stop, fun i => ⟨X.neg_one_lt i, X.start_le_stop i, X.stop_lt_one i⟩,
      X.separated, (IntervalModules.outside_data ⟨U, h⟩).symm.trans (outside_eq X)⟩
  · change -1 ∈ U.down.1 ∧ 1 ∈ U.down.1
    rw [← h.outside_data]
    exact (GapData.toDisc.{u} h.data).property

/-- The set `[-1, 0) ∪ (0, 1]` is disc-like and contains both end points. -/
theorem exists_bothEnds : ∃ U : IntervalOp.Disc.{u} (Set.Icc (-1 : ℝ) 1),
    U.down.1 = Set.Ico (-1) 0 ∪ Set.Ioc 0 1 ∧ BothEnds U :=
  ⟨⟨⟨_, IntervalOp.isDiscLike_Ico_union_Ioc (by norm_num) le_rfl (by norm_num)⟩⟩, rfl,
    .inl ⟨le_rfl, by norm_num⟩, .inr ⟨by norm_num, le_rfl⟩⟩

/-- The set `[-1, 1)` is disc-like but does not contain both end points. -/
theorem exists_not_bothEnds : ∃ U : IntervalOp.Disc.{u} (Set.Icc (-1 : ℝ) 1),
    U.down.1 = Set.Ico (-1) 1 ∧ ¬ BothEnds U :=
  ⟨⟨⟨_, (IntervalOp.isBasic_Icc_iff.2 (.inl ⟨1, by norm_num, le_rfl, rfl⟩)).isDiscLike⟩⟩, rfl,
    fun h => lt_irrefl _ h.2.2⟩

/-- A disc-like open subset lies in one that contains both end points exactly when it does not
contain the whole of `(-1, 1)`. -/
theorem exists_le_bothEnds_iff {U : IntervalOp.Disc.{u} (Set.Icc (-1 : ℝ) 1)} :
    (∃ E, BothEnds.{u} E ∧ U.down.1 ⊆ E.down.1) ↔ ¬ Set.Ioo (-1) 1 ⊆ U.down.1 :=
  (exists_congr fun E => and_congr_right fun _ => (⟨fun h => ⟨⟨⟨h⟩⟩⟩, fun ⟨f⟩ => f.down.down⟩ :
    U.down.1 ⊆ E.down.1 ↔ Nonempty (U ⟶ E))).trans RelativeTensor.exists_containsEnds_iff

/-- The subsets that contain both end points are cofinal in the subsets that lie in one of them. -/
theorem isCofinal_bothEnds :
    ∃ h : BothEnds.{u} ≤ fun U => ∃ E, BothEnds E ∧ Nonempty (U ⟶ E),
      InfinityCat.IsCofinal (nerveMap (ObjectProperty.ιOfLE h)) :=
  RelativeTensor.isCofinal_containsEnds

/-- Up to isotopy the subsets that contain both end points are cofinal among all disc-like open
subsets: a cocone under a diagram that sends isotopy equivalences to equivalences is a colimit
cocone exactly when its restriction to the subsets that contain both end points is one. -/
theorem isColimitCocone_bothEnds_iff {W : SSet.{u + 1}} [Quasicategory W]
    {h : nerve (IntervalOp.Disc.{u} (Set.Icc (-1 : ℝ) 1)) ⊗ Δ[1] ⟶ W} {x : W _⦋0⦌}
    (hx : ι₁ ≫ h = SSet.const x)
    (hinv : ∀ {U U' : IntervalOp.Disc.{u} (Set.Icc (-1 : ℝ) 1)} (f : U ⟶ U'),
      IntervalOp.IsIsotopyEquivalence (Set.Icc (-1) 1) U.down.1 U'.down.1 →
        W.IsInvertibleEdge ((ι₀ ≫ h).app (op ⦋1⦌) (ComposableArrows.mk₁ f))) :
    IsColimitCocone (nerveMap BothEnds.ι ▷ Δ[1] ≫ h) x ↔ IsColimitCocone h x :=
  isColimitCocone_containsEnds_iff hx fun f hf => (isInvertibleEdge_iff_edge _).2 (hinv f hf)

/-- The count of gaps sends a subset with `a + 1` gaps to `[a]`, and an inclusion `U ⊆ U'` to the
monotone map in the opposite direction that sends each gap of `U'` to the gap of `U` around it. -/
theorem exists_gaps_eq {U U' : BothEnds.{u}.FullSubcategory} {a a' : ℕ}
    {s t : Fin (a + 1) → ℝ} {s' t' : Fin (a' + 1) → ℝ} (h : HasGaps U.obj.down.1 s t)
    (h' : HasGaps U'.obj.down.1 s' t') (f : U ⟶ U') :
    ∃ φ : Fin (a' + 1) →o Fin (a + 1),
      (∀ j, Set.Icc (s' j) (t' j) ⊆ Set.Icc (s (φ j)) (t (φ j))) ∧
      gaps.{u}.app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
        ComposableArrows.mk₁ (AsSmall.up.map (SimplexCategory.mkHom φ).op) := by
  have key : ∀ {X Y : GapData} (_ : GapData.toDisc X = U) (_ : GapData.toDisc Y = U'),
      ∃ hle : X ≤ Y, gaps.{u}.app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
        ComposableArrows.mk₁ (AsSmall.up.map (SimplexCategory.mkHom (GapData.index hle)).op) := by
    rintro X Y rfl rfl
    have hle : X ≤ Y := by
      have := EndsDisc.data_mono f.hom.down.down
      rwa [GapData.data_toDisc, GapData.data_toDisc] at this
    refine ⟨hle, (congrArg (simplexMap.app (op ⦋1⦌)) (gapsMap_toDisc hle f)).trans ?_⟩
    exact ComposableArrows.ext₁ rfl rfl (by simp; rfl)
  obtain ⟨hle, e⟩ := key (EndsDisc.ext h.outside_data) (EndsDisc.ext h'.outside_data)
  exact ⟨GapData.index hle, fun j => Set.Icc_subset_Icc (GapData.index_spec hle j).1
    (GapData.index_spec hle j).2, e⟩

/-- The count of gaps is the localization of the disc-like open subsets with both end points at the
isotopy equivalences. -/
theorem isLocalizationAt_gaps : SSet.IsLocalizationAt
    (fun e : (nerve BothEnds.{u}.FullSubcategory) _⦋1⦌ => IntervalOp.IsIsotopyEquivalence
      (Set.Icc (-1) 1) (ComposableArrows.left e).obj.down.1 (ComposableArrows.right e).obj.down.1)
    gaps.{u} := by
  have : Quasicategory (NDelta.{u + 1} 1) :=
    inferInstanceAs (Quasicategory (nerve (DeltaN.{u + 1} 1)ᵒᵖ))
  refine isLocalizationAt_of_le (InfinityCat.isLocalizationAt_comp_of_isEquivalence
    isLocalizationAt_gapsMap (isEquivalence_of_isIso simplexMap)) ?_ ?_
  · rintro e ⟨h, h₁, h₂⟩
    obtain ⟨U, U', a, rfl⟩ := ComposableArrows.mk₁_surjective e
    have := (isIsotopyEquivalence_iff_bijective_index (EndsDisc.data_mono a.hom.down.down)).2 ?_
    · rwa [outside_data, outside_data] at this
    · have : IsIso (gapCount.map h) := h₂ ▸ inferInstance
      obtain ⟨ψ, hψ, hψ'⟩ := this
      exact Function.bijective_iff_has_inverse.2
        ⟨(ψ.down.unop 0).toOrderHom, fun i => congrArg (fun φ => (ULift.down φ).unop 0 i) hψ',
          fun i => congrArg (fun φ => (ULift.down φ).unop 0 i) hψ⟩
  · intro e he
    obtain ⟨U, U', a, rfl⟩ := ComposableArrows.mk₁_surjective e
    have hle := EndsDisc.data_mono a.hom.down.down
    have hb : Function.Bijective (IntervalOp.gapMap a.hom.down.down) := by
      rw [← EndsDisc.index_data a.hom.down.down hle]
      refine (isIsotopyEquivalence_iff_bijective_index hle).1 ?_
      rw [outside_data, outside_data]
      exact he
    have : IsIso (SimplexCategory.mkHom (IntervalOp.gapMap a.hom.down.down)) :=
      SimplexCategory.isIso_of_bijective hb
    have e : gaps.{u}.app (op ⦋1⦌) (ComposableArrows.mk₁ a) = ComposableArrows.mk₁
        (AsSmall.up.map (SimplexCategory.mkHom (IntervalOp.gapMap a.hom.down.down)).op) :=
      ComposableArrows.ext₁ rfl rfl (by simp; rfl)
    rw [e]
    exact isInvertibleEdge_nerve_mk₁ _

end Gaps

end ComparisonTheorems.IntervalModules.BarSanity
