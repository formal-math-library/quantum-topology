/-
Tests for E₁-algebras, pairs of modules and relative tensor products on intervals.
-/
import Canon.FactorizationHomology.IntervalAlgebra
import Canon.FactorizationHomology.IntervalAlgebra.Witnesses.Actions
import Canon.FactorizationHomology.IntervalOperad.Sanity
import Canon.FactorizationHomology.Models.IntervalComponents
import Canon.FactorizationHomology.Models.IntervalFirstLabel
import Canon.FactorizationHomology.Models.IntervalCuts
import Canon.FactorizationHomology.Models.IntervalReverse
import Canon.InfinityCat.Equivalence.Sanity
import Canon.InfinityCat.EquivalentOver.Sanity
import Canon.InfinityCat.RelativeTensorProduct.Sanity
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.FactorizationHomology.GapConfiguration
import Canon.Lemmas.FactorizationHomology.IntervalCoCartesian
import Canon.Lemmas.FactorizationHomology.IntervalTruth
import Canon.Lemmas.InfinityCat.ColimitUnique
import Canon.Lemmas.InfinityCat.NerveFibration
import Canon.Lemmas.FurtherNotions.GluedExcision.Models.BarConstruction
import Canon.Lemmas.FurtherNotions.LineAlgebras.Extension
import Canon.Lemmas.FurtherNotions.LineAlgebras.Models.Reparametrisation
import Mathlib.Order.Interval.Set.IsoIoo

/-!
# Tests for algebras on intervals

* Isotopy equivalences: every inclusion of open intervals of the line is one; the inclusion of
  the empty set, or of two intervals in one, or of an open interval in an interval containing
  the end `-1` or the end `1` of `[-1, 1]`, is not.
* The `E₁`-algebras are the algebras over the ∞-operad of little intervals: a map on the families
  of bounded intervals comes from one exactly when it comes from the other, and either is
  determined by this map.
* Algebras with values in truth values, where the tensor product is the disjunction: "`U` is
  not empty" is an `E₁`-algebra; "`0 ∈ U`" takes disjoint unions to disjunctions but is not
  locally constant; the constant value "true" is locally constant but does not take the empty
  set to the unit.  On `[-1, 1]`, "`-1 ∈ U`" is a pair of modules over the unit algebra, with
  left module "true" and right module "false", and "`1 ∈ U`" is one with left module "false"
  and right module "true"; the relative tensor product of each is "true".
* Algebras with values in sets, where the tensor product is the disjoint union, a symmetric
  monoidal ∞-category that is not a poset: the sets of connected components are an
  `E₁`-algebra on the line and a pair of modules on `[-1, 1]`, and the multiplication and the
  action, which merge two components, are not invertible.  The relative tensor product of
  this pair is the one-point set, and not the tensor product of the two modules, which has two
  points.
* Algebras with values in sets with the cartesian product, where an `E₁`-algebra is a monoid:
  for a set `S` of labels, the monoid `Option S` whose product keeps the first factor that is
  not `none` is an `E₁`-algebra on the line, not commutative when `S` has two elements, and
  on `[-1, 1]` it is a pair of modules whose left and right actions differ.  The relative
  tensor product of the monoid with itself over itself is the monoid, by the multiplication, and
  not the product of two copies of it.
* The restriction of an algebra on `[-1, 1]` to the open interval is an `E₁`-algebra, and the
  algebra is a pair of modules over it.
* The pairs of modules are the algebras with a left and a right module: those that an algebra over
  the ∞-operad of these gives on `[-1, 1]`, over the `E₁`-algebra that it gives on the line.  In
  sets they are the monoids with a pointed left set and a pointed right set.
* Neither choice matters: a pair of modules over an `E₁`-algebra is one through every increasing
  bijection of the line onto `(-1, 1)`, and a relative tensor product is a colimit of the values of
  the pair on the disc-like open subsets with both end points, in every symmetric monoidal
  ∞-category, so that it is determined by the pair.
* The order of the line matters: the restriction read through a decreasing bijection of the
  line onto `(-1, 1)` is an `E₁`-algebra as well, and for the algebra of first labels with two
  labels it is not one over which the algebra on `[-1, 1]` is a pair of modules.
* The interval without the point `0` contains both end points and indexes the term `[0]` of the
  bar construction; the open interval `(-1, 1)` does not index a term.  A set with three
  components indexes the term `[1]`, the two inclusions that join its middle component to a
  neighbour are the two different face maps, and the connected components of a set are, naturally
  in the set, the monotone maps from its gaps to `[1]`.
* Every morphism of `Δᵒᵖ` is the count of gaps of an inclusion, in particular the degeneracies,
  and an inclusion that is bijective on gaps is an isotopy equivalence, which an algebra inverts:
  so the values and the maps of the bar construction are those of the pair of modules.
* Relative tensor products in truth values exist and are the disjunctions of the two modules,
  as in every partially ordered set, and agree there with the relative tensor product of the
  monoidal infinity-categories; a cocone exhibits one exactly when it is a colimit cocone
  under the values on all disc-like open subsets, the factorization homology of the interval.
-/

namespace FactorizationHomology

namespace IntervalSanity

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Set
  InfinityCat IntervalOp IntervalOperadSanity

universe u

/-! ### Isotopy equivalences -/

/-- An inclusion of basic intervals of `J` is an isotopy equivalence when the smaller one
contains the ends of `J` that lie in the larger one. -/
theorem isIsotopyEquivalence_of_isBasic {J I I' : Set ℝ} (hI : IsBasic J I) (hI' : IsBasic J I')
    (h : I ⊆ I') (hends : ∀ x ∈ I', IsLeast J x ∨ IsGreatest J x → x ∈ I) :
    IsIsotopyEquivalence J I I' :=
  ⟨1, fun _ => I, fun _ => I', fun _ => ⟨hI, hI', h, hends⟩,
    fun i j hij => absurd (Subsingleton.elim i j) hij, (iUnion_const I).symm,
    (iUnion_const I').symm⟩

/-- Every inclusion of non-empty open intervals of the line is an isotopy equivalence. -/
theorem isIsotopyEquivalence_univ_of_isBasic {I I' : Set ℝ} (hI : IsBasic univ I)
    (hI' : IsBasic univ I') (h : I ⊆ I') : IsIsotopyEquivalence univ I I' :=
  isIsotopyEquivalence_of_isBasic hI hI' h fun x _ hx => by
    rcases hx with hx | hx
    · exact absurd (hx.2 (mem_univ (x - 1))) (by linarith)
    · exact absurd (hx.2 (mem_univ (x + 1))) (by linarith)

/-- In `[-1, 1]`, the inclusion of `[-1, a)` in `[-1, b)` is an isotopy equivalence. -/
theorem isIsotopyEquivalence_Ico {a b : ℝ} (ha : -1 < a) (hab : a ≤ b) (hb : b ≤ 1) :
    IsIsotopyEquivalence (Icc (-1 : ℝ) 1) (Ico (-1) a) (Ico (-1) b) :=
  isIsotopyEquivalence_of_isBasic (isBasic_Icc_iff.2 (Or.inl ⟨a, ha, hab.trans hb, rfl⟩))
    (isBasic_Icc_iff.2 (Or.inl ⟨b, ha.trans_le hab, hb, rfl⟩)) (Ico_subset_Ico_right hab)
    fun x hx hx' => by
      rcases hx' with hx' | hx'
      · have : x = -1 := le_antisymm (hx'.2 (left_mem_Icc.2 (by norm_num))) hx.1
        rw [this]
        exact ⟨le_rfl, ha⟩
      · have : (1 : ℝ) ≤ x := hx'.2 (right_mem_Icc.2 (by norm_num))
        exact absurd hx.2 (not_lt.2 (hb.trans this))

/-- In `[-1, 1]`, the inclusion of the open interval `(0, 1/2)` in `[-1, 1/2)` is not an
isotopy equivalence: the larger interval contains the end `-1`. -/
theorem not_isIsotopyEquivalence_Ioo_Ico :
    ¬ IsIsotopyEquivalence (Icc (-1 : ℝ) 1) (Ioo 0 (1 / 2)) (Ico (-1) (1 / 2)) := by
  rintro ⟨k, I, I', hI, -, hU, hU'⟩
  have h1 : (-1 : ℝ) ∈ ⋃ i, I' i := hU' ▸ ⟨le_rfl, by norm_num⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 h1
  have h2 : (-1 : ℝ) ∈ I i :=
    (hI i).2.2.2 (-1) hi (Or.inl ⟨left_mem_Icc.2 (by norm_num), fun y hy => hy.1⟩)
  have h3 : (-1 : ℝ) ∈ Ioo (0 : ℝ) (1 / 2) := hU ▸ mem_iUnion.2 ⟨i, h2⟩
  exact absurd h3.1 (by norm_num)

/-- In `[-1, 1]`, the inclusion of `(b, 1]` in `(a, 1]` is an isotopy equivalence. -/
theorem isIsotopyEquivalence_Ioc {a b : ℝ} (ha : -1 ≤ a) (hab : a ≤ b) (hb : b < 1) :
    IsIsotopyEquivalence (Icc (-1 : ℝ) 1) (Ioc b 1) (Ioc a 1) :=
  isIsotopyEquivalence_of_isBasic (isBasic_Icc_iff.2 (Or.inr (Or.inr ⟨b, ha.trans hab, hb, rfl⟩)))
    (isBasic_Icc_iff.2 (Or.inr (Or.inr ⟨a, ha, hab.trans_lt hb, rfl⟩))) (Ioc_subset_Ioc_left hab)
    fun x hx hx' => by
      rcases hx' with hx' | hx'
      · have : x ≤ -1 := hx'.2 (left_mem_Icc.2 (by norm_num))
        exact absurd hx.1 (not_lt.2 (this.trans ha))
      · have : x = 1 := le_antisymm hx.2 (hx'.2 (right_mem_Icc.2 (by norm_num)))
        rw [this]
        exact ⟨hb, le_rfl⟩

/-- In `[-1, 1]`, the inclusion of the open interval `(0, 1/2)` in `(0, 1]` is not an isotopy
equivalence: the larger interval contains the end `1`. -/
theorem not_isIsotopyEquivalence_Ioo_Ioc :
    ¬ IsIsotopyEquivalence (Icc (-1 : ℝ) 1) (Ioo 0 (1 / 2)) (Ioc 0 1) := by
  rintro ⟨k, I, I', hI, -, hU, hU'⟩
  have h1 : (1 : ℝ) ∈ ⋃ i, I' i := hU' ▸ ⟨by norm_num, le_rfl⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 h1
  have h2 : (1 : ℝ) ∈ I i :=
    (hI i).2.2.2 1 hi (Or.inr ⟨right_mem_Icc.2 (by norm_num), fun y hy => hy.2⟩)
  have h3 : (1 : ℝ) ∈ Ioo (0 : ℝ) (1 / 2) := hU ▸ mem_iUnion.2 ⟨i, h2⟩
  exact absurd h3.2 (by norm_num)

/-- The inclusion of the empty set in a non-empty set is not an isotopy equivalence. -/
theorem not_isIsotopyEquivalence_empty {J U' : Set ℝ} (h : U'.Nonempty) :
    ¬ IsIsotopyEquivalence J ∅ U' := by
  rintro ⟨k, I, I', hI, -, hU, rfl⟩
  obtain ⟨x, hx⟩ := h
  obtain ⟨i, -⟩ := mem_iUnion.1 hx
  obtain ⟨y, hy⟩ := (hI i).1.2.1
  exact (hU ▸ mem_iUnion.2 ⟨i, hy⟩ : y ∈ (∅ : Set ℝ))

/-- The inclusion of the two intervals `(0, 1)` and `(2, 3)` in the interval `(0, 3)` is not an
isotopy equivalence: the multiplication of an algebra need not be invertible. -/
theorem not_isIsotopyEquivalence_union_Ioo :
    ¬ IsIsotopyEquivalence univ (Ioo (0 : ℝ) 1 ∪ Ioo 2 3) (Ioo 0 3) := by
  rintro ⟨k, I, I', hI, hd, hU, hU'⟩
  have hc : _root_.IsPreconnected (⋃ i, I' i) := hU' ▸ isPreconnected_Ioo
  have h1 : (1 / 2 : ℝ) ∈ ⋃ i, I i := hU ▸ Or.inl ⟨by norm_num, by norm_num⟩
  have h2 : (5 / 2 : ℝ) ∈ ⋃ i, I i := hU ▸ Or.inr ⟨by norm_num, by norm_num⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 h1
  obtain ⟨j, hj⟩ := mem_iUnion.1 h2
  obtain rfl : i = j := eq_of_isPreconnected_iUnion (fun l => (hI l).2.1) hd hc i j
  have h3 : (3 / 2 : ℝ) ∈ I i := (hI i).1.2.2.1.out hi hj ⟨by norm_num, by norm_num⟩
  have h4 : (3 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 ∪ Ioo 2 3 := hU ▸ mem_iUnion.2 ⟨i, h3⟩
  rcases h4 with h4 | h4
  · exact absurd h4.2 (by norm_num)
  · exact absurd h4.1 (by norm_num)

/-- The identity inclusion of a disc-like open subset is an isotopy equivalence. -/
theorem isIsotopyEquivalence_refl {J U : Set ℝ} (hU : IsDiscLike J U) :
    IsIsotopyEquivalence J U U := by
  obtain ⟨k, I, hI, hd, rfl⟩ := hU
  exact ⟨k, I, I, fun i => ⟨hI i, hI i, subset_rfl, fun _ hx _ => hx⟩, hd, rfl, rfl⟩

/-! ### Algebras: general properties -/

section General

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}

/-- An `E₁`-algebra takes its values in a symmetric monoidal ∞-category, and it is a symmetric
monoidal functor that sends every inclusion of non-empty open intervals of the line to an
equivalence. -/
theorem isInvertibleEdge_map_inclEdge_of_isE1Algebra {B : (IntervalOp.{u} univ).1 ⟶ V}
    (hB : IsE1Algebra q B) {I I' : Set ℝ} (hI : IsBasic univ I) (hI' : IsBasic univ I')
    (h : I ⊆ I') :
    IsSymmetricMonoidal q ∧ IsSymMonFunctor (IntervalOp.proj univ) q B ∧
      IsInvertibleEdge ((inclEdge hI.isDiscLike hI'.isDiscLike h).map B) :=
  ⟨hB.1, hB.2.1, hB.2.2 I I' (isIsotopyEquivalence_univ_of_isBasic hI hI' h)⟩

/-- A pair of modules sends the inclusions among the intervals `[-1, a)` to equivalences: the
left module does not depend on the size of the collar of the end `-1`. -/
theorem isInvertibleEdge_map_inclEdge_Ico_of_isModulePair {B : (IntervalOp.{u} univ).1 ⟶ V}
    {T : (IntervalOp.{u} (Icc (-1 : ℝ) 1)).1 ⟶ V} (hT : IsModulePair q B T) {a b : ℝ} (ha : -1 < a)
    (hab : a ≤ b) (hb : b ≤ 1) :
    IsInvertibleEdge ((inclEdge (isIsotopyEquivalence_Ico ha hab hb).isDiscLike_left
      (isIsotopyEquivalence_Ico ha hab hb).isDiscLike_right (Ico_subset_Ico_right hab)).map T) :=
  hT.2.1.2.2 _ _ (isIsotopyEquivalence_Ico ha hab hb)

/-- A pair of modules sends the inclusions among the intervals `(b, 1]` to equivalences: the
right module does not depend on the size of the collar of the end `1`. -/
theorem isInvertibleEdge_map_inclEdge_Ioc_of_isModulePair {B : (IntervalOp.{u} univ).1 ⟶ V}
    {T : (IntervalOp.{u} (Icc (-1 : ℝ) 1)).1 ⟶ V} (hT : IsModulePair q B T) {a b : ℝ} (ha : -1 ≤ a)
    (hab : a ≤ b) (hb : b < 1) :
    IsInvertibleEdge ((inclEdge (isIsotopyEquivalence_Ioc ha hab hb).isDiscLike_left
      (isIsotopyEquivalence_Ioc ha hab hb).isDiscLike_right (Ioc_subset_Ioc_left hab)).map T) :=
  hT.2.1.2.2 _ _ (isIsotopyEquivalence_Ioc ha hab hb)

/-- An increasing bijection from the line onto `(-1, 1)` carries the isotopy equivalences of
the line to isotopy equivalences of `[-1, 1]`. -/
theorem isIsotopyEquivalence_image_orderIso (φ : ℝ ≃o Ioo (-1 : ℝ) 1) {U U' : Set ℝ}
    (h : IsIsotopyEquivalence univ U U') :
    IsIsotopyEquivalence (Icc (-1 : ℝ) 1) ((fun x : ℝ => (φ x : ℝ)) '' U)
      ((fun x : ℝ => (φ x : ℝ)) '' U') := by
  obtain ⟨k, I, I', hI, hd, rfl, rfl⟩ := h
  refine ⟨k, fun i => (fun x : ℝ => (φ x : ℝ)) '' I i, fun i => (fun x : ℝ => (φ x : ℝ)) '' I' i,
    fun i => ⟨(hI i).1.image_orderIso φ, (hI i).2.1.image_orderIso φ, image_mono (hI i).2.2.1,
      ?_⟩, fun i j hij => ?_, image_iUnion, image_iUnion⟩
  · rintro _ ⟨x, -, rfl⟩ hx
    rcases hx with hx | hx
    · exact absurd (hx.2 (left_mem_Icc.2 (by norm_num))) (not_le.2 (φ x).2.1)
    · exact absurd (hx.2 (right_mem_Icc.2 (by norm_num))) (not_le.2 (φ x).2.2)
  · exact (disjoint_image_iff (isOpenEmbedding_coe_orderIso φ).injective).2 (hd hij)

end General

section Restriction

variable {V : SSet.{1}} {q : V ⟶ NFin.{1}}

/-- The restriction to the open interval `(-1, 1)`, read on the line, of an algebra on
`[-1, 1]` is an `E₁`-algebra. -/
theorem isE1Algebra_reparam_comp (φ : ℝ ≃o Ioo (-1 : ℝ) 1)
    {T : (IntervalOp.{0} (Icc (-1 : ℝ) 1)).1 ⟶ V} (hT : IsAlgebra (Icc (-1 : ℝ) 1) q T) :
    IsE1Algebra q (reparam φ ≫ T) := by
  refine ⟨hT.1, ⟨?_, fun e he => ?_⟩, fun U U' h => ?_⟩
  · rw [Category.assoc, hT.2.1.1]
    rfl
  · obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    have hY := (Fam.isCoCartesianEdge_mk₁_iff f).1 he
    have he' : IsCoCartesianEdge (IntervalOp.proj.{0} (Icc (-1 : ℝ) 1))
        ((reparam φ).app _ (ComposableArrows.mk₁ f)) := by
      refine (congrArg (IsCoCartesianEdge (IntervalOp.proj.{0} (Icc (-1 : ℝ) 1)))
        (nerveMap_app_mk₁ (reparamFunctor φ) f)).mpr ?_
      refine (Fam.isCoCartesianEdge_mk₁_iff _).2 fun j => ?_
      exact (congrArg (fun W : Set ℝ => (fun x : ℝ => (φ x : ℝ)) '' W) (hY j)).trans
        (image_iUnion₂ _ _)
    exact hT.2.1.2 _ he'
  · have h' := hT.2.2 _ _ (isIsotopyEquivalence_image_orderIso φ h)
    refine isInvertibleEdge_of_edge_eq ?_ h'
    exact (congrArg (T.app _) (nerveMap_app_mk₁ (reparamFunctor φ)
      (Fam.homMk (X := Fam.single h.isDiscLike_left) (Y := Fam.single h.isDiscLike_right) some
        ⟨fun i i' _ _ _ hne => absurd (Subsingleton.elim i i') hne,
          fun _ _ _ => h.subset⟩))).symm

/-- An algebra on `[-1, 1]` is a pair of modules over the `E₁`-algebra of its restriction to
the open interval `(-1, 1)`. -/
theorem isModulePair_reparam_comp (φ : ℝ ≃o Ioo (-1 : ℝ) 1)
    {T : (IntervalOp.{0} (Icc (-1 : ℝ) 1)).1 ⟶ V} (hT : IsAlgebra (Icc (-1 : ℝ) 1) q T) :
    IsModulePair q (reparam φ ≫ T) T :=
  have := hT.1.isCoCartesianFibration.1
  ⟨isE1Algebra_reparam_comp φ hT, hT, φ, EquivalentOverSanity.areNaturallyEquivalentOver_refl _ _⟩

end Restriction

/-! ### Algebras with values in truth values -/

section TruthValues

variable {J : Set ℝ}

/-- The map of a property `φ` sends the one-member family `U` to the one-member family of the
truth value `φ U`. -/
theorem ofPred_app_pt (φ : Set ℝ → Prop) (hφ : ∀ ⦃U V : Set ℝ⦄, U ⊆ V → φ U → φ V) {U : Set ℝ}
    (hU : IsDiscLike J U) :
    (ofPred φ hφ).app _ (pt hU) = nerveEquiv.symm (PropFam.of.{1} fun _ : Fin 1 => φ U) :=
  rfl

/-- The map of a property `φ` to truth values is an algebra on `J` exactly when it is a
symmetric monoidal functor and `φ U'` implies `φ U` for every isotopy equivalence
`U ⊆ U'`. -/
theorem isAlgebra_ofPred_iff (φ : Set ℝ → Prop) (hφ : ∀ ⦃U V : Set ℝ⦄, U ⊆ V → φ U → φ V) :
    IsAlgebra J PropFam.proj.{1} (ofPred φ hφ) ↔
      IsSymMonFunctor (IntervalOp.proj J) PropFam.proj.{1} (ofPred φ hφ) ∧
        ∀ U U', IsIsotopyEquivalence J U U' → φ U' → φ U :=
  (and_iff_right PropFam.isSymmetricMonoidal_proj).trans
    (and_congr Iff.rfl (forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
      isInvertibleEdge_map_inclEdge_ofPred_iff hφ _ _ _))

/-- "`U` is not empty" is an `E₁`-algebra in truth values: the algebra "true", whose
multiplication is the disjunction. -/
theorem isE1Algebra_ofPred_nonempty :
    IsE1Algebra PropFam.proj.{1}
      (ofPred (fun U : Set ℝ => U.Nonempty) fun _ _ h hU => hU.mono h) := by
  refine (isAlgebra_ofPred_iff _ _).2 ⟨isSymMonFunctor_ofPred _ _ fun I hI => ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hI
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact ⟨i, x, hi⟩
  · rintro U U' ⟨k, I, I', hI, -, rfl, rfl⟩ ⟨x, hx⟩
    obtain ⟨i, -⟩ := mem_iUnion.1 hx
    obtain ⟨y, hy⟩ := (hI i).1.2.1
    exact ⟨y, mem_iUnion.2 ⟨i, hy⟩⟩

/-- "`0 ∈ U`" is a symmetric monoidal functor from the disc-like open subsets of the line to
truth values: it takes disjoint unions to disjunctions. -/
theorem isSymMonFunctor_ofPred_zero_mem :
    IsSymMonFunctor (IntervalOp.proj univ) PropFam.proj.{1}
      (ofPred (fun U : Set ℝ => (0 : ℝ) ∈ U) fun _ _ h hU => h hU) :=
  isSymMonFunctor_ofPred _ _ fun _ hI => mem_iUnion.1 hI

/-- "`0 ∈ U`" is not an `E₁`-algebra: it is not locally constant, since the inclusion of
`(1, 2)` in `(-1, 2)` is not sent to an equivalence. -/
theorem not_isE1Algebra_ofPred_zero_mem :
    ¬ IsE1Algebra PropFam.proj.{1}
      (ofPred (fun U : Set ℝ => (0 : ℝ) ∈ U) fun _ _ h hU => h hU) := by
  intro h
  have h1 := ((isAlgebra_ofPred_iff _ _).1 h).2 (Ioo 1 2) (Ioo (-1) 2)
    (isIsotopyEquivalence_univ_of_isBasic (isBasic_univ_Ioo (by norm_num))
      (isBasic_univ_Ioo (by norm_num)) (Ioo_subset_Ioo_left (by norm_num)))
    ⟨by norm_num, by norm_num⟩
  exact absurd h1.1 (by norm_num)

/-- The constant value "true" is not a symmetric monoidal functor, and so not an algebra: it
does not take the empty set to the unit "false". -/
theorem not_isSymMonFunctor_ofPred_true :
    ¬ IsSymMonFunctor (IntervalOp.proj J) PropFam.proj.{1}
      (ofPred (fun _ : Set ℝ => True) fun _ _ _ h => h) := by
  intro h
  let X : Fam.{0} J := Fam.of fun i : Fin 0 => i.elim0
  let f : X ⟶ Fam.single (isDiscLike_empty J) :=
    Fam.homMk (fun i => i.elim0) ⟨fun i => i.elim0, fun i => i.elim0⟩
  have hf : IsCoCartesianEdge (IntervalOp.proj.{0} J) (ComposableArrows.mk₁ f) :=
    (Fam.isCoCartesianEdge_mk₁_iff f).2 fun j => by
      refine (Set.eq_empty_of_forall_notMem fun x hx => ?_).symm
      obtain ⟨i, -⟩ := mem_iUnion.1 hx
      exact i.elim0
  have h1 := (congrArg (IsCoCartesianEdge PropFam.proj.{1})
    (nerveMap_app_mk₁ (Fam.predFunctor (fun _ : Set ℝ => True) fun _ _ _ h => h) f)).mp
    (h.2 _ hf)
  obtain ⟨a, -⟩ := ((PropFam.isCoCartesianEdge_iff _).1 h1 (0 : Fin 1)).1 trivial
  exact a.elim0

/-- The constant value "true" is not an `E₁`-algebra, although it lies over the nerve of
pointed finite sets and sends every inclusion to an equivalence: an algebra takes the empty
set to the unit. -/
theorem not_isE1Algebra_ofPred_true :
    ¬ IsE1Algebra PropFam.proj.{1} (ofPred (fun _ : Set ℝ => True) fun _ _ _ h => h) :=
  fun h => not_isSymMonFunctor_ofPred_true h.2.1

/-- "`-1 ∈ U`" is an algebra on `[-1, 1]` with values in truth values. -/
theorem isAlgebra_ofPred_left :
    IsAlgebra (Icc (-1 : ℝ) 1) PropFam.proj.{1}
      (ofPred (fun U : Set ℝ => (-1 : ℝ) ∈ U) fun _ _ h hU => h hU) := by
  refine (isAlgebra_ofPred_iff _ _).2 ⟨isSymMonFunctor_ofPred _ _ fun _ hI => mem_iUnion.1 hI, ?_⟩
  rintro U U' ⟨k, I, I', hI, -, rfl, rfl⟩ hx
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  exact mem_iUnion.2 ⟨i, (hI i).2.2.2 (-1) hi
    (Or.inl ⟨left_mem_Icc.2 (by norm_num), fun y hy => hy.1⟩)⟩

/-- "`-1 ∈ U`" is a pair of modules, over the `E₁`-algebra of its restriction to the open
interval: the left module, its value on `[-1, 1)`, is "true", the right module, its value on
`(-1, 1]`, is "false", and the algebra is "false", the unit. -/
theorem isModulePair_ofPred_left (φ₀ : ℝ ≃o Ioo (-1 : ℝ) 1) :
    IsModulePair PropFam.proj.{1}
        (reparam φ₀ ≫ ofPred (fun U : Set ℝ => (-1 : ℝ) ∈ U) fun _ _ h hU => h hU)
        (ofPred (fun U : Set ℝ => (-1 : ℝ) ∈ U) fun _ _ h hU => h hU) ∧
      (-1 : ℝ) ∈ Ico (-1 : ℝ) 1 ∧ (-1 : ℝ) ∉ Ioc (-1 : ℝ) 1 ∧
      ∀ U : Set ℝ, (-1 : ℝ) ∉ (fun x : ℝ => (φ₀ x : ℝ)) '' U :=
  ⟨isModulePair_reparam_comp φ₀ isAlgebra_ofPred_left, ⟨le_rfl, by norm_num⟩,
    fun h => lt_irrefl _ h.1, fun U ⟨x, _, hx⟩ =>
      absurd (φ₀ x).2.1 (by rw [show (φ₀ x : ℝ) = -1 from hx]; exact lt_irrefl _)⟩

/-- "`1 ∈ U`" is an algebra on `[-1, 1]` with values in truth values. -/
theorem isAlgebra_ofPred_right :
    IsAlgebra (Icc (-1 : ℝ) 1) PropFam.proj.{1}
      (ofPred (fun U : Set ℝ => (1 : ℝ) ∈ U) fun _ _ h hU => h hU) := by
  refine (isAlgebra_ofPred_iff _ _).2 ⟨isSymMonFunctor_ofPred _ _ fun _ hI => mem_iUnion.1 hI, ?_⟩
  rintro U U' ⟨k, I, I', hI, -, rfl, rfl⟩ hx
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  exact mem_iUnion.2 ⟨i, (hI i).2.2.2 1 hi
    (Or.inr ⟨right_mem_Icc.2 (by norm_num), fun y hy => hy.2⟩)⟩

/-- "`1 ∈ U`" is a pair of modules, over the `E₁`-algebra of its restriction to the open
interval: the right module, its value on `(-1, 1]`, is "true", the left module, its value on
`[-1, 1)`, is "false", and the algebra is "false", the unit.  The right module is not the
algebra: the inclusion of the open interval `(0, 1/2)` in `(0, 1]`, the unit map of the right
module, is not sent to an equivalence. -/
theorem isModulePair_ofPred_right (φ₀ : ℝ ≃o Ioo (-1 : ℝ) 1) :
    IsModulePair PropFam.proj.{1}
        (reparam φ₀ ≫ ofPred (fun U : Set ℝ => (1 : ℝ) ∈ U) fun _ _ h hU => h hU)
        (ofPred (fun U : Set ℝ => (1 : ℝ) ∈ U) fun _ _ h hU => h hU) ∧
      (1 : ℝ) ∈ Ioc (-1 : ℝ) 1 ∧ (1 : ℝ) ∉ Ico (-1 : ℝ) 1 ∧
      (∀ U : Set ℝ, (1 : ℝ) ∉ (fun x : ℝ => (φ₀ x : ℝ)) '' U) ∧
      ¬ IsInvertibleEdge ((inclEdge.{0}
        (isBasic_Icc_iff.2 (Or.inr (Or.inl
          ⟨0, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩))).isDiscLike
        (isBasic_Icc_iff.2 (Or.inr (Or.inr ⟨0, by norm_num, by norm_num, rfl⟩))).isDiscLike
        (fun x hx => ⟨hx.1, by linarith [hx.2]⟩ : Ioo (0 : ℝ) (1 / 2) ⊆ Ioc 0 1)).map
        (ofPred (fun U : Set ℝ => (1 : ℝ) ∈ U) fun _ _ h hU => h hU)) :=
  ⟨isModulePair_reparam_comp φ₀ isAlgebra_ofPred_right, ⟨by norm_num, le_rfl⟩,
    fun h => lt_irrefl _ h.2, fun U ⟨x, _, hx⟩ =>
      absurd (φ₀ x).2.2 (by rw [show (φ₀ x : ℝ) = 1 from hx]; exact lt_irrefl _),
    fun h => absurd (((isInvertibleEdge_map_inclEdge_ofPred_iff _ _ _ _).1 h)
      ⟨by norm_num, le_rfl⟩).2 (by norm_num)⟩

/-- "`U` is not empty" on the line and "`-1 ∈ U`" on `[-1, 1]` are not a pair of modules over
an algebra: the restriction of the second to the open interval is the unit algebra "false",
which is not equivalent to the algebra "true". -/
theorem not_isModulePair_nonempty_left :
    ¬ IsModulePair PropFam.proj.{1}
      (ofPred (fun U : Set ℝ => U.Nonempty) fun _ _ h hU => hU.mono h)
      (ofPred (fun U : Set ℝ => (-1 : ℝ) ∈ U) fun _ _ h hU => h hU) := by
  rintro ⟨-, -, φ₀, h⟩
  obtain ⟨e, he⟩ := (EquivalentOverSanity.areNaturallyEquivalentOver_nerveMap_iff PropFam.index
    (F := Fam.predFunctor (fun U : Set ℝ => U.Nonempty) fun _ _ h hU => hU.mono h)
    (G := reparamFunctor φ₀ ⋙
      Fam.predFunctor (fun U : Set ℝ => (-1 : ℝ) ∈ U) fun _ _ h hU => h hU)).1 h
  obtain ⟨h1, hm⟩ := he (Fam.single isBasic_univ_univ.isDiscLike)
  have h0 : (e.hom.app (Fam.single isBasic_univ_univ.isDiscLike)).1 (0 : Fin 1) =
      some (0 : Fin 1) :=
    (congrFun hm (0 : Fin 1)).trans (FinPtd.eqToHom_apply h1 (0 : Fin 1))
  obtain ⟨x, -, hx⟩ : (-1 : ℝ) ∈ (fun x : ℝ => (φ₀ x : ℝ)) '' univ :=
    (e.hom.app (Fam.single isBasic_univ_univ.isDiscLike)).2 (0 : Fin 1) (0 : Fin 1) h0
      univ_nonempty
  exact absurd (φ₀ x).2.1 (by rw [show (φ₀ x : ℝ) = -1 from hx]; exact lt_irrefl _)

/-- "`U` is not empty" on `[-1, 1]` is a pair of modules over the `E₁`-algebra "`U` is not
empty" on the line: the algebra "true" with its left and right module "true". -/
theorem isModulePair_ofPred_nonempty :
    IsModulePair PropFam.proj.{1}
      (ofPred (fun U : Set ℝ => U.Nonempty) fun _ _ h hU => hU.mono h)
      (ofPred (fun U : Set ℝ => U.Nonempty) fun _ _ h hU => hU.mono h) := by
  refine ⟨isE1Algebra_ofPred_nonempty, (isAlgebra_ofPred_iff _ _).2
    ⟨isSymMonFunctor_ofPred _ _ fun I hI => ?_, ?_⟩, orderIsoIooNegOneOne ℝ, ?_⟩
  · obtain ⟨x, hx⟩ := hI
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact ⟨i, x, hi⟩
  · rintro U U' ⟨k, I, I', hI, -, rfl, rfl⟩ ⟨x, hx⟩
    obtain ⟨i, -⟩ := mem_iUnion.1 hx
    obtain ⟨y, hy⟩ := (hI i).1.2.1
    exact ⟨y, mem_iUnion.2 ⟨i, hy⟩⟩
  · refine (EquivalentOverSanity.areNaturallyEquivalentOver_nerveMap_iff PropFam.index
      (F := Fam.predFunctor (fun U : Set ℝ => U.Nonempty) fun _ _ h hU => hU.mono h)
      (G := reparamFunctor (orderIsoIooNegOneOne ℝ) ⋙
        Fam.predFunctor (fun U : Set ℝ => U.Nonempty) fun _ _ h hU => hU.mono h)).2
      ⟨NatIso.ofComponents (fun X =>
        { hom := ⟨some, fun i j hij hi => Option.some.inj hij ▸ hi.image _⟩
          inv := ⟨some, fun i j hij hi => Option.some.inj hij ▸ hi.of_image⟩
          hom_inv_id := rfl
          inv_hom_id := rfl }) fun f => Subtype.ext (funext fun i => ?_), fun X => ⟨rfl, rfl⟩⟩
    exact Option.bind_fun_some _

end TruthValues

/-! ### Algebras with values in sets: connected components -/

section Components

/-- An inclusion of disc-like open subsets that is an isotopy equivalence induces a bijection
between the sets of connected components. -/
theorem bijective_connectedComponentsMap_of_isIsotopyEquivalence {J U U' : Set ℝ}
    (h : IsIsotopyEquivalence J U U') :
    Function.Bijective (continuous_inclusion h.subset).connectedComponentsMap := by
  obtain ⟨k, I, I', hI, hd, hU, hU'⟩ := id h
  refine ⟨fun c c' hcc => ?_, fun d => ?_⟩
  · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c'
    have h1 : uIcc (x : ℝ) y ⊆ U' := (connectedComponents_mk_eq_mk_iff
      (Set.inclusion h.subset x) (Set.inclusion h.subset y)).1 hcc
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hU.subset x.2)
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hU.subset y.2)
    have h2 : uIcc (x : ℝ) y ⊆ I' i :=
      subset_of_isPreconnected_of_subset_iUnion (fun l => (hI l).2.1.2.2.2.1) hd
        isPreconnected_uIcc (h1.trans hU'.subset) left_mem_uIcc ((hI i).2.2.1 hi)
    obtain rfl : i = j := by
      by_contra hne
      exact Set.disjoint_left.1 (hd hne) (h2 right_mem_uIcc) ((hI j).2.2.1 hj)
    exact (connectedComponents_mk_eq_mk_iff x y).2
      (((hI i).1.2.2.1.uIcc_subset hi hj).trans ((subset_iUnion I i).trans hU.superset))
  · obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe d
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hU'.subset y.2)
    obtain ⟨x, hx⟩ := (hI i).1.2.1
    refine ⟨ConnectedComponents.mk ⟨x, hU.superset (mem_iUnion.2 ⟨i, hx⟩)⟩, ?_⟩
    exact (connectedComponents_mk_eq_mk_iff _ y).2
      (((hI i).2.1.2.2.1.uIcc_subset ((hI i).2.2.1 hx) hi).trans
        ((subset_iUnion I' i).trans hU'.superset))

/-- The sets of connected components are an algebra on every `J` with values in the sets with
disjoint unions: the connected components of a disjoint union are those of its members, and an
isotopy equivalence is a bijection on connected components. -/
theorem isAlgebra_components (J : Set ℝ) : IsAlgebra J TypeFam.proj (components J) :=
  ⟨TypeFam.isSymmetricMonoidal_proj, isSymMonFunctor_components J, fun _ _ h =>
    (isInvertibleEdge_map_inclEdge_components_iff _ _ _).2
      (bijective_connectedComponentsMap_of_isIsotopyEquivalence h)⟩

/-- The sets of connected components are an `E₁`-algebra in the sets with disjoint unions, a
symmetric monoidal ∞-category that is not a poset: the algebra of the one-point set, the set
of components of an interval.  Its multiplication, the edge of the inclusion of the two
intervals `(0, 1)` and `(2, 3)` in the interval `(0, 3)`, sends two points to one and is not
invertible. -/
theorem isE1Algebra_components :
    IsE1Algebra TypeFam.proj (components univ) ∧
      ∀ (hU : IsDiscLike univ (Ioo (0 : ℝ) 1 ∪ Ioo 2 3)) (hU' : IsDiscLike univ (Ioo (0 : ℝ) 3))
        (h : Ioo (0 : ℝ) 1 ∪ Ioo 2 3 ⊆ Ioo 0 3),
        ¬ IsInvertibleEdge ((inclEdge hU hU' h).map (components univ)) := by
  refine ⟨isAlgebra_components univ, fun hU hU' h => ?_⟩
  refine not_isInvertibleEdge_map_inclEdge_components hU hU' h (x := 1 / 2) (y := 5 / 2)
    (z := 3 / 2) (Or.inl ⟨by norm_num, by norm_num⟩) (Or.inr ⟨by norm_num, by norm_num⟩)
    (fun z hz => ?_) (mem_uIcc.2 (Or.inl ⟨by norm_num, by norm_num⟩)) fun hz => ?_
  · rw [uIcc_of_le (by norm_num)] at hz
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  · rcases hz with hz | hz
    · exact absurd hz.2 (by norm_num)
    · exact absurd hz.1 (by norm_num)

/-- On `[-1, 1]`, the sets of connected components are a pair of modules in the sets with
disjoint unions, over the `E₁`-algebra of their restriction to the open interval: the algebra
and its two modules are one-point sets.  The action on the left module, the edge of the
inclusion of `[-1, -1/2)` and `(0, 1/2)` in `[-1, 1/2)`, sends two points to one and is not
invertible. -/
theorem isModulePair_components (φ₀ : ℝ ≃o Ioo (-1 : ℝ) 1) :
    IsModulePair TypeFam.proj (reparam φ₀ ≫ components (Icc (-1 : ℝ) 1))
        (components (Icc (-1 : ℝ) 1)) ∧
      ∀ (hU : IsDiscLike (Icc (-1 : ℝ) 1) (Ico (-1 : ℝ) (-1 / 2) ∪ Ioo 0 (1 / 2)))
        (hU' : IsDiscLike (Icc (-1 : ℝ) 1) (Ico (-1 : ℝ) (1 / 2)))
        (h : Ico (-1 : ℝ) (-1 / 2) ∪ Ioo 0 (1 / 2) ⊆ Ico (-1) (1 / 2)),
        ¬ IsInvertibleEdge ((inclEdge hU hU' h).map (components (Icc (-1 : ℝ) 1))) := by
  refine ⟨isModulePair_reparam_comp φ₀ (isAlgebra_components _), fun hU hU' h => ?_⟩
  refine not_isInvertibleEdge_map_inclEdge_components hU hU' h (x := -1) (y := 1 / 4)
    (z := -1 / 4) (Or.inl ⟨le_rfl, by norm_num⟩) (Or.inr ⟨by norm_num, by norm_num⟩)
    (fun z hz => ?_) (mem_uIcc.2 (Or.inl ⟨by norm_num, by norm_num⟩)) fun hz => ?_
  · rw [uIcc_of_le (by norm_num)] at hz
    exact ⟨hz.1, by linarith [hz.2]⟩
  · rcases hz with hz | hz
    · exact absurd hz.2 (by norm_num)
    · exact absurd hz.1 (by norm_num)

end Components

/-! ### The gaps of a disc-like set -/

section GapTests

variable {a b c d : ℝ}

/-- The set `[-1, a) ∪ (b, 1]` has one gap, that starts at `a`. -/
theorem gapStarts_Ico_union_Ioc (ha : -1 < a) (hab : a ≤ b) (hb : b < 1) :
    gapStarts (Ico (-1) a ∪ Ioc b 1) = {a} := by
  ext x
  constructor
  · rintro ⟨hx, hxU, y, hy, hsub⟩
    have h1 : a ≤ x := not_lt.1 fun h => hxU (Or.inl ⟨hx.1, h⟩)
    refine (eq_or_lt_of_le h1).elim Eq.symm fun hlt => absurd hx.2 ?_
    obtain ⟨v, hv1, hv2⟩ := exists_between (max_lt hlt hy)
    rcases hsub ⟨(le_max_right _ _).trans_lt hv1, hv2⟩ with h | h
    · exact absurd h.2 (not_lt.2 ((le_max_left _ _).trans_lt hv1).le)
    · exact absurd (Or.inr ⟨h.1.trans hv2, hx.2⟩) hxU
  · rintro rfl
    exact ⟨⟨ha.le, hab.trans hb.le⟩, fun h => h.elim (fun h => lt_irrefl _ h.2)
      (fun h => absurd h.1 (not_lt.2 hab)), -1, ha, fun v hv => Or.inl ⟨hv.1.le, hv.2⟩⟩

/-- The set `[-1, a) ∪ (b, c) ∪ (d, 1]` has two gaps, that start at `a` and at `c`. -/
theorem gapStarts_Ico_union_Ioo_union_Ioc (ha : -1 < a) (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d)
    (hd : d < 1) : gapStarts (Ico (-1) a ∪ Ioo b c ∪ Ioc d 1) = {a, c} := by
  ext x
  constructor
  · rintro ⟨hx, hxU, y, hy, hsub⟩
    have h1 : a ≤ x := not_lt.1 fun h => hxU (Or.inl (Or.inl ⟨hx.1, h⟩))
    refine (eq_or_lt_of_le h1).elim (fun h => Or.inl h.symm) fun hlt => Or.inr ?_
    obtain ⟨v, hv1, hv2⟩ := exists_between (max_lt hlt hy)
    have hcx : c ≤ x := not_lt.1 fun h => by
      rcases hsub ⟨(le_max_right _ _).trans_lt hv1, hv2⟩ with (h' | h') | h'
      · exact absurd h'.2 (not_lt.2 ((le_max_left _ _).trans_lt hv1).le)
      · exact hxU (Or.inl (Or.inr ⟨h'.1.trans hv2, h⟩))
      · exact hxU (Or.inr ⟨h'.1.trans hv2, hx.2⟩)
    refine (eq_or_lt_of_le hcx).elim Eq.symm fun hlt' => absurd hx.2 ?_
    obtain ⟨w, hw1, hw2⟩ := exists_between (max_lt hlt' hy)
    rcases hsub ⟨(le_max_right _ _).trans_lt hw1, hw2⟩ with (h | h) | h
    · linarith [h.2, le_max_left c y]
    · linarith [h.2, le_max_left c y]
    · exact absurd (Or.inr ⟨h.1.trans hw2, hx.2⟩) hxU
  · rintro (rfl | rfl)
    · refine ⟨⟨ha.le, by linarith⟩, ?_, -1, ha, fun v hv => Or.inl (Or.inl ⟨hv.1.le, hv.2⟩)⟩
      rintro ((h | h) | h)
      · exact lt_irrefl _ h.2
      · linarith [h.1]
      · linarith [h.1]
    · refine ⟨⟨by linarith, by linarith⟩, ?_, b, hbc, fun v hv => Or.inl (Or.inr hv)⟩
      rintro ((h | h) | h)
      · linarith [h.2]
      · exact lt_irrefl _ h.2
      · linarith [h.1]

/-- A set with one gap indexes the term `[0]` of the bar construction and a set with two gaps
the term `[1]`. -/
theorem gaps_obj_eq (U : Disc.containsEnds.{0}.FullSubcategory) :
    (U.obj.down.1 = Ico (-1 : ℝ) 0 ∪ Ioc 0 1 →
        Disc.gaps.obj U = op (DeltaN.of fun _ => ⦋0⦌)) ∧
      (U.obj.down.1 = Ico (-1 : ℝ) (-1 / 2) ∪ Ioo (-1 / 4) (1 / 4) ∪ Ioc (1 / 2) 1 →
        Disc.gaps.obj U = op (DeltaN.of fun _ => ⦋1⦌)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' : gapDegree U.obj.down.1 = 0 := by
      rw [gapDegree, h, gapStarts_Ico_union_Ioc (by norm_num) le_rfl (by norm_num),
        Set.ncard_singleton]
    exact congrArg (fun n => op (DeltaN.of fun _ : Fin 1 => ⦋n⦌)) h'
  · have h' : gapDegree U.obj.down.1 = 1 := by
      rw [gapDegree, h, gapStarts_Ico_union_Ioo_union_Ioc (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num), Set.ncard_pair (by norm_num)]
    exact congrArg (fun n => op (DeltaN.of fun _ : Fin 1 => ⦋n⦌)) h'

/-- The two inclusions that join the middle component of `[-1, a) ∪ (b, c) ∪ (d, 1]` to one of
its neighbours are the two face maps: the only gap that is left is the first when the middle
component joins the last, and the second when it joins the first. -/
theorem gaps_map_face (U E E' : Disc.containsEnds.{0}.FullSubcategory) (f : U ⟶ E) (g : U ⟶ E')
    (ha : -1 < a) (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d) (hd : d < 1)
    (hU : U.obj.down.1 = Ico (-1) a ∪ Ioo b c ∪ Ioc d 1)
    (hE : E.obj.down.1 = Ico (-1) a ∪ Ioc b 1) (hE' : E'.obj.down.1 = Ico (-1) c ∪ Ioc d 1) :
    (∀ i, (((Disc.gaps.map f).unop 0).toOrderHom i : ℕ) = 0) ∧
      ∀ i, (((Disc.gaps.map g).unop 0).toOrderHom i : ℕ) = 1 := by
  have hS : gapStarts U.obj.down.1 = {a, c} :=
    hU ▸ gapStarts_Ico_union_Ioo_union_Ioc ha hab hbc hcd hd
  have hac : a < c := hab.trans_lt hbc
  have hn : gapDegree U.obj.down.1 = 1 := by rw [gapDegree, hS, Set.ncard_pair hac.ne]
  have hval : ∀ j : Fin (gapDegree U.obj.down.1 + 1),
      ((j : ℕ) = 0 → gapStart U j = a) ∧ ((j : ℕ) = 1 → gapStart U j = c) := by
    have h01 : ∀ i j : Fin (gapDegree U.obj.down.1 + 1), (i : ℕ) = 0 → (j : ℕ) = 1 →
        gapStart U i = a ∧ gapStart U j = c := by
      intro i j hi hj
      have hlt := (gapStart U).strictMono (show i < j by rw [Fin.lt_def]; omega)
      have h1 : gapStart U i = a ∨ gapStart U i = c :=
        (Set.ext_iff.1 hS _).1 (gapStart_mem U i)
      have h2 : gapStart U j = a ∨ gapStart U j = c :=
        (Set.ext_iff.1 hS _).1 (gapStart_mem U j)
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact absurd hlt (by rw [h1, h2]; exact lt_irrefl _)
      · exact ⟨h1, h2⟩
      · exact absurd hlt (by rw [h1, h2]; exact not_lt.2 hac.le)
      · exact absurd hlt (by rw [h1, h2]; exact lt_irrefl _)
    exact fun j => ⟨fun h => (h01 j ⟨1, by omega⟩ h rfl).1,
      fun h => (h01 ⟨0, by omega⟩ j rfl h).2⟩
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have hi : gapStart E i = a :=
      (Set.ext_iff.1 ((congrArg gapStarts hE).trans
        (gapStarts_Ico_union_Ioc ha hab (by linarith))) _).1 (gapStart_mem E i)
    have h1 := gapIndex_spec (U := U) (gapStart_mem E i).1
      fun hm => (gapStart_mem E i).2.1 (f.hom.down.down hm)
    change (gapMap f.hom.down.down i : ℕ) = 0
    by_contra hne
    have hlt := (gapMap f.hom.down.down i).isLt
    have hc := (hval (gapMap f.hom.down.down i)).2 (by omega)
    have hle : gapStart U (gapMap f.hom.down.down i) ≤ gapStart E i := h1.1
    linarith
  · have hi : gapStart E' i = c :=
      (Set.ext_iff.1 ((congrArg gapStarts hE').trans
        (gapStarts_Ico_union_Ioc (by linarith) hcd hd)) _).1 (gapStart_mem E' i)
    have h1 := gapIndex_spec (U := U) (gapStart_mem E' i).1
      fun hm => (gapStart_mem E' i).2.1 (g.hom.down.down hm)
    change (gapMap g.hom.down.down i : ℕ) = 1
    by_contra hne
    have hlt := (gapMap g.hom.down.down i).isLt
    have hc := (hval (gapMap g.hom.down.down i)).1 (by omega)
    have hd' : Disjoint (Icc (gapStart U (gapMap g.hom.down.down i)) (gapStart E' i))
        U.obj.down.1 := h1.2
    obtain ⟨v, hv1, hv2⟩ := exists_between hbc
    refine Set.disjoint_left.1 hd'
      (show v ∈ Icc (gapStart U (gapMap g.hom.down.down i)) (gapStart E' i) from
        ⟨by linarith, by linarith⟩) ?_
    rw [hU]
    exact Or.inl (Or.inr ⟨hv1, hv2⟩)

/-- Every monotone map is the map of gaps of an inclusion of sets with both end points. -/
theorem exists_gapMap_eq (n m : ℕ) (φ : Fin (m + 1) →o Fin (n + 1)) :
    ∃ (U U' : Disc.containsEnds.{0}.FullSubcategory) (a : U ⟶ U'),
      gapDegree U.obj.down.1 = n ∧ ∃ hm : gapDegree U'.obj.down.1 = m,
        ∀ i, (gapMap a.hom.down.down i : ℕ) = φ (Fin.cast (by rw [hm]) i) := by
  obtain ⟨L, hL⟩ : ∃ L, L = 2 * ((n : ℝ) + 1) * ((m : ℝ) + 1) + 2 := ⟨_, rfl⟩
  have hn : ∀ i : Fin (n + 1), ((i : ℕ) : ℝ) + 1 ≤ (n : ℝ) + 1 := fun i => by
    exact_mod_cast i.isLt
  have hm0 : ∀ j : Fin (m + 1), ((j : ℕ) : ℝ) + 1 ≤ (m : ℝ) + 1 := fun j => by
    exact_mod_cast j.isLt
  have hpos : (0 : ℝ) < L := by rw [hL]; positivity
  let s : ℝ → ℝ := fun t => -1 + 2 * (t + 1) / L
  have hs : ∀ {t t' : ℝ}, t ≤ t' → s t ≤ s t' := fun h => by simp only [s]; gcongr
  have hs' : ∀ {t t' : ℝ}, t < t' → s t < s t' := fun h => by simp only [s]; gcongr
  have hs0 : ∀ {t : ℝ}, 0 ≤ t → -1 < s t := fun h => by
    have h' : 0 < 2 * (_ + 1) / L := div_pos (by linarith) hpos
    simp only [s]
    linarith
  have hs1 : ∀ {t : ℝ}, t + 2 ≤ L → s t < 1 := fun {t} h => by
    have h' : 2 * (t + 1) / L < 2 := by rw [div_lt_iff₀ hpos]; linarith
    simp only [s]
    linarith
  let M : ℝ := (m : ℝ) + 1
  let X : Bridge.GapData :=
    { deg := n
      start := fun i => s (2 * (i : ℕ) * M)
      stop := fun i => s ((2 * (i : ℕ) + 1) * M)
      start_le_stop := fun i => hs (by simp only [M]; nlinarith)
      neg_one_lt := fun i => hs0 (by simp only [M]; positivity)
      stop_lt_one := fun i => hs1 (by simp only [M, hL]; nlinarith [hn i])
      separated := fun i j hij => hs' (by
        have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hij
        simp only [M]
        nlinarith) }
  let Y : Bridge.GapData :=
    { deg := m
      start := fun j => s (2 * (φ j : ℕ) * M + (j : ℕ))
      stop := fun j => s (2 * (φ j : ℕ) * M + (j : ℕ))
      start_le_stop := fun j => le_rfl
      neg_one_lt := fun j => hs0 (by simp only [M]; positivity)
      stop_lt_one := fun j => hs1 (by simp only [M, hL]; nlinarith [hn (φ j), hm0 j])
      separated := fun i j hij => hs' (by
        have h1 : ((φ i : ℕ) : ℝ) ≤ (φ j : ℕ) := by exact_mod_cast φ.monotone hij.le
        have h2 : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast hij
        simp only [M]
        nlinarith) }
  have hXY : ∀ j, X.start (φ j) ≤ Y.start j ∧ Y.stop j ≤ X.stop (φ j) := fun j =>
    ⟨hs (by simp only [M]; linarith [Nat.cast_nonneg (α := ℝ) (j : ℕ)]),
      hs (by simp only [M]; linarith [hm0 j])⟩
  have hle : X ≤ Y := fun j => ⟨φ j, hXY j⟩
  let a : Bridge.GapData.toDisc.{0} X ⟶ Bridge.GapData.toDisc.{0} Y :=
    ObjectProperty.homMk ⟨⟨Bridge.GapData.outside_mono hle⟩⟩
  refine ⟨_, _, a, congrArg Bridge.GapData.deg (Bridge.GapData.data_toDisc.{0} X),
    congrArg Bridge.GapData.deg (Bridge.GapData.data_toDisc.{0} Y), fun i => ?_⟩
  have key : ∀ (A B : Bridge.GapData) (eA : A = X) (eB : B = Y) (h : A ≤ B)
      (j : Fin (B.deg + 1)),
      (Bridge.GapData.index h j : ℕ) = φ (Fin.cast (by rw [eB]) j) := by
    rintro A B rfl rfl h j
    rw [Bridge.GapData.index_eq h (hXY j).1 (hXY j).2]
    rfl
  have h' := Bridge.EndsDisc.data_mono a.hom.down.down
  rw [← Bridge.EndsDisc.index_data a.hom.down.down h']
  exact key _ _ (Bridge.GapData.data_toDisc.{0} X) (Bridge.GapData.data_toDisc.{0} Y) h' i

/-- An inclusion of sets with both end points that is bijective on gaps is an isotopy
equivalence, so every algebra on `[-1, 1]` sends it to an equivalence. -/
theorem isInvertibleEdge_map_inclEdge_of_bijective_gapMap {V : SSet.{1}} {q : V ⟶ NFin.{1}}
    {T : (IntervalOp.{0} (Icc (-1 : ℝ) 1)).1 ⟶ V} (hT : IsAlgebra (Icc (-1 : ℝ) 1) q T)
    {U U' : Disc.containsEnds.{0}.FullSubcategory} (a : U ⟶ U')
    (ha : Function.Bijective (gapMap a.hom.down.down)) :
    IsIsotopyEquivalence (Icc (-1 : ℝ) 1) U.obj.down.1 U'.obj.down.1 ∧
      IsInvertibleEdge ((inclEdge U.obj.down.2 U'.obj.down.2 a.hom.down.down).map T) := by
  have hle := Bridge.EndsDisc.data_mono a.hom.down.down
  have h := Bridge.GapData.isIsotopyEquivalence_outside hle
    (by rw [Bridge.EndsDisc.index_data a.hom.down.down hle]; exact ha)
  have e : ∀ W : Disc.containsEnds.{0}.FullSubcategory,
      (Bridge.EndsDisc.data W).outside = W.obj.down.1 := fun W =>
    congrArg (fun W : Disc.containsEnds.{0}.FullSubcategory => W.obj.down.1)
      (Bridge.GapData.toDisc_data W)
  rw [e, e] at h
  exact ⟨h, hT.2.2 _ _ h⟩

/-- A simplicial object that pulls back along the count of gaps to a pair of modules is forced on
every map: each morphism of `Δᵒᵖ` is the count of gaps of an inclusion, and an inclusion whose
count of gaps is an isomorphism is one that the pair sends to an equivalence. -/
theorem isModulePair_gaps {V : SSet.{1}} {q : V ⟶ NFin.{1}}
    {B : (IntervalOp.{0} univ).1 ⟶ V} {T : (IntervalOp.{0} (Icc (-1 : ℝ) 1)).1 ⟶ V}
    (hT : IsModulePair q B T) :
    (∀ (n m : ℕ) (φ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌),
      ∃ (U U' : Disc.containsEnds.{0}.FullSubcategory) (a : U ⟶ U')
        (e : Disc.gaps.obj U = op (DeltaN.of fun _ => ⦋n⦌))
        (e' : Disc.gaps.obj U' = op (DeltaN.of fun _ => ⦋m⦌)),
        Disc.gaps.map a = eqToHom e ≫ Quiver.Hom.op (X := DeltaN.of fun _ => ⦋m⦌)
          (Y := DeltaN.of fun _ => ⦋n⦌) (fun _ => φ) ≫ eqToHom e'.symm) ∧
      ∀ {U U' : Disc.containsEnds.{0}.FullSubcategory} (a : U ⟶ U'),
        IsIso (Disc.gaps.map a) →
          IsInvertibleEdge ((inclEdge U.obj.down.2 U'.obj.down.2 a.hom.down.down).map T) := by
  refine ⟨fun n m φ => ?_, fun {U U'} a ha => ?_⟩
  · obtain ⟨U, U', a, hn, hm, hv⟩ := exists_gapMap_eq n m φ.toOrderHom
    have key : ∀ (A B : ℕ) (hA : A = n) (hB : B = m) (ψ : Fin (B + 1) →o Fin (A + 1)),
        (∀ i, (ψ i : ℕ) = φ.toOrderHom (Fin.cast (by rw [hB]) i)) →
        ∃ (e : op (DeltaN.of fun _ : Fin 1 => ⦋A⦌) = op (DeltaN.of fun _ => ⦋n⦌))
          (e' : op (DeltaN.of fun _ : Fin 1 => ⦋B⦌) = op (DeltaN.of fun _ => ⦋m⦌)),
          Quiver.Hom.op (X := DeltaN.of.{1} fun _ => ⦋B⦌) (Y := DeltaN.of fun _ => ⦋A⦌)
              (fun _ => SimplexCategory.Hom.mk ψ) =
            eqToHom e ≫ Quiver.Hom.op (X := DeltaN.of fun _ => ⦋m⦌)
              (Y := DeltaN.of fun _ => ⦋n⦌) (fun _ => φ) ≫ eqToHom e'.symm := by
      rintro A B rfl rfl ψ hψ
      refine ⟨rfl, rfl, ?_⟩
      rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      exact Quiver.Hom.unop_inj (funext fun _ => SimplexCategory.Hom.ext _ _
        (OrderHom.ext _ _ (funext fun i => Fin.ext (hψ i))))
    exact ⟨U, U', a, key _ _ hn hm _ hv⟩
  · obtain ⟨g, hg₁, hg₂⟩ := ha.out
    have h₁ := congrArg (fun f => (f.unop 0).toOrderHom) hg₁
    have h₂ := congrArg (fun f => (f.unop 0).toOrderHom) hg₂
    exact (isInvertibleEdge_map_inclEdge_of_bijective_gapMap hT.2.1 a
      (Function.bijective_iff_has_inverse.2 ⟨(g.unop 0).toOrderHom,
        fun i => congrArg (fun f => f i) h₂,
        fun i => congrArg (fun f => f i) h₁⟩)).2

end GapTests

/-! ### The bar construction of the connected components -/

section ComponentsBar

/-- Natural transformations that correspond under natural isomorphisms give naturally
equivalent maps on the cylinder. -/
theorem areNaturallyEquivalent_nerveHomotopy {K D : Type 1} [Category.{0} K] [Category.{0} D]
    {F F' G G' : K ⥤ D} (β : F ⟶ F') (β' : G ⟶ G') (e : F ≅ G) (e' : F' ≅ G')
    (w : β ≫ e'.hom = e.hom ≫ β') :
    AreNaturallyEquivalent (nerveHomotopy β) (nerveHomotopy β') := by
  let pr : nerve K ⊗ Δ[1] ⟶ nerve (Fin 2 × K) :=
    { app := fun n => ↾fun σt =>
        (SimplexCategory.toCat.map (stdSimplex.objEquiv σt.2)).toFunctor.prod' σt.1
      naturality := fun n m f => ConcreteCategory.hom_ext _ _ fun σt => rfl }
  exact (EquivalenceSanity.areNaturallyEquivalent_nerveMap
    (Functor.uncurry.mapIso (ComposableArrows.isoMk₁ e e' w) :
      transformationFunctor β ≅ transformationFunctor β')).comp_left pr

/-- The sets of connected components on `[-1, 1]` have a relative tensor product whose vertex
is the one-point set: the relative tensor product of the one-point right module and the
one-point left module over the one-point algebra is their pushout, and the bar construction is
the simplicial set `Δ[1]`.  It is not their tensor product, the set of connected components of
`[-1, 0) ∪ (0, 1]`, the first term of the bar construction, which has two points. -/
theorem isRelativeTensorProduct_components (φ₀ : ℝ ≃o Ioo (-1 : ℝ) 1) :
    (∃ c, IsRelativeTensorProduct TypeFam.proj (reparam φ₀ ≫ components (Icc (-1 : ℝ) 1))
        (components (Icc (-1 : ℝ) 1)) c ∧
      ι₁ ≫ c = const (nerveEquiv.symm (TypeFam.single.obj PUnit))) ∧
    ∀ (h₁ : (-1 : ℝ) ∈ Ico (-1 : ℝ) 0 ∪ Ioc 0 1) (h₂ : (1 : ℝ) ∈ Ico (-1 : ℝ) 0 ∪ Ioc 0 1),
      ConnectedComponents.mk (⟨-1, h₁⟩ : ↥(Ico (-1 : ℝ) 0 ∪ Ioc 0 1)) ≠
        ConnectedComponents.mk ⟨1, h₂⟩ := by
  refine ⟨?_, fun h₁ h₂ h => ?_⟩
  · refine ⟨(nerveCocone (Disc.componentsCocone _) ≫ TypeFam.underlyingIso.hom) ≫
      (underlying TypeFam.proj).ι, ⟨(isModulePair_components φ₀).1, ?_,
        nerveCocone (Disc.componentsCocone _) ≫ TypeFam.underlyingIso.hom,
        TypeFam.underlyingIso.hom.app _ (nerveEquiv.symm PUnit), rfl, ?_,
        nerveCocone cutsCocone ≫ TypeFam.underlyingIso.hom,
        TypeFam.underlyingIso.hom.app _ (nerveEquiv.symm PUnit),
        ((isColimitCocone_nerveCocone_iff _).2 ⟨isColimitCutsCocone⟩).comp_iso
          TypeFam.underlyingIso, ?_⟩, ?_⟩
    · rw [Category.assoc, TypeFam.underlyingIso_hom_ι, ι₀_nerveCocone_assoc]
      exact congrArg nerveMap (Disc.single_comp_componentsFunctor _).symm
    · rw [ι₁_nerveCocone_assoc]
      exact const_comp _ _
    · have e1 := whiskerRight_nerveMap_comp_nerveHomotopy Disc.containsEnds.{0}.ι
        (Disc.componentsCocone (Icc (-1 : ℝ) 1)).ι
      have e2 := whiskerRight_nerveMap_comp_nerveHomotopy Disc.gaps.{0} cutsCocone.ι
      change AreNaturallyEquivalent
        ((nerveMap Disc.containsEnds.{0}.ι ▷ Δ[1] ≫ nerveCocone (Disc.componentsCocone _)) ≫
          TypeFam.underlyingIso.hom)
        ((nerveMap Disc.gaps.{0} ▷ Δ[1] ≫ nerveCocone cutsCocone) ≫ TypeFam.underlyingIso.hom)
      refine AreNaturallyEquivalent.comp_right ?_ _
      change AreNaturallyEquivalent (nerveMap Disc.containsEnds.{0}.ι ▷ Δ[1] ≫ nerveHomotopy
        (Disc.componentsCocone (Icc (-1 : ℝ) 1)).ι)
        (nerveMap Disc.gaps.{0} ▷ Δ[1] ≫ nerveHomotopy cutsCocone.ι)
      rw [e1, e2]
      exact areNaturallyEquivalent_nerveHomotopy _ _ componentsIsoCuts
        (Iso.refl ((Functor.const _).obj PUnit)) rfl
    · rw [Category.assoc, TypeFam.underlyingIso_hom_ι, ι₁_nerveCocone_assoc]
      exact (const_comp _ _).trans (congrArg const (ComposableArrows.ext₀ rfl))
  · have h0 : (0 : ℝ) ∈ Ico (-1 : ℝ) 0 ∪ Ioc 0 1 :=
      (connectedComponents_mk_eq_mk_iff _ _).1 h (mem_uIcc.2 (Or.inl ⟨by norm_num, by norm_num⟩))
    rcases h0 with h0 | h0
    · exact lt_irrefl _ h0.2
    · exact lt_irrefl _ h0.1

/-- The one-point set is also the colimit of the sets of connected components over the
disc-like sets that contain both end points, with their inclusions: no information is lost in
passing to the simplicial object. -/
theorem isColimitCocone_containsEnds_components :
    ∃ (h : nerve (Disc.{0} (Icc (-1 : ℝ) 1)) ⊗ Δ[1] ⟶ (underlying TypeFam.proj : SSet.{1}))
      (x : (underlying TypeFam.proj : SSet.{1}) _⦋0⦌),
      ι₀ ≫ h ≫ (underlying TypeFam.proj).ι =
        nerveMap (Disc.single.{0} (Icc (-1 : ℝ) 1)) ≫ components (Icc (-1 : ℝ) 1) ∧
      x.1 = nerveEquiv.symm (TypeFam.single.obj PUnit) ∧
      IsColimitCocone (nerveMap Disc.containsEnds.ι ▷ Δ[1] ≫ h) x := by
  obtain ⟨h, x, h0, -, hx, hcol⟩ :=
    exists_isColimitCocone_components Disc.containsEnds fun _ => Iff.rfl
  exact ⟨h, x, h0, hx, hcol⟩

end ComponentsBar

/-! ### Relative tensor products in truth values -/

section RelativeTensor

variable {φ : Set ℝ → Prop} {hφ : ∀ ⦃U V : Set ℝ⦄, U ⊆ V → φ U → φ V}

/-- The constant value "false" is an algebra on `[-1, 1]`: the unit algebra with its unit
modules. -/
theorem isAlgebra_ofPred_false :
    IsAlgebra (Icc (-1 : ℝ) 1) PropFam.proj.{1}
      (ofPred (fun _ : Set ℝ => False) fun _ _ _ h => h) :=
  (isAlgebra_ofPred_iff _ _).2 ⟨isSymMonFunctor_ofPred _ _ fun _ h => h.elim, fun _ _ _ h => h⟩

/-- A symmetric monoidal functor to truth values given by a property takes disjoint unions to
disjunctions: if a finite disjoint union of disc-like sets has the property, then one of them
has it. -/
theorem exists_of_isSymMonFunctor_ofPred {J : Set ℝ}
    (h : IsSymMonFunctor (IntervalOp.proj J) PropFam.proj.{1} (ofPred φ hφ)) {k : ℕ}
    {I : Fin k → Set ℝ} (hI : ∀ i, IsDiscLike J (I i))
    (hd : Pairwise (Function.onFun Disjoint I)) (hU : φ (⋃ i, I i)) : ∃ i, φ (I i) := by
  let X : Fam.{0} J := Fam.of fun i => ⟨I i, hI i⟩
  let f : X ⟶ Fam.single (IsDiscLike.iUnion hI hd) :=
    Fam.homMk (fun _ => some 0) ⟨fun i i' _ _ _ hne => hd hne, fun i _ _ => subset_iUnion I i⟩
  have hf : IsCoCartesianEdge (IntervalOp.proj.{0} J) (ComposableArrows.mk₁ f) :=
    (Fam.isCoCartesianEdge_mk₁_iff f).2 fun j => by
      obtain rfl : j = 0 := Subsingleton.elim _ _
      refine Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.1 (show x ∈ ⋃ i, I i from hx)
        exact mem_iUnion₂.2 ⟨i, rfl, hi⟩
      · obtain ⟨i, -, hi⟩ := mem_iUnion₂.1 hx
        exact (mem_iUnion.2 ⟨i, hi⟩ : x ∈ ⋃ i, I i)
  have h1 := (congrArg (IsCoCartesianEdge PropFam.proj.{1})
    (nerveMap_app_mk₁ (Fam.predFunctor φ hφ) f)).mp (h.2 _ hf)
  obtain ⟨a, -, ha⟩ := ((PropFam.isCoCartesianEdge_iff _).1 h1 (0 : Fin 1)).1 hU
  exact ⟨a, ha⟩

/-- In an algebra on `[-1, 1]` with values in truth values, given by a property, every value
implies the disjunction of the left module, the value on `[-1, 0)`, and the right module, the
value on `(0, 1]`: the value on an open interval, a value of the algebra, implies the left
module, on which the algebra acts. -/
theorem ofPred_Ico_or_Ioc_of_isAlgebra
    (hT : IsAlgebra (Icc (-1 : ℝ) 1) PropFam.proj.{1} (ofPred φ hφ)) {U : Set ℝ}
    (hU : IsDiscLike (Icc (-1 : ℝ) 1) U) (h : φ U) : φ (Ico (-1) 0) ∨ φ (Ioc 0 1) := by
  obtain ⟨hsm, hloc⟩ := (isAlgebra_ofPred_iff φ hφ).1 hT
  obtain ⟨k, I, hI, hd, rfl⟩ := hU
  obtain ⟨i, hi⟩ := exists_of_isSymMonFunctor_ofPred hsm (fun i => (hI i).isDiscLike) hd h
  have hleft : ∀ a : ℝ, -1 < a → a ≤ 1 → φ (Ico (-1) a) → φ (Ico (-1) 0) := by
    intro a ha ha1 hφa
    rcases le_or_gt a 0 with h0 | h0
    · exact hφ (Ico_subset_Ico_right h0) hφa
    · exact hloc _ _ (isIsotopyEquivalence_Ico (by norm_num) h0.le ha1) hφa
  have hright : ∀ b : ℝ, -1 ≤ b → b < 1 → φ (Ioc b 1) → φ (Ioc 0 1) := by
    intro b hb hb1 hφb
    rcases le_or_gt 0 b with h0 | h0
    · exact hφ (Ioc_subset_Ioc_left h0) hφb
    · exact hloc _ _ (isIsotopyEquivalence_Ioc hb h0.le (by norm_num)) hφb
  rcases isBasic_Icc_iff.1 (hI i) with ⟨a, ha, ha1, e⟩ | ⟨a, b, ha, hab, hb, e⟩ | ⟨b, hb, hb1, e⟩
  · exact Or.inl (hleft a ha ha1 (e ▸ hi))
  · exact Or.inl (hleft b (by linarith) hb
      (hφ (fun x hx => ⟨by linarith [hx.1], hx.2⟩ : Ioo a b ⊆ Ico (-1) b) (e ▸ hi)))
  · exact Or.inr (hright b hb hb1 (e ▸ hi))

/-- The interval `[-1, 1]` without the point `0` is a disc-like open subset that contains both
end points: the first term of the two-sided bar construction is indexed by it. -/
theorem containsEnds_Ico_union_Ioc :
    Disc.containsEnds.{0} ⟨⟨Ico (-1 : ℝ) 0 ∪ Ioc 0 1,
      isDiscLike_Ico_union_Ioc (by norm_num) le_rfl (by norm_num)⟩⟩ :=
  ⟨Or.inl ⟨le_rfl, by norm_num⟩, Or.inr ⟨by norm_num, le_rfl⟩⟩

/-- The open interval `(-1, 1)`, on which an algebra on `[-1, 1]` takes the value of its
algebra, does not contain the end points: it does not index a term of the bar construction. -/
theorem not_containsEnds_Ioo :
    ¬ Disc.containsEnds.{0} ⟨⟨Ioo (-1 : ℝ) 1,
      (isBasic_Icc_iff.2
        (Or.inr (Or.inl ⟨-1, 1, le_rfl, by norm_num, le_rfl, rfl⟩))).isDiscLike⟩⟩ :=
  fun h => lt_irrefl _ h.1.1

/-- Naturally equivalent maps to truth values have the same values. -/
theorem val_iff_of_areNaturallyEquivalent {X : SSet.{1}}
    {f g : X ⟶ (underlying PropFam.proj.{1} : SSet.{1})} (h : AreNaturallyEquivalent f g)
    (v : X _⦋0⦌) : PropFam.val (f.app _ v) ↔ PropFam.val (g.app _ v) := by
  obtain ⟨H, rfl, rfl, hinv⟩ := h
  obtain ⟨e, -, -, -⟩ := hinv v
  have h1 := PropFam.val_mono (SSet.yonedaEquiv (CartesianMonoidalCategory.lift (const v) (𝟙 Δ[1]) ≫ H))
  have h2 := PropFam.val_mono e.edge
  rw [e.src_eq, e.tgt_eq] at h2
  rw [δ_one_component H v, δ_zero_component H v] at h1 h2
  exact ⟨h1, h2⟩

/-- A cocone under the values of an algebra on `[-1, 1]` given by a property, with vertex `x`,
exhibits a relative tensor product exactly when the pair is a pair of modules over `B` and `x`
is true only if one of the two modules is. -/
theorem isRelativeTensorProduct_ofPred_iff {B : (IntervalOp.{0} univ).1 ⟶ nerve PropFam.{1}}
    {h : nerve (Disc.{0} (Icc (-1 : ℝ) 1)) ⊗ Δ[1] ⟶ (underlying PropFam.proj.{1} : SSet.{1})}
    {x : (underlying PropFam.proj.{1} : SSet.{1}) _⦋0⦌}
    (h0 : ι₀ ≫ h ≫ (underlying PropFam.proj.{1}).ι =
      nerveMap (Disc.single.{0} (Icc (-1 : ℝ) 1)) ≫ ofPred φ hφ)
    (h1 : ι₁ ≫ h = const x) :
    IsRelativeTensorProduct PropFam.proj.{1} B (ofPred φ hφ)
        (h ≫ (underlying PropFam.proj.{1}).ι) ↔
      IsModulePair PropFam.proj.{1} B (ofPred φ hφ) ∧
        (PropFam.val x → φ (Ico (-1) 0) ∨ φ (Ioc 0 1)) := by
  have h0' : ι₀ ≫ h = discDiagram φ hφ := by
    rw [← cancel_mono (underlying PropFam.proj.{1}).ι, Category.assoc, h0, discDiagram_ι]
  have hW : IsDiscLike (Icc (-1 : ℝ) 1) (Ico (-1 : ℝ) 0 ∪ Ioc 0 1) :=
    isDiscLike_Ico_union_Ioc (by norm_num) le_rfl (by norm_num)
  let W : Disc.containsEnds.{0}.FullSubcategory := ⟨⟨⟨_, hW⟩⟩, containsEnds_Ico_union_Ioc⟩
  let W' : (nerve Disc.containsEnds.{0}.FullSubcategory) _⦋0⦌ := nerveEquiv.symm W
  constructor
  · rintro ⟨hT, -, h', x', e, h1', bar, y, hcol, heq⟩
    obtain rfl : h' = h := (cancel_mono (underlying PropFam.proj.{1}).ι).1 e
    refine ⟨hT, fun hv => ?_⟩
    obtain ⟨hy, hsup⟩ := (PropFam.isColimitCocone_iff _ _).1 hcol
    have e1 : PropFam.val ((ι₁ ≫ nerveMap Disc.containsEnds.ι ▷ Δ[1] ≫ h').app _ W') ↔
        PropFam.val ((ι₁ ≫ Disc.gapsMap ▷ Δ[1] ≫ bar).app _ W') :=
      val_iff_of_areNaturallyEquivalent (heq.comp_left ι₁) W'
    have hvy : PropFam.val y := by
      rw [ι₁_comp_assoc, ι₁_comp_assoc, hy, h1, comp_const, comp_const] at e1
      simpa only [InfinityCat.const_app_vertex, NatTrans.comp_app, types_comp_apply] using e1.1 hv
    obtain ⟨k, hk⟩ := hsup hvy
    have hedge : PropFam.val ((ι₀ ≫ bar).app _ (Disc.gapsMap.app _ W')) := by
      obtain ⟨K, rfl⟩ := nerveEquiv.symm.surjective k
      let E := (nerve.edgeMk (C := (DeltaN.{1} 1)ᵒᵖ) (x := K) (y := Disc.gaps.obj W)
        (Quiver.Hom.op (fun _ => SimplexCategory.const _ _ 0 :
          (Disc.gaps.obj W).unop ⟶ K.unop))).map (ι₀ ≫ bar)
      have he := PropFam.val_mono E.edge
      rw [E.src_eq, E.tgt_eq] at he
      have e : Disc.gapsMap.app _ W' = nerveEquiv.symm (Disc.gaps.obj W) :=
        ComposableArrows.ext₀ rfl
      exact e.symm ▸ he hk
    have e0 : PropFam.val ((ι₀ ≫ nerveMap Disc.containsEnds.ι ▷ Δ[1] ≫ h').app _ W') ↔
        PropFam.val ((ι₀ ≫ Disc.gapsMap ▷ Δ[1] ≫ bar).app _ W') :=
      val_iff_of_areNaturallyEquivalent (heq.comp_left ι₀) W'
    rw [ι₀_comp_assoc, ι₀_comp_assoc, h0'] at e0
    exact ofPred_Ico_or_Ioc_of_isAlgebra hT.2.1 hW ((val_discDiagram_app φ hφ _).1 (e0.2 hedge))
  · rintro ⟨hT, hx⟩
    refine ⟨hT, h0, h, x, rfl, h1, SSet.const x, x,
      (PropFam.isColimitCocone_iff _ _).2 ⟨comp_const _ _, fun hv =>
        ⟨Disc.gapsMap.app _ W', by rw [comp_const, InfinityCat.const_app_vertex]; exact hv⟩⟩, ?_⟩
    have heq : nerveMap Disc.containsEnds.ι ▷ Δ[1] ≫ h =
        Disc.gapsMap ▷ Δ[1] ≫ SSet.const x := by
      rw [comp_const]
      refine PropFam.hom_ext fun v => ?_
      rw [InfinityCat.const_app_vertex]
      obtain ⟨U, t⟩ := v
      obtain ⟨U, rfl⟩ := nerveEquiv.symm.surjective U
      obtain ⟨j, rfl⟩ : ∃ j, stdSimplex.obj₀Equiv.symm j = t :=
        ⟨_, Equiv.symm_apply_apply _ t⟩
      let kU : (nerve (Disc.{0} (Icc (-1 : ℝ) 1))) _⦋0⦌ := nerveEquiv.symm U.obj
      fin_cases j
      · change PropFam.val ((ι₀ ≫ h).app _ kU) ↔ PropFam.val x
        rw [h0']
        refine (val_discDiagram_app φ hφ _).trans ⟨fun hU => ?_, fun hv => ?_⟩
        · have hmono := PropFam.val_mono (SSet.yonedaEquiv
            (CartesianMonoidalCategory.lift (const kU) (𝟙 Δ[1]) ≫ h))
          rw [δ_one_component h _, δ_zero_component h _, h1, InfinityCat.const_app_vertex,
            h0'] at hmono
          exact hmono ((val_discDiagram_app φ hφ _).2 hU)
        · obtain ⟨hsm, hloc⟩ := (isAlgebra_ofPred_iff φ hφ).1 hT.2.1
          rcases hx hv with hl | hr
          · obtain ⟨a, ha, ha0, haU⟩ := U.obj.down.2.exists_Ico_subset U.property.1
            exact hφ haU (hloc _ _ (isIsotopyEquivalence_Ico ha ha0 (by norm_num)) hl)
          · obtain ⟨b, hb0, hb, hbU⟩ := U.obj.down.2.exists_Ioc_subset U.property.2
            exact hφ hbU (hloc _ _ (isIsotopyEquivalence_Ioc (by norm_num) hb0 hb) hr)
      · change PropFam.val ((ι₁ ≫ h).app _ kU) ↔ PropFam.val x
        rw [h1, InfinityCat.const_app_vertex]
    rw [heq]
    exact areNaturallyEquivalent_refl _

/-- The vertex of a relative tensor product in truth values, of a pair given by a property, is
the disjunction of the left module, the value on `[-1, 0)`, and the right module, the value on
`(0, 1]`: in a partially ordered set the relative tensor product of two modules is their tensor
product. -/
theorem val_of_isRelativeTensorProduct_ofPred
    {B : (IntervalOp.{0} univ).1 ⟶ nerve PropFam.{1}}
    {c : nerve (Disc.{0} (Icc (-1 : ℝ) 1)) ⊗ Δ[1] ⟶ nerve PropFam.{1}}
    (hc : IsRelativeTensorProduct PropFam.proj.{1} B (ofPred φ hφ) c) :
    ∃ x : (underlying PropFam.proj.{1} : SSet.{1}) _⦋0⦌, ι₁ ≫ c = const x.1 ∧
      (PropFam.val x ↔ φ (Ico (-1) 0) ∨ φ (Ioc 0 1)) := by
  obtain ⟨-, h0, h, x, rfl, h1, -⟩ := id hc
  refine ⟨x, ?_, ((isRelativeTensorProduct_ofPred_iff h0 h1).1 hc).2, fun hx => ?_⟩
  · rw [← Category.assoc, h1]
    rfl
  · have h0' : ι₀ ≫ h = discDiagram φ hφ := by
      rw [← cancel_mono (underlying PropFam.proj.{1}).ι, Category.assoc, h0, discDiagram_ι]
    have hW : IsDiscLike (Icc (-1 : ℝ) 1) (Ico (-1 : ℝ) 0 ∪ Ioc 0 1) :=
      isDiscLike_Ico_union_Ioc (by norm_num) le_rfl (by norm_num)
    let k : (nerve (Disc.{0} (Icc (-1 : ℝ) 1))) _⦋0⦌ := nerveEquiv.symm ⟨⟨_, hW⟩⟩
    have hmono := PropFam.val_mono
      (SSet.yonedaEquiv (CartesianMonoidalCategory.lift (const k) (𝟙 Δ[1]) ≫ h))
    rw [δ_one_component h _, δ_zero_component h _, h1, InfinityCat.const_app_vertex, h0'] at hmono
    refine hmono ((val_discDiagram_app φ hφ _).2 ?_)
    rcases hx with hx | hx
    · exact hφ subset_union_left hx
    · exact hφ subset_union_right hx

/-- A pair of modules in truth values given by a property of sets has a relative tensor
product. -/
theorem exists_isRelativeTensorProduct_ofPred
    {B : (IntervalOp.{0} univ).1 ⟶ nerve PropFam.{1}}
    (hT : IsModulePair PropFam.proj.{1} B (ofPred φ hφ)) :
    ∃ c, IsRelativeTensorProduct PropFam.proj.{1} B (ofPred φ hφ) c := by
  obtain ⟨x, hx⟩ : ∃ x : (underlying PropFam.proj.{1} : SSet.{1}) _⦋0⦌,
      PropFam.val x ↔ φ (Ico (-1) 0) ∨ φ (Ioc 0 1) :=
    ⟨(PropFam.lift (X := Δ[0]) (fun _ => φ (Ico (-1) 0) ∨ φ (Ioc 0 1)) fun _ h => h).app _
      (yonedaEquiv (𝟙 _)), PropFam.val_lift_app _ _ _⟩
  obtain ⟨h, h0, h1⟩ := exists_cocone_ofPred φ hφ x fun U hU hφU =>
    hx.2 (ofPred_Ico_or_Ioc_of_isAlgebra hT.2.1 hU hφU)
  exact ⟨_, (isRelativeTensorProduct_ofPred_iff h0 h1).2 ⟨hT, hx.1⟩⟩

/-- In truth values, a cocone under the values of a pair of modules given by a property
exhibits its vertex as their relative tensor product exactly when it is a colimit cocone under
the values on all the disc-like open subsets: the colimit of the bar construction is the
colimit over all `1`-disks of `[-1, 1]`, the factorization homology of the interval. -/
theorem isRelativeTensorProduct_ofPred_iff_isColimitCocone
    {B : (IntervalOp.{0} univ).1 ⟶ nerve PropFam.{1}}
    (hT : IsModulePair PropFam.proj.{1} B (ofPred φ hφ))
    (h : nerve (Disc.{0} (Icc (-1 : ℝ) 1)) ⊗ Δ[1] ⟶ (underlying PropFam.proj.{1} : SSet.{1}))
    (h0 : ι₀ ≫ h ≫ (underlying PropFam.proj.{1}).ι =
      nerveMap (Disc.single.{0} (Icc (-1 : ℝ) 1)) ≫ ofPred φ hφ) :
    IsRelativeTensorProduct PropFam.proj.{1} B (ofPred φ hφ)
        (h ≫ (underlying PropFam.proj.{1}).ι) ↔
      ∃ x, IsColimitCocone h x := by
  have h0' : ι₀ ≫ h = discDiagram φ hφ := by
    rw [← cancel_mono (underlying PropFam.proj.{1}).ι, Category.assoc, h0, discDiagram_ι]
  constructor
  · intro hR
    obtain ⟨-, -, h', x, e, h1, -⟩ := id hR
    obtain rfl : h' = h := (cancel_mono (underlying PropFam.proj.{1}).ι).1 e
    refine ⟨x, (PropFam.isColimitCocone_iff _ _).2 ⟨h1, fun hv => ?_⟩⟩
    rw [h0']
    rcases ((isRelativeTensorProduct_ofPred_iff h0 h1).1 hR).2 hv with hl | hr
    · exact ⟨nerveEquiv.symm ⟨⟨_, (isBasic_Icc_iff.2 (Or.inl ⟨0, by norm_num, by norm_num,
        rfl⟩)).isDiscLike⟩⟩, (val_discDiagram_app φ hφ _).2 hl⟩
    · exact ⟨nerveEquiv.symm ⟨⟨_, (isBasic_Icc_iff.2 (Or.inr (Or.inr ⟨0, by norm_num, by norm_num,
        rfl⟩))).isDiscLike⟩⟩, (val_discDiagram_app φ hφ _).2 hr⟩
  · rintro ⟨x, hcol⟩
    obtain ⟨h1, hx⟩ := (PropFam.isColimitCocone_iff _ _).1 hcol
    refine (isRelativeTensorProduct_ofPred_iff h0 h1).2 ⟨hT, fun hv => ?_⟩
    obtain ⟨k, hk⟩ := hx hv
    rw [h0'] at hk
    exact ofPred_Ico_or_Ioc_of_isAlgebra hT.2.1 (nerveEquiv k).down.2
      ((val_discDiagram_app φ hφ k).1 hk)

/-- In truth values the relative tensor product of a pair on the interval has the value of the
relative tensor product, in the sense of monoidal infinity-categories, of the bimodules with
the same two values over the unit algebra. -/
theorem val_iff_fibreVal_of_isRelativeTensorProduct
    {B : (IntervalOp.{0} univ).1 ⟶ nerve PropFam.{1}}
    {c : nerve (Disc.{0} (Icc (-1 : ℝ) 1)) ⊗ Δ[1] ⟶ nerve PropFam.{1}}
    (hc : IsRelativeTensorProduct PropFam.proj.{1} B (ofPred φ hφ) c)
    {y : (deltaUnderlying 1 (PropFam.deltaProj.{1} 1) : SSet.{1}) _⦋0⦌}
    (hy : InfinityCat.IsRelativeTensorProduct (PropFam.deltaProj.{1} 1)
      (RelativeTensorSanity.bimodules (φ (Ico (-1) 0)) (φ (Ioc 0 1))) y) :
    ∃ x : (underlying PropFam.proj.{1} : SSet.{1}) _⦋0⦌, ι₁ ≫ c = const x.1 ∧
      (PropFam.val x ↔
        PropFam.fibreVal (PropFam.deltaFst.{1} 1) (op (DeltaN.corolla 1)) y) := by
  obtain ⟨x, hx, hval⟩ := val_of_isRelativeTensorProduct_ofPred hc
  exact ⟨x, hx, hval.trans
    ((RelativeTensorProductSanity.isRelativeTensorProduct_bimodules_iff _ _ y).1 hy).symm⟩

/-- Nothing is a relative tensor product over an algebra that does not act: the modules
"`-1 ∈ U`" are modules over the unit algebra and have none over the algebra "`U` is not
empty". -/
theorem not_isRelativeTensorProduct_nonempty_left
    (c : nerve (Disc.{0} (Icc (-1 : ℝ) 1)) ⊗ Δ[1] ⟶ nerve PropFam.{1}) :
    ¬ IsRelativeTensorProduct PropFam.proj.{1}
      (ofPred (fun U : Set ℝ => U.Nonempty) fun _ _ h hU => hU.mono h)
      (ofPred (fun U : Set ℝ => (-1 : ℝ) ∈ U) fun _ _ h hU => h hU) c :=
  fun h => not_isModulePair_nonempty_left h.1

/-- The relative tensor product of the pair of modules "`-1 ∈ U`", with left module "true"
and right module "false" over the unit algebra "false", exists and its vertex is "true". -/
theorem isRelativeTensorProduct_ofPred_left (φ₀ : ℝ ≃o Ioo (-1 : ℝ) 1) :
    (∃ c, IsRelativeTensorProduct PropFam.proj.{1}
      (reparam φ₀ ≫ ofPred (fun U : Set ℝ => (-1 : ℝ) ∈ U) fun _ _ h hU => h hU)
      (ofPred (fun U : Set ℝ => (-1 : ℝ) ∈ U) fun _ _ h hU => h hU) c) ∧
    ∀ c, IsRelativeTensorProduct PropFam.proj.{1}
        (reparam φ₀ ≫ ofPred (fun U : Set ℝ => (-1 : ℝ) ∈ U) fun _ _ h hU => h hU)
        (ofPred (fun U : Set ℝ => (-1 : ℝ) ∈ U) fun _ _ h hU => h hU) c →
      ∃ x : (underlying PropFam.proj.{1} : SSet.{1}) _⦋0⦌, ι₁ ≫ c = const x.1 ∧
        PropFam.val x := by
  refine ⟨exists_isRelativeTensorProduct_ofPred
    (isModulePair_reparam_comp φ₀ isAlgebra_ofPred_left), fun c hc => ?_⟩
  obtain ⟨x, hx, hval⟩ := val_of_isRelativeTensorProduct_ofPred hc
  exact ⟨x, hx, hval.2 (Or.inl (left_mem_Ico.2 (by norm_num)))⟩

/-- The relative tensor product of the pair of modules "`1 ∈ U`", with right module "true"
and left module "false" over the unit algebra "false", exists and its vertex is "true". -/
theorem isRelativeTensorProduct_ofPred_right (φ₀ : ℝ ≃o Ioo (-1 : ℝ) 1) :
    (∃ c, IsRelativeTensorProduct PropFam.proj.{1}
      (reparam φ₀ ≫ ofPred (fun U : Set ℝ => (1 : ℝ) ∈ U) fun _ _ h hU => h hU)
      (ofPred (fun U : Set ℝ => (1 : ℝ) ∈ U) fun _ _ h hU => h hU) c) ∧
    ∀ c, IsRelativeTensorProduct PropFam.proj.{1}
        (reparam φ₀ ≫ ofPred (fun U : Set ℝ => (1 : ℝ) ∈ U) fun _ _ h hU => h hU)
        (ofPred (fun U : Set ℝ => (1 : ℝ) ∈ U) fun _ _ h hU => h hU) c →
      ∃ x : (underlying PropFam.proj.{1} : SSet.{1}) _⦋0⦌, ι₁ ≫ c = const x.1 ∧
        PropFam.val x := by
  refine ⟨exists_isRelativeTensorProduct_ofPred
    (isModulePair_reparam_comp φ₀ isAlgebra_ofPred_right), fun c hc => ?_⟩
  obtain ⟨x, hx, hval⟩ := val_of_isRelativeTensorProduct_ofPred hc
  exact ⟨x, hx, hval.2 (Or.inr (right_mem_Ioc.2 (by norm_num)))⟩

/-- The relative tensor product of the unit modules over the unit algebra "false" exists and
its vertex is the unit "false": no cocone with vertex "true" exhibits a relative tensor
product. -/
theorem isRelativeTensorProduct_ofPred_false (φ₀ : ℝ ≃o Ioo (-1 : ℝ) 1) :
    (∃ c, IsRelativeTensorProduct PropFam.proj.{1}
      (reparam φ₀ ≫ ofPred (fun _ : Set ℝ => False) fun _ _ _ h => h)
      (ofPred (fun _ : Set ℝ => False) fun _ _ _ h => h) c) ∧
    ∀ c, IsRelativeTensorProduct PropFam.proj.{1}
        (reparam φ₀ ≫ ofPred (fun _ : Set ℝ => False) fun _ _ _ h => h)
        (ofPred (fun _ : Set ℝ => False) fun _ _ _ h => h) c →
      ∃ x : (underlying PropFam.proj.{1} : SSet.{1}) _⦋0⦌, ι₁ ≫ c = const x.1 ∧
        ¬ PropFam.val x := by
  refine ⟨exists_isRelativeTensorProduct_ofPred
    (isModulePair_reparam_comp φ₀ isAlgebra_ofPred_false), fun c hc => ?_⟩
  obtain ⟨x, hx, hval⟩ := val_of_isRelativeTensorProduct_ofPred hc
  exact ⟨x, hx, fun h => (hval.1 h).elim id id⟩

end RelativeTensor

/-! ### Algebras with values in sets with the cartesian product: the monoid of first labels -/

section FirstLabels

/-- The labellings of components by elements of `Option S`, with the maps of first labels,
are an algebra on every interval `J`, with values in sets with the cartesian product. -/
theorem isAlgebra_firstLabel (S : Type) (J : Set ℝ) :
    IsAlgebra J TypeProd.proj (firstLabel S J) :=
  ⟨TypeProd.isSymmetricMonoidal_proj, isSymMonFunctor_firstLabel S J, fun U U' h => by
    obtain ⟨k, I, I', hI, hd, rfl, rfl⟩ := h
    exact isInvertibleEdge_map_inclEdge_firstLabel
      (fun i => ⟨(hI i).1, (hI i).2.1, (hI i).2.2.1⟩) hd _ _ _⟩

/-- The monoid `Option S` whose product keeps the first factor that is not `none` is an
`E₁`-algebra in sets with the cartesian product: the algebra of first labels sends the edge of
the inclusion of `(0, 1)` and `(2, 3)` in `(0, 3)` to the map that multiplies the label `a` of
`(0, 1)` and the label `b` of `(2, 3)` to `a` when `a` is not `none`, and to `b` otherwise.
It is not commutative: the product of `some true` and `some false` is `some true`, and that
of `some false` and `some true` is `some false`. -/
theorem isE1Algebra_firstLabel (S : Type) :
    IsE1Algebra TypeProd.proj (firstLabel S univ) ∧
      (firstLabel S univ).app (op ⦋1⦌) (ComposableArrows.mk₁ Fam.twoInOne) =
        ComposableArrows.mk₁ ((Fam.labelFunctor S univ).map Fam.twoInOne) ∧
      ∀ (a b : Option S) (t' : ℝ), t' ∈ Ioo (0 : ℝ) 3 →
        Fam.labelProd S Fam.twoInOne (0 : Fin 1) ![a, b] t' = a.orElse fun _ => b :=
  ⟨isAlgebra_firstLabel S univ, nerveMap_app_mk₁ (Fam.labelFunctor S univ) Fam.twoInOne,
    fun a b _ ht' => Fam.labelProd_twoInOne S a b ht'⟩

/-- The labellings of the components of the disc-like open subsets of `[-1, 1]` are a pair of
modules over the `E₁`-algebra of their restriction to the open interval, in sets with the
cartesian product, and the two modules differ.  On the module at the end `-1` the product of
the label `m` of `[-1, -1/2)`, an element of the module, and the label `a` of `(0, 1/2)`, an
element of the algebra, is `m` when `m` is not `none`.  On the module at the end `1` the
product of the label `a` of `(-1/2, 0)`, an element of the algebra, and the label `m` of
`(1/2, 1]`, an element of the module, is `a` when `a` is not `none`. -/
theorem isModulePair_firstLabel (S : Type) (φ₀ : ℝ ≃o Ioo (-1 : ℝ) 1) :
    IsModulePair TypeProd.proj (reparam φ₀ ≫ firstLabel S (Icc (-1 : ℝ) 1))
        (firstLabel S (Icc (-1 : ℝ) 1)) ∧
      (∀ (m a : Option S) (t' : ℝ), t' ∈ Ico (-1 : ℝ) 1 →
        Fam.labelProd S Fam.actIco (0 : Fin 1) ![m, a] t' = m.orElse fun _ => a) ∧
      ∀ (a m : Option S) (t' : ℝ), t' ∈ Ioc (-1 : ℝ) 1 →
        Fam.labelProd S Fam.actIoc (0 : Fin 1) ![a, m] t' = a.orElse fun _ => m :=
  ⟨isModulePair_reparam_comp φ₀ (isAlgebra_firstLabel S _),
    fun m a _ ht' => Fam.labelProd_actIco S m a ht',
    fun a m _ ht' => Fam.labelProd_actIoc S a m ht'⟩

end FirstLabels

/-! ### The relative tensor product of the monoid of first labels with itself -/

section FirstLabelsBar

/-- The cocone of the products of all the factors, under the values of the first labels on the
disc-like open subsets of `[-1, 1]` with both end points. -/
noncomputable abbrev productCocone (S : Type) :
    nerve (Disc (Icc (-1 : ℝ) 1)) ⊗ Δ[1] ⟶ nerve TypeProd :=
  (nerveCocone (Disc.labelCocone S (Icc (-1 : ℝ) 1)) ≫ TypeProd.underlyingIso.hom) ≫
    (underlying TypeProd.proj).ι

/-- The monoid `Option S` of first labels, as a right and a left module over itself, has as its
relative tensor product the monoid itself, in sets with the cartesian product: the cocone of
the products of all the factors exhibits it, and its leg at `[-1, 0) ∪ (0, 1]` is the
multiplication.  With two labels the monoid is not in bijection with the value at this set, the
tensor product of the two modules. -/
theorem isRelativeTensorProduct_firstLabel (S : Type) (φ₀ : ℝ ≃o Ioo (-1 : ℝ) 1) :
    IsRelativeTensorProduct TypeProd.proj (reparam φ₀ ≫ firstLabel S (Icc (-1 : ℝ) 1))
        (firstLabel S (Icc (-1 : ℝ) 1)) (productCocone S) ∧
      ι₁ ≫ productCocone S = const (nerveEquiv.symm (TypeProd.single.obj (Option S))) ∧
      (∀ (hW : IsDiscLike (Icc (-1 : ℝ) 1) (Ico (-1 : ℝ) 0 ∪ Ioc 0 1))
        (g : {g : ℝ → Option S // IsLabelling (Ico (-1 : ℝ) 0 ∪ Ioc 0 1) g}),
        (Disc.labelCocone S (Icc (-1 : ℝ) 1)).ι.app ⟨⟨_, hW⟩⟩ g =
          (g.1 (-1)).orElse fun _ => g.1 1) ∧
      IsEmpty ({g : ℝ → Option Bool // IsLabelling (Ico (-1 : ℝ) 0 ∪ Ioc 0 1) g} ≃ Option Bool) := by
  refine ⟨⟨(isModulePair_firstLabel S φ₀).1, ?_,
    nerveCocone (Disc.labelCocone S _) ≫ TypeProd.underlyingIso.hom,
    TypeProd.underlyingIso.hom.app _ (nerveEquiv.symm (Option S)), rfl, ?_,
    nerveCocone (Cut.barCocone S) ≫ TypeProd.underlyingIso.hom,
    TypeProd.underlyingIso.hom.app _ (nerveEquiv.symm (Option S)),
    ((isColimitCocone_nerveCocone_iff _).2 ⟨Cut.isColimitBarCocone S⟩).comp_iso
      TypeProd.underlyingIso, ?_⟩, ?_, fun hW g => ?_, ⟨fun e => ?_⟩⟩
  · rw [productCocone, Category.assoc, TypeProd.underlyingIso_hom_ι, ι₀_nerveCocone_assoc]
    exact congrArg nerveMap (Disc.single_comp_labelFunctor S _).symm
  · rw [ι₁_nerveCocone_assoc]
    exact const_comp _ _
  · have e1 := whiskerRight_nerveMap_comp_nerveHomotopy Disc.containsEnds.{0}.ι
      (Disc.labelCocone S (Icc (-1 : ℝ) 1)).ι
    have e2 := whiskerRight_nerveMap_comp_nerveHomotopy Disc.gaps.{0} (Cut.barCocone S).ι
    change AreNaturallyEquivalent
      ((nerveMap Disc.containsEnds.{0}.ι ▷ Δ[1] ≫ nerveCocone (Disc.labelCocone S _)) ≫
        TypeProd.underlyingIso.hom)
      ((nerveMap Disc.gaps.{0} ▷ Δ[1] ≫ nerveCocone (Cut.barCocone S)) ≫
        TypeProd.underlyingIso.hom)
    refine AreNaturallyEquivalent.comp_right ?_ _
    change AreNaturallyEquivalent (nerveMap Disc.containsEnds.{0}.ι ▷ Δ[1] ≫ nerveHomotopy
      (Disc.labelCocone S (Icc (-1 : ℝ) 1)).ι)
      (nerveMap Disc.gaps.{0} ▷ Δ[1] ≫ nerveHomotopy (Cut.barCocone S).ι)
    rw [e1, e2]
    refine areNaturallyEquivalent_nerveHomotopy _ _ (labelsIsoBar S)
      (Iso.refl ((Functor.const _).obj (Option S))) (NatTrans.ext (funext fun U => ?_))
    exact ConcreteCategory.hom_ext _ _ fun g => firstLab_eq_first U g _
      (fun x => labelEquivCuts_cut U g) univ 0 _ fun _ _ => iff_of_true (subset_univ _) trivial
  · rw [productCocone, Category.assoc, TypeProd.underlyingIso_hom_ι, ι₁_nerveCocone_assoc]
    exact (const_comp _ _).trans (congrArg const (ComposableArrows.ext₀ rfl))
  · change firstLab univ (fun t l => g.1 t = some l) 0 = _
    have hside : ∀ x l, g.1 x = some l →
        (x ∈ Ico (-1 : ℝ) 0 ∧ g.1 (-1) = some l) ∨ (x ∈ Ioc (0 : ℝ) 1 ∧ g.1 1 = some l) := by
      intro x l hl
      rcases g.2.1 x (by rw [hl]; simp) with hx | hx
      · exact Or.inl ⟨hx, (g.2.2 (-1) x ((ordConnected_Ico.uIcc_subset
          ⟨le_rfl, by norm_num⟩ hx).trans subset_union_left)).trans hl⟩
      · exact Or.inr ⟨hx, (g.2.2 1 x ((ordConnected_Ioc.uIcc_subset
          ⟨by norm_num, le_rfl⟩ hx).trans subset_union_right)).trans hl⟩
    rcases h0 : g.1 (-1) with _ | l
    · rcases h1 : g.1 1 with _ | l
      · refine Option.eq_none_iff_forall_ne_some.2 fun l hl => ?_
        obtain ⟨x, -, hx, -⟩ := firstLab_eq_some_iff.1 hl
        rcases hside x l hx with ⟨-, h⟩ | ⟨-, h⟩
        · exact absurd (h0.symm.trans h) (by simp)
        · exact absurd (h1.symm.trans h) (by simp)
      · refine firstLab_eq_some_iff.2 ⟨1, subset_univ _, h1, fun u l' _ _ hu => ?_⟩
        rcases hside u l' hu with ⟨-, h⟩ | ⟨-, h⟩
        · exact absurd (h0.symm.trans h) (by simp)
        · exact Option.some.inj (h.symm.trans h1)
    · refine firstLab_eq_some_iff.2 ⟨-1, subset_univ _, h0, fun u l' hule _ hu => ?_⟩
      rcases hside u l' hu with ⟨-, h⟩ | ⟨hu', -⟩
      · exact Option.some.inj (h.symm.trans h0)
      · exact absurd hu'.1 (by linarith)
  · have hsurj : Function.Surjective fun o : Option Bool =>
        ((e.symm o).1 (-1), (e.symm o).1 1) := by
      rintro ⟨m, n⟩
      classical
      refine ⟨e ⟨fun x => if x ∈ Ico (-1 : ℝ) 0 then m else if x ∈ Ioc (0 : ℝ) 1 then n
        else none, fun x hx => ?_, fun x y h => ?_⟩, ?_⟩
      · by_contra hxU
        exact hx ((if_neg fun h => hxU (Or.inl h)).trans (if_neg fun h => hxU (Or.inr h)))
      · have hdisj : ∀ x : ℝ, x ∈ Ico (-1 : ℝ) 0 → x ∉ Ioc (0 : ℝ) 1 :=
          fun x hx hx' => by linarith [hx.2, hx'.1]
        have h0 : (0 : ℝ) ∉ uIcc x y := fun hz => by
          rcases h hz with h' | h'
          · exact lt_irrefl _ h'.2
          · exact lt_irrefl _ h'.1
        rcases h left_mem_uIcc with hx | hx <;> rcases h right_mem_uIcc with hy | hy
        · simp only [if_pos hx, if_pos hy]
        · exact absurd (mem_uIcc.2 (Or.inl ⟨hx.2.le, hy.1.le⟩)) h0
        · exact absurd (mem_uIcc.2 (Or.inr ⟨hy.2.le, hx.1.le⟩)) h0
        · simp only [if_neg fun h => hdisj _ h hx, if_neg fun h => hdisj _ h hy, if_pos hx,
            if_pos hy]
      · simp only [Equiv.symm_apply_apply]
        norm_num
    exact absurd (Fintype.card_le_of_surjective _ hsurj) (by decide)

end FirstLabelsBar

/-! ### The order of the line: the restriction read through a decreasing bijection -/

section Orientation

/-- The reflection `x ↦ -x` carries the isotopy equivalences of the line to isotopy
equivalences. -/
theorem isIsotopyEquivalence_image_neg {U U' : Set ℝ} (h : IsIsotopyEquivalence univ U U') :
    IsIsotopyEquivalence univ ((fun x : ℝ => -x) '' U) ((fun x : ℝ => -x) '' U') := by
  obtain ⟨k, I, I', hI, hd, rfl, rfl⟩ := h
  refine ⟨k, fun i => (fun x : ℝ => -x) '' I i, fun i => (fun x : ℝ => -x) '' I' i,
    fun i => ⟨(hI i).1.image_neg, (hI i).2.1.image_neg, image_mono (hI i).2.2.1,
      fun x _ hx => ?_⟩, fun _ _ hij => (disjoint_image_iff neg_injective).2 (hd hij),
    image_iUnion, image_iUnion⟩
  rcases hx with hx | hx
  · exact absurd (hx.2 (mem_univ (x - 1))) (by linarith)
  · exact absurd (hx.2 (mem_univ (x + 1))) (by linarith)

/-- The restriction to the open interval `(-1, 1)` of an algebra on `[-1, 1]`, read on the
line through the decreasing bijection `x ↦ φ (-x)`, is an `E₁`-algebra. -/
theorem isE1Algebra_reverse_comp {V : SSet.{1}} {q : V ⟶ NFin.{1}} (φ : ℝ ≃o Ioo (-1 : ℝ) 1)
    {T : (IntervalOp.{0} (Icc (-1 : ℝ) 1)).1 ⟶ V} (hT : IsAlgebra (Icc (-1 : ℝ) 1) q T) :
    IsE1Algebra q (reverse φ ≫ T) := by
  refine ⟨hT.1, ⟨?_, fun e he => ?_⟩, fun U U' h => ?_⟩
  · rw [Category.assoc, hT.2.1.1]
    rfl
  · obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    have hY := (Fam.isCoCartesianEdge_mk₁_iff f).1 he
    have he' : IsCoCartesianEdge (IntervalOp.proj.{0} (Icc (-1 : ℝ) 1))
        ((reverse φ).app _ (ComposableArrows.mk₁ f)) := by
      refine (congrArg (IsCoCartesianEdge (IntervalOp.proj.{0} (Icc (-1 : ℝ) 1)))
        (nerveMap_app_mk₁ (Fam.reverseFunctor φ) f)).mpr ?_
      refine (Fam.isCoCartesianEdge_mk₁_iff _).2 fun j => ?_
      exact (congrArg (fun W : Set ℝ => (fun x : ℝ => (φ x : ℝ)) '' ((fun x : ℝ => -x) '' W))
        (hY j)).trans ((congrArg (fun W : Set ℝ => (fun x : ℝ => (φ x : ℝ)) '' W)
          (image_iUnion₂ _ _)).trans (image_iUnion₂ _ _))
    exact hT.2.1.2 _ he'
  · have h' := hT.2.2 _ _ (isIsotopyEquivalence_image_orderIso φ
      (isIsotopyEquivalence_image_neg h))
    refine isInvertibleEdge_of_edge_eq ?_ h'
    exact (congrArg (T.app _) (nerveMap_app_mk₁ (Fam.reverseFunctor φ)
      (Fam.homMk (X := Fam.single h.isDiscLike_left) (Y := Fam.single h.isDiscLike_right) some
        ⟨fun i i' _ _ _ hne => absurd (Subsingleton.elim i i') hne,
          fun _ _ _ => h.subset⟩))).symm

/-- In the restriction of the algebra of first labels on `[-1, 1]` read through an increasing
bijection `φ`, the product of a labelling of the image of `(0, 1)` and a labelling of the image
of `(2, 3)` is the label of the first when this is not `none`, and the label of the second
otherwise. -/
theorem labelFunctor_map_reparamFunctor_map_twoInOne (S : Type) (φ : ℝ ≃o Ioo (-1 : ℝ) 1)
    (x : ∀ i, ((reparamFunctor φ).map Fam.twoInOne).down.1 i = some (0 : Fin 1) →
      {g : ℝ → Option S // IsLabelling (((reparamFunctor φ).obj
        (Fam.pair (J := univ) (Fam.isDiscLike_Ioo (show (0 : ℝ) < 1 by norm_num))
          (Fam.isDiscLike_Ioo (show (2 : ℝ) < 3 by norm_num)))).mem i) g})
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 3) :
    (((reparamFunctor φ ⋙ Fam.labelFunctor S (Icc (-1 : ℝ) 1)).map Fam.twoInOne).map
        (0 : Fin 1) x).1 (φ t) =
      ((x (0 : Fin 2) rfl).1 (φ (1 / 2))).orElse fun _ => (x (1 : Fin 2) rfl).1 (φ (5 / 2)) :=
  Fam.labelFunctor_map_apply ((reparamFunctor φ).map Fam.twoInOne) (0 : Fin 1)
    (i₀ := (0 : Fin 2)) (i₁ := (1 : Fin 2)) rfl rfl
    (fun i _ => Fin.exists_fin_two.1 ⟨i, rfl⟩)
    ((isBasic_univ_Ioo (show (0 : ℝ) < 1 by norm_num)).image_orderIso φ).2.2.1
    ((isBasic_univ_Ioo (show (2 : ℝ) < 3 by norm_num)).image_orderIso φ).2.2.1
    ((isBasic_univ_Ioo (show (0 : ℝ) < 3 by norm_num)).image_orderIso φ).2.2.1
    (mem_image_of_mem _ (show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num))
    (mem_image_of_mem _ (show (5 / 2 : ℝ) ∈ Ioo (2 : ℝ) 3 by norm_num))
    (Subtype.coe_lt_coe.2 (φ.lt_iff_lt.2 (by norm_num))) x (mem_image_of_mem _ ht)

/-- In the restriction of the algebra of first labels on `[-1, 1]` read through the decreasing
bijection `x ↦ φ (-x)`, the product of a labelling of the image of `(0, 1)` and a labelling of
the image of `(2, 3)` is the label of the second when this is not `none`, and the label of the
first otherwise: the image of `(2, 3)` lies on the left. -/
theorem labelFunctor_map_reverseFunctor_map_twoInOne (S : Type) (φ : ℝ ≃o Ioo (-1 : ℝ) 1)
    (x : ∀ i, ((Fam.reverseFunctor φ).map Fam.twoInOne).down.1 i = some (0 : Fin 1) →
      {g : ℝ → Option S // IsLabelling (((Fam.reverseFunctor φ).obj
        (Fam.pair (J := univ) (Fam.isDiscLike_Ioo (show (0 : ℝ) < 1 by norm_num))
          (Fam.isDiscLike_Ioo (show (2 : ℝ) < 3 by norm_num)))).mem i) g})
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 3) :
    (((Fam.reverseFunctor φ ⋙ Fam.labelFunctor S (Icc (-1 : ℝ) 1)).map Fam.twoInOne).map
        (0 : Fin 1) x).1 (φ (-t)) =
      ((x (1 : Fin 2) rfl).1 (φ (-(5 / 2)))).orElse fun _ =>
        (x (0 : Fin 2) rfl).1 (φ (-(1 / 2))) :=
  Fam.labelFunctor_map_apply ((Fam.reverseFunctor φ).map Fam.twoInOne) (0 : Fin 1)
    (i₀ := (1 : Fin 2)) (i₁ := (0 : Fin 2)) rfl rfl
    (fun i _ => (Fin.exists_fin_two.1 ⟨i, rfl⟩).symm)
    ((isBasic_univ_Ioo (show (2 : ℝ) < 3 by norm_num)).image_neg.image_orderIso φ).2.2.1
    ((isBasic_univ_Ioo (show (0 : ℝ) < 1 by norm_num)).image_neg.image_orderIso φ).2.2.1
    ((isBasic_univ_Ioo (show (0 : ℝ) < 3 by norm_num)).image_neg.image_orderIso φ).2.2.1
    (mem_image_of_mem _ (mem_image_of_mem _ (show (5 / 2 : ℝ) ∈ Ioo (2 : ℝ) 3 by norm_num)))
    (mem_image_of_mem _ (mem_image_of_mem _ (show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num)))
    (Subtype.coe_lt_coe.2 (φ.lt_iff_lt.2 (by norm_num))) x
    (mem_image_of_mem _ (mem_image_of_mem _ ht))

/-- The bijection of the line onto `(-1, 1)` in a pair of modules has to be increasing.  The
restriction of the algebra of first labels on `[-1, 1]`, with two labels, to the open interval,
read on the line through the decreasing bijection `x ↦ φ₀ (-x)`, is an `E₁`-algebra: the
monoid `Option Bool` with the product that keeps the last factor that is not `none`.  With the
algebra of first labels on `[-1, 1]` it is not a pair of modules: an equivalence with the
restriction read through an increasing bijection would be a bijection `c` of `Option Bool`
with `c (a * b) = c b * c a` for the product that keeps the first factor that is not `none`,
and there is none. -/
theorem not_isModulePair_reverse_firstLabel (φ₀ : ℝ ≃o Ioo (-1 : ℝ) 1) :
    IsE1Algebra TypeProd.proj (reverse φ₀ ≫ firstLabel Bool (Icc (-1 : ℝ) 1)) ∧
      ¬ IsModulePair TypeProd.proj (reverse φ₀ ≫ firstLabel Bool (Icc (-1 : ℝ) 1))
        (firstLabel Bool (Icc (-1 : ℝ) 1)) := by
  refine ⟨isE1Algebra_reverse_comp φ₀ (isAlgebra_firstLabel Bool _), ?_⟩
  rintro ⟨-, -, φ, h⟩
  obtain ⟨e, he⟩ := (EquivalentOverSanity.areNaturallyEquivalentOver_nerveMap_iff TypeProd.index
    (F := Fam.reverseFunctor φ₀ ⋙ Fam.labelFunctor Bool (Icc (-1 : ℝ) 1))
    (G := reparamFunctor φ ⋙ Fam.labelFunctor Bool (Icc (-1 : ℝ) 1))).1 h
  have hidx : ∀ X : Fam.{0} univ, (e.hom.app X).index = some := fun X => by
    obtain ⟨h1, hm⟩ := he X
    funext i
    exact (congrFun hm i).trans (FinPtd.eqToHom_apply h1 i)
  obtain ⟨cP, hcP⟩ := TypeProd.exists_map_eq_of_index_eq_some (e.hom.app _) (hidx
    (Fam.pair (J := univ) (Fam.isDiscLike_Ioo (show (0 : ℝ) < 1 by norm_num))
      (Fam.isDiscLike_Ioo (show (2 : ℝ) < 3 by norm_num))))
  obtain ⟨cY, hcY⟩ := TypeProd.exists_map_eq_of_index_eq_some (e.hom.app _) (hidx
    (Fam.single (Fam.isDiscLike_Ioo (show (0 : ℝ) < 3 by norm_num))))
  have key : ∀ a : ∀ i : Fin 2, {g : ℝ → Option Bool // IsLabelling
      (((Fam.reverseFunctor φ₀).obj
        (Fam.pair (J := univ) (Fam.isDiscLike_Ioo (show (0 : ℝ) < 1 by norm_num))
          (Fam.isDiscLike_Ioo (show (2 : ℝ) < 3 by norm_num)))).mem i) g},
      cY (0 : Fin 1) (((Fam.reverseFunctor φ₀ ⋙ Fam.labelFunctor Bool (Icc (-1 : ℝ) 1)).map
          Fam.twoInOne).map (0 : Fin 1) fun i _ => a i) =
        ((reparamFunctor φ ⋙ Fam.labelFunctor Bool (Icc (-1 : ℝ) 1)).map Fam.twoInOne).map
          (0 : Fin 1) fun i _ => cP i (a i) := by
    intro a
    have h1 := TypeProd.map_eq_of_eq (e.hom.naturality Fam.twoInOne) (0 : Fin 1) (fun i _ => a i)
    refine ((hcY (0 : Fin 1) _).symm.trans h1).trans ?_
    change ((reparamFunctor φ ⋙ Fam.labelFunctor Bool (Icc (-1 : ℝ) 1)).map Fam.twoInOne).map
      (0 : Fin 1) (fun j _ => (e.hom.app _).map j fun i _ => a i) = _
    exact congrArg (((reparamFunctor φ ⋙ Fam.labelFunctor Bool (Icc (-1 : ℝ) 1)).map
      Fam.twoInOne).map (0 : Fin 1)) (funext fun j => funext fun _ => hcP j _)
  have hsurj : Function.Surjective (cP (0 : Fin 2)) := fun b => by
    obtain ⟨x, hx⟩ := (TypeProd.bijective_map_of_isIso (e.hom.app
      (Fam.pair (J := univ) (Fam.isDiscLike_Ioo (show (0 : ℝ) < 1 by norm_num))
        (Fam.isDiscLike_Ioo (show (2 : ℝ) < 3 by norm_num)))) (0 : Fin 2)).2 b
    exact ⟨x (0 : Fin 2) _, (hcP (0 : Fin 2) x).symm.trans hx⟩
  obtain ⟨bT, hbT⟩ := hsurj (constLabelling _ (some true))
  obtain ⟨bF, hbF⟩ := hsurj (constLabelling _ (some false))
  let a₀ : ∀ i : Fin 2, {g : ℝ → Option Bool // IsLabelling
      (((Fam.reverseFunctor φ₀).obj
        (Fam.pair (J := univ) (Fam.isDiscLike_Ioo (show (0 : ℝ) < 1 by norm_num))
          (Fam.isDiscLike_Ioo (show (2 : ℝ) < 3 by norm_num)))).mem i) g} :=
    fun i => constLabelling _ (some true)
  have hor : ∀ (o : Option Bool) (f : Unit → Option Bool) (c : Bool), o = some c →
      o.orElse f = some c := by
    rintro _ f c rfl
    rfl
  have hval : ∀ b, ∀ t' : ℝ,
      (((Fam.reverseFunctor φ₀ ⋙ Fam.labelFunctor Bool (Icc (-1 : ℝ) 1)).map Fam.twoInOne).map
        (0 : Fin 1) fun i _ => Function.update a₀ (0 : Fin 2) b i).1 t' =
        (constLabelling ((fun x : ℝ => (φ₀ x : ℝ)) '' ((fun x : ℝ => -x) '' Ioo (0 : ℝ) 3))
          (some true)).1 t' := by
    intro b t'
    by_cases ht' : t' ∈ (fun x : ℝ => (φ₀ x : ℝ)) '' ((fun x : ℝ => -x) '' Ioo (0 : ℝ) 3)
    · obtain ⟨_, ⟨t, ht, rfl⟩, rfl⟩ := ht'
      have h1 : (Function.update a₀ (0 : Fin 2) b (1 : Fin 2)).1 (φ₀ (-(5 / 2))) = some true :=
        (congrArg (fun z : {g : ℝ → Option Bool // IsLabelling
            ((fun x : ℝ => (φ₀ x : ℝ)) '' ((fun x : ℝ => -x) '' Ioo (2 : ℝ) 3)) g} =>
            z.1 (φ₀ (-(5 / 2))))
          (Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0) b a₀)).trans
          (constLabelling_apply _ (mem_image_of_mem _ (mem_image_of_mem _
            (show (5 / 2 : ℝ) ∈ Ioo (2 : ℝ) 3 by norm_num))))
      exact (labelFunctor_map_reverseFunctor_map_twoInOne Bool φ₀ _ ht).trans
        ((hor _ _ _ h1).trans
          (constLabelling_apply _ (mem_image_of_mem _ (mem_image_of_mem _ ht))).symm)
    · exact ((((Fam.reverseFunctor φ₀ ⋙ Fam.labelFunctor Bool (Icc (-1 : ℝ) 1)).map
        Fam.twoInOne).map (0 : Fin 1) _).2.eq_none ht').trans
        ((constLabelling _ (some true)).2.eq_none ht').symm
  have hG : ∀ (b : {g : ℝ → Option Bool // IsLabelling
        ((fun x : ℝ => (φ₀ x : ℝ)) '' ((fun x : ℝ => -x) '' Ioo (0 : ℝ) 1)) g}) (c : Bool),
      cP (0 : Fin 2) b = constLabelling _ (some c) →
      (((reparamFunctor φ ⋙ Fam.labelFunctor Bool (Icc (-1 : ℝ) 1)).map Fam.twoInOne).map
        (0 : Fin 1) fun i _ => cP i (Function.update a₀ (0 : Fin 2) b i)).1 (φ 1) = some c := by
    intro b c hb
    have h1 : (cP (0 : Fin 2) (Function.update a₀ (0 : Fin 2) b (0 : Fin 2))).1 (φ (1 / 2)) =
        some c :=
      (congrArg (fun z : {g : ℝ → Option Bool // IsLabelling
          ((fun x : ℝ => (φ₀ x : ℝ)) '' ((fun x : ℝ => -x) '' Ioo (0 : ℝ) 1)) g} =>
        (cP (0 : Fin 2) z).1 (φ (1 / 2))) (Function.update_self (0 : Fin 2) b a₀)).trans
        ((congrArg (fun y : {g : ℝ → Option Bool // IsLabelling
          ((fun x : ℝ => (φ x : ℝ)) '' Ioo (0 : ℝ) 1) g} => y.1 (φ (1 / 2))) hb).trans
          (constLabelling_apply _ (mem_image_of_mem _
            (show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num))))
    exact (labelFunctor_map_reparamFunctor_map_twoInOne Bool φ _
      (show (1 : ℝ) ∈ Ioo (0 : ℝ) 3 by norm_num)).trans (hor _ _ _ h1)
  have hA : ((Fam.reverseFunctor φ₀ ⋙ Fam.labelFunctor Bool (Icc (-1 : ℝ) 1)).map
      Fam.twoInOne).map (0 : Fin 1) (fun i _ => Function.update a₀ (0 : Fin 2) bT i) =
      ((Fam.reverseFunctor φ₀ ⋙ Fam.labelFunctor Bool (Icc (-1 : ℝ) 1)).map
        Fam.twoInOne).map (0 : Fin 1) (fun i _ => Function.update a₀ (0 : Fin 2) bF i) :=
    Subtype.ext (funext fun t' => (hval bT t').trans (hval bF t').symm)
  have hB := (key _).symm.trans ((congrArg (cY (0 : Fin 1)) hA).trans (key _))
  have hfin : some true = some false :=
    (hG bT true hbT).symm.trans ((congrArg (fun y : {g : ℝ → Option Bool // IsLabelling
      ((fun x : ℝ => (φ x : ℝ)) '' Ioo (0 : ℝ) 3) g} => y.1 (φ 1)) hB).trans (hG bF false hbF))
  exact absurd (Option.some.inj hfin) (by decide)

end Orientation

/-! ### Algebras over the little intervals -/

section LittleIntervals

open CatTransfer FurtherNotions.LineAlgebras

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}

/-- **The `E₁`-algebras are the algebras over the little intervals.**  A map on the families of
bounded intervals, to a symmetric monoidal ∞-category, comes from an `E₁`-algebra exactly when it
comes from an algebra over the ∞-operad of little intervals, up to natural equivalence over pointed
finite sets. -/
theorem exists_isE1Algebra_iff (hq : IsSymmetricMonoidal q) {F : boxTuples.{u + 1} 1 ⟶ V} :
    (∃ B, IsE1Algebra q B ∧ AreNaturallyEquivalentOver q (boxes.{u} ≫ B) F) ↔
      ∃ A, IsOperadMap (LittleCubesOperad.liftProj 1) q A ∧
        AreNaturallyEquivalentOver q (boxTupleToCubes 1 ≫ A) F := by
  have hq' := hq.isCoCartesianFibration
  constructor
  · rintro ⟨B, hB, h⟩
    obtain ⟨A, hA, hAB⟩ := exists_littleIntervalsAlgebra hB
    exact ⟨A, hA, areNaturallyEquivalentOver_trans hq' hAB h⟩
  · rintro ⟨A, hA, h⟩
    obtain ⟨B, hB, hBA⟩ := exists_isE1Algebra hq hA
    exact ⟨B, hB, areNaturallyEquivalentOver_trans hq' hBA h⟩

/-- An `E₁`-algebra is determined by its restriction to the families of bounded intervals. -/
theorem areNaturallyEquivalentOver_iff_boxes {B B' : (IntervalOp.{u} univ).1 ⟶ V}
    (hB : IsE1Algebra q B) (hB' : IsE1Algebra q B') :
    AreNaturallyEquivalentOver q B B' ↔
      AreNaturallyEquivalentOver q (boxes ≫ B) (boxes ≫ B') :=
  ⟨areNaturallyEquivalentOver_comp_left boxes, areNaturallyEquivalentOver_of_boxes hB hB'⟩

/-- So is an algebra over the little intervals. -/
theorem areNaturallyEquivalentOver_iff_boxTupleToCubes (hq : IsSymmetricMonoidal q)
    {A A' : LittleCubesOperad.lift.{u + 1} 1 ⟶ V}
    (hA : IsOperadMap (LittleCubesOperad.liftProj 1) q A)
    (hA' : IsOperadMap (LittleCubesOperad.liftProj 1) q A') :
    AreNaturallyEquivalentOver q A A' ↔
      AreNaturallyEquivalentOver q (boxTupleToCubes 1 ≫ A) (boxTupleToCubes 1 ≫ A') :=
  ⟨areNaturallyEquivalentOver_comp_left _,
    areNaturallyEquivalentOver_of_boxTupleToCubes hq.isCoCartesianFibration hA hA'⟩

end LittleIntervals

/-! ### Left and right modules -/

section Modules

open ComparisonTheorems.IntervalAlgebra

/-- **A pair of modules is an algebra with a module at each side**: an algebra over the ∞-operad of
these gives the `E₁`-algebra on the line and the pair on `[-1, 1]`. -/
theorem isModulePair_iff_exists_isAlgebraOf {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}
    [IsSymmetricMonoidal q] {B : (IntervalOp.{u} univ).1 ⟶ V}
    {T : (IntervalOp.{u} (Icc (-1 : ℝ) 1)).1 ⟶ V} :
    IsModulePair q B T ↔ ∃ S, IsAlgebraOf univ q S B ∧ IsAlgebraOf (Icc (-1) 1) q S T :=
  ⟨fun h => (exists_isAlgebraOf h.2.1.2.1 h.2.1.2.2).imp fun _ hS => ⟨hS.isModulePair_iff.1 h, hS⟩,
    fun ⟨_, hB, hT⟩ => hT.isModulePair_iff.2 hB⟩

open Actions

/-- **In sets with the cartesian product, every pair of modules is a monoid with a pointed left set,
on `[-1, 1)`, and a pointed right set, on `(-1, 1]`.** -/
theorem exists_equiv_of_isModulePair {B : (IntervalOp.{0} univ).1 ⟶ nerve TypeProd}
    {F : Fam.{0} (Icc (-1 : ℝ) 1) ⥤ TypeProd} (h : IsModulePair TypeProd.proj B (nerveMap F)) :
    ∃ (A M N : Type) (_ : Monoid A) (_ : MulAction A M) (_ : MulAction Aᵐᵒᵖ N) (m₀ : M) (n₀ : N)
      (a : Points F middle ≃ A) (m : Points F lower ≃ M) (n : Points F upper ≃ N),
      IsActionPair m₀ n₀ a m n :=
  exists_isActionPair h

/-- Every monoid with a pointed left set and a pointed right set arises in this way. -/
theorem exists_isModulePair_of_mulAction {A M N : Type} [Monoid A] [MulAction A M]
    [MulAction Aᵐᵒᵖ N] (m₀ : M) (n₀ : N) : ∃ (B : (IntervalOp.{0} univ).1 ⟶ nerve TypeProd)
      (F : Fam.{0} (Icc (-1 : ℝ) 1) ⥤ TypeProd) (a : Points F middle ≃ A) (m : Points F lower ≃ M)
      (n : Points F upper ≃ N),
      IsModulePair TypeProd.proj B (nerveMap F) ∧ IsActionPair m₀ n₀ a m n :=
  exists_isModulePair m₀ n₀

end Modules

/-! ### The choices -/

section Choices

open FurtherNotions.GluedExcision FurtherNotions.LineAlgebras

/-- **The coordinate of the open interval does not matter**: a pair of modules over an `E₁`-algebra
is one through every increasing bijection of the line onto `(-1, 1)`. -/
theorem isModulePair_iff {V : SSet.{1}} {q : V ⟶ NFin.{1}} {B : (IntervalOp.{0} univ).1 ⟶ V}
    {T : (IntervalOp.{0} (Icc (-1 : ℝ) 1)).1 ⟶ V} :
    IsModulePair q B T ↔ IsE1Algebra q B ∧ IsAlgebra (Icc (-1 : ℝ) 1) q T ∧
      ∀ φ : ℝ ≃o Ioo (-1 : ℝ) 1, AreNaturallyEquivalentOver q B (reparam φ ≫ T) :=
  ⟨fun ⟨hB, hT, φ, h⟩ => ⟨hB, hT, fun φ' => CatTransfer.areNaturallyEquivalentOver_trans
      hT.1.isCoCartesianFibration h (areNaturallyEquivalentOver_reparam hT φ φ')⟩,
    fun ⟨hB, hT, h⟩ => ⟨hB, hT, _, h (orderIsoIooNegOneOne ℝ)⟩⟩

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} {B B' : (IntervalOp.{u} univ).1 ⟶ V}
  {T : (IntervalOp.{u} (Icc (-1 : ℝ) 1)).1 ⟶ V}

/-- **The simplicial object does not matter**: a cocone under the values of a pair of modules is a
relative tensor product exactly when it is a colimit cocone on the disc-like open subsets that
contain both end points, for every symmetric monoidal ∞-category. -/
theorem isRelativeTensorProduct_iff_isColimitCocone_containsEnds (hT : IsModulePair q B T)
    {h : nerve (Disc.{u} (Icc (-1 : ℝ) 1)) ⊗ Δ[1] ⟶ (underlying q : SSet.{u + 1})}
    {x : (underlying q : SSet.{u + 1}) _⦋0⦌}
    (h₀ : ι₀ ≫ h ≫ (underlying q).ι = nerveMap (Disc.single.{u} (Icc (-1 : ℝ) 1)) ≫ T)
    (h₁ : ι₁ ≫ h = const x) :
    IsRelativeTensorProduct q B T (h ≫ (underlying q).ι) ↔
      IsColimitCocone (nerveMap Disc.containsEnds.ι ▷ Δ[1] ≫ h) x := by
  refine ⟨fun hc => ?_, fun hcol => ⟨hT, h₀, h, x, rfl, h₁, exists_bar_of_isColimitCocone hT.2.1 h₀
    hcol⟩⟩
  obtain ⟨h', x', hh, hx, hcol⟩ := isColimitCocone_containsEnds_of_isRelativeTensorProduct hc
  obtain rfl : h' = h := (cancel_mono _).1 hh
  let v : (nerve (Disc.{u} (Icc (-1 : ℝ) 1))) _⦋0⦌ := nerveEquiv.symm ⟨⟨∅, isDiscLike_empty _⟩⟩
  have e : x' = x := (InfinityCat.const_app_vertex x' v).symm.trans
    ((congrArg (fun f => f.app (op ⦋0⦌) v) (hx.symm.trans h₁)).trans
      (InfinityCat.const_app_vertex x v))
  exact e ▸ hcol

/-- **A relative tensor product is determined by the pair of modules** up to equivalence. -/
theorem exists_isInvertibleEdge_of_isRelativeTensorProduct
    {c c' : nerve (Disc.{u} (Icc (-1 : ℝ) 1)) ⊗ Δ[1] ⟶ V}
    (hc : IsRelativeTensorProduct q B T c) (hc' : IsRelativeTensorProduct q B' T c') :
    ∃ (x x' : (underlying q : SSet.{u + 1}) _⦋0⦌) (e : SSet.Edge x x'),
      ι₁ ≫ c = const x.1 ∧ ι₁ ≫ c' = const x'.1 ∧ IsInvertibleEdge e := by
  obtain ⟨h, x, rfl, hx, hcol⟩ := isColimitCocone_containsEnds_of_isRelativeTensorProduct hc
  obtain ⟨h', x', rfl, hx', hcol'⟩ := isColimitCocone_containsEnds_of_isRelativeTensorProduct hc'
  have h₀ : ι₀ ≫ h = ι₀ ≫ h' := by
    rw [← cancel_mono (underlying q).ι, Category.assoc, Category.assoc, hc.2.1, hc'.2.1]
  obtain ⟨e, he⟩ := hcol.exists_isInvertibleEdge hcol'
    (by rw [ι₀_comp_assoc, ι₀_comp_assoc, h₀])
  refine ⟨x, x', e, ?_, ?_, he⟩
  · rw [← Category.assoc, hx]
    rfl
  · rw [← Category.assoc, hx']
    rfl

end Choices

end IntervalSanity

end FactorizationHomology
