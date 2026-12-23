import Canon.HigherCat.AlgUple.Sanity
import Canon.Lemmas.HigherCat.AlgUpleOrderedMonoid
import Canon.HigherCat.DwyerKan.Sanity
import Canon.HigherCat.DwyerKan.Witnesses.CompleteReflect
import Canon.HigherCat.DwyerKan.Witnesses.SegalEquivalentObj
import Canon.HigherCat.Extension.Sanity
import Canon.HigherCat.HigherMorita
import Canon.HigherCat.HigherMorita.Witnesses.BicyclicCompletion
import Canon.HigherCat.MappingSpace.Sanity
import Canon.HigherCat.Morita.Witnesses.Delooping
import Canon.HigherCat.Morita.Witnesses.UnderlyingSegalTwoObjects
import Canon.HigherCat.NFold.Sanity
import Canon.HigherCat.PointedMorita.Witnesses.Delooping
import Canon.HigherCat.Truncation.Sanity
import Canon.InfinityCat.DeltaMonoidal.Sanity
import Canon.Lemmas.HigherCat.AlgUpleNerve
import Canon.Lemmas.HigherCat.AlgUpleTruthValues
import Canon.Lemmas.HigherCat.Anodyne
import Canon.Lemmas.HigherCat.AugmentedSubspaces
import Canon.Lemmas.HigherCat.AugmentedSubspacesTensor
import Canon.Lemmas.HigherCat.BarComplete
import Canon.Lemmas.HigherCat.BarDelta
import Canon.Lemmas.HigherCat.ChainSpaceOne
import Canon.Lemmas.HigherCat.EmptyCompletion
import Canon.Lemmas.HigherCat.MoritaTrivial
import Canon.Lemmas.HigherCat.SegalComposition
import Canon.Lemmas.HigherCat.UnderlyingSegalObjects
import Canon.Lemmas.HigherCat.UnderlyingSegalTerminal
import Canon.Lemmas.InfinityCat.PluralFamilies
import Canon.Lemmas.InfinityCat.TrivialTensor

/-!
# Tests of the higher Morita category `Alg_(n)(S)`

The higher Morita category is the completion of the fold Segal space underlying Haugseng's
uple space of composite algebras; it exists only for a `Δⁿ`-monoidal infinity-category with
good relative tensor products: the plural types under disjoint union, a monoidal
infinity-category without them, have none.  It is determined by `p` up to a span of Dwyer–Kan
equivalences, it is a complete fold Segal space, so that its
truncation `Alg°_(n)(S)` is a complete fold Segal space too, and its objects are given by the
algebras.  With no tensor product, `Alg_(0)(S)` is `S`: for the nerve of a partial order the
higher Morita categories are the completions of the nerve.  With one tensor product, the
truth values under disjunction have a higher Morita category with exactly two objects up to
equivalence, one for each truth value, and in any higher Morita category of the types under
disjoint union bimodules compose over an algebra by the pushout, their relative tensor product.  Again with one tensor product, let `N` be a
monoid, commutative or not, in which a product is the unit only if its first factor is, such as
the natural numbers under addition or a free monoid.  Its higher Morita category is the delooping of `N`: one object, the unit
algebra; the elements of `N` as 1-morphisms, the bimodules over the unit algebra, composed by
the multiplication, their relative tensor product; and only identities above, so that the
morphisms from the unit algebra to itself form `Alg_(0)` of the bimodules.  For a commutative
monoid the delooping is the higher Morita category exactly when the unit is the only
invertible element: the delooping of the integers under multiplication is not complete and
is not their higher Morita category.

With any number `n` of tensor products, let `A` be an additive commutative monoid in which a
sum is zero only if its first summand is, such as the natural numbers.  Its higher Morita
category is the `n`-fold delooping of `A`, the `n`-fold bar construction: one `k`-morphism
for `k < n`, the elements of `A` as `n`-morphisms, composed in each of the `n` directions by
the addition, and only identities above.  The recursion holds: the mapping space between two
objects of the higher Morita category of `A` with `n + 1` tensor products is the higher
Morita category, with `n` tensor products, of the bimodules over the unit algebra, which are
the elements of `A`.  Then `Alg°_(n)` is the `n`-fold bar construction, and the mapping
spaces of `Alg°_(n + 1)` are `Alg°_(n)`.  The iterated delooping of a commutative group other
than zero is not its higher Morita category.

Over a field `k`, the subspaces of the free algebra `k⟨x, y⟩` that contain `1` or lie in the
augmentation ideal have a higher Morita category whose objects up to equivalence are the unital
subalgebras, such as `k`, `k[x]` and `k[y]`; the bimodules are the subspaces closed under two of
them, left and right kept apart, and compose over the middle algebra by the span of the
products; the maps between two algebras are the chains of inclusions of their bimodules, which is
`Alg_(0)` of the bimodules.

In all the monoid models before these the unit is the only algebra.  The bicyclic monoid with its order has
the algebras `(i, i)`; the algebra `(1, 1)` is Morita equivalent to the unit and not equal to
it.  The higher Morita category is the delooping, in which these two are one object.
-/

namespace HigherCat

namespace HigherMoritaSanity

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat NUpleSimplicialSpace

variable {n : ℕ} {C : SSet.{u}} (p : C ⟶ NDelta.{u} n)

/-- The choice of the uple space of composite algebras does not matter: if `Y₀` is one, the
higher Morita categories of `p` are the completions of the fold Segal space underlying
`Y₀`. -/
theorem isHigherMoritaCategory_iff_of_isAlgUple (hp : IsDeltaMonoidal n p)
    (hgood : ∀ (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal p k r → HasGoodRelativeTensorProducts r)
    {Y₀ : NUpleSimplicialSpace.{u} (n + 1)} (hY₀ : IsAlgUple p Y₀)
    (X : NUpleSimplicialSpace.{u} (n + 1)) :
    IsHigherMoritaCategory p X ↔ ∃ i : (underlyingSegal (n + 1)).obj Y₀ ⟶ X, IsCompletion i := by
  constructor
  · rintro ⟨-, -, Y, i, hY, hi⟩
    obtain ⟨e⟩ := AlgUpleSanity.isAlgUple_nonempty_iso p hY₀ hY
    exact ⟨(underlyingSegal (n + 1)).map e.hom ≫ i, hi.isIso_comp _
      (hi.1.of_iso ((underlyingSegal (n + 1)).mapIso e.symm))⟩
  · rintro ⟨i, hi⟩
    exact ⟨hp, hgood, Y₀, i, hY₀, hi⟩

/-! ### First properties -/

/-- An uple space isomorphic to a higher Morita category of `p` is a higher Morita category
of `p`. -/
theorem isHigherMoritaCategory_of_iso {X X' : NUpleSimplicialSpace.{u} (n + 1)} (e : X ≅ X')
    (h : IsHigherMoritaCategory p X) : IsHigherMoritaCategory p X' := by
  obtain ⟨hp, hg, Y, i, hY, hi⟩ := h
  exact ⟨hp, hg, Y, i ≫ e.hom, hY, hi.1, hi.2.1.of_iso e, hi.2.2.comp_isIso e.hom⟩

/-- Only a `Δⁿ`-monoidal infinity-category has a higher Morita category. -/
theorem isDeltaMonoidal_of_isHigherMoritaCategory {X : NUpleSimplicialSpace.{u} (n + 1)}
    (h : IsHigherMoritaCategory p X) : IsDeltaMonoidal n p :=
  h.1

/-- If `p` has a higher Morita category, each of its underlying monoidal infinity-categories has good
relative tensor products. -/
theorem hasGoodRelativeTensorProducts_of_isHigherMoritaCategory
    {X : NUpleSimplicialSpace.{u} (n + 1)} (h : IsHigherMoritaCategory p X) (k : Fin n)
    {D : SSet.{u}} (r : D ⟶ NDelta.{u} 1) (hr : IsUnderlyingMonoidal p k r) :
    HasGoodRelativeTensorProducts r :=
  h.2.1 k D r hr

/-- A higher Morita category is an `(∞, n + 1)`-category: a complete `(n + 1)`-fold Segal
space. -/
theorem isCompleteNFoldSegal_of_isHigherMoritaCategory {X : NUpleSimplicialSpace.{u} (n + 1)}
    (h : IsHigherMoritaCategory p X) : IsCompleteNFoldSegal X := by
  obtain ⟨-, -, Y, i, -, hi⟩ := h
  exact hi.2.1

/-- Throwing away the `(n + 1)`-morphisms of a higher Morita category that are not invertible
leaves an `(∞, n)`-category `Alg°_(n)(S)`: the truncation is a complete `n`-fold Segal
space. -/
theorem isCompleteNFoldSegal_truncation_of_isHigherMoritaCategory
    {X : NUpleSimplicialSpace.{u} (n + 1)} (h : IsHigherMoritaCategory p X) :
    IsCompleteNFoldSegal ((truncation n 1).obj X) :=
  isCompleteNFoldSegal_truncation_obj (isCompleteNFoldSegal_of_isHigherMoritaCategory p h)

/-- The constant uple space at the interval, which is not complete, is not a higher Morita
category of any `p`. -/
theorem not_isHigherMoritaCategory_const_interval :
    ¬ IsHigherMoritaCategory p (NUpleSimplicialSpace.const (n + 1) (Δ[1] : SSet.{u})) :=
  fun h => not_isCompleteNFoldSegal_const_interval (n + 1)
    (isCompleteNFoldSegal_of_isHigherMoritaCategory p h)

/-- A completion of the underlying Segal space of the uple space of composite algebras of `p`
has an object exactly when `p` has an algebra, that is a composite algebra of the shape
`([0], …, [0])`. -/
theorem nonempty_obj_iff_of_isCompletion {X Y : NUpleSimplicialSpace.{u} (n + 1)}
    (i : (underlyingSegal (n + 1)).obj Y ⟶ X) (hY : IsAlgUple p Y) (hi : IsCompletion i) :
    Nonempty X.Obj ↔ ∃ M : NDelta.over.{u} (zeroIndex n) ⟶ C,
      DeltaAlg.IsComposite p (zeroIndex n) M := by
  obtain ⟨ι, hι⟩ := hY
  constructor
  · rintro ⟨x⟩
    obtain ⟨x₀, -⟩ := hi.exists_isEquivalentObj x
    exact ⟨_, AlgUpleSanity.isComposite_of_app_eq_homVertexEquiv p hι (zeroIndex (n + 1))
      (objMap ((underlyingSegalCounit (n + 1)).app Y) x₀) _
      ((homVertexEquiv _ _).apply_symm_apply _).symm
      (stdSimplex.objEquiv.symm (𝟙 _))⟩
  · rintro ⟨M, hM⟩
    obtain ⟨y, -⟩ := AlgUpleSanity.exists_app_eq_const_of_isComposite p hι (zeroIndex (n + 1))
      M hM
    obtain ⟨x₀, -⟩ := objMap_underlyingSegalCounit_surjective (n + 1) Y y
    exact ⟨objMap i x₀⟩

/-- The objects of a higher Morita category are given by the algebras with `n` compatible
multiplications: it has an object exactly when `p` has an algebra, a composite algebra of the
shape `([0], …, [0])`. -/
theorem nonempty_obj_iff_of_isHigherMoritaCategory {X : NUpleSimplicialSpace.{u} (n + 1)}
    (h : IsHigherMoritaCategory p X) :
    Nonempty X.Obj ↔ ∃ M : NDelta.over.{u} (zeroIndex n) ⟶ C,
      DeltaAlg.IsComposite p (zeroIndex n) M := by
  obtain ⟨-, -, Y, i, hY, hi⟩ := h
  exact nonempty_obj_iff_of_isCompletion p i hY hi

/-- For `n ≥ 1`, a `p` whose total space has no vertex has no higher Morita category: it is
not a `Δⁿ`-monoidal infinity-category, which has a unit object. -/
theorem not_isHigherMoritaCategory_of_isEmpty (hn : 0 < n) [IsEmpty (C _⦋0⦌)]
    (X : NUpleSimplicialSpace.{u} (n + 1)) : ¬ IsHigherMoritaCategory p X := fun h => by
  have := h.1
  obtain ⟨x, -⟩ := DeltaMonoidalSanity.exists_vertex_over_pt hn p fun _ => ⦋0⦌
  exact isEmptyElim x

/-- If `C` has no vertex there is no algebra, and the point is not a higher Morita category of
`p`: it has an object. -/
theorem not_isHigherMoritaCategory_const_point [IsEmpty (C _⦋0⦌)] :
    ¬ IsHigherMoritaCategory p (NUpleSimplicialSpace.const (n + 1) (Δ[0] : SSet.{u})) :=
  fun h => by
    obtain ⟨M, -⟩ := (nonempty_obj_iff_of_isHigherMoritaCategory p h).1
      ⟨stdSimplex.objEquiv.symm (𝟙 _)⟩
    exact isEmptyElim (M.app (op ⦋0⦌)
      (nerveEquiv.symm (op (Over.mk (𝟙 (DeltaN.of.{u} (zeroIndex n)))))))

/-- The empty infinity-category, with no tensor products: if `C` has no vertex and `n = 0`
there is no algebra, and the constant simplicial space at the empty simplicial set is a Morita
category of `p`. -/
theorem isHigherMoritaCategory_const_bot (p : C ⟶ NDelta.{u} 0) [IsEmpty (C _⦋0⦌)] :
    IsHigherMoritaCategory p (NUpleSimplicialSpace.const (0 + 1) ((⊥ : C.Subcomplex) : SSet.{u})) := by
  have he : IsEmpty (((⊥ : C.Subcomplex) : SSet.{u}) _⦋0⦌) := ⟨fun x => x.2.elim⟩
  have hk : KanComplex ((⊥ : C.Subcomplex) : SSet.{u}) := kanComplex_of_isEmpty _
  exact ⟨isDeltaMonoidal_zero_of_isEmpty p, fun k => k.elim0,
    _, (underlyingSegalCounit (0 + 1)).app _, AlgUpleSanity.isAlgUple_const_bot p,
    isCompletion_underlyingSegalCounit_const_of_isEmpty 0 _⟩

/-! ### Without good relative tensor products -/

/-- A non-example that has its tensor product, algebras and bimodules: the plural types, the
types with no element or at least two, form a monoidal infinity-category under disjoint union in
which relative tensor products do not exist, and no uple space is their higher Morita category.
In particular the empty uple space, which has no algebra to compose, is not one. -/
theorem not_exists_isHigherMoritaCategory_plural :
    IsDeltaMonoidal 1 (PluralFam.deltaProj 1) ∧
      ¬ ∃ X : NUpleSimplicialSpace.{1} (1 + 1),
        IsHigherMoritaCategory (PluralFam.deltaProj 1) X :=
  ⟨PluralFam.isDeltaMonoidal_deltaProj 1, fun ⟨_, h⟩ =>
    PluralFam.not_hasGoodRelativeTensorProducts_deltaProj
      (h.2.1 0 _ _ PluralFam.isUnderlyingMonoidal_deltaProj)⟩

/-! ### The trivial model: the identity of the base -/

/-- For an isomorphism onto the base, an infinity-category with `n` compatible tensor products
whose underlying infinity-category is a point, the higher Morita categories are the completions of
the point: an uple space is a higher Morita category exactly when it is a completion of the constant
uple space at the point. -/
theorem isHigherMoritaCategory_iff_of_isIso {S : SSet.{u}} (q : S ⟶ NDelta.{u} n) [IsIso q]
    (X : NUpleSimplicialSpace.{u} (n + 1)) :
    IsHigherMoritaCategory q X ↔
      ∃ i : NUpleSimplicialSpace.const (n + 1) (Δ[0] : SSet.{u}) ⟶ X, IsCompletion i := by
  constructor
  · rintro ⟨-, -, Y, i, hY, hi⟩
    obtain ⟨e⟩ := AlgUpleSanity.isAlgUple_nonempty_iso _ (isAlgUple_const_point_of_isIso q) hY
    have hterm : ∀ k, Nonempty (Limits.IsTerminal (Y.obj k)) := fun k =>
      ⟨Limits.IsTerminal.ofIso stdSimplex.isTerminalObj₀ (e.app k)⟩
    have hiso := isIso_underlyingSegalCounit_of_isTerminal (n + 1) Y hterm
    exact ⟨e.hom ≫ inv ((underlyingSegalCounit (n + 1)).app Y) ≫ i,
      (hi.isIso_comp _ (isNFoldSegal_of_forall_isTerminal Y hterm)).isIso_comp _
        (isNFoldSegal_of_forall_isTerminal _ fun _ => ⟨stdSimplex.isTerminalObj₀⟩)⟩
  · rintro ⟨i, hi⟩
    have hiso := isIso_underlyingSegalCounit_of_isTerminal (n + 1)
      (NUpleSimplicialSpace.const (n + 1) (Δ[0] : SSet.{u}))
      (fun _ => ⟨stdSimplex.isTerminalObj₀⟩)
    exact ⟨isDeltaMonoidal_of_isIso _,
      hasGoodRelativeTensorProducts_of_isUnderlyingMonoidal_of_isIso _,
      NUpleSimplicialSpace.const (n + 1) (Δ[0] : SSet.{u}),
      (underlyingSegalCounit (n + 1)).app (NUpleSimplicialSpace.const (n + 1) Δ[0]) ≫ i,
      isAlgUple_const_point_of_isIso q,
      hi.isIso_comp _ (isNFoldSegal_underlyingSegal_of_isTerminal (n + 1) _
        fun _ => ⟨stdSimplex.isTerminalObj₀⟩)⟩

/-- For the identity of the base, the higher Morita categories are the completions of the point: an
uple space is a higher Morita category exactly when it is a completion of the constant uple space at
the point. -/
theorem isHigherMoritaCategory_id_iff (X : NUpleSimplicialSpace.{u} (n + 1)) :
    IsHigherMoritaCategory (𝟙 (NDelta.{u} n)) X ↔
      ∃ i : NUpleSimplicialSpace.const (n + 1) (Δ[0] : SSet.{u}) ⟶ X, IsCompletion i :=
  isHigherMoritaCategory_iff_of_isIso _ X

/-- A real example: for the identity of the base, the trivial infinity-category with `n`
compatible tensor products, the constant uple space at the point is a higher Morita category: there
is one algebra, and its only bimodules and maps are identities. -/
theorem isHigherMoritaCategory_id_const_point :
    IsHigherMoritaCategory (𝟙 (NDelta.{u} n)) (NUpleSimplicialSpace.const (n + 1) (Δ[0] : SSet.{u})) :=
  HigherCat.isHigherMoritaCategory_id_const_point

/-- For the identity of the base, a higher Morita category has an object to which every object is
equivalent: there is only one algebra. -/
theorem exists_obj_forall_isEquivalentObj_of_isHigherMoritaCategory_id
    {X : NUpleSimplicialSpace.{u} (n + 1)} (h : IsHigherMoritaCategory (𝟙 (NDelta.{u} n)) X) :
    ∃ a : X.Obj, ∀ x : X.Obj, IsEquivalentObj X a x := by
  obtain ⟨i, hi⟩ := (isHigherMoritaCategory_id_iff X).1 h
  refine ⟨objMap i (stdSimplex.obj₀Equiv.symm 0), fun x => ?_⟩
  obtain ⟨b, hb⟩ := hi.exists_isEquivalentObj x
  have hb0 : b = stdSimplex.obj₀Equiv.symm 0 :=
    stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
  rwa [hb0] at hb

/-- The trivial infinity-category with `n` compatible tensor products, the identity of the
base: the point is its higher Morita category, and the empty uple space is not, because the
one algebra gives an object. -/
theorem isHigherMoritaCategory_id_const_point_and_not_const_bot :
    IsHigherMoritaCategory (𝟙 (NDelta.{u} n))
        (NUpleSimplicialSpace.const (n + 1) (Δ[0] : SSet.{u})) ∧
      ¬ IsHigherMoritaCategory (𝟙 (NDelta.{u} n)) (NUpleSimplicialSpace.const (n + 1)
        ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})) := by
  refine ⟨isHigherMoritaCategory_id_const_point, fun h => ?_⟩
  obtain ⟨x⟩ := (nonempty_obj_iff_of_isHigherMoritaCategory _ h).2
    ⟨_, isComposite_id_overProj _⟩
  exact x.2.elim

/-! ### The higher Morita category is determined by `p` -/

/-- Any two completions of the underlying Segal spaces of uple spaces of composite algebras
of `p` are joined by a span of Dwyer–Kan equivalences: the uple space of composite algebras is
determined by `p` up to isomorphism. -/
theorem exists_span_of_isCompletion {X X' Y Y' : NUpleSimplicialSpace.{u} (n + 1)}
    (i : (underlyingSegal (n + 1)).obj Y ⟶ X) (i' : (underlyingSegal (n + 1)).obj Y' ⟶ X')
    (hY : IsAlgUple p Y) (hY' : IsAlgUple p Y') (hi : IsCompletion i) (hi' : IsCompletion i') :
    ∃ (W : NUpleSimplicialSpace.{u} (n + 1)) (f : W ⟶ X) (g : W ⟶ X'),
      IsDwyerKanEquivalence f ∧ IsDwyerKanEquivalence g := by
  obtain ⟨e⟩ := AlgUpleSanity.isAlgUple_nonempty_iso p hY hY'
  exact ⟨_, i, (underlyingSegal (n + 1)).map e.hom ≫ i', hi.2.2, hi'.2.2.isIso_comp _⟩

/-- Any two higher Morita categories of `p` are joined by a span of Dwyer–Kan equivalences:
the `(∞, n + 1)`-category `Alg_(n)(S)` is determined by `S`. -/
theorem exists_span_of_isHigherMoritaCategory {X X' : NUpleSimplicialSpace.{u} (n + 1)}
    (h : IsHigherMoritaCategory p X) (h' : IsHigherMoritaCategory p X') :
    ∃ (W : NUpleSimplicialSpace.{u} (n + 1)) (f : W ⟶ X) (g : W ⟶ X'),
      IsDwyerKanEquivalence f ∧ IsDwyerKanEquivalence g := by
  obtain ⟨-, -, Y, i, hY, hi⟩ := h
  obtain ⟨-, -, Y', i', hY', hi'⟩ := h'
  exact exists_span_of_isCompletion p i i' hY hY' hi hi'

/-- The completion identifies exactly the Morita equivalent algebras.  A higher Morita category
`X` of `p` receives a map `i` from the fold Segal space underlying an uple space `Y` of
composite algebras, whose objects lie over the algebras and all algebras occur; every object of
`X` is equivalent to an image of one, and two images are equivalent in `X` exactly when the
two objects are equivalent already in the space underlying `Y`: Morita equivalence of algebras
is the relation of equivalence of objects there. -/
theorem isEquivalentObj_iff_of_isHigherMoritaCategory {X : NUpleSimplicialSpace.{u} (n + 1)}
    (h : IsHigherMoritaCategory p X) :
    ∃ (Y : NUpleSimplicialSpace.{u} (n + 1)) (i : (underlyingSegal (n + 1)).obj Y ⟶ X),
      IsAlgUple p Y ∧
      (∀ y : Y.Obj, ∃ a, objMap ((underlyingSegalCounit (n + 1)).app Y) a = y) ∧
      (∀ x : X.Obj, ∃ a, IsEquivalentObj X (objMap i a) x) ∧
      ∀ a b, IsEquivalentObj X (objMap i a) (objMap i b) ↔
        IsEquivalentObj ((underlyingSegal (n + 1)).obj Y) a b := by
  obtain ⟨-, -, Y, i, hY, hi⟩ := h
  exact ⟨Y, i, hY, objMap_underlyingSegalCounit_surjective (n + 1) Y,
    hi.exists_isEquivalentObj, fun a b =>
      ⟨hi.2.2.isEquivalentObj_of_map_of_isNFoldSegal hi.1 hi.2.1.1, IsEquivalentObj.map i⟩⟩

/-! ### No tensor product: `Alg_(0)(S)` is `S` -/

section PartialOrder

variable {P : Type u} [PartialOrder P] (p : nerve P ⟶ NDelta.{u} 0)

/-- With no tensor product the higher Morita category is the infinity-category itself.  For
the nerve of a partial order `P` the higher Morita categories are the completions of the
nerve of `P`, taken with discrete levels. -/
theorem isHigherMoritaCategory_nerve_partialOrder_iff (X : NUpleSimplicialSpace.{u} (0 + 1)) :
    IsHigherMoritaCategory p X ↔ ∃ i : discreteSpace.obj (nerve P) ⟶ X, IsCompletion i :=
  isHigherMoritaCategory_iff_of_isAlgUple p (isDeltaMonoidal_zero_nerve p) (fun k => k.elim0)
    (isAlgUple_discreteSpace_nerve p) X

/-- With no tensor product, the nerve of a partial order with discrete levels is a higher
Morita category of the nerve: `Alg_(0)(S) = S`. -/
theorem isHigherMoritaCategory_nerve_partialOrder :
    IsHigherMoritaCategory p (discreteSpace.obj (nerve P)) :=
  (isHigherMoritaCategory_nerve_partialOrder_iff p _).2 ⟨𝟙 _, (isCompletion_id_iff _).2
    ((isCompleteNFoldSegal_ofSimplicial_iff (nerve P ⋙ discrete)).2
      (isCompleteSegalSpace_nerve_partialOrder P))⟩

/-- With no tensor products, two distinct elements of a partial order give two inequivalent
objects of every higher Morita category of its nerve: a higher Morita category of the interval, the nerve of
`Fin 2`, has two objects that are not equivalent. -/
theorem exists_not_isEquivalentObj_of_isHigherMoritaCategory_nerve
    {X : NUpleSimplicialSpace.{u} (0 + 1)} (h : IsHigherMoritaCategory p X) {x y : P} (hxy : x ≠ y) :
    ∃ a b : X.Obj, ¬ IsEquivalentObj X a b := by
  obtain ⟨i, hi⟩ := (isHigherMoritaCategory_nerve_partialOrder_iff p X).1 h
  refine ⟨objMap i (nerveEquiv.symm x), objMap i (nerveEquiv.symm y), ?_⟩
  rintro ⟨u, v, -, -⟩
  obtain ⟨a, -⟩ := Quot.exists_rep u
  obtain ⟨b, -⟩ := Quot.exists_rep v
  obtain ⟨a'⟩ := (hi.2.2.2 (nerveEquiv.symm x) (nerveEquiv.symm y)).nonempty_obj ⟨a⟩
  obtain ⟨b'⟩ := (hi.2.2.2 (nerveEquiv.symm y) (nerveEquiv.symm x)).nonempty_obj ⟨b⟩
  obtain ⟨f, -⟩ := nerve.edgeMk_surjective (discreteSpace.homObjEquiv _ _ _ a')
  obtain ⟨g, -⟩ := nerve.edgeMk_surjective (discreteSpace.homObjEquiv _ _ _ b')
  exact hxy (le_antisymm (leOfHom f) (leOfHom g))

/-- With no tensor products, the constant simplicial space at the point is not a Morita
category of the nerve of a partial order with two distinct elements: its objects are all
equal. -/
theorem not_isHigherMoritaCategory_nerve_const_point {x y : P} (hxy : x ≠ y) :
    ¬ IsHigherMoritaCategory p (NUpleSimplicialSpace.const (0 + 1) (Δ[0] : SSet.{u})) := fun h => by
  obtain ⟨a, b, hab⟩ := exists_not_isEquivalentObj_of_isHigherMoritaCategory_nerve p h hxy
  obtain rfl : a = b := stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
  exact hab (IsEquivalentObj.refl _ _)

end PartialOrder

/-- The interval with no tensor products: the nerve of `Fin 2` with discrete levels is a Morita
category of the nerve of `Fin 2`, and its two objects are not equivalent. -/
theorem isHigherMoritaCategory_nerve_fin_two (p : nerve (Fin 2) ⟶ NDelta.{0} 0) :
    IsHigherMoritaCategory p (discreteSpace.obj (nerve (Fin 2))) ∧
      ¬ IsEquivalentObj (discreteSpace.obj (nerve (Fin 2))) (nerveEquiv.symm 0)
        (nerveEquiv.symm 1) :=
  ⟨isHigherMoritaCategory_nerve_partialOrder p, (isEquivalentObj_nerve_fin_two 0).2⟩

/-! ### One idempotent tensor product: the truth values under disjunction -/

/-- Every uple space of composite algebras of the truth values with one tensor product,
disjunction, is an uple Segal space. -/
theorem isNUpleSegal_of_isAlgUple_truthValues {Y : NUpleSimplicialSpace.{u} 2}
    (hY : IsAlgUple (PropFam.deltaProj.{u} 1) Y) : IsNUpleSegal Y :=
  PropFam.isNUpleSegal_chainSpace_one.of_iso
    (Classical.choice (AlgUpleSanity.isAlgUple_nonempty_iso _ hY
      (isAlgUple_chainSpace (PropFam.isPullback_deltaProj.{u} 1)))).symm

/-- A real example with a tensor product: the truth values with one tensor product,
disjunction.  The 2-fold Segal space underlying their uple space `Y` of composite algebras is
complete, so it is a higher Morita category, with the identity as completion map.  The uple space `Y`
itself is not a 2-fold Segal space, since `false` implies `true`, a map of algebras that is not
an identity; so `Y` has no completion, and the passage to the underlying Segal space cannot be
left out. -/
theorem isHigherMoritaCategory_underlyingSegal_of_isAlgUple_truthValues
    {Y : NUpleSimplicialSpace.{u} 2} (hY : IsAlgUple (PropFam.deltaProj.{u} 1) Y) :
    IsHigherMoritaCategory (PropFam.deltaProj.{u} 1) ((underlyingSegal 2).obj Y) ∧
      ¬ IsNFoldSegal Y := by
  obtain ⟨e⟩ := AlgUpleSanity.isAlgUple_nonempty_iso _ hY
    (isAlgUple_chainSpace (PropFam.isPullback_deltaProj.{u} 1))
  obtain ⟨ι, hι, hv⟩ := AlgUpleSanity.exists_embedding_truthValues_of_isAlgUple hY
  obtain ⟨y, -⟩ := hv (zeroIndex 2) True
  have hg := AlgUpleSanity.isDeltaMonoidal_and_good_of_isAlgUple _ hY (zeroIndex 2) y
  exact ⟨⟨hg.1, hg.2, Y, 𝟙 _, hY,
    (isCompletion_id_iff _).2 (PropFam.isCompleteNFoldSegal_underlyingSegal_chainSpace_one.of_iso
      ((underlyingSegal 2).mapIso e.symm))⟩,
    fun h => not_isNFoldSegal_chainSpace_succ 0 (h.of_iso e)⟩

/-- The truth values with one tensor product, disjunction, have an uple space of composite
algebras, and the 2-fold Segal space underlying it is a higher Morita category of them: they have a
Morita category. -/
theorem exists_isHigherMoritaCategory_truthValues :
    ∃ Y : NUpleSimplicialSpace.{u} 2, IsAlgUple (PropFam.deltaProj.{u} 1) Y ∧
      IsHigherMoritaCategory (PropFam.deltaProj.{u} 1) ((underlyingSegal 2).obj Y) := by
  obtain ⟨Y, hY⟩ := AlgUpleSanity.exists_isAlgUple_truthValues.{u} 1
  exact ⟨Y, hY, (isHigherMoritaCategory_underlyingSegal_of_isAlgUple_truthValues hY).1⟩

/-- In the 2-fold Segal space underlying the uple space `Y` of composite algebras of the truth
values with one tensor product, two objects are equivalent exactly when they lie over the same
object of `Y`, that is over the same algebra. -/
theorem isEquivalentObj_underlyingSegal_iff_of_isAlgUple_truthValues
    {Y : NUpleSimplicialSpace.{u} 2} (hY : IsAlgUple (PropFam.deltaProj.{u} 1) Y)
    (w w' : ((underlyingSegal 2).obj Y).Obj) :
    IsEquivalentObj ((underlyingSegal 2).obj Y) w w' ↔
      objMap ((underlyingSegalCounit 2).app Y) w =
        objMap ((underlyingSegalCounit 2).app Y) w' := by
  obtain ⟨e⟩ : Nonempty (Y ≅ PropFam.chainType.{u} 1 ⋙ discrete) :=
    AlgUpleSanity.isAlgUple_nonempty_iso _ hY
      (isAlgUple_chainSpace (PropFam.isPullback_deltaProj.{u} 1))
  have he := (surjective_objMap_and_isEquivalentObj_iff_underlyingSegal_two_comp_discrete
    (PropFam.chainType.{u} 1) PropFam.isNUpleSegal_chainSpace_one
    PropFam.chainSpace_one_satisfiesCSS).2
  have hn : ∀ w : ((underlyingSegal 2).obj Y).Obj,
      objMap ((underlyingSegalCounit 2).app _) (objMap ((underlyingSegal 2).map e.hom) w) =
        objMap e.hom (objMap ((underlyingSegalCounit 2).app Y) w) := fun w =>
    congrArg (fun φ => objMap φ w) ((underlyingSegalCounit 2).naturality e.hom)
  have hinv : ∀ y : Y.Obj, objMap e.inv (objMap e.hom y) = y := fun y =>
    congrArg (fun φ => objMap φ y) e.hom_inv_id
  have hinv' : ∀ w : ((underlyingSegal 2).obj Y).Obj,
      objMap ((underlyingSegal 2).map e.inv) (objMap ((underlyingSegal 2).map e.hom) w) = w :=
    fun w => congrArg (fun φ => objMap φ w) (((underlyingSegal 2).mapIso e).hom_inv_id)
  constructor
  · intro h
    have h1 := (he _ _).1 (IsEquivalentObj.map ((underlyingSegal 2).map e.hom) h)
    rw [hn, hn] at h1
    rw [← hinv (objMap _ w), h1, hinv]
  · intro h
    have h1 := (he (objMap ((underlyingSegal 2).map e.hom) w)
      (objMap ((underlyingSegal 2).map e.hom) w')).2 (by rw [hn, hn, h])
    have h2 := IsEquivalentObj.map ((underlyingSegal 2).map e.inv) h1
    rwa [hinv', hinv'] at h2

/-- Every higher Morita category of the truth values with one tensor product, disjunction, has exactly
two objects up to equivalence, one for each truth value: its objects are classified up to
equivalence by a surjective map to the truth values. -/
theorem exists_surjective_isEquivalentObj_iff_of_isHigherMoritaCategory_truthValues
    {X : NUpleSimplicialSpace.{u} 2} (h : IsHigherMoritaCategory (PropFam.deltaProj.{u} 1) X) :
    ∃ t : X.Obj → Prop, Function.Surjective t ∧
      ∀ x y : X.Obj, IsEquivalentObj X x y ↔ (t x ↔ t y) := by
  obtain ⟨-, -, Y, i, hY, hi⟩ := h
  obtain ⟨e⟩ : Nonempty (Y ≅ PropFam.chainType.{u} 1 ⋙ discrete) :=
    AlgUpleSanity.isAlgUple_nonempty_iso _ hY
      (isAlgUple_chainSpace (PropFam.isPullback_deltaProj.{u} 1))
  have hW : IsCompleteNFoldSegal ((underlyingSegal 2).obj Y) :=
    PropFam.isCompleteNFoldSegal_underlyingSegal_chainSpace_one.of_iso
      ((underlyingSegal 2).mapIso e.symm)
  obtain ⟨t', ht', hcl⟩ := hi.2.2.exists_classMap hW hi.2.1
    (objMap ((underlyingSegalCounit 2).app Y))
    (isEquivalentObj_underlyingSegal_iff_of_isAlgUple_truthValues hY)
  have hinv : ∀ c, objMap e.hom (objMap e.inv c) = c := fun c =>
    congrArg (fun φ => objMap φ c) e.inv_hom_id
  have hinv' : ∀ y : Y.Obj, objMap e.inv (objMap e.hom y) = y := fun y =>
    congrArg (fun φ => objMap φ y) e.hom_inv_id
  refine ⟨fun x => PropFam.chainTypeZeroEquiv.{u} (objMap e.hom (t' x)), fun P => ?_,
    fun x y => ?_⟩
  · obtain ⟨w, hw⟩ := objMap_underlyingSegalCounit_surjective 2 Y
      (objMap e.inv (PropFam.chainTypeZeroEquiv.{u}.symm P))
    refine ⟨objMap i w, ?_⟩
    change PropFam.chainTypeZeroEquiv.{u} (objMap e.hom (t' (objMap i w))) = P
    rw [ht', hw, hinv]
    exact PropFam.chainTypeZeroEquiv.{u}.apply_symm_apply P
  · refine (hcl x y).trans ⟨fun h => iff_of_eq (congrArg
      (fun c => (PropFam.chainTypeZeroEquiv.{u} (objMap e.hom c) : Prop)) h), fun h => ?_⟩
    have h1 : objMap e.hom (t' x) = objMap e.hom (t' y) :=
      PropFam.chainTypeZeroEquiv.{u}.injective (propext h)
    rw [← hinv' (t' x), h1, hinv']

/-! ### One tensor product that is not idempotent: the types under disjoint union -/

/-- Composition over an algebra other than the unit is the relative tensor product.  In the
types with the disjoint union as their one tensor product every type is an algebra, a
bimodule between two algebras is a type with maps from both, and the relative tensor product
is the pushout.  Let `X` be a higher Morita category of these types: a completion of the
2-fold Segal space underlying an uple space `Y` of composite algebras.  Take subsets `A` and
`B` of a type, a subset `W` of both and a subset `Z` containing both.  The family over
`Δ_{/[2]}` with the bimodules `A` and `B`, the middle algebra `W`, and `Z` in the place of
the composite is a point of `Y` exactly when `Z = A ∪ B` and `W = A ∩ B`, that is, exactly
when `Z` is the pushout of `A` and `B` along `W`.  That such an `X` exists is a case of the
existence theorem for the Morita category. -/
theorem exists_setAlg_iff_of_isHigherMoritaCategory_typeFam
    {X : NUpleSimplicialSpace.{1} 2} (h : IsHigherMoritaCategory (TypeFam.deltaProj 1) X) :
    ∃ (Y : NUpleSimplicialSpace.{1} 2) (ι : Y ⟶ (algAmbient 1).obj _)
      (i : (underlyingSegal 2).obj Y ⟶ X),
      IsAlgEmbedding (TypeFam.deltaProj 1) ι ∧ IsCompletion i ∧
        ∀ {S : Type} (A B W Z : Set S), W ⊆ A ∩ B → A ∪ B ⊆ Z →
          ((∃ y : (Y.obj (op fun _ => ⦋2⦌)) _⦋0⦌, (ι.app (op fun _ => ⦋2⦌)).app _ y =
              homVertexEquiv _ _ (SSet.const (homVertexEquiv _ _
                (TypeFam.setAlg (TypeFam.isPullback_deltaProj 1) DeltaN.two
                  (TypeFam.twoSets A B W Z) (TypeFam.twoSets_mono A B W Z))))) ↔
            Z = A ∪ B ∧ A ∩ B = W) := by
  obtain ⟨-, -, Y, i, ⟨ι, hι⟩, hi⟩ := h
  refine ⟨Y, ι, i, hι, hi, fun {S} A B W Z hW hZ => ⟨?_, fun hc => ?_⟩⟩
  · rintro ⟨y, hy⟩
    have h1 := AlgUpleSanity.isComposite_of_app_eq_homVertexEquiv _ hι (fun _ => ⦋2⦌) y _ hy
      (stdSimplex.obj₀Equiv.symm 0)
    erw [const_app_vertex, Equiv.symm_apply_apply] at h1
    exact (CompositeAlgebraSanity.isComposite_setAlg_twoSets_iff A B W Z hW hZ).1 h1
  · exact AlgUpleSanity.exists_app_eq_const_of_isComposite _ hι (fun _ => ⦋2⦌) _
      ((CompositeAlgebraSanity.isComposite_setAlg_twoSets_iff A B W Z hW hZ).2 hc)

/-! ### One tensor product: the delooping of a monoid -/

section Monoid

open InfinityCat.MonoidBar

variable (N : Type u) [Monoid N]

/-- The uple space of composite algebras of a monoid `N`, commutative or not, with its
multiplication as the one tensor product: its level at `([l], [j])` is the discrete space of
the families of `l` elements of `N`, whatever `j` is. -/
theorem isAlgUple_monoid :
    IsAlgUple (elementsDeltaProj (barFunctor N)) (elementsLevels (barFunctor N) ⋙ discrete) :=
  isAlgUple_elementsLevels _ (DeltaMonoidalSanity.isDeltaMonoidal_monoid N)
    fun k _ _ hr => hasGoodRelativeTensorProducts_of_isUnderlyingMonoidal_elements _ k hr

/-- A real example with one tensor product, in which the relative tensor product is not
trivial.  For a monoid `N`, commutative or not, in which a product is the unit only if its
first factor is, the delooping of `N` is a higher Morita category of `N`: the 2-uple space
whose level at `([l], [j])` is the discrete space of the families of `l` elements of `N`. -/
theorem isHigherMoritaCategory_monoid (hN : ∀ x y : N, x * y = 1 → x = 1) :
    IsHigherMoritaCategory (elementsDeltaProj (barFunctor N))
      (elementsLevels (barFunctor N) ⋙ discrete) :=
  ⟨DeltaMonoidalSanity.isDeltaMonoidal_monoid N,
    fun k _ _ hr => hasGoodRelativeTensorProducts_of_isUnderlyingMonoidal_elements _ k hr,
    _, (underlyingSegalCounit 2).app _, isAlgUple_monoid N,
    isCompletion_underlyingSegalCounit_of_isCompleteNFoldSegal
      (isCompleteNFoldSegal_elementsLevels_comp_discrete
        (isCompleteSegalSpace_elementsNerve_barFunctor N hN))⟩

/-- The uple space of composite algebras of such a monoid is an uple Segal space. -/
theorem isNUpleSegal_of_isAlgUple_monoid (hN : ∀ x y : N, x * y = 1 → x = 1)
    {Y : NUpleSimplicialSpace.{u} 2} (hY : IsAlgUple (elementsDeltaProj (barFunctor N)) Y) :
    IsNUpleSegal Y :=
  IsNUpleSegal.of_iso
    (Classical.choice (AlgUpleSanity.isAlgUple_nonempty_iso _ (isAlgUple_monoid N) hY))
    (isCompleteNFoldSegal_elementsLevels_comp_discrete
      (isCompleteSegalSpace_elementsNerve_barFunctor N hN)).1.1

/-- The higher Morita category of a monoid has exactly one object: the unit is the only
algebra. -/
theorem nonempty_unique_obj_monoid :
    Nonempty (Unique (Obj (n := 2) (elementsLevels (barFunctor N) ⋙ discrete))) :=
  ⟨inferInstanceAs (Unique (Fin 0 → N))⟩

/-- The 1-morphisms of the higher Morita category of a monoid `N` and their composition.  In
the first direction, at the last index `0`, the edges are the elements of `N`, the bimodules
over the unit algebra; the `2`-simplices are the pairs of elements; the last and the first
face of a pair are its two entries; and the middle face, the composite, is their product in
this order: the relative tensor product of the two bimodules. -/
theorem exists_equiv_slice_monoid :
    ∃ (e₁ : ((slice (n := 2) (elementsLevels (barFunctor N) ⋙ discrete) 0 (zeroIndex 2)) _⦋1⦌)
        _⦋0⦌ ≃ N)
      (e₂ : ((slice (n := 2) (elementsLevels (barFunctor N) ⋙ discrete) 0 (zeroIndex 2)) _⦋2⦌)
        _⦋0⦌ ≃ N × N),
      ∀ t : ((slice (n := 2) (elementsLevels (barFunctor N) ⋙ discrete) 0 (zeroIndex 2)) _⦋2⦌)
          _⦋0⦌,
        e₁ (((slice (n := 2) (elementsLevels (barFunctor N) ⋙ discrete) 0 (zeroIndex 2)).δ 2).app
          (op ⦋0⦌) t) = (e₂ t).1 ∧
        e₁ (((slice (n := 2) (elementsLevels (barFunctor N) ⋙ discrete) 0 (zeroIndex 2)).δ 0).app
          (op ⦋0⦌) t) = (e₂ t).2 ∧
        e₁ (((slice (n := 2) (elementsLevels (barFunctor N) ⋙ discrete) 0 (zeroIndex 2)).δ 1).app
          (op ⦋0⦌) t) = (e₂ t).1 * (e₂ t).2 := by
  obtain ⟨e₁', e₂', h⟩ := exists_equiv_elementsNerve_barFunctor N
  exact exists_equiv_of_eq_comp_discrete
    (congrArg (fun X : SSet.{u} => X ⋙ discrete)
      (slice_zero_elementsLevels (barFunctor N) (zeroIndex 2)))
    (Iso.refl _) e₁' e₂' (fun t => (h t).1) (fun t => (h t).2.1) (fun t => (h t).2.2)

/-- In the last direction the higher Morita category of a monoid `N` is constant: the maps of
bimodules are identities.  So the morphisms from the unit algebra to itself, the elements of
`N` with only identities between them, form the infinity-category of the bimodules over the
unit algebra, which is `Alg_(0)` of it. -/
theorem slice_one_monoid (k : Fin 2 → SimplexCategory) :
    slice (n := 2) (elementsLevels (barFunctor N) ⋙ discrete) 1 k =
      ((Functor.const SimplexCategoryᵒᵖ).obj (Fin (k 0).len → N) : SSet.{u}) ⋙ discrete :=
  congrArg (fun X : SSet.{u} => X ⋙ discrete) (slice_one_elementsLevels (barFunctor N) k)

/-- The bar construction of a monoid with an invertible element other than the unit, with
discrete levels, is not a complete Segal space: that element is an invertible arrow which is
not an identity. -/
theorem not_isCompleteSegalSpace_elementsNerve_barFunctor {x : N} (hx : IsUnit x) (hx1 : x ≠ 1) :
    ¬ IsCompleteSegalSpace (elementsNerve (barFunctor N) ⋙ discrete) := fun h => by
  obtain ⟨y, rfl⟩ := hx
  let e : (elementsNerve (barFunctor N)) _⦋1⦌ := fun _ : Fin 1 => (y : N)
  have hinv : IsInvertible (elementsNerve (barFunctor N) ⋙ discrete) e :=
    (isInvertible_comp_discrete_iff_exists_compStruct (elementsNerve (barFunctor N)) e).2
      ⟨(exists_compStruct_edgeOfSimplex_id_iff _ e).2
        ⟨(![(y : N), ((y⁻¹ : Nˣ) : N)] : Fin 2 → N), elementsNerve_barFunctor_δ_two _,
          (elementsNerve_barFunctor_δ_one _).trans
            ((funext fun _ => y.mul_inv).trans (elementsNerve_barFunctor_σ _).symm)⟩,
      (exists_compStruct_id_edgeOfSimplex_iff _ e).2
        ⟨(![((y⁻¹ : Nˣ) : N), (y : N)] : Fin 2 → N), elementsNerve_barFunctor_δ_zero _,
          (elementsNerve_barFunctor_δ_one _).trans
            ((funext fun _ => y.inv_mul).trans (elementsNerve_barFunctor_σ _).symm)⟩⟩
  obtain ⟨v, hv⟩ :=
    (((isCompleteSegalSpace_comp_discrete_iff_forall_isInvertible _).1 h).2 e).1 hinv
  exact hx1 (congrFun (hv.symm.trans (elementsNerve_barFunctor_σ v)) (0 : Fin 1))

/-- The delooping of a monoid with an invertible element other than the unit is not a higher
Morita category of the monoid: it is not complete, and the higher Morita category is a
completion of it. -/
theorem not_isHigherMoritaCategory_monoid {x : N} (hx : IsUnit x) (hx1 : x ≠ 1) :
    ¬ IsHigherMoritaCategory (elementsDeltaProj (barFunctor N))
      (elementsLevels (barFunctor N) ⋙ discrete) := fun h =>
  not_isCompleteSegalSpace_elementsNerve_barFunctor N hx hx1
    ((slice_zero_elementsLevels (barFunctor N) (zeroAfter 0 (zeroIndex 2))) ▸
      (satisfiesCSS_comp_discrete_iff _ 0).1
        ((isCompleteNFoldSegal_of_isHigherMoritaCategory _ h).2.2 0) (zeroIndex 2))

/-- The levels of `Alg°_(1)` of a monoid `N`, the truncation of its delooping: the discrete
spaces of the families of elements of `N`, the nerve of `N`. -/
theorem truncation_monoid_obj (l : Fin 1 → SimplexCategory) :
    ((truncation 1 1).obj (elementsLevels (barFunctor N) ⋙ discrete)).obj (op l) =
      discrete.obj (Fin (l 0).len → N) :=
  (truncation_obj_obj (n := 1) (elementsLevels (barFunctor N) ⋙ discrete) l).trans
    (congrArg (fun s : SimplexCategory => discrete.obj (Fin s.len → N))
      (Fin.snoc_castSucc (α := fun _ => SimplexCategory) ⦋0⦌ l 0))

end Monoid

/-- For a commutative monoid the delooping is the higher Morita category exactly when the
unit is the only invertible element. -/
theorem isHigherMoritaCategory_commMonoid_iff (M : Type u) [CommMonoid M] :
    IsHigherMoritaCategory (elementsDeltaProj (MonoidBar.barFunctor M))
        (elementsLevels (MonoidBar.barFunctor M) ⋙ discrete) ↔
      ∀ x : M, IsUnit x → x = 1 :=
  ⟨fun h _ hx => by_contra fun hx1 => not_isHigherMoritaCategory_monoid M hx hx1 h,
    fun h => isHigherMoritaCategory_monoid M fun x y hxy => h x (IsUnit.of_mul_eq_one y hxy)⟩

/-- The integers under multiplication: their delooping is not their higher Morita category,
because `-1` is invertible. -/
theorem not_isHigherMoritaCategory_int :
    ¬ IsHigherMoritaCategory (elementsDeltaProj (MonoidBar.barFunctor ℤ))
      (elementsLevels (MonoidBar.barFunctor ℤ) ⋙ discrete) :=
  not_isHigherMoritaCategory_monoid ℤ (x := -1) isUnit_one.neg (by decide)

/-- The natural numbers under addition: their delooping, with the words of natural numbers
as chains of 1-morphisms and the sum as composition, is their higher Morita category. -/
theorem isHigherMoritaCategory_multiplicative_nat :
    IsHigherMoritaCategory (elementsDeltaProj (MonoidBar.barFunctor (Multiplicative ℕ)))
      (elementsLevels (MonoidBar.barFunctor (Multiplicative ℕ)) ⋙ discrete) :=
  isHigherMoritaCategory_monoid _ fun _ _ h =>
    Multiplicative.toAdd.injective (Nat.eq_zero_of_add_eq_zero_right
      (congrArg Multiplicative.toAdd h))

/-- A monoid that is not commutative: the delooping of the free monoid on two letters, in
which composition is the concatenation of words, is its higher Morita category. -/
theorem isHigherMoritaCategory_freeMonoid :
    IsHigherMoritaCategory (elementsDeltaProj (MonoidBar.barFunctor (FreeMonoid (ULift.{u} Bool))))
      (elementsLevels (MonoidBar.barFunctor (FreeMonoid (ULift.{u} Bool))) ⋙ discrete) :=
  isHigherMoritaCategory_monoid _ fun x y h => FreeMonoid.toList.injective
    (List.append_eq_nil_iff.1 ((FreeMonoid.toList_mul x y).symm.trans
      (congrArg FreeMonoid.toList h))).1

/-! ### Every number of tensor products: the iterated delooping of a commutative monoid -/

section Bar

variable (n : ℕ) (A : Type u) [AddCommMonoid A]

variable {A} in
/-- A real example with every number `n` of tensor products, in which the relative tensor
product is not trivial.  Let `A` be an additive commutative monoid in which a sum is zero only
if its first summand is: a set, with the addition as each of `n` compatible tensor products.
Zero is its only algebra, the bimodules over zero are the elements of `A`, and their relative
tensor product is the sum.  The `n`-fold delooping of `A`, its `n`-fold bar construction,
constant in the last direction, is a higher Morita category of `A`: it is the uple space of
composite algebras itself, which is a complete fold Segal space. -/
theorem isHigherMoritaCategory_bar (hA : ∀ a b : A, a + b = 0 → a = 0) :
    IsHigherMoritaCategory (elementsDeltaProj (barDelta n A)) ((extensionFunctor n).obj (bar n A)) :=
  have hc := isCompleteNFoldSegal_extensionFunctor_obj (bar_isCompleteNFoldSegal (k := n) hA)
  ⟨isDeltaMonoidal_barDelta n A,
    fun k _ _ hr => hasGoodRelativeTensorProducts_of_isUnderlyingMonoidal_elements _ k hr,
    _, (underlyingSegalCounit (n + 1)).app _, isAlgUple_bar n A,
    isCompletion_underlyingSegalCounit_of_isCompleteNFoldSegal hc⟩

variable {A} in
/-- The uple space of composite algebras of such a monoid, with any number `n` of tensor
products, is an uple Segal space. -/
theorem isNUpleSegal_of_isAlgUple_bar (hA : ∀ a b : A, a + b = 0 → a = 0)
    {Y : NUpleSimplicialSpace.{u} (n + 1)}
    (hY : IsAlgUple (elementsDeltaProj (barDelta n A)) Y) : IsNUpleSegal Y :=
  IsNUpleSegal.of_iso
    (Classical.choice (AlgUpleSanity.isAlgUple_nonempty_iso _ (isAlgUple_bar n A) hY))
    (isCompleteNFoldSegal_extensionFunctor_obj (bar_isCompleteNFoldSegal (k := n) hA)).1.1

/-- With no tensor product, `Alg_(0)(S)` is `S`: for a set `A`, with no morphisms other than
identities, it is the constant simplicial space at the discrete space `A`. -/
theorem isHigherMoritaCategory_bar_zero :
    IsHigherMoritaCategory (elementsDeltaProj (barDelta 0 A))
      ((extensionFunctor 0).obj (bar 0 A)) :=
  ⟨isDeltaMonoidal_barDelta 0 A, fun k => k.elim0,
    _, (underlyingSegalCounit 1).app _, isAlgUple_bar 0 A,
    isCompletion_underlyingSegalCounit_of_isCompleteNFoldSegal
      (isCompleteNFoldSegal_extensionFunctor_obj
        ⟨bar_isNFoldSegal A, bar_kanComplex A, fun i => i.elim0⟩)⟩

/-- The natural numbers under addition: for every `n` their `n`-fold delooping is their
higher Morita category with `n` tensor products. -/
theorem isHigherMoritaCategory_bar_nat :
    IsHigherMoritaCategory (elementsDeltaProj (barDelta n ℕ))
      ((extensionFunctor n).obj (bar n ℕ)) :=
  isHigherMoritaCategory_bar n fun _ _ h => Nat.eq_zero_of_add_eq_zero_right h

variable {A} in
/-- The recursion.  For an additive commutative monoid `A` in which a sum is zero only if its
first summand is, the mapping space between two objects of the higher Morita category of `A`
with `n + 1` tensor products is the higher Morita category, with `n` tensor products, of the
bimodules over the unit algebra: the elements of `A` with the remaining tensor products. -/
theorem isHigherMoritaCategory_mappingSpace_bar (hA : ∀ a b : A, a + b = 0 → a = 0)
    (x y : Obj ((extensionFunctor (n + 1)).obj (bar (n + 1) A))) :
    IsHigherMoritaCategory (elementsDeltaProj (barDelta n A))
      (((extensionFunctor (n + 1)).obj (bar (n + 1) A)).mappingSpace x y) :=
  isHigherMoritaCategory_of_iso _
    (Classical.choice (nonempty_mappingSpace_extension_bar_iso n A x y)).symm
    (isHigherMoritaCategory_bar n hA)

/-- `Alg°_(n)` of an additive commutative monoid `A`, the truncation of its higher Morita
category with `n` tensor products, is the `n`-fold bar construction of `A`. -/
theorem truncation_bar :
    (truncation n 1).obj ((extensionFunctor n).obj (bar n A)) = bar n A :=
  truncation_obj_extension _

/-- The recursion, after the top morphisms are thrown away: the mapping space between two
objects of `Alg°_(n + 1)` of an additive commutative monoid `A` is `Alg°_(n)` of `A`, the
bimodules over the unit algebra. -/
theorem nonempty_mappingSpace_truncation_bar_iso
    (x y : ((truncation (n + 1) 1).obj ((extensionFunctor (n + 1)).obj (bar (n + 1) A))).Obj) :
    Nonempty
      (((truncation (n + 1) 1).obj ((extensionFunctor (n + 1)).obj (bar (n + 1) A))).mappingSpace
          x y ≅ (truncation n 1).obj ((extensionFunctor n).obj (bar n A))) := by
  have key : ∀ X : NUpleSimplicialSpace.{u} (n + 1), X = bar (n + 1) A → ∀ x y : X.Obj,
      Nonempty (X.mappingSpace x y ≅ bar n A) := by
    rintro X rfl x y
    exact MappingSpaceSanity.nonempty_mappingSpace_bar_iso A x y
  rw [truncation_bar n A]
  exact key _ (truncation_bar (n + 1) A) x y

/-- With at least one tensor product the higher Morita category of an additive commutative monoid
has exactly one object: zero is the only algebra. -/
theorem nonempty_unique_obj_bar :
    Nonempty (Unique (Obj ((extensionFunctor (n + 1)).obj (bar (n + 1) A)))) :=
  ⟨(barSet.equivPUnit A (i := 0) rfl).unique⟩

/-- The `n`-morphisms of the higher Morita category of an additive commutative monoid `A` with `n`
tensor products are the elements of `A`, the bimodules over the unit algebra in all
directions: the level at a multi-index `(1, …, 1, j)` is the discrete space of the elements of
`A`, whatever `j` is. -/
theorem nonempty_obj_cube_bar_equiv (k : Fin (n + 1) → SimplexCategory)
    (hk : ∀ i : Fin n, k i.castSucc = ⦋1⦌) :
    Nonempty ((((extensionFunctor n).obj (bar n A)).obj (op k)) _⦋0⦌ ≃ A) := by
  have h : Fin.init k = fun _ => ⦋1⦌ := funext hk
  have e : (((extensionFunctor n).obj (bar n A)).obj (op k)) _⦋0⦌ =
      (barSet n A).obj (op fun _ => ⦋1⦌) := by
    show (barSet n A).obj (op (Fin.init k)) = _
    rw [h]
  exact ⟨(Equiv.cast e).trans (barSet.cubeEquiv A)⟩

/-- Composition in each of the first `n` directions is the addition of `A`, the relative
tensor product over the unit algebra.  In the direction `i`, over a grid with a single cell
in the other directions, the higher Morita category of `A` is the discrete simplicial space of a
simplicial set in which the label of the middle face of a `2`-simplex, the composite, is the
sum of the labels of its last and first faces. -/
theorem slice_castSucc_bar (i : Fin n) (k : Fin (n + 1) → SimplexCategory)
    (hk : ∀ j, j ≠ i → (k j.castSucc).len = 1) :
    slice ((extensionFunctor n).obj (bar n A)) i.castSucc k =
        ((sliceFunctor i (Fin.init k)).op ⋙ barSet n A : SSet.{u}) ⋙ discrete ∧
      ∀ τ : ((sliceFunctor i (Fin.init k)).op ⋙ barSet n A).obj (op ⦋2⦌),
        (((sliceFunctor i (Fin.init k)).op ⋙ barSet n A).map (SimplexCategory.δ (1 : Fin 3)).op
            τ).1 (GridVertex.low _) (GridVertex.high _) =
          (((sliceFunctor i (Fin.init k)).op ⋙ barSet n A).map (SimplexCategory.δ (2 : Fin 3)).op
              τ).1 (GridVertex.low _) (GridVertex.high _) +
            (((sliceFunctor i (Fin.init k)).op ⋙ barSet n A).map
              (SimplexCategory.δ (0 : Fin 3)).op τ).1 (GridVertex.low _) (GridVertex.high _) := by
  refine ⟨extensionFunctor_obj_slice_castSucc _ i k, fun τ => ?_⟩
  have h := barSet_slice_apply_δ_one i (Fin.init k) hk τ
  rw [subinterval_zero_one_eq_δ, subinterval_one_one_eq_δ] at h
  exact h

/-- The iterated delooping of a commutative group other than zero is not its higher Morita
category: it is not complete, because every element is invertible. -/
theorem not_isHigherMoritaCategory_bar_group (G : Type u) [AddCommGroup G] [Nontrivial G] :
    ¬ IsHigherMoritaCategory (elementsDeltaProj (barDelta (n + 1) G))
      ((extensionFunctor (n + 1)).obj (bar (n + 1) G)) := fun h =>
  not_isCompleteNFoldSegal_extension_bar_group n G
    (isCompleteNFoldSegal_of_isHigherMoritaCategory _ h)

end Bar

/-! ### Algebras and bimodules over a field -/

section AlgebrasOverAField

variable (k : Type u) [Field k]

/-- A classical example: algebras and bimodules over a field `k`.  The subspaces of the free
algebra `k⟨x, y⟩` that contain `1` or lie in the augmentation ideal are multiplied by the span of
the products.  Their algebras are the unital subalgebras, the bimodules are the subspaces closed
under two of them, and the 2-fold Segal space underlying their uple space of composite algebras is
a higher Morita category of them. -/
theorem isHigherMoritaCategory_freeAlgebra :
    IsHigherMoritaCategory
      (MonoidBar.orderedBarProj ↥(augmentedSubspaces (freeAugmentation k)))
      ((underlyingSegal 2).obj
        (bimoduleChainSet ↥(augmentedSubspaces (freeAugmentation k)) ⋙ discrete)) :=
  isHigherMoritaCategory_underlyingSegal_bimoduleChainSet
    (invertibleBimodulesTrivial_augmentedSubspaces _)

/-- In that higher Morita category the objects up to equivalence are the unital subalgebras: there
is a surjective map to them under which two objects are equivalent exactly when they have the same
image.  So the scalars and the polynomial algebras `k[x]` and `k[y]`, which differ, give three
objects no two of which are equivalent. -/
theorem exists_surjective_isEquivalentObj_iff_freeAlgebra :
    ∃ t : ((underlyingSegal 2).obj
        (bimoduleChainSet ↥(augmentedSubspaces (freeAugmentation k)) ⋙ discrete)).Obj →
        Subalgebra k (FreeAlgebra k (Fin 2)),
      Function.Surjective t ∧
        (∀ a b, IsEquivalentObj ((underlyingSegal 2).obj
          (bimoduleChainSet ↥(augmentedSubspaces (freeAugmentation k)) ⋙ discrete)) a b ↔
            t a = t b) ∧
        Algebra.adjoin k {FreeAlgebra.ι k (0 : Fin 2)} ≠
          Algebra.adjoin k {FreeAlgebra.ι k (1 : Fin 2)} ∧
        ∀ i : Fin 2, Algebra.adjoin k {FreeAlgebra.ι k i} ≠ ⊥ := by
  let M := ↥(augmentedSubspaces (freeAugmentation k))
  obtain ⟨hs, he⟩ := surjective_objMap_and_isEquivalentObj_iff_underlyingSegal_two_comp_discrete
    (bimoduleChainSet M) (isNUpleSegal_bimoduleChainSet_comp_discrete M)
    (satisfiesCSS_bimoduleChainSet (invertibleBimodulesTrivial_augmentedSubspaces _))
  let v : (bimoduleChainSet M).obj (op (zeroIndex 2)) → M := fun c =>
    ((show Fin 1 →o BimoduleChain M 0 from c) 0).1 0 0
  have hv : Function.Injective v := fun c c' h => OrderHom.ext _ _ (funext fun r => by
    obtain rfl : r = 0 := Subsingleton.elim (α := Fin 1) _ _
    refine BimoduleChain.ext_of_le fun i j _ => ?_
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact h)
  have hex : ∀ c, ∃ S, ofSubalgebra (freeAugmentation k) S = v c := fun c =>
    exists_ofSubalgebra_eq _ (((show Fin 1 →o BimoduleChain M 0 from c) 0).2.2.1 0)
      (((show Fin 1 →o BimoduleChain M 0 from c) 0).2.2.2 0 0 0 le_rfl le_rfl)
  choose S hS using hex
  refine ⟨fun a => S (objMap ((underlyingSegalCounit 2).app _) a), fun T => ?_,
    fun a b => (he a b).trans ⟨fun h => ?_, fun h => hv ?_⟩, ?_, fun i h => ?_⟩
  · obtain ⟨h₁, h₂⟩ := one_le_ofSubalgebra_and_mul_self (freeAugmentation k) T
    obtain ⟨a, ha⟩ := hs (OrderHom.const _ (BimoduleChain.const (ofSubalgebra _ T) h₁ h₂ _))
    refine ⟨a, Subalgebra.toSubmodule.injective ?_⟩
    show Subalgebra.toSubmodule (S _) = Subalgebra.toSubmodule T
    have key := hS (objMap ((underlyingSegalCounit 2).app (bimoduleChainSet M ⋙ discrete)) a)
    refine congrArg Subtype.val (key.trans ?_ :
      ofSubalgebra (freeAugmentation k) _ = ofSubalgebra (freeAugmentation k) T)
    rw [ha]
    exact BimoduleChain.const_apply _ h₁ h₂ le_rfl
  · exact congrArg S h
  · exact (hS _).symm.trans ((congrArg _ h).trans (hS _))
  · exact fun h => polynomialSubspace_zero_ne_one k (congrArg (ofSubalgebra _) h)
  · exact polynomialSubspace_ne_one k i ((congrArg (ofSubalgebra _) h).trans
      (Subtype.ext Algebra.toSubmodule_bot))

/-- Left and right are separated: `M = k[x]k[y]` is a bimodule from `k[x]` to `k[y]`, a point of
the uple space of composite algebras at `([1], [0])` with these two ends, and no such point is a
bimodule `M` from `k[y]` to `k[x]`, as `y * x` is not in `M`. -/
theorem exists_bimodule_freeAlgebra :
    (∃ c : Fin 1 →o BimoduleChain ↥(augmentedSubspaces (freeAugmentation k)) 1,
      (c 0).1 0 0 = polynomialSubspace k 0 ∧ (c 0).1 1 1 = polynomialSubspace k 1 ∧
        (c 0).1 0 1 = polynomialSubspace k 0 * polynomialSubspace k 1) ∧
    ¬ ∃ c : Fin 1 →o BimoduleChain ↥(augmentedSubspaces (freeAugmentation k)) 1,
      (c 0).1 0 0 = polynomialSubspace k 1 ∧
        (c 0).1 0 1 = polynomialSubspace k 0 * polynomialSubspace k 1 := by
  obtain ⟨hl, hr, hne⟩ := polynomialSubspace_bimodule k
  refine ⟨⟨OrderHom.const _ ⟨![![polynomialSubspace k 0,
      polynomialSubspace k 0 * polynomialSubspace k 1], ![1, polynomialSubspace k 1]], ?_, ?_, ?_⟩,
      rfl, rfl, rfl⟩, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i <;> exact (one_le_ofSubalgebra_and_mul_self _ _).1
  · intro i j l h h'
    fin_cases i <;> fin_cases j <;> fin_cases l <;>
      simp_all [polynomialSubspace, (one_le_ofSubalgebra_and_mul_self _ _).2]
  · rintro ⟨c, h0, h01⟩
    apply hne
    rw [← h01, ← h0]
    exact (c 0).2.2.2 0 0 1 le_rfl (by decide)

/-- Bimodules compose by the relative tensor product: over the middle algebra `k[y]` the bimodules
`k[x]k[y]`, from `k[x]`, and `k[y]k[x]`, back to `k[x]`, are the two short edges of a point at
`([2], [0])`, and at every such point the long edge is the span `k[x]k[y]k[x]` of the products,
in which the middle `k[y]` appears once. -/
theorem exists_composite_bimodule_freeAlgebra :
    let A := polynomialSubspace k 0
    let B := polynomialSubspace k 1
    (∃ c : Fin 1 →o BimoduleChain ↥(augmentedSubspaces (freeAugmentation k)) 2,
      (c 0).1 0 0 = A ∧ (c 0).1 1 1 = B ∧ (c 0).1 2 2 = A ∧
        (c 0).1 0 1 = A * B ∧ (c 0).1 1 2 = B * A) ∧
    ∀ c : Fin 1 →o BimoduleChain ↥(augmentedSubspaces (freeAugmentation k)) 2,
      (c 0).1 0 1 = A * B → (c 0).1 1 2 = B * A → (c 0).1 0 2 = A * B * A := by
  intro A B
  have hA : A * A = A := (one_le_ofSubalgebra_and_mul_self (freeAugmentation k) _).2
  have hB : B * B = B := (one_le_ofSubalgebra_and_mul_self (freeAugmentation k) _).2
  have hBl : ∀ Z, B * (B * Z) = B * Z := fun Z => by rw [← mul_assoc, hB]
  have hAl : ∀ Z, A * (A * Z) = A * Z := fun Z => by rw [← mul_assoc, hA]
  refine ⟨⟨OrderHom.const _ ⟨![![A, A * B, A * B * A], ![1, B, B * A], ![1, 1, A]], ?_, ?_, ?_⟩,
      rfl, rfl, rfl, rfl, rfl⟩, fun c h01 h12 => ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i <;> exact (one_le_ofSubalgebra_and_mul_self _ _).1
  · intro i j l h h'
    fin_cases i <;> fin_cases j <;> fin_cases l <;> simp_all [mul_assoc]
    rfl
  · rw [← (c 0).2.2.2 0 1 2 (by decide) (by decide), h01, h12, mul_assoc A B (B * A), hBl,
      mul_assoc]

/-- The recursion `Map(A, B) = Alg_(0)` of the `A`-`B`-bimodules: for two algebras `A` and `B` of
subspaces, the points at `([1], [j])` of the uple space of composite algebras with these ends are
the chains of `j` inclusions of `A`-`B`-bimodules, the subspaces closed under `A` on the left and
under `B` on the right. -/
theorem nonempty_equiv_bimodules_freeAlgebra {A B : ↥(augmentedSubspaces (freeAugmentation k))}
    (hA : 1 ≤ A ∧ A * A = A) (hB : 1 ≤ B ∧ B * B = B) (j : ℕ) :
    Nonempty ({c : Fin (j + 1) →o BimoduleChain ↥(augmentedSubspaces (freeAugmentation k)) 1 //
        ∀ i, (c i).1 0 0 = A ∧ (c i).1 1 1 = B} ≃
      (Fin (j + 1) →o {M : ↥(augmentedSubspaces (freeAugmentation k)) //
        A * M = M ∧ M * B = M})) := by
  let chain : {M : ↥(augmentedSubspaces (freeAugmentation k)) // A * M = M ∧ M * B = M} →
      BimoduleChain ↥(augmentedSubspaces (freeAugmentation k)) 1 := fun M =>
    ⟨![![A, M.1], ![1, B]], by
      intro r s h
      fin_cases r <;> fin_cases s <;> simp_all, by
      intro r
      fin_cases r
      · exact hA.1
      · exact hB.1, by
      intro r s l h h'
      fin_cases r <;> fin_cases s <;> fin_cases l <;> simp_all [M.2.1, M.2.2]⟩
  refine ⟨{
    toFun := fun c => ⟨fun i => ⟨(c.1 i).1 0 1, ?_, ?_⟩, fun i i' h => c.1.monotone h 0 1⟩
    invFun := fun f => ⟨⟨fun i => chain (f i), fun i i' h => BimoduleChain.le_of_forall
      fun r s hrs => ?_⟩, fun i => ⟨rfl, rfl⟩⟩
    left_inv := fun c => Subtype.ext (OrderHom.ext _ _ (funext fun i =>
      BimoduleChain.ext_of_le fun r s hrs => ?_))
    right_inv := fun f => rfl }⟩
  · have h := (c.1 i).2.2.2 0 0 1 le_rfl (by decide)
    rwa [(c.2 i).1] at h
  · have h := (c.1 i).2.2.2 0 1 1 (by decide) le_rfl
    rwa [(c.2 i).2] at h
  · fin_cases r <;> fin_cases s
    · exact le_rfl
    · exact f.monotone h
    · exact absurd hrs (by decide)
    · exact le_rfl
  · fin_cases r <;> fin_cases s
    · exact (c.2 i).1.symm
    · rfl
    · exact absurd hrs (by decide)
    · exact (c.2 i).2.symm

/-- Composition over the scalars is the tensor product: the composite of the `k[x]`-`k` bimodule
`k[x]` and the `k`-`k[y]` bimodule `k[y]` has the basis `x ^ i * y ^ j` of `k[x] ⊗ k[y]`. -/
theorem polynomialSubspace_mul_tensor_basis :
    (polynomialSubspace k 0 * polynomialSubspace k 1).1 =
        Submodule.span k (Set.range fun p : ℕ × ℕ =>
          FreeAlgebra.ι k (0 : Fin 2) ^ p.1 * FreeAlgebra.ι k (1 : Fin 2) ^ p.2) ∧
      LinearIndependent k fun p : ℕ × ℕ =>
        FreeAlgebra.ι k (0 : Fin 2) ^ p.1 * FreeAlgebra.ι k (1 : Fin 2) ^ p.2 :=
  ⟨polynomialSubspace_mul_eq_span k, linearIndependent_pow_mul_pow k⟩

end AlgebrasOverAField

/-! ### Bimodules over algebras other than the unit: the bicyclic monoid -/

section BicyclicModel

/-- The monoidal infinity-category of the bicyclic monoid with its order has good relative
tensor products. -/
theorem hasGoodRelativeTensorProducts_bicyclic (k : Fin 1) (D : SSet.{u})
    (r : D ⟶ NDelta.{u} 1)
    (hr : IsUnderlyingMonoidal (MonoidBar.orderedBarProj Bicyclic.{u}) k r) :
    HasGoodRelativeTensorProducts r := by
  obtain ⟨-, t, sq⟩ := id hr
  exact MonoidBar.hasGoodRelativeTensorProducts_of_isPullback_orderedBarProj sq
    (DeltaMonoidalSanity.isDeltaMonoidal_of_isUnderlyingMonoidal hr)

/-- A real example with bimodules over algebras other than the unit, and maps of bimodules that
are not invertible.  The algebras in the bicyclic monoid with its order are the pairs `(i, i)`;
the uple space of composite algebras is that of the chains of chains of bimodules, and the
delooping of the monoid, with one object, is a higher Morita category. -/
theorem isHigherMoritaCategory_bicyclic :
    IsHigherMoritaCategory (MonoidBar.orderedBarProj Bicyclic.{u})
      (monoidNerveSet Bicyclic.{u} ⋙ discrete) :=
  ⟨MonoidBar.isDeltaMonoidal_orderedBarProj _, hasGoodRelativeTensorProducts_bicyclic, _,
    Bicyclic.toDelooping, isAlgUple_bimoduleChainSet _, Bicyclic.isCompletion_toDelooping⟩

/-- In the bicyclic model two algebras that are not equal, `(1, 1)` and the unit, are equivalent
by bimodules both ways, `(1, 0)` and `(0, 1)`, with composites the two identity bimodules, and
the completion sends them to one object.  The composite of these two bimodules depends on their
order. -/
theorem exists_ne_isEquivalentObj_bicyclic :
    IsAlgUple (MonoidBar.orderedBarProj Bicyclic.{u}) (bimoduleChainSet Bicyclic.{u} ⋙ discrete) ∧
    IsCompletion Bicyclic.toDelooping.{u} ∧
    (∃ a b : ((underlyingSegal 2).obj (bimoduleChainSet Bicyclic.{u} ⋙ discrete)).Obj,
      objMap ((underlyingSegalCounit 2).app (bimoduleChainSet Bicyclic.{u} ⋙ discrete)) a ≠
          objMap ((underlyingSegalCounit 2).app (bimoduleChainSet Bicyclic.{u} ⋙ discrete)) b ∧
        IsEquivalentObj ((underlyingSegal 2).obj (bimoduleChainSet Bicyclic.{u} ⋙ discrete)) a b ∧
        objMap Bicyclic.toDelooping a = objMap Bicyclic.toDelooping b) ∧
    (⟨1, 0⟩ : Bicyclic.{u}) * ⟨0, 1⟩ = ⟨1, 1⟩ ∧ (⟨0, 1⟩ : Bicyclic.{u}) * ⟨1, 0⟩ = 1 := by
  refine ⟨isAlgUple_bimoduleChainSet _, Bicyclic.isCompletion_toDelooping, ?_,
    Bicyclic.mk_zero_mul_zero_mk 1, Bicyclic.zero_mk_mul_mk_zero 1⟩
  let V : NUpleSimplicialSpace.{u} 2 := bimoduleChainSet Bicyclic.{u} ⋙ discrete
  obtain ⟨a, ha⟩ := objMap_underlyingSegalCounit_surjective 2 V
    (OrderHom.const (Fin 1) (BimoduleChain.const (⟨1, 1⟩ : Bicyclic.{u}) (Bicyclic.one_le_mk 1)
      (Bicyclic.mk_mul_self 1) 0))
  obtain ⟨b, hb⟩ := objMap_underlyingSegalCounit_surjective 2 V
    (OrderHom.const (Fin 1) (BimoduleChain.const (1 : Bicyclic.{u}) le_rfl (one_mul 1) 0))
  have hab : objMap Bicyclic.toDelooping a = objMap Bicyclic.toDelooping b :=
    (monoidNerveSet_subsingleton Bicyclic.{u} (zeroIndex 2) rfl).elim _ _
  have hi := Bicyclic.isCompletion_toDelooping.{u}
  refine ⟨a, b, ?_, hi.2.2.isEquivalentObj_of_map_of_isNFoldSegal hi.1 hi.2.1.1
    (hab ▸ IsEquivalentObj.refl _ _), hab⟩
  rw [ha, hb]
  intro h
  have := congrArg (fun v : Fin 1 →o BimoduleChain Bicyclic.{u} 0 => ((v 0).1 0 0).left) h
  simp [BimoduleChain.const_apply] at this

end BicyclicModel

end HigherMoritaSanity

end HigherCat
