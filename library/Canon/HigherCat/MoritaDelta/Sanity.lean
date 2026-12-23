import Canon.HigherCat.HigherMorita.Sanity
import Canon.HigherCat.MoritaDelta
import Canon.HigherCat.MoritaDelta.Witnesses.PowersOfDelooping
import Canon.Lemmas.HigherCat.AlgDeltaNerve
import Canon.Lemmas.HigherCat.AlgDeltaUnique
import Canon.Lemmas.HigherCat.AlgUpleEmpty
import Canon.Lemmas.HigherCat.AlgUpleImage
import Canon.Lemmas.HigherCat.AlgUpleTruthValues
import Canon.Lemmas.HigherCat.EmptyCompletion
import Canon.Lemmas.HigherCat.MoritaDeltaTrivial
import Canon.Lemmas.HigherCat.MoritaDeltaZero
import Canon.Lemmas.HigherCat.OneFoldSlice
import Canon.Lemmas.HigherCat.TruthValuesPower
import Canon.Lemmas.InfinityCat.TrivialDelta
import Canon.Lemmas.InfinityCat.TruthValuesDelta

/-!
# Tests of the tensor products of the Morita category

A Morita `Δᵐ`-object exists only for a `Δⁿ⁺ᵐ`-monoidal infinity-category `p'` with good
relative tensor products.  Its value at `J` is a completion of the space of composite algebras
of the `J`-th power of `p'`, formed with the first `n` tensor products: a Morita category of
that power, as soon as the power is `Δⁿ`-monoidal with good relative tensor products.  So
every value is a complete `(n + 1)`-fold Segal space, and a value has an object exactly when
the power has an algebra.  Two Morita `Δᵐ`-objects of `p'` are joined by a natural span of
Dwyer–Kan equivalences: the functor, with its maps between the values, is determined by `p'`.
The Morita `Δ⁰`-object of the empty infinity-category, with no tensor products, is empty; the
Morita `Δᵐ`-objects of the identity of the base, the trivial infinity-category with `n + m`
compatible tensor products, have completions of the point as values, and the constant functor
at the point is one.  With no further tensor product, for `m = 0`, the notion is that of the
Morita category: for the map of nerves of a functor to the opposite of `Δⁿ`, the values of a
Morita `Δ⁰`-object are Morita categories of the functor itself, and the constant functor at
`X` is a Morita `Δ⁰`-object exactly when `X` is a Morita category.  So there are Morita
`Δ⁰`-objects with several objects: with no tensor products at all, the objects of every value
of a Morita `Δ⁰`-object of the nerve of a partial order, up to equivalence, are the elements of
the partial order, so with two distinct elements, for instance for the interval, every value
has two inequivalent objects.  With tensor products that are not used to form algebras: the
truth values with `m` compatible tensor products, all of them disjunction, have the Morita
`Δᵐ`-object whose value at `J` is the `J`-th power of the truth values with discrete levels,
and whose maps are the maps between the powers.  In every Morita `Δᵐ`-object of the truth
values the objects of the value at `J` are classified, up to equivalence, by the families of
truth values indexed by the cells of `J`, and the maps act on these families by disjunction
over the cells that a cell covers: for one tensor product the value at `[1]` has exactly two
objects up to equivalence, and the map `[1] ⟶ [2]` omitting `1` induces the disjunction of the
two members of a pair.  With tensor products that are used to form algebras, and no further
one: for the truth values with `n` compatible tensor products the constant functor at `X` is a
Morita `Δ⁰`-object exactly when `X` is a Morita category of the truth values.  For one tensor
product there is one: the constant functor at the underlying 2-fold Segal space of the uple
space of composite algebras, which is itself no 2-fold Segal space.  In every Morita
`Δ⁰`-object of the truth values with one tensor product each value has exactly two objects up
to equivalence.  With tensor products of both kinds, for every `n` and `m`: an additive
commutative monoid `A` in which a sum is zero only if its first summand is, for instance the
natural numbers, has with the addition as each of `n + m` tensor products the Morita
`Δᵐ`-object that sends `J` to the `n`-fold delooping of the monoid of labellings of the grid of
shape `J`; every other one is joined to it by a natural span.  So the value at `([1], …, [1])` is
the Morita category of `A`, a shape with an empty direction has a value with one cell at each
level, and the long edge of a `2`-simplex in a direction acts by the sum of its short edges.
For a group other than zero the deloopings are not complete, and are no Morita `Δᵐ`-object.
Every `Δᵐ`-object of composite algebras of these monoids has uple Segal values, although the
notion does not ask it.
-/

namespace HigherCat

namespace MoritaDeltaSanity

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat NUpleSimplicialSpace

variable {n m : ℕ} {C' : SSet.{u}} (p' : C' ⟶ NDelta.{u} (n + m))

/-! ### The values are Morita categories of the powers -/

/-- The value at `J` of the `Δᵐ`-object of composite algebras of `p'` is the uple space of
composite algebras of the `J`-th power of `p'`. -/
theorem isAlgUple_of_isAlgDelta
    {Y : (Fin m → SimplexCategory)ᵒᵖ ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    (h : IsAlgDelta n m p' Y) (J : Fin m → SimplexCategory) :
    IsAlgUple (slicePower.proj n p' J) (Y.obj (op J)) := by
  obtain ⟨ι, hι⟩ := h
  exact isAlgUple_of_range_eq_image _ _ (ι.app (op J)) (hι J)

/-- Only a `Δⁿ⁺ᵐ`-monoidal infinity-category has a Morita `Δᵐ`-object. -/
theorem isDeltaMonoidal_of_isMoritaDelta
    {B : (Fin m → SimplexCategory)ᵒᵖ ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    (h : IsMoritaDelta n m p' B) : IsDeltaMonoidal (n + m) p' :=
  h.1

/-- If `p'` has a Morita `Δᵐ`-object, each of its underlying monoidal infinity-categories has
good relative tensor products. -/
theorem hasGoodRelativeTensorProducts_of_isMoritaDelta
    {B : (Fin m → SimplexCategory)ᵒᵖ ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    (h : IsMoritaDelta n m p' B) (k : Fin (n + m)) {D : SSet.{u}} (r : D ⟶ NDelta.{u} 1)
    (hr : IsUnderlyingMonoidal p' k r) : HasGoodRelativeTensorProducts r :=
  h.2.1 k D r hr

/-- With at least one tensor product, a `p'` whose total space has no vertex has no Morita
`Δᵐ`-object at all: it is not a `Δⁿ⁺ᵐ`-monoidal infinity-category, which has a unit object. -/
theorem not_isMoritaDelta_of_isEmpty (hnm : 0 < n + m) [IsEmpty (C' _⦋0⦌)]
    (B : (Fin m → SimplexCategory)ᵒᵖ ⥤ NUpleSimplicialSpace.{u} (n + 1)) :
    ¬ IsMoritaDelta n m p' B := fun h => by
  have := h.1
  obtain ⟨x, -⟩ := DeltaMonoidalSanity.exists_vertex_over_pt hnm p' fun _ => ⦋0⦌
  exact isEmptyElim x

/-- The value at `J` of a Morita `Δᵐ`-object of `p'` is a Morita category of the `J`-th power
of `p'`, formed with the first `n` tensor products, as soon as that power is a `Δⁿ`-monoidal
infinity-category each of whose underlying monoidal infinity-categories has good relative
tensor products. -/
theorem isHigherMoritaCategory_of_isMoritaDelta
    {B : (Fin m → SimplexCategory)ᵒᵖ ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    (h : IsMoritaDelta n m p' B) (J : Fin m → SimplexCategory)
    (hp : IsDeltaMonoidal n (slicePower.proj n p' J))
    (hg : ∀ (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal (slicePower.proj n p' J) k r → HasGoodRelativeTensorProducts r) :
    IsHigherMoritaCategory (slicePower.proj n p' J) (B.obj (op J)) := by
  obtain ⟨-, -, Y, i, hY, hi⟩ := h
  exact ⟨hp, hg, Y.obj (op J), i.app (op J), isAlgUple_of_isAlgDelta p' hY J,
    hi (op J)⟩

/-- Every value of a Morita `Δᵐ`-object is a complete `(n + 1)`-fold Segal space. -/
theorem isCompleteNFoldSegal_of_isMoritaDelta
    {B : (Fin m → SimplexCategory)ᵒᵖ ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    (h : IsMoritaDelta n m p' B) (J : Fin m → SimplexCategory) :
    IsCompleteNFoldSegal (B.obj (op J)) := by
  obtain ⟨-, -, Y, i, -, hi⟩ := h
  exact (hi (op J)).2.1

/-- Two Morita `Δᵐ`-objects of `p'` are joined, value by value, by spans of Dwyer–Kan
equivalences: the predicate determines the values up to equivalence. -/
theorem exists_span_of_isMoritaDelta
    {B B' : (Fin m → SimplexCategory)ᵒᵖ ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    (h : IsMoritaDelta n m p' B) (h' : IsMoritaDelta n m p' B') (J : Fin m → SimplexCategory) :
    ∃ (W : NUpleSimplicialSpace.{u} (n + 1)) (f : W ⟶ B.obj (op J)) (g : W ⟶ B'.obj (op J)),
      IsDwyerKanEquivalence f ∧ IsDwyerKanEquivalence g := by
  obtain ⟨-, -, Y, i, hY, hi⟩ := h
  obtain ⟨-, -, Y', i', hY', hi'⟩ := h'
  exact HigherMoritaSanity.exists_span_of_isCompletion _ (i.app (op J)) (i'.app (op J))
    (isAlgUple_of_isAlgDelta p' hY J) (isAlgUple_of_isAlgDelta p' hY' J) (hi (op J)) (hi' (op J))

/-- The value at `J` of a Morita `Δᵐ`-object of `p'` has an object exactly when the `J`-th
power of `p'` has an algebra with `n` compatible multiplications. -/
theorem nonempty_obj_iff_of_isMoritaDelta
    {B : (Fin m → SimplexCategory)ᵒᵖ ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    (h : IsMoritaDelta n m p' B) (J : Fin m → SimplexCategory) :
    Nonempty (B.obj (op J)).Obj ↔
      ∃ M : NDelta.over.{u} (zeroIndex n) ⟶ (slicePower n p' J : SSet.{u}),
        DeltaAlg.IsComposite (slicePower.proj n p' J) (zeroIndex n) M := by
  obtain ⟨-, -, Y, i, hY, hi⟩ := h
  exact HigherMoritaSanity.nonempty_obj_iff_of_isCompletion _ (i.app (op J))
    (isAlgUple_of_isAlgDelta p' hY J) (hi (op J))

/-- The interval is not complete, so the constant functor at the constant uple space at the
interval is not a Morita `Δᵐ`-object of any `p'`. -/
theorem not_isMoritaDelta_const_interval :
    ¬ IsMoritaDelta n m p' ((Functor.const _).obj
      (NUpleSimplicialSpace.const (n + 1) (Δ[1] : SSet.{u}))) := fun h =>
  not_isCompleteNFoldSegal_const_interval (n + 1)
    (isCompleteNFoldSegal_of_isMoritaDelta p' h fun _ => ⦋1⦌)

/-! ### No objects: the empty Morita `Δᵐ`-object -/

/-- A vertex of the `J`-th power of `p'` gives a vertex of `C'`: the member of the family at
the identity of `J`. -/
noncomputable def powerValue (J : Fin m → SimplexCategory)
    (x : (slicePower n p' J : SSet.{u}) _⦋0⦌) : C' _⦋0⦌ :=
  ((homVertexEquiv _ _).symm ((fst _ _ : (ihom (NDelta.over.{u} J)).obj C' ⊗ NDelta.{u} n ⟶ _).app
    _ x.1)).app _ (nerveEquiv.symm (op (Over.mk (𝟙 (DeltaN.of.{u} J)))))

/-- If `C'` has no vertex, no power of `p'` has a vertex. -/
theorem isEmpty_slicePower [IsEmpty (C' _⦋0⦌)] (J : Fin m → SimplexCategory) :
    IsEmpty ((slicePower n p' J : SSet.{u}) _⦋0⦌) :=
  ⟨fun x => isEmptyElim (powerValue p' J x)⟩

/-- If `C'` has no vertex, the constant functor at the constant uple space at the point is not
a Morita `Δᵐ`-object of `p'`: its values have an object, and the powers have no algebra. -/
theorem not_isMoritaDelta_const_point [IsEmpty (C' _⦋0⦌)] :
    ¬ IsMoritaDelta n m p' ((Functor.const _).obj
      (NUpleSimplicialSpace.const (n + 1) (Δ[0] : SSet.{u}))) := fun h => by
  have := isEmpty_slicePower p' (n := n) fun _ : Fin m => ⦋1⦌
  obtain ⟨M, -⟩ := (nonempty_obj_iff_of_isMoritaDelta p' h fun _ => ⦋1⦌).1
    ⟨stdSimplex.objEquiv.symm (𝟙 _)⟩
  exact isEmptyElim (M.app (op ⦋0⦌)
    (nerveEquiv.symm (op (Over.mk (𝟙 (DeltaN.of.{u} (zeroIndex n)))))))

/-- The empty infinity-category, with no tensor products: if `C'` has no vertex and
`n = m = 0`, the constant functor at the constant simplicial space at the empty simplicial set
is a Morita `Δ⁰`-object of `p'`. -/
theorem isMoritaDelta_const_bot (p' : C' ⟶ NDelta.{u} (0 + 0)) [IsEmpty (C' _⦋0⦌)] :
    IsMoritaDelta 0 0 p' ((Functor.const _).obj
      (NUpleSimplicialSpace.const (0 + 1) ((⊥ : C'.Subcomplex) : SSet.{u}))) := by
  have he : ∀ Δ : SimplexCategoryᵒᵖ, IsEmpty (((⊥ : C'.Subcomplex) : SSet.{u}).obj Δ) :=
    fun Δ => ⟨fun x => x.2.elim⟩
  have hk : KanComplex ((⊥ : C'.Subcomplex) : SSet.{u}) := kanComplex_of_isEmpty _
  let ι₀ : ∀ J : (Fin 0 → SimplexCategory)ᵒᵖ,
      NUpleSimplicialSpace.const (0 + 1) ((⊥ : C'.Subcomplex) : SSet.{u}) ⟶
        (deltaAmbient C' 0 0).obj J := fun J =>
    { app := fun K => Subcomplex.isInitialBot.to _
      naturality := fun _ _ _ => Subcomplex.isInitialBot.hom_ext _ _ }
  refine ⟨isDeltaMonoidal_zero_of_isEmpty p', fun k => k.elim0, (Functor.const _).obj _,
    { app := fun _ => (underlyingSegalCounit (0 + 1)).app _
      naturality := fun _ _ _ => (underlyingSegalCounit (0 + 1)).naturality (𝟙 _) },
    ⟨{ app := ι₀
       naturality := fun _ _ _ => by
          ext K : 2
          exact Subcomplex.isInitialBot.hom_ext _ _ }, fun J K => ⟨?_, ?_⟩⟩,
    fun _ => @isCompletion_underlyingSegalCounit_const_of_isEmpty 0 _ (he _)⟩
  · rw [NatTrans.mono_iff_mono_app]
    intro Δ
    rw [mono_iff_injective]
    intro x
    exact (he Δ).elim x
  · have := isEmpty_slicePower p' (n := 0) J
    rw [algLevel_eq_bot_of_isEmpty]
    refine le_antisymm ?_ ?_
    · rintro Δ _ ⟨x, rfl⟩
      exact (he Δ).elim x
    · rintro Δ _ ⟨x, hx, -⟩
      exact hx.elim

/-! ### The trivial model: isomorphisms onto the base -/

/-- A real example: for the identity of the base `N((Δⁿ⁺ᵐ)ᵒᵖ)`, the trivial infinity-category
with `n + m` compatible tensor products, the constant functor at the constant uple space at the
point is a Morita `Δᵐ`-object: the Morita category of a point is a point, with its `m` tensor
products. -/
theorem isMoritaDelta_id_const_point :
    IsMoritaDelta n m (𝟙 (NDelta.{u} (n + m))) ((Functor.const _).obj
      (NUpleSimplicialSpace.const (n + 1) (Δ[0] : SSet.{u}))) :=
  isMoritaDelta_const_point_of_isIso _

/-- For an isomorphism onto the base, every value of a Morita `Δᵐ`-object is a completion of
the constant uple space at the point: each power is again an isomorphism onto the base, with
one algebra. -/
theorem exists_isCompletion_of_isMoritaDelta_of_isIso [IsIso p']
    {B : (Fin m → SimplexCategory)ᵒᵖ ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    (h : IsMoritaDelta n m p' B) (J : Fin m → SimplexCategory) :
    ∃ i : NUpleSimplicialSpace.const (n + 1) (Δ[0] : SSet.{u}) ⟶ B.obj (op J), IsCompletion i :=
  (HigherMoritaSanity.isHigherMoritaCategory_iff_of_isIso (slicePower.proj n p' J) _).1
    (isHigherMoritaCategory_of_isMoritaDelta p' h J (isDeltaMonoidal_of_isIso _)
      (hasGoodRelativeTensorProducts_of_isUnderlyingMonoidal_of_isIso _))

/-- For an isomorphism onto the base, every value of a Morita `Δᵐ`-object has an object to
which every object is equivalent: each power has only one algebra. -/
theorem exists_obj_forall_isEquivalentObj_of_isMoritaDelta_of_isIso [IsIso p']
    {B : (Fin m → SimplexCategory)ᵒᵖ ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    (h : IsMoritaDelta n m p' B) (J : Fin m → SimplexCategory) :
    ∃ a : (B.obj (op J)).Obj, ∀ x : (B.obj (op J)).Obj, IsEquivalentObj (B.obj (op J)) a x := by
  obtain ⟨i, hi⟩ := exists_isCompletion_of_isMoritaDelta_of_isIso p' h J
  refine ⟨objMap i (stdSimplex.obj₀Equiv.symm 0), fun x => ?_⟩
  obtain ⟨b, hb⟩ := hi.exists_isEquivalentObj x
  have hb0 : b = stdSimplex.obj₀Equiv.symm 0 :=
    stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
  rwa [hb0] at hb

/-- For an isomorphism onto the base, the constant functor at the constant uple space at the
empty simplicial set is not a Morita `Δᵐ`-object: the algebra of each power gives an object. -/
theorem not_isMoritaDelta_const_bot_of_isIso [IsIso p'] :
    ¬ IsMoritaDelta n m p' ((Functor.const _).obj (NUpleSimplicialSpace.const (n + 1)
      ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}))) := by
  intro h
  obtain ⟨a, -⟩ := exists_obj_forall_isEquivalentObj_of_isMoritaDelta_of_isIso p' h fun _ => ⦋1⦌
  exact a.2.elim

/-! ### The functor is determined by `p'` -/

section Natural

variable {n m : ℕ} {C' : SSet.{u}} (p' : C' ⟶ NDelta.{u} (n + m))

/-- Two `Δᵐ`-objects of composite algebras of `p'` are naturally isomorphic: the functor, with
its maps between the values, is determined by `p'`. -/
theorem isAlgDelta_nonempty_iso
    {Y Y' : (Fin m → SimplexCategory)ᵒᵖ ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    (h : IsAlgDelta n m p' Y) (h' : IsAlgDelta n m p' Y') : Nonempty (Y ≅ Y') :=
  h.exists_natIso h'

/-- Two Morita `Δᵐ`-objects of `p'` are joined by a natural span of maps that are Dwyer–Kan
equivalences at every `J`: the predicate determines the functor, with the inherited tensor
products, and not only its values. -/
theorem exists_natural_span_of_isMoritaDelta
    {B B' : (Fin m → SimplexCategory)ᵒᵖ ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    (h : IsMoritaDelta n m p' B) (h' : IsMoritaDelta n m p' B') :
    ∃ (W : (Fin m → SimplexCategory)ᵒᵖ ⥤ NUpleSimplicialSpace.{u} (n + 1)) (f : W ⟶ B)
      (g : W ⟶ B'), ∀ J, IsDwyerKanEquivalence (f.app J) ∧ IsDwyerKanEquivalence (g.app J) := by
  obtain ⟨-, -, Y, i, hY, hi⟩ := h
  obtain ⟨-, -, Y', i', hY', hi'⟩ := h'
  obtain ⟨θ⟩ := hY.exists_natIso hY'
  exact ⟨Y ⋙ underlyingSegal (n + 1),
    i, Functor.whiskerRight θ.hom (underlyingSegal (n + 1)) ≫ i',
    fun J => ⟨(hi J).2.2, (hi' J).2.2.isIso_comp ((underlyingSegal (n + 1)).map (θ.hom.app J))⟩⟩

end Natural

/-! ### No further tensor product: the Morita category itself -/

section Zero

variable {E : Type u} [Category.{0} E] (P : E ⥤ (DeltaN.{u} n)ᵒᵖ)

/-- With no further tensor product, for `m = 0`, every value of a Morita `Δ⁰`-object of the
map of nerves of a functor `P` to the opposite of `Δⁿ` is a Morita category of that map itself:
the power indexed by the empty family is the nerve of the source of `P`, over the base. -/
theorem isHigherMoritaCategory_of_isMoritaDelta_zero_nerveMap
    {B : (Fin 0 → SimplexCategory)ᵒᵖ ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    (h : IsMoritaDelta n 0 (nerveMap P) B) (J : Fin 0 → SimplexCategory) :
    IsHigherMoritaCategory (nerveMap P) (B.obj (op J)) :=
  isHigherMoritaCategory_of_isMoritaDelta_zero _ (isCoCartesianEdge_nerveMap_σ_zero P) h J

/-- With no further tensor product the notion is that of the Morita category: for `m = 0` and
the map of nerves of a functor `P` to the opposite of `Δⁿ`, the constant functor at `X` is a
Morita `Δ⁰`-object exactly when `X` is a Morita category. -/
theorem isMoritaDelta_zero_nerveMap_const_iff (X : NUpleSimplicialSpace.{u} (n + 1)) :
    IsMoritaDelta n 0 (nerveMap P) ((Functor.const _).obj X) ↔
      IsHigherMoritaCategory (nerveMap P) X :=
  isMoritaDelta_zero_const_iff _ (isCoCartesianEdge_nerveMap_σ_zero P) X

end Zero

/-! ### A model with several objects: a partial order and no tensor products at all -/

section PartialOrder

variable {P : Type u} [PartialOrder P] (p : nerve P ⟶ NDelta.{u} (0 + 0))

/-- With no tensor products at all, for the nerve of a partial order, the notion is that of
the Morita category: the constant functor at `X` is a Morita `Δ⁰`-object exactly when `X` is a
Morita category. -/
theorem isMoritaDelta_zero_nerve_partialOrder_const_iff (X : NUpleSimplicialSpace.{u} (0 + 1)) :
    IsMoritaDelta 0 0 p ((Functor.const _).obj X) ↔ IsHigherMoritaCategory p X :=
  isMoritaDelta_zero_const_iff p (isCoCartesianEdge_zero_σ p) X

/-- Morita `Δ⁰`-objects with several objects: with no tensor products at all, two distinct
elements of a partial order give two inequivalent objects of every value of every Morita
`Δ⁰`-object of its nerve. -/
theorem exists_not_isEquivalentObj_of_isMoritaDelta_zero_nerve
    {B : (Fin 0 → SimplexCategory)ᵒᵖ ⥤ NUpleSimplicialSpace.{u} (0 + 1)}
    (h : IsMoritaDelta 0 0 p B) {x y : P} (hxy : x ≠ y) (J : Fin 0 → SimplexCategory) :
    ∃ a b : (B.obj (op J)).Obj, ¬ IsEquivalentObj (B.obj (op J)) a b :=
  HigherMoritaSanity.exists_not_isEquivalentObj_of_isHigherMoritaCategory_nerve p
    (isHigherMoritaCategory_of_isMoritaDelta_zero p (isCoCartesianEdge_zero_σ p) h J) hxy

/-- The objects of a completion of the nerve of a partial order, up to equivalence, are the
elements of the partial order: there is a map `c` from the objects of the completion to the
partial order that sends two objects to the same element exactly when they are equivalent, and
sends the image of each element to that element. -/
theorem exists_classMap_of_isCompletion {X : NUpleSimplicialSpace.{u} (0 + 1)}
    (i : discreteSpace.obj (nerve P) ⟶ X) (hi : IsCompletion i) :
    ∃ c : X.Obj → P, (∀ a b, IsEquivalentObj X a b ↔ c a = c b) ∧
      ∀ x : P, c (objMap i (nerveEquiv.symm x)) = x := by
  have tr : ∀ {a b c : X.Obj}, IsEquivalentObj X a b → IsEquivalentObj X b c →
      IsEquivalentObj X a c := by
    intro a b c hab hbc
    let e := ofSimplicialSliceIso X (zeroIndex 1)
    have key : ∀ a : X.Obj, objMap e.hom (objMap e.inv a) = a := fun a =>
      congrArg (fun t : X ⟶ X => objMap t a) e.inv_hom_id
    have h := IsEquivalentObj.map e.hom (IsEquivalentObj.trans_of_isSegalSpace _
      (hi.2.1.1.1 0 (zeroIndex 1)) (IsEquivalentObj.map e.inv hab) (IsEquivalentObj.map e.inv hbc))
    rwa [key, key] at h
  have rf : ∀ x y : P, IsEquivalentObj X (objMap i (nerveEquiv.symm x))
      (objMap i (nerveEquiv.symm y)) → x = y := by
    rintro x y ⟨u, v, -, -⟩
    obtain ⟨a, -⟩ := Quot.exists_rep u
    obtain ⟨b, -⟩ := Quot.exists_rep v
    obtain ⟨a'⟩ := (hi.2.2.2 (nerveEquiv.symm x) (nerveEquiv.symm y)).nonempty_obj ⟨a⟩
    obtain ⟨b'⟩ := (hi.2.2.2 (nerveEquiv.symm y) (nerveEquiv.symm x)).nonempty_obj ⟨b⟩
    obtain ⟨f, -⟩ := nerve.edgeMk_surjective (discreteSpace.homObjEquiv _ _ _ a')
    obtain ⟨g, -⟩ := nerve.edgeMk_surjective (discreteSpace.homObjEquiv _ _ _ b')
    exact le_antisymm (leOfHom f) (leOfHom g)
  have ex : ∀ a : X.Obj, ∃ x : P, IsEquivalentObj X (objMap i (nerveEquiv.symm x)) a := by
    intro a
    obtain ⟨x, hx⟩ := hi.exists_isEquivalentObj a
    obtain ⟨x, rfl⟩ := (nerveEquiv (C := P)).symm.surjective x
    exact ⟨x, hx⟩
  choose c hc using ex
  refine ⟨c, fun a b => ⟨fun h => rf _ _ (tr (tr (hc a) h) (hc b).symm), fun h => ?_⟩,
    fun x => rf _ _ (hc _)⟩
  exact tr (hc a).symm (h ▸ hc b)

/-- The classes of objects of a Morita `Δ⁰`-object: with no tensor products at all, the objects
of every value of a Morita `Δ⁰`-object of the nerve of a partial order, up to equivalence, are
the elements of the partial order. -/
theorem exists_classMap_of_isMoritaDelta_zero_nerve
    {B : (Fin 0 → SimplexCategory)ᵒᵖ ⥤ NUpleSimplicialSpace.{u} (0 + 1)}
    (h : IsMoritaDelta 0 0 p B) (J : Fin 0 → SimplexCategory) :
    ∃ c : (B.obj (op J)).Obj → P, Function.Surjective c ∧
      ∀ a b, IsEquivalentObj (B.obj (op J)) a b ↔ c a = c b := by
  obtain ⟨i, hi⟩ := (HigherMoritaSanity.isHigherMoritaCategory_nerve_partialOrder_iff p _).1
    (isHigherMoritaCategory_of_isMoritaDelta_zero p (isCoCartesianEdge_zero_σ p) h J)
  obtain ⟨c, hc, hx⟩ := exists_classMap_of_isCompletion i hi
  exact ⟨c, fun x => ⟨_, hx x⟩, hc⟩

end PartialOrder

/-- A real example with two objects, the interval with no tensor products at all: the constant
functor at the nerve of `Fin 2` with discrete levels is a Morita `Δ⁰`-object of the nerve of
`Fin 2`, and the two objects of its value are not equivalent. -/
theorem isMoritaDelta_zero_nerve_fin_two (p : nerve (Fin 2) ⟶ NDelta.{0} (0 + 0)) :
    IsMoritaDelta 0 0 p ((Functor.const _).obj (discreteSpace.obj (nerve (Fin 2)))) ∧
      ¬ IsEquivalentObj (discreteSpace.obj (nerve (Fin 2))) (nerveEquiv.symm 0)
        (nerveEquiv.symm 1) :=
  ⟨(isMoritaDelta_zero_nerve_partialOrder_const_iff p _).2
    (HigherMoritaSanity.isHigherMoritaCategory_nerve_fin_two p).1,
    (HigherMoritaSanity.isHigherMoritaCategory_nerve_fin_two p).2⟩

/-! ### A model with tensor products: the truth values and disjunction -/

section TruthValues

/-- The simplicial space with discrete levels of a simplicial set that is isomorphic to the
nerve of a partial order is a complete Segal space. -/
theorem isCompleteNFoldSegal_discreteSpace_of_iso {P : Type u} [PartialOrder P] {Z : SSet.{u}}
    (e : nerve P ≅ Z) : IsCompleteNFoldSegal (discreteSpace.obj Z) :=
  (isCompleteNFoldSegal_ofSimplicial_iff (Z ⋙ discrete)).2
    ((isCompleteSegalSpace_nerve_partialOrder P).of_iso (Functor.isoWhiskerRight e discrete))

/-- With no tensor products among the first ones (`n = 0`), an algebra of a power is an object.
If `p'` is a `Δᵐ`-monoidal infinity-category with good relative tensor products each of whose
powers is isomorphic to the nerve of a partial order, the functor sending `J` to the `J`-th
power of `p'` with discrete levels, and a morphism to the map between the powers, is a Morita
`Δᵐ`-object of `p'`. -/
theorem isMoritaDelta_discreteSpace_slicePower (p' : C' ⟶ NDelta.{u} (0 + m))
    (hp : IsDeltaMonoidal (0 + m) p')
    (hg : ∀ (k : Fin (0 + m)) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal p' k r → HasGoodRelativeTensorProducts r)
    (h : ∀ J : Fin m → SimplexCategory, ∃ (P : Type u) (_ : PartialOrder P),
      Nonempty (nerve P ≅ (slicePower 0 p' J : SSet.{u}))) :
    IsMoritaDelta 0 m p' (slicePowerFunctor 0 p' ⋙ discreteSpace) := by
  refine ⟨hp, hg, slicePowerFunctor 0 p' ⋙ discreteSpace, 𝟙 _,
    isAlgDelta_discreteSpace_slicePower p' h, fun J => ?_⟩
  obtain ⟨P, _, ⟨e⟩⟩ := h J.unop
  exact (isCompletion_id_iff _).2 (isCompleteNFoldSegal_discreteSpace_of_iso e)

/-- A real example with tensor products: the truth values with `m` compatible tensor products,
all of them disjunction, and none of them used to form algebras (`n = 0`).  The functor sending
`J` to the `J`-th power of the truth values with discrete levels, and a morphism to the map
between the powers, is a Morita `Δᵐ`-object. -/
theorem isMoritaDelta_truthValues (m : ℕ) :
    IsMoritaDelta 0 m (PropFam.deltaProj.{u} (0 + m))
      (slicePowerFunctor 0 (PropFam.deltaProj.{u} (0 + m)) ⋙ discreteSpace) :=
  isMoritaDelta_discreteSpace_slicePower _ (PropFam.isDeltaMonoidal_deltaProj (0 + m))
    (fun _ _ _ hr => PropFam.hasGoodRelativeTensorProducts_of_isPullback_incl
      (PropFam.isPullback_deltaProj (0 + m)) hr.2.choose_spec)
    (PropFam.exists_partialOrder_iso_slicePower (PropFam.isPullback_deltaProj (0 + m)))

/-- The classes of objects of every Morita `Δᵐ`-object of the truth values with `m` compatible
tensor products, all of them disjunction and none of them used to form algebras (`n = 0`): the
objects of the value at `J` are classified, up to equivalence, by the families of truth values
indexed by the cells of `J`, every family occurs, and the map induced by a morphism
`g : J ⟶ J'` sends an object with the family `q'` to an object whose family is the member at
`g` of the coCartesian section of `q'`, the pushforward of `q'` along the pointed map of `g`:
a cell of `J` gets the disjunction of the truth values of the cells of `J'` that it covers. -/
theorem exists_family_of_isMoritaDelta_truthValues
    {B : (Fin m → SimplexCategory)ᵒᵖ ⥤ NUpleSimplicialSpace.{u} (0 + 1)}
    (h : IsMoritaDelta 0 m (PropFam.deltaProj.{u} (0 + m)) B) :
    ∃ c : ∀ J : Fin m → SimplexCategory, (B.obj (op J)).Obj →
        Fin (PropFam.powerCard J (DeltaN.cut.{u} (0 + m))) → Prop,
      (∀ J a b, IsEquivalentObj (B.obj (op J)) a b ↔ c J a = c J b) ∧
      (∀ J, Function.Surjective (c J)) ∧
      ∀ {J J' : Fin m → SimplexCategory} (g : J ⟶ J') (w : (B.obj (op J')).Obj),
        c J (objMap (B.map g.op) w) = PropFam.powerFam J' (DeltaN.cut.{u} (0 + m)) (c J' w)
          (op (Over.mk ((DeltaN.lift.{u} m).map g))) := by
  obtain ⟨-, -, Y, i, ⟨ι, hι⟩, hi⟩ := h
  have sq : IsPullback (PropFam.deltaFst.{u} (0 + m)) (PropFam.deltaProj.{u} (0 + m))
      PropFam.proj.{u} (PropFam.baseMap (DeltaN.cut.{u} (0 + m))) :=
    PropFam.isPullback_deltaProj (0 + m)
  obtain ⟨θ, -⟩ := exists_natIso_comp_eq_of_isAlgDelta hι
    (powerChainMap_mono_range (PropFam.deltaProj.{u} (0 + m))
      (PropFam.exists_partialOrder_iso_slicePower sq))
  have hk : ∀ J : Fin m → SimplexCategory, IsCompletion
      (discreteSpace.map (PropFam.orderPowerIso J sq).hom ≫ θ.inv.app (op J) ≫ i.app (op J)) :=
    fun J => IsCompletion.isIso_comp _ (isNFoldSegal_discreteSpace_nerve _)
      (IsCompletion.isIso_comp (θ.inv.app (op J))
        (isCompleteNFoldSegal_discreteSpace_of_iso (PropFam.orderPowerIso J sq)).1 (hi (op J)))
  choose c hc hc' using fun J => exists_classMap_of_isCompletion _ (hk J)
  refine ⟨fun J a => (c J a).down, fun J a b => (hc J a b).trans
    ⟨congrArg ULift.down, fun h => ULift.ext _ _ h⟩,
    fun J q => ⟨objMap (discreteSpace.map (PropFam.orderPowerIso J sq).hom ≫
      θ.inv.app (op J) ≫ i.app (op J)) (nerveEquiv.symm ⟨q⟩),
      congrArg ULift.down (hc' J ⟨q⟩)⟩,
    fun {J J'} g w => ?_⟩
  have hw : IsEquivalentObj (B.obj (op J'))
      (objMap (discreteSpace.map (PropFam.orderPowerIso J' sq).hom ≫ θ.inv.app (op J') ≫
        i.app (op J')) (nerveEquiv.symm (c J' w))) w :=
    (hc J' _ _).2 (hc' J' (c J' w))
  have hmap := IsEquivalentObj.map (B.map g.op) hw
  have h1 : i.app (op J') ≫ B.map g.op = Y.map g.op ≫ i.app (op J) := (i.naturality g.op).symm
  have h2 : θ.inv.app (op J') ≫ Y.map g.op =
      discreteSpace.map (slicePowerMap (PropFam.deltaProj.{u} (0 + m)) g) ≫
        θ.inv.app (op J) := (θ.inv.naturality g.op).symm
  have hnat : (discreteSpace.map (PropFam.orderPowerIso J' sq).hom ≫ θ.inv.app (op J') ≫
      i.app (op J')) ≫ B.map g.op =
      discreteSpace.map ((PropFam.orderPowerIso J' sq).hom ≫
        slicePowerMap (PropFam.deltaProj.{u} (0 + m)) g) ≫ θ.inv.app (op J) ≫ i.app (op J) :=
    (Category.assoc _ _ _).trans ((congrArg (discreteSpace.map _ ≫ ·)
      ((Category.assoc _ _ _).trans ((congrArg (θ.inv.app (op J') ≫ ·) h1).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ i.app (op J)) h2).trans
          (Category.assoc _ _ _)))))).trans ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ θ.inv.app (op J) ≫ i.app (op J))
              (discreteSpace.map_comp _ _).symm)))
  have hv : objMap (discreteSpace.map ((PropFam.orderPowerIso J' sq).hom ≫
      slicePowerMap (PropFam.deltaProj.{u} (0 + m)) g)) (nerveEquiv.symm (c J' w)) =
      objMap (discreteSpace.map (PropFam.orderPowerIso J sq).hom) (nerveEquiv.symm
        ⟨PropFam.powerFam J' (DeltaN.cut.{u} (0 + m)) (c J' w).down
          (op (Over.mk ((DeltaN.lift.{u} m).map g)))⟩) :=
    (objMap_discreteSpace_map _ _).trans
      ((PropFam.slicePowerMap_app_orderPowerIso sq g (c J' w)).trans
        (objMap_discreteSpace_map _ _).symm)
  have k1 := (objMap_comp_apply (discreteSpace.map (PropFam.orderPowerIso J' sq).hom ≫
      θ.inv.app (op J') ≫ i.app (op J')) (B.map g.op) (nerveEquiv.symm (c J' w))).symm
  have k2 := congrArg (fun φ => objMap φ (nerveEquiv.symm (c J' w))) hnat
  have k3 := objMap_comp_apply (discreteSpace.map ((PropFam.orderPowerIso J' sq).hom ≫
        slicePowerMap (PropFam.deltaProj.{u} (0 + m)) g)) (θ.inv.app (op J) ≫ i.app (op J))
        (nerveEquiv.symm (c J' w))
  have k4 := congrArg (objMap (θ.inv.app (op J) ≫ i.app (op J))) hv
  have k5 := (objMap_comp_apply (discreteSpace.map (PropFam.orderPowerIso J sq).hom)
            (θ.inv.app (op J) ≫ i.app (op J)) (nerveEquiv.symm
        ⟨PropFam.powerFam J' (DeltaN.cut.{u} (0 + m)) (c J' w).down
          (op (Over.mk ((DeltaN.lift.{u} m).map g)))⟩)).symm
  have key := k1.trans (k2.trans (k3.trans (k4.trans k5)))
  have hmap' : IsEquivalentObj (B.obj (op J))
      (objMap (discreteSpace.map (PropFam.orderPowerIso J sq).hom ≫ θ.inv.app (op J) ≫
        i.app (op J)) (nerveEquiv.symm
          ⟨PropFam.powerFam J' (DeltaN.cut.{u} (0 + m)) (c J' w).down
            (op (Over.mk ((DeltaN.lift.{u} m).map g)))⟩))
      (objMap (B.map g.op) w) := key ▸ hmap
  exact congrArg ULift.down (((hc J _ _).1 hmap').symm.trans (hc' J _))

/-- The Morita category of the truth values with one tensor product, disjunction, that is not
used to form algebras (`n = 0`, `m = 1`), and its tensor product.  For every Morita
`Δ¹`-object `B` of the truth values, the value at `[1]` has exactly two objects up to
equivalence, the truth values: there is a truth value `t` of its objects that separates the
classes of equivalent objects and is surjective, so takes both values.  The map induced by
the map `[1] ⟶ [2]` that omits `1`, the tensor product of the Morita category, is
disjunction: for every object `w` of the value at `[2]`, a pair, the truth value of its image
is the disjunction of the truth values of its images under the maps that omit `2` and `0`,
the two members of the pair. -/
theorem exists_truthValue_of_isMoritaDelta_truthValues
    {B : (Fin 1 → SimplexCategory)ᵒᵖ ⥤ NUpleSimplicialSpace.{u} (0 + 1)}
    (h : IsMoritaDelta 0 1 (PropFam.deltaProj.{u} (0 + 1)) B) :
    ∃ t : (B.obj (op fun _ => ⦋1⦌)).Obj → Prop,
      (∀ x y, IsEquivalentObj (B.obj (op fun _ => ⦋1⦌)) x y ↔ (t x ↔ t y)) ∧
      Function.Surjective t ∧
      ∀ w : (B.obj (op fun _ => ⦋2⦌)).Obj,
        t (objMap (B.map (Quiver.Hom.op (X := fun _ : Fin 1 => ⦋1⦌) (Y := fun _ => ⦋2⦌)
            fun _ => SimplexCategory.δ 1)) w) ↔
          t (objMap (B.map (Quiver.Hom.op (X := fun _ : Fin 1 => ⦋1⦌) (Y := fun _ => ⦋2⦌)
            fun _ => SimplexCategory.δ 2)) w) ∨
          t (objMap (B.map (Quiver.Hom.op (X := fun _ : Fin 1 => ⦋1⦌) (Y := fun _ => ⦋2⦌)
            fun _ => SimplexCategory.δ 0)) w) := by
  obtain ⟨c, hc, hsurj, hnat⟩ := exists_family_of_isMoritaDelta_truthValues h
  refine ⟨fun x => c _ x (0 : Fin 1), fun x y => ?_, fun P => ?_, fun w => ?_⟩
  · refine (hc _ x y).trans ⟨fun h => iff_of_eq (congrFun h (0 : Fin 1)),
      fun h => funext fun k => ?_⟩
    obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact propext h
  · obtain ⟨x, hx⟩ := hsurj (fun _ => ⦋1⦌) fun _ => P
    exact ⟨x, congrFun hx (0 : Fin 1)⟩
  · have e1 := congrFun (hnat (PropFam.cofaceHom 1) w) (0 : Fin 1)
    have e2 := congrFun (hnat (PropFam.cofaceHom 2) w) (0 : Fin 1)
    have e0 := congrFun (hnat (PropFam.cofaceHom 0) w) (0 : Fin 1)
    have key := PropFam.powerFam_cut_cofaceHom_one_iff.{u} (c (fun _ => ⦋2⦌) w) (0 : Fin 1)
    exact (iff_of_eq e1).trans (key.trans (or_congr (iff_of_eq e2).symm (iff_of_eq e0).symm))

end TruthValues

/-! ### Tensor products used to form algebras: the truth values, with no further one -/

section TruthValuesAlgebras

/-- With no further tensor product, for the truth values with `n` compatible tensor products,
all of them disjunction and all of them used to form algebras: the constant functor at `X` is a
Morita `Δ⁰`-object exactly when `X` is a Morita category of the truth values. -/
theorem isMoritaDelta_zero_truthValues_const_iff (n : ℕ)
    (X : NUpleSimplicialSpace.{u} (n + 1)) :
    IsMoritaDelta n 0 (PropFam.deltaProj.{u} n) ((Functor.const _).obj X) ↔
      IsHigherMoritaCategory (PropFam.deltaProj.{u} n) X :=
  isMoritaDelta_zero_const_iff _
    (PropFam.isCoCartesianEdge_snd_σ_zero (PropFam.isPullback_deltaProj n)) X

/-- A real example in which a tensor product is used to form algebras (`n = 1`, `m = 0`): the
truth values with one tensor product, the disjunction.  For every uple space `Y` of composite
algebras of the truth values, the constant functor at the underlying 2-fold Segal space of `Y`
is a Morita `Δ⁰`-object, while `Y` itself is not a 2-fold Segal space: the underlying 2-fold
Segal space cannot be left out of the notion. -/
theorem isMoritaDelta_const_underlyingSegal_of_isAlgUple_truthValues
    {Y : NUpleSimplicialSpace.{u} 2} (hY : IsAlgUple (PropFam.deltaProj.{u} 1) Y) :
    IsMoritaDelta 1 0 (PropFam.deltaProj.{u} 1)
      ((Functor.const _).obj ((underlyingSegal 2).obj Y)) ∧ ¬ IsNFoldSegal Y :=
  ⟨(isMoritaDelta_zero_truthValues_const_iff 1 _).2
    (HigherMoritaSanity.isHigherMoritaCategory_underlyingSegal_of_isAlgUple_truthValues hY).1,
    (HigherMoritaSanity.isHigherMoritaCategory_underlyingSegal_of_isAlgUple_truthValues hY).2⟩

/-- The truth values with one tensor product, the disjunction, have a Morita `Δ⁰`-object: the
constant functor at the underlying 2-fold Segal space of the uple space of chains of composite
monotone predicates on boxes. -/
theorem exists_isMoritaDelta_one_zero_truthValues :
    ∃ B, IsMoritaDelta 1 0 (PropFam.deltaProj.{u} 1) B :=
  ⟨_, (isMoritaDelta_const_underlyingSegal_of_isAlgUple_truthValues
    (isAlgUple_chainSpace (PropFam.isPullback_deltaProj 1))).1⟩

/-- The classes of objects of every Morita `Δ⁰`-object of the truth values with one tensor
product, the disjunction, used to form algebras (`n = 1`, `m = 0`): the objects of each value
are classified, up to equivalence, by a truth value, and both truth values occur.  So every
value has exactly two objects up to equivalence, the algebras `False` and `True`. -/
theorem exists_truthValue_of_isMoritaDelta_one_zero_truthValues
    {B : (Fin 0 → SimplexCategory)ᵒᵖ ⥤ NUpleSimplicialSpace.{u} (1 + 1)}
    (h : IsMoritaDelta 1 0 (PropFam.deltaProj.{u} 1) B) (J : Fin 0 → SimplexCategory) :
    ∃ t : (B.obj (op J)).Obj → Prop, Function.Surjective t ∧
      ∀ x y : (B.obj (op J)).Obj, IsEquivalentObj (B.obj (op J)) x y ↔ (t x ↔ t y) :=
  HigherMoritaSanity.exists_surjective_isEquivalentObj_iff_of_isHigherMoritaCategory_truthValues
    (isHigherMoritaCategory_of_isMoritaDelta_zero _
      (PropFam.isCoCartesianEdge_snd_σ_zero (PropFam.isPullback_deltaProj 1)) h J)

end TruthValuesAlgebras

/-! ### Tensor products of both kinds: powers of a commutative monoid -/

section Bar

variable (n m : ℕ) {A : Type u} [AddCommMonoid A]

/-- A real example with every number `n` of tensor products that form algebras and every number
`m` of inherited ones: the `n`-fold deloopings of the monoids of labellings of the grids of
shape `J` by elements of `A`, with the substitutions as maps, form a Morita `Δᵐ`-object of `A`
with the addition as each of the `n + m` tensor products. -/
theorem isMoritaDelta_barPowers (hA : ∀ a b : A, a + b = 0 → a = 0) :
    IsMoritaDelta n m (elementsDeltaProj (barDelta (n + m) A)) (barPowers n m A) := by
  have hc : ∀ J : (Fin m → SimplexCategory)ᵒᵖ,
      IsCompleteNFoldSegal ((barPowers n m A).obj J) := fun J =>
    isCompleteNFoldSegal_extensionFunctor_obj (bar_isCompleteNFoldSegal fun a b h =>
      Subtype.ext (funext₂ fun p q => hA _ _ (congrArg (fun f => f.1 p q) h)))
  exact ⟨isDeltaMonoidal_barDelta (n + m) A,
    fun k _ _ hr => hasGoodRelativeTensorProducts_of_isUnderlyingMonoidal_elements _ k hr,
    barPowers n m A, { app := fun J => (underlyingSegalCounit (n + 1)).app _
                       naturality := fun _ _ f => (underlyingSegalCounit (n + 1)).naturality _ },
    isAlgDelta_barPowers n m A,
    fun J => isCompletion_underlyingSegalCounit_of_isCompleteNFoldSegal (hc J)⟩

/-- For these monoids, as the source proves in general, every value of every `Δᵐ`-object of
composite algebras of `A` is an uple Segal space. -/
theorem isNUpleSegal_of_isAlgDelta_bar (hA : ∀ a b : A, a + b = 0 → a = 0)
    {Y : (Fin m → SimplexCategory)ᵒᵖ ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    (hY : IsAlgDelta n m (elementsDeltaProj (barDelta (n + m) A)) Y)
    (J : (Fin m → SimplexCategory)ᵒᵖ) : IsNUpleSegal (Y.obj J) := by
  obtain ⟨θ⟩ := hY.exists_natIso (isAlgDelta_barPowers n m A)
  exact IsNUpleSegal.of_iso (θ.app J).symm
    (isCompleteNFoldSegal_extensionFunctor_obj (bar_isCompleteNFoldSegal fun a b h =>
      Subtype.ext (funext₂ fun p q => hA _ _ (congrArg (fun f => f.1 p q) h)))).1.1

/-- With no further tensor product the notion is that of the Morita category for these monoids,
without a further condition: the constant functor at `X` is a Morita `Δ⁰`-object of `A` exactly
when `X` is a Morita category of `A`. -/
theorem isMoritaDelta_zero_bar_const_iff
    (X : NUpleSimplicialSpace.{u} (n + 1)) :
    IsMoritaDelta n 0 (elementsDeltaProj (barDelta n A)) ((Functor.const _).obj X) ↔
      IsHigherMoritaCategory (elementsDeltaProj (barDelta n A)) X :=
  isMoritaDelta_zero_nerveMap_const_iff (CategoryOfElements.π (barDelta n A)) X

/-- The last `m` tensor products give the powers: every Morita `Δᵐ`-object of `A`, with its
maps, is joined to the deloopings of the monoids of labellings by a natural span of maps that
are Dwyer–Kan equivalences at every `J`. -/
theorem exists_span_barPowers_of_isMoritaDelta (hA : ∀ a b : A, a + b = 0 → a = 0)
    {B : (Fin m → SimplexCategory)ᵒᵖ ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    (h : IsMoritaDelta n m (elementsDeltaProj (barDelta (n + m) A)) B) :
    ∃ (W : (Fin m → SimplexCategory)ᵒᵖ ⥤ NUpleSimplicialSpace.{u} (n + 1)) (f : W ⟶ B)
      (g : W ⟶ barPowers n m A),
      ∀ J, IsDwyerKanEquivalence (f.app J) ∧ IsDwyerKanEquivalence (g.app J) :=
  exists_natural_span_of_isMoritaDelta _ h (isMoritaDelta_barPowers n m hA)

/-- The delooping with `n` tensor products, constant in the last direction, as a functor of the
monoid. -/
def deloop : AddCommMonCat.{u} ⥤ NUpleSimplicialSpace.{u} (n + 1) :=
  barMon n ⋙ (Functor.whiskeringRight _ _ _).obj (forget AddCommMonCat.{u} ⋙ discrete) ⋙
    extensionFunctor n

/-- The value at `([1], …, [1])` is the Morita category of `A` with the first `n` tensor
products. -/
theorem isHigherMoritaCategory_barPowers_corolla (hA : ∀ a b : A, a + b = 0 → a = 0) :
    IsHigherMoritaCategory (elementsDeltaProj (barDelta n A))
      ((barPowers n m A).obj (op fun _ => ⦋1⦌)) :=
  HigherMoritaSanity.isHigherMoritaCategory_of_iso _
    (((deloop n).mapIso (AddEquiv.ofBijective _
      (boxSubmonoid.eval_corner_bijective (A := A)
        (m := fun _ : Fin m => ⦋1⦌) rfl)).toAddCommMonCatIso).symm)
    (HigherMoritaSanity.isHigherMoritaCategory_bar n hA)

/-- The map of the long edge of a `2`-simplex in the direction `i` is the tensor product: after
the identifications with the Morita category of `A` by the label of the one cell, it is induced
by the sum of the labels of the two short edges. -/
theorem barPowers_map_δ_one (A : Type u) [AddCommMonoid A] (i : Fin m) :
    let J : Fin m → SimplexCategory := fun _ => ⦋1⦌
    let e : boxSubmonoid A ((sliceFunctor i J).obj ⦋1⦌) →+ A :=
      boxSubmonoid.eval (GridVertex.low _) (GridVertex.high _)
    let front := (sliceFunctor i J).map (SimplexCategory.subinterval (n := 1 + 1) 0 1 (by omega))
    let back := (sliceFunctor i J).map (SimplexCategory.subinterval (n := 1 + 1) 1 1 le_rfl)
    (barPowers n m A).map ((sliceFunctor i J).map (SimplexCategory.δ (1 : Fin 3))).op ≫
        (deloop n).map (AddCommMonCat.ofHom e) =
      (deloop n).map (AddCommMonCat.ofHom
        (e.comp (boxSubmonoid.comap front) + e.comp (boxSubmonoid.comap back))) := by
  intro J e front back
  refine ((deloop n).map_comp _ _).symm.trans (congrArg (deloop n).map ?_)
  ext f
  exact barSet_slice_apply_δ_one i J (fun _ _ => rfl) ⟨f.1, f.2⟩

/-- A shape with an empty direction is the empty product: its value has one point at every
level. -/
theorem subsingleton_barPowers_of_len_eq_zero (A : Type u) [AddCommMonoid A]
    {J : Fin m → SimplexCategory} {i : Fin m} (hJ : (J i).len = 0)
    (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    Subsingleton ((((barPowers n m A).obj (op J)).obj K) _⦋0⦌) := by
  have hs : Subsingleton (boxSubmonoid A J) :=
    ⟨fun f g => (boxSubmonoid.eq_zero_of_len_eq_zero hJ f).trans
      (boxSubmonoid.eq_zero_of_len_eq_zero hJ g).symm⟩
  exact ⟨fun a b => Subtype.ext (funext₂ fun p q => hs.elim _ _)⟩

/-- The natural numbers with addition as each of two tensor products, one forming algebras and
one inherited. -/
theorem isMoritaDelta_barPowers_nat :
    IsMoritaDelta 1 1 (elementsDeltaProj (barDelta (1 + 1) ℕ)) (barPowers 1 1 ℕ) :=
  isMoritaDelta_barPowers 1 1 fun _ _ h => Nat.eq_zero_of_add_eq_zero_right h

/-- For a group other than zero the deloopings are not complete, so they form no Morita
`Δᵐ`-object. -/
theorem not_isMoritaDelta_barPowers_group (G : Type u) [AddCommGroup G] [Nontrivial G] :
    ¬ IsMoritaDelta (n + 1) m (elementsDeltaProj (barDelta (n + 1 + m) G))
      (barPowers (n + 1) m G) := fun h =>
  not_isCompleteNFoldSegal_extension_bar_group n G
    ((isCompleteNFoldSegal_of_isMoritaDelta _ h fun _ => ⦋1⦌).of_iso
      ((deloop (n + 1)).mapIso (AddEquiv.ofBijective _
        (boxSubmonoid.eval_corner_bijective (A := G)
          (m := fun _ : Fin m => ⦋1⦌) rfl)).toAddCommMonCatIso))

end Bar

end MoritaDeltaSanity

end HigherCat
