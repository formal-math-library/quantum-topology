import Canon.HigherCat.DwyerKan.Witnesses.DwyerKanSegal
import Canon.HigherCat.DwyerKan.Witnesses.SegalEquivalentObj
import Canon.HigherCat.HigherMorita.Sanity
import Canon.HigherCat.HigherMorita.Witnesses.BicyclicCompletion
import Canon.HigherCat.Morita.Witnesses.UnderlyingSegalMap
import Canon.HigherCat.MoritaCell
import Canon.HigherCat.MoritaObject
import Canon.HigherCat.MoritaObject.Witnesses.ConstantChain
import Canon.Lemmas.HigherCat.AlgebraObjectNerve
import Canon.Lemmas.HigherCat.ElementsSection
import Canon.Lemmas.HigherCat.UnderlyingSegalZero
import Canon.Lemmas.InfinityCat.TruthValuesConstAlg
import Canon.Models.FurtherNotions.EckmannHilton.CommMonoid

/-!
# Tests of the objects of the Morita category

An object given by a map `A` from the base lives in a Morita category, so in that of a
`Δⁿ`-monoidal infinity-category with good relative tensor products, and then `A` is an algebra
with `n` compatible multiplications, composite as an algebra of the shape `([0], …, [0])`.
Conversely every such algebra gives an object of every Morita category, and every object of a
Morita category is equivalent to one given by an algebra.  Where the uple spaces of composite
algebras are uple Segal spaces, which good relative tensor products make them, the objects given
by algebras are those of the presentations of the Morita category.  The predicate does not fix the
presentation of the Morita category: two objects given by one algebra come from two equivalent
objects of one uple space of composite algebras, by two completion maps, so they share every
property that completion maps preserve and reflect and that equivalent objects share; and with
the completion map fixed the object is determined up to equivalence.  The space
in which an algebra gives an object is complete, so that equivalent objects of it lie in one
path component; and an algebra that is Morita equivalent to one giving an object, through an
invertible bimodule between them in the space of composite algebras, gives an object in the same
path component.  For the identity of the base the only algebra is the identity.  For the truth
values with `n` compatible tensor products, all of them disjunction, the maps from the base that
give an object of a Morita category are exactly the truth values, as constant sections; with one
tensor product every Morita category has the objects given by `false` and by `true`, and they
are not equivalent, although there are arrows between them in both directions, given by
bimodules, while a map of algebras goes in one direction only.  In the bicyclic monoid with
its order the algebras `(i, i)` are pairwise not isomorphic, yet all Morita equivalent: they give
the one object of a Morita category, the delooping of the monoid. With no tensor products an algebra
of the nerve of a partial order is an element, and its objects are the images of that element under
the completion maps from the nerve; in the interval the object given by an algebra is its value, and
no other object, no algebra of the interval gives an object of the point, and the algebra of the
point gives no object of the interval. An additive commutative monoid in which a sum is zero only if
its summands are has, for every positive number of tensor products, all of them the addition, a
Morita category that is not a partial order: its iterated delooping, in which the cells of top
dimension are the elements of the monoid, composed by addition. Zero is its only algebra and gives
its only object. In a group other than zero every element is an invertible bimodule from the algebra
zero to itself, which is no isomorphism of algebras; the uple space of composite algebras is then
not complete, and no algebra gives an object of it. In sets with the cartesian product an algebra
with two or more compatible multiplications is a commutative monoid, so a monoid that is not
commutative, like the bicyclic monoid, is an algebra with one multiplication only, and with more of
them it gives no object.
-/

namespace HigherCat

namespace MoritaObjectSanity

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat NUpleSimplicialSpace

variable {n : ℕ} {C : SSet.{u}} (p : C ⟶ NDelta.{u} n)

/-- The space in which an algebra gives an object is a Morita category. -/
theorem isHigherMoritaCategory_of_isAlgebraObject {X : NUpleSimplicialSpace.{u} (n + 1)}
    {A : NDelta.{u} n ⟶ C} {x : X.Obj} (h : IsAlgebraObject p X A x) :
    IsHigherMoritaCategory p X := by
  obtain ⟨hp, hg, Y, i, ι, y, hι, hY, hi, -, -⟩ := h
  exact ⟨hp, hg, Y, i, ⟨ι, hι⟩, hi⟩

/-- The space in which an algebra gives an object is complete: an object equivalent to the one
given by the algebra lies in its path component of the space of objects. -/
theorem π₀_mk_eq_of_isAlgebraObject_of_isEquivalentObj {X : NUpleSimplicialSpace.{u} (n + 1)}
    {A : NDelta.{u} n ⟶ C} {x x' : X.Obj} (h : IsAlgebraObject p X A x)
    (hx : IsEquivalentObj X x x') : SSet.π₀.mk x = SSet.π₀.mk x' :=
  (isEquivalentObj_iff_of_isCompleteNFoldSegal
    (HigherMoritaSanity.isCompleteNFoldSegal_of_isHigherMoritaCategory p
      (isHigherMoritaCategory_of_isAlgebraObject p h)) x x').1 hx

/-- A map from the base that gives an object of a Morita category is, composed with the
projection from the nerve of the opposite of `Δⁿ_{/([0], …, [0])}`, a composite algebra of the
shape `([0], …, [0])`. -/
theorem isComposite_of_isAlgebraObject {X : NUpleSimplicialSpace.{u} (n + 1)}
    {A : NDelta.{u} n ⟶ C} {x : X.Obj} (h : IsAlgebraObject p X A x) :
    DeltaAlg.IsComposite p (zeroIndex n) (NDelta.overProj.{u} (zeroIndex n) ≫ A) := by
  obtain ⟨-, -, Y, i, ι, y, hι, -, -, -, hy⟩ := h
  have h1 := AlgUpleSanity.isComposite_of_app_eq_homVertexEquiv p hι (zeroIndex (n + 1))
    (objMap ((underlyingSegalCounit (n + 1)).app Y) y)
    (SSet.const (homVertexEquiv _ _ (NDelta.overProj.{u} (zeroIndex n) ≫ A))) hy
    (stdSimplex.objEquiv.symm (𝟙 _))
  rwa [const_app_vertex, Equiv.symm_apply_apply] at h1

/-- The first two clauses follow from the others: an object over an algebra in the uple space of
composite algebras exists only if `p` is a `Δⁿ`-monoidal infinity-category whose underlying monoidal
infinity-categories have good relative tensor products, as no other algebra is composite. -/
theorem isAlgebraObject_iff_exists {X : NUpleSimplicialSpace.{u} (n + 1)} {A : NDelta.{u} n ⟶ C}
    {x : X.Obj} :
    IsAlgebraObject p X A x ↔
      ∃ (Y : NUpleSimplicialSpace.{u} (n + 1)) (i : (underlyingSegal (n + 1)).obj Y ⟶ X)
        (ι : Y ⟶ (algAmbient n).obj C) (y : ((underlyingSegal (n + 1)).obj Y).Obj),
        IsAlgEmbedding p ι ∧ IsNUpleSegal Y ∧ IsCompletion i ∧ objMap i y = x ∧
          objMap ((underlyingSegalCounit (n + 1)).app Y ≫ ι) y = algObj A := by
  refine ⟨fun h => h.2.2, fun h => ?_⟩
  obtain ⟨Y, i, ι, y, hι, -, -, -, hy⟩ := id h
  have h1 := AlgUpleSanity.isComposite_of_app_eq_homVertexEquiv p hι (zeroIndex (n + 1))
    (objMap ((underlyingSegalCounit (n + 1)).app Y) y)
    (SSet.const (homVertexEquiv _ _ (NDelta.overProj.{u} (zeroIndex n) ≫ A))) hy
    (stdSimplex.objEquiv.symm (𝟙 _))
  exact ⟨h1.1, h1.2.1, h⟩

/-- A map from the base that gives an object of a Morita category is an algebra with `n`
compatible multiplications: the objects of the Morita category are given by algebras. -/
theorem isDeltaAlg_of_isAlgebraObject {X : NUpleSimplicialSpace.{u} (n + 1)}
    {A : NDelta.{u} n ⟶ C} {x : X.Obj} (h : IsAlgebraObject p X A x) :
    IsDeltaAlg (𝟙 (NDelta.{u} n)) p A :=
  (isDeltaAlg_overProj_zero_comp_iff p A).1 (isComposite_of_isAlgebraObject p h).2.2.1

/-- The object of the uple space of all maps given by a map from the base determines that
map. -/
theorem algObj_injective : Function.Injective (algObj (n := n) (C := C)) := by
  intro A A' h
  have hiso := NDelta.isIso_overProj_zero.{u} n
  have h1 := (homVertexEquiv _ _).injective h
  have h2 := congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ _ => φ.app (op ⦋0⦌)
    (stdSimplex.objEquiv.symm (𝟙 _))) h1
  simp only [const_app_vertex] at h2
  exact (cancel_epi (NDelta.overProj.{u} (zeroIndex n))).1 ((homVertexEquiv _ _).injective h2)

/-- Every algebra that is composite as an algebra of the shape `([0], …, [0])` gives an object
of every Morita category, when the uple spaces of composite algebras are uple Segal spaces. -/
theorem exists_isAlgebraObject {X : NUpleSimplicialSpace.{u} (n + 1)}
    (h : IsHigherMoritaCategory p X) (hS : ∀ Y, IsAlgUple p Y → IsNUpleSegal Y)
    (A : NDelta.{u} n ⟶ C)
    (hA : DeltaAlg.IsComposite p (zeroIndex n) (NDelta.overProj.{u} (zeroIndex n) ≫ A)) :
    ∃ x : X.Obj, IsAlgebraObject p X A x := by
  obtain ⟨hp, hg, Y, i, ⟨ι, hι⟩, hi⟩ := h
  have hY := hS Y ⟨ι, hι⟩
  obtain ⟨y₀, hy₀⟩ := AlgUpleSanity.exists_app_eq_const_of_isComposite p hι (zeroIndex (n + 1))
    (NDelta.overProj.{u} (zeroIndex n) ≫ A) hA
  obtain ⟨y, hy⟩ := objMap_underlyingSegalCounit_surjective (n + 1) Y y₀
  refine ⟨objMap i y, hp, hg, Y, i, ι, y, hι, hY, hi, rfl, ?_⟩
  exact (congrArg (fun t => (ι.app (op (zeroIndex (n + 1)))).app (op ⦋0⦌) t) hy).trans hy₀

/-- Every object of a Morita category is equivalent to the object given by an algebra, when the
uple spaces of composite algebras are uple Segal spaces. -/
theorem exists_isAlgebraObject_isEquivalentObj {X : NUpleSimplicialSpace.{u} (n + 1)}
    (h : IsHigherMoritaCategory p X) (hS : ∀ Y, IsAlgUple p Y → IsNUpleSegal Y) (x : X.Obj) :
    ∃ (A : NDelta.{u} n ⟶ C) (x' : X.Obj), IsAlgebraObject p X A x' ∧ IsEquivalentObj X x' x := by
  obtain ⟨hp, hg, Y, i, ⟨ι, hι⟩, hi⟩ := h
  have hY := hS Y ⟨ι, hι⟩
  obtain ⟨y, hy⟩ := hi.exists_isEquivalentObj x
  have hiso := NDelta.isIso_overProj_zero.{u} n
  obtain ⟨c, hc⟩ := (homVertexEquiv _ _).surjective
    (objMap ((underlyingSegalCounit (n + 1)).app Y ≫ ι) y)
  obtain ⟨M, hM⟩ := (homVertexEquiv _ _).surjective
    (c.app (op ⦋0⦌) (stdSimplex.objEquiv.symm (𝟙 _)))
  refine ⟨inv (NDelta.overProj.{u} (zeroIndex n)) ≫ M, objMap i y,
    ⟨hp, hg, Y, i, ι, y, hι, hY, hi, rfl, ?_⟩, hy⟩
  have hM' : NDelta.overProj.{u} (zeroIndex n) ≫ inv (NDelta.overProj.{u} (zeroIndex n)) ≫ M =
      M := IsIso.hom_inv_id_assoc _ _
  have hc2 : c = SSet.const (c.app (op ⦋0⦌) (stdSimplex.objEquiv.symm (𝟙 _))) :=
    (yonedaEquiv.symm_apply_apply c).symm.trans (yonedaEquiv_symm_zero _)
  rw [← hc]
  exact congrArg (homVertexEquiv _ _)
    (hc2.trans (congrArg SSet.const (hM.symm.trans (congrArg (homVertexEquiv _ _) hM'.symm))))

/-- Where the uple spaces of composite algebras are uple Segal spaces, as good relative tensor
products make them in general, the predicate is the one without that clause: `x` is the image,
in some presentation of `X` as a Morita category, of an object over the algebra. -/
theorem isAlgebraObject_iff_exists_presentation {X : NUpleSimplicialSpace.{u} (n + 1)}
    (hS : ∀ Y, IsAlgUple p Y → IsNUpleSegal Y) {A : NDelta.{u} n ⟶ C} {x : X.Obj} :
    IsAlgebraObject p X A x ↔
      ∃ (P : MoritaPresentation p X) (y : ((underlyingSegal (n + 1)).obj P.uple).Obj),
        objMap P.toCategory y = x ∧
          objMap ((underlyingSegalCounit (n + 1)).app P.uple ≫ P.toMaps) y = algObj A :=
  ⟨fun ⟨hp, hg, Y, i, ι, y, hι, _, hi, h⟩ => ⟨⟨Y, ι, i, hp, hg, hι, hi⟩, y, h⟩,
    fun ⟨P, y, h⟩ => ⟨P.isDeltaMonoidal, P.hasGoodRelativeTensorProducts, P.uple, P.toCategory,
      P.toMaps, y, P.isAlgEmbedding, hS _ ⟨_, P.isAlgEmbedding⟩, P.isCompletion, h⟩⟩

/-- Nothing is lost by hiding the presentation.  A claim about every object given by an algebra
`A` is the claim about the image of `A` in every presentation of `X` as a Morita category,
whichever identification of `X` with the completion of the algebras one has in mind. -/
theorem forall_isAlgebraObject_iff {X : NUpleSimplicialSpace.{u} (n + 1)}
    (hS : ∀ Y, IsAlgUple p Y → IsNUpleSegal Y) {A : NDelta.{u} n ⟶ C} (Q : X.Obj → Prop) :
    (∀ x, IsAlgebraObject p X A x → Q x) ↔
      ∀ (P : MoritaPresentation p X) (y : ((underlyingSegal (n + 1)).obj P.uple).Obj),
        objMap ((underlyingSegalCounit (n + 1)).app P.uple ≫ P.toMaps) y = algObj A →
          Q (objMap P.toCategory y) := by
  simp only [isAlgebraObject_iff_exists_presentation p hS]
  exact ⟨fun h P y hy => h _ ⟨P, y, rfl, hy⟩, fun h _ ⟨P, y, hx, hy⟩ => hx ▸ h P y hy⟩

/-- In a model with several algebras, the truth values with one tensor product, the clause is
redundant outright: the objects given by an algebra are those of the presentations. -/
theorem isAlgebraObject_iff_exists_presentation_truthValues
    {X : NUpleSimplicialSpace.{u} 2}
    {A : NDelta.{u} 1 ⟶ Limits.pullback PropFam.proj.{u} (NDelta.cut.{u} 1)} {x : X.Obj} :
    IsAlgebraObject (PropFam.deltaProj.{u} 1) X A x ↔
      ∃ (P : MoritaPresentation (PropFam.deltaProj.{u} 1) X)
        (y : ((underlyingSegal 2).obj P.uple).Obj), objMap P.toCategory y = x ∧
          objMap ((underlyingSegalCounit 2).app P.uple ≫ P.toMaps) y = algObj A :=
  isAlgebraObject_iff_exists_presentation _
    fun _ hY => HigherMoritaSanity.isNUpleSegal_of_isAlgUple_truthValues hY

/-- The same for an additive commutative monoid in which a sum is zero only if its first summand
is, with any positive number of tensor products. -/
theorem isAlgebraObject_iff_exists_presentation_bar {A : Type u} [AddCommMonoid A]
    (hA : ∀ a b : A, a + b = 0 → a = 0) {X : NUpleSimplicialSpace.{u} (n + 1 + 1)}
    {B : NDelta.{u} (n + 1) ⟶ nerve (barDelta (n + 1) A).Elements} {x : X.Obj} :
    IsAlgebraObject (elementsDeltaProj (barDelta (n + 1) A)) X B x ↔
      ∃ (P : MoritaPresentation (elementsDeltaProj (barDelta (n + 1) A)) X)
        (y : ((underlyingSegal (n + 1 + 1)).obj P.uple).Obj), objMap P.toCategory y = x ∧
          objMap ((underlyingSegalCounit (n + 1 + 1)).app P.uple ≫ P.toMaps) y = algObj B :=
  isAlgebraObject_iff_exists_presentation _
    fun _ hY => HigherMoritaSanity.isNUpleSegal_of_isAlgUple_bar (n + 1) hA hY

/-- Two objects of the underlying `(n + 1)`-fold Segal space of an uple Segal space `Y` that lie
over one object of `Y` are equivalent: the natural map to `Y` is a weak homotopy equivalence on
the spaces of objects, so the two objects are joined by a path of objects. -/
theorem isEquivalentObj_of_objMap_underlyingSegalCounit_eq {Y : NUpleSimplicialSpace.{u} (n + 1)}
    (hY : IsNUpleSegal Y) {w w' : ((underlyingSegal (n + 1)).obj Y).Obj}
    (h : objMap ((underlyingSegalCounit (n + 1)).app Y) w =
      objMap ((underlyingSegalCounit (n + 1)).app Y) w') :
    IsEquivalentObj ((underlyingSegal (n + 1)).obj Y) w w' := by
  have hK : ∀ k, SSet.KanComplex (Y.obj k) := fun k => hY.kanComplex_obj 0 k.unop
  have := (isNUpleSegal_underlyingSegal (n + 1) Y hK hY).kanComplex_obj 0 (zeroIndex (n + 1))
  have hπ : SSet.π₀.mk w = SSet.π₀.mk w' :=
    (bijective_mapπ₀_of_isWeakEquivalence
      (isWeakEquivalence_underlyingSegalCounit_app_zeroIndex (n + 1) Y hK)).1
      (congrArg SSet.π₀.mk h)
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _ hπ
  exact isEquivalentObj_of_edge _ e

/-- An algebra gives its objects up to equivalence of Morita categories: a Dwyer–Kan equivalence to
another complete fold Segal space carries an object given by `A` to one given by `A`.  So the
objects given by `A` in one space differ only by the self-equivalences of that space. -/
theorem isAlgebraObject_objMap {X X' : NUpleSimplicialSpace.{u} (n + 1)}
    {A : NDelta.{u} n ⟶ C} {x : X.Obj} (h : IsAlgebraObject p X A x) (φ : X ⟶ X')
    (hX' : IsCompleteNFoldSegal X') (hφ : IsDwyerKanEquivalence φ) :
    IsAlgebraObject p X' A (objMap φ x) := by
  obtain ⟨hp, hg, Y, i, ι, y, hι, hY, hi, rfl, hy⟩ := h
  exact ⟨hp, hg, Y, i ≫ φ, ι, y, hι, hY,
    ⟨hi.1, hX', hi.2.2.comp_of_isNFoldSegal hφ hX'.1⟩, rfl, hy⟩

/-- Morita equivalent algebras give objects in one path component.  Let the algebra `A` give
the object `x` of a Morita category `X`, and let `B` be Morita equivalent to `A`: in the fold
Segal space underlying some uple space `Y` of composite algebras, an object `y` over `A` is
equivalent to an object `y'` over `B`, through an invertible bimodule, which need not come from
an isomorphism of algebras.  Then `B` gives an object of `X` in the path component of `x`. -/
theorem exists_isAlgebraObject_π₀_mk_eq {X : NUpleSimplicialSpace.{u} (n + 1)}
    {A B : NDelta.{u} n ⟶ C} {x : X.Obj} (h : IsAlgebraObject p X A x)
    {Y : NUpleSimplicialSpace.{u} (n + 1)} {ι : Y ⟶ (algAmbient n).obj C}
    (hι : IsAlgEmbedding p ι) {y y' : ((underlyingSegal (n + 1)).obj Y).Obj}
    (hy : objMap ((underlyingSegalCounit (n + 1)).app Y ≫ ι) y = algObj A)
    (hy' : objMap ((underlyingSegalCounit (n + 1)).app Y ≫ ι) y' = algObj B)
    (hyy' : IsEquivalentObj ((underlyingSegal (n + 1)).obj Y) y y') :
    ∃ x' : X.Obj, IsAlgebraObject p X B x' ∧ SSet.π₀.mk x = SSet.π₀.mk x' := by
  obtain ⟨hp, hg, Y₁, i, ι₁, y₁, hι₁, hY₁, hi, rfl, hy₁⟩ := h
  obtain ⟨e, he⟩ := AlgUpleSanity.exists_iso_comp_eq_of_isAlgEmbedding p hι hι₁
  have hnat : (underlyingSegal (n + 1)).map e.hom ≫ (underlyingSegalCounit (n + 1)).app Y₁ ≫ ι₁ =
      (underlyingSegalCounit (n + 1)).app Y ≫ ι := by
    rw [← he, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ ι₁) ((underlyingSegalCounit (n + 1)).naturality e.hom)
  have hw : objMap ((underlyingSegalCounit (n + 1)).app Y₁ ≫ ι₁)
      (objMap ((underlyingSegal (n + 1)).map e.hom) y) = algObj A :=
    (congrArg (fun t => objMap t y) hnat).trans hy
  have hw' : objMap ((underlyingSegalCounit (n + 1)).app Y₁ ≫ ι₁)
      (objMap ((underlyingSegal (n + 1)).map e.hom) y') = algObj B :=
    (congrArg (fun t => objMap t y') hnat).trans hy'
  have := (hι₁ (zeroIndex (n + 1))).1
  have hinj : Function.Injective ((ι₁.app (op (zeroIndex (n + 1)))).app (op ⦋0⦌)) :=
    (mono_iff_injective _).1 inferInstance
  have h1 : IsEquivalentObj ((underlyingSegal (n + 1)).obj Y₁) y₁
      (objMap ((underlyingSegal (n + 1)).map e.hom) y) :=
    isEquivalentObj_of_objMap_underlyingSegalCounit_eq hY₁ (hinj (hy₁.trans hw.symm))
  have hX := isEquivalentObj_iff_of_isCompleteNFoldSegal hi.2.1
  exact ⟨objMap i (objMap ((underlyingSegal (n + 1)).map e.hom) y'),
    ⟨hp, hg, Y₁, i, ι₁, _, hι₁, hY₁, hi, rfl, hw'⟩,
    ((hX _ _).1 (IsEquivalentObj.map i h1)).trans ((hX _ _).1
      (IsEquivalentObj.map i (IsEquivalentObj.map ((underlyingSegal (n + 1)).map e.hom) hyy')))⟩

/-- What the hidden presentation leaves open.  Two objects given by one algebra, in two Morita
categories, come from two equivalent objects of one uple space of composite algebras: there are
an uple space `Y` of composite algebras of `p`, completions `f` and `g` of its underlying Segal
space to the two Morita categories and two objects of that Segal space, over the same object of
`Y` and equivalent to each other, that `f` and `g` send to the two given objects.  So the
algebra determines its object up to the choice of the completion map. -/
theorem exists_completions_of_isAlgebraObject {X X' : NUpleSimplicialSpace.{u} (n + 1)}
    {A : NDelta.{u} n ⟶ C} {x : X.Obj} {x' : X'.Obj} (h : IsAlgebraObject p X A x)
    (h' : IsAlgebraObject p X' A x') :
    ∃ (Y : NUpleSimplicialSpace.{u} (n + 1)) (f : (underlyingSegal (n + 1)).obj Y ⟶ X)
      (g : (underlyingSegal (n + 1)).obj Y ⟶ X')
      (w w' : ((underlyingSegal (n + 1)).obj Y).Obj),
      IsAlgUple p Y ∧ IsCompletion f ∧ IsCompletion g ∧ objMap f w = x ∧ objMap g w' = x' ∧
        objMap ((underlyingSegalCounit (n + 1)).app Y) w =
          objMap ((underlyingSegalCounit (n + 1)).app Y) w' ∧
        IsEquivalentObj ((underlyingSegal (n + 1)).obj Y) w w' := by
  obtain ⟨-, -, Y, i, ι, y, hι, hY, hi, hx, hy⟩ := h
  obtain ⟨-, -, Y', i', ι', y', hι', -, hi', hx', hy'⟩ := h'
  obtain ⟨e, he⟩ := AlgUpleSanity.exists_iso_comp_eq_of_isAlgEmbedding p hι hι'
  have he' : e.inv ≫ ι = ι' := by rw [← he, Iso.inv_hom_id_assoc]
  have hw : objMap ((underlyingSegalCounit (n + 1)).app Y) y =
      objMap ((underlyingSegalCounit (n + 1)).app Y)
        (objMap ((underlyingSegal (n + 1)).map e.inv) y') := by
    have := (hι (zeroIndex (n + 1))).1
    have hinj : Function.Injective ((ι.app (op (zeroIndex (n + 1)))).app (op ⦋0⦌)) :=
      (mono_iff_injective _).1 inferInstance
    apply hinj
    have h2 : (underlyingSegal (n + 1)).map e.inv ≫ (underlyingSegalCounit (n + 1)).app Y ≫ ι =
        (underlyingSegalCounit (n + 1)).app Y' ≫ ι' := by
      rw [← he', ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ ι) ((underlyingSegalCounit (n + 1)).naturality e.inv)
    exact hy.trans (hy'.symm.trans (congrArg (fun t => objMap t y') h2).symm)
  refine ⟨Y, i, (underlyingSegal (n + 1)).map e.hom ≫ i', y,
    objMap ((underlyingSegal (n + 1)).map e.inv) y', ⟨ι, hι⟩, hi, hi'.isIso_comp _ hi.1, hx,
    ?_, hw, isEquivalentObj_of_objMap_underlyingSegalCounit_eq hY hw⟩
  have h1 : (underlyingSegal (n + 1)).map e.inv ≫ (underlyingSegal (n + 1)).map e.hom ≫ i' =
      i' := by
    rw [← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.id_comp]
  exact (congrArg (fun t => objMap t y') h1).trans hx'

/-- The pair of a Morita category and its object given by an algebra is unique up to equivalence:
for two such pairs there are Dwyer–Kan equivalences from a third space to the two Morita categories
that send one object of it to the two objects, up to equivalence. -/
theorem exists_isDwyerKanEquivalence_of_isAlgebraObject {X X' : NUpleSimplicialSpace.{u} (n + 1)}
    {A : NDelta.{u} n ⟶ C} {x : X.Obj} {x' : X'.Obj} (h : IsAlgebraObject p X A x)
    (h' : IsAlgebraObject p X' A x') :
    ∃ (W : NUpleSimplicialSpace.{u} (n + 1)) (f : W ⟶ X) (g : W ⟶ X') (w : W.Obj),
      IsDwyerKanEquivalence f ∧ IsDwyerKanEquivalence g ∧
        IsEquivalentObj X (objMap f w) x ∧ IsEquivalentObj X' (objMap g w) x' := by
  obtain ⟨Y, f, g, w, w', -, hf, hg, rfl, rfl, -, hw⟩ :=
    exists_completions_of_isAlgebraObject p h h'
  have hX := isEquivalentObj_iff_of_isCompleteNFoldSegal hf.2.1
  exact ⟨_, f, g, w, hf.2.2, hg.2.2, (hX _ _).2 rfl, IsEquivalentObj.map g hw⟩

/-- With the completion fixed the object is determined.  If `A` gives the object `x` of `X`,
then some completion map `i` to `X`, from the Segal space underlying a space `Y` of composite
algebras, sends every object over `A` to an object equivalent to `x`: only the identification of
`X` with the completion of the algebras is left open. -/
theorem exists_completion_forall_isEquivalentObj {X : NUpleSimplicialSpace.{u} (n + 1)}
    {A : NDelta.{u} n ⟶ C} {x : X.Obj} (h : IsAlgebraObject p X A x) :
    ∃ (Y : NUpleSimplicialSpace.{u} (n + 1)) (ι : Y ⟶ (algAmbient n).obj C)
      (i : (underlyingSegal (n + 1)).obj Y ⟶ X),
      IsAlgEmbedding p ι ∧ IsCompletion i ∧
        ∀ y : ((underlyingSegal (n + 1)).obj Y).Obj,
          objMap ((underlyingSegalCounit (n + 1)).app Y ≫ ι) y = algObj A →
            IsEquivalentObj X (objMap i y) x := by
  obtain ⟨-, -, Y, i, ι, y₀, hι, hY, hi, rfl, hy₀⟩ := h
  refine ⟨Y, ι, i, hι, hi, fun y hy => ?_⟩
  have := (hι (zeroIndex (n + 1))).1
  have hinj : Function.Injective ((ι.app (op (zeroIndex (n + 1)))).app (op ⦋0⦌)) :=
    (mono_iff_injective _).1 inferInstance
  exact IsEquivalentObj.map i
    (isEquivalentObj_of_objMap_underlyingSegalCounit_eq hY (hinj (hy.trans hy₀.symm)))

/-- With the presentation given, an algebra has one object.  Let `P` present `X` as a Morita
category by an uple Segal space of composite algebras, and let the algebra `A` be composite as
an algebra of the shape `([0], …, [0])`.  Then `A` gives an object of `X` to which the completion
map of `P` sends every object over `A`, up to equivalence. -/
theorem exists_isAlgebraObject_forall_isEquivalentObj {X : NUpleSimplicialSpace.{u} (n + 1)}
    (P : MoritaPresentation p X) (hP : IsNUpleSegal P.uple) {A : NDelta.{u} n ⟶ C}
    (hA : DeltaAlg.IsComposite p (zeroIndex n) (NDelta.overProj.{u} (zeroIndex n) ≫ A)) :
    ∃ x : X.Obj, IsAlgebraObject p X A x ∧
      ∀ y : ((underlyingSegal (n + 1)).obj P.uple).Obj,
        objMap ((underlyingSegalCounit (n + 1)).app P.uple ≫ P.toMaps) y = algObj A →
          IsEquivalentObj X (objMap P.toCategory y) x := by
  obtain ⟨y₀, hy₀⟩ := AlgUpleSanity.exists_app_eq_const_of_isComposite p P.isAlgEmbedding
    (zeroIndex (n + 1)) (NDelta.overProj.{u} (zeroIndex n) ≫ A) hA
  obtain ⟨y₁, hy₁⟩ := objMap_underlyingSegalCounit_surjective (n + 1) P.uple y₀
  have hy : objMap ((underlyingSegalCounit (n + 1)).app P.uple ≫ P.toMaps) y₁ = algObj A :=
    (congrArg (fun t => (P.toMaps.app (op (zeroIndex (n + 1)))).app (op ⦋0⦌) t) hy₁).trans hy₀
  have := (P.isAlgEmbedding (zeroIndex (n + 1))).1
  have hinj : Function.Injective ((P.toMaps.app (op (zeroIndex (n + 1)))).app (op ⦋0⦌)) :=
    (mono_iff_injective _).1 inferInstance
  exact ⟨objMap P.toCategory y₁, ⟨P.isDeltaMonoidal, P.hasGoodRelativeTensorProducts, P.uple,
    P.toCategory, P.toMaps, y₁, P.isAlgEmbedding, hP, P.isCompletion, rfl, hy⟩,
    fun y hy' => IsEquivalentObj.map P.toCategory
      (isEquivalentObj_of_objMap_underlyingSegalCounit_eq hP (hinj (hy'.trans hy.symm)))⟩

/-- The hidden presentation is harmless for the properties of objects that a statement about
a Morita category can use.  Let `P` be a property of objects of `(n + 1)`-uple simplicial
spaces that completion maps preserve and reflect and that equivalent objects of an
`(n + 1)`-fold Segal space share.  Then the objects given by one algebra in two Morita
categories, through any two presentations, both have `P` or both lack it. -/
theorem iff_of_isAlgebraObject {X X' : NUpleSimplicialSpace.{u} (n + 1)}
    (P : ∀ Z : NUpleSimplicialSpace.{u} (n + 1), Z.Obj → Prop)
    (hP : ∀ {Z Z' : NUpleSimplicialSpace.{u} (n + 1)} (φ : Z ⟶ Z'), IsCompletion φ →
      ∀ z : Z.Obj, P Z z ↔ P Z' (objMap φ z))
    (hP' : ∀ Z : NUpleSimplicialSpace.{u} (n + 1), IsNFoldSegal Z →
      ∀ z z' : Z.Obj, IsEquivalentObj Z z z' → (P Z z ↔ P Z z'))
    {A : NDelta.{u} n ⟶ C} {x : X.Obj} {x' : X'.Obj} (h : IsAlgebraObject p X A x)
    (h' : IsAlgebraObject p X' A x') : P X x ↔ P X' x' := by
  obtain ⟨Y, f, g, w, w', -, hf, hg, rfl, rfl, -, hw⟩ :=
    exists_completions_of_isAlgebraObject p h h'
  exact ((hP f hf w).symm.trans (hP' _ hf.1 w w' hw)).trans (hP g hg w')

/-! ### The trivial model: the identity of the base -/

/-- For the identity of the base, a map from the base gives an object of a Morita category
only if it is the identity: the identity is the only algebra. -/
theorem eq_id_of_isAlgebraObject_id {X : NUpleSimplicialSpace.{u} (n + 1)}
    {A : NDelta.{u} n ⟶ NDelta.{u} n} {x : X.Obj}
    (h : IsAlgebraObject (𝟙 (NDelta.{u} n)) X A x) : A = 𝟙 _ :=
  (isDeltaAlg_id_iff _ _).1 (isDeltaAlg_of_isAlgebraObject _ h)

/-- A real example: for the identity of the base, the identity gives the object of the
Morita category that is a point. -/
theorem isAlgebraObject_id_const_point :
    IsAlgebraObject (𝟙 (NDelta.{u} n)) (NUpleSimplicialSpace.const (n + 1) (Δ[0] : SSet.{u}))
      (𝟙 _) (stdSimplex.obj₀Equiv.symm 0) := by
  obtain ⟨x, hx⟩ :=
    exists_isAlgebraObject _ HigherMoritaSanity.isHigherMoritaCategory_id_const_point
    (fun _ hY => IsNUpleSegal.of_iso
      (Classical.choice (AlgUpleSanity.isAlgUple_nonempty_iso _ isAlgUple_id_const_point hY))
      fun _ _ => (isSegalSpace_const_iff _).2 kanComplex_stdSimplex_zero)
    (𝟙 (NDelta.{u} n)) (by rw [Category.comp_id]; exact isComposite_id_overProj _)
  have hx0 : x = stdSimplex.obj₀Equiv.symm 0 :=
    stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
  rwa [hx0] at hx

/-- A failing example: for the identity of the base with at least one tensor product, the
constant map at the corolla gives no object of any space: it is not a section of the identity. -/
theorem not_isAlgebraObject_id_const_corolla {X : NUpleSimplicialSpace.{u} (n + 2)}
    {x : X.Obj} :
    ¬ IsAlgebraObject (𝟙 (NDelta.{u} (n + 1))) X (SSet.const (NDelta.corolla (n + 1))) x := by
  intro h
  have h1 := congrArg (fun φ : NDelta.{u} (n + 1) ⟶ NDelta.{u} (n + 1) =>
    φ.app (op ⦋0⦌) (NDelta.pt (zeroIndex (n + 1)))) (eq_id_of_isAlgebraObject_id h)
  simp only [const_app_vertex] at h1
  have h2 : DeltaN.corolla.{u} (n + 1) = DeltaN.of (zeroIndex (n + 1)) :=
    Opposite.op_injective (nerveEquiv.symm.injective h1)
  have h3 : (⦋1⦌ : SimplexCategory) = ⦋0⦌ := congrFun (congrArg ULift.down h2) 0
  exact absurd (congrArg SimplexCategory.len h3) (by simp)

/-! ### The truth values with `n` compatible tensor products -/

/-- A model with tensor products and several algebras: the truth values with `n` compatible
tensor products, all of them disjunction.  In every Morita category of them the maps from the
base that give an object are exactly the truth values, as constant sections: every truth
value is an algebra with `n` compatible multiplications, and nothing else is.  Objects given by
algebras are spoken of when the uple space of composite algebras is an uple Segal space. -/
theorem exists_isAlgebraObject_truthValues_iff {X : NUpleSimplicialSpace.{u} (n + 1)}
    (h : IsHigherMoritaCategory (PropFam.deltaProj.{u} n) X)
    (hS : ∀ Y, IsAlgUple (PropFam.deltaProj.{u} n) Y → IsNUpleSegal Y)
    (A : NDelta.{u} n ⟶ Limits.pullback PropFam.proj.{u} (NDelta.cut.{u} n)) :
    (∃ x : X.Obj, IsAlgebraObject (PropFam.deltaProj.{u} n) X A x) ↔
      ∃ P : Prop, A = PropFam.constAlg (PropFam.isPullback_deltaProj n) P := by
  constructor
  · rintro ⟨x, hx⟩
    exact (PropFam.isDeltaAlg_id_iff (PropFam.isPullback_deltaProj n) A).1
      (isDeltaAlg_of_isAlgebraObject _ hx)
  · rintro ⟨P, rfl⟩
    exact exists_isAlgebraObject _ h hS _
      (PropFam.isComposite_overProj_comp_constAlg (PropFam.isPullback_deltaProj n) _ P)

/-- In every Morita category of the truth values with one tensor product, disjunction, each
truth value `P`, as a constant section, gives an object `a P`, and the objects given by two
truth values are equivalent only if the truth values are equal: `false` and `true` are not
Morita equivalent. -/
theorem exists_isAlgebraObject_isEquivalentObj_iff_truthValues
    {X : NUpleSimplicialSpace.{u} 2} (h : IsHigherMoritaCategory (PropFam.deltaProj.{u} 1) X) :
    ∃ a : Prop → X.Obj,
      (∀ P : Prop, IsAlgebraObject (PropFam.deltaProj.{u} 1) X
        (PropFam.constAlg (PropFam.isPullback_deltaProj 1) P) (a P)) ∧
        ∀ P Q : Prop, IsEquivalentObj X (a P) (a Q) ↔ (P ↔ Q) := by
  have sq := PropFam.isPullback_deltaProj.{u} 1
  obtain ⟨hp, hg, Y, i, ⟨ι, hι⟩, hi⟩ := h
  have hY := HigherMoritaSanity.isNUpleSegal_of_isAlgUple_truthValues ⟨ι, hι⟩
  obtain ⟨e⟩ : Nonempty (Y ≅ PropFam.chainType.{u} 1 ⋙ discrete) :=
    AlgUpleSanity.isAlgUple_nonempty_iso _ ⟨ι, hι⟩ (isAlgUple_chainSpace sq)
  have hW : IsCompleteNFoldSegal ((underlyingSegal 2).obj Y) :=
    PropFam.isCompleteNFoldSegal_underlyingSegal_chainSpace_one.of_iso
      ((underlyingSegal 2).mapIso e.symm)
  have hy := fun P : Prop => AlgUpleSanity.exists_app_eq_const_of_isComposite _ hι (zeroIndex 2)
    (NDelta.overProj.{u} (zeroIndex 1) ≫ PropFam.constAlg sq P)
    (PropFam.isComposite_overProj_comp_constAlg sq _ P)
  choose y hy using hy
  choose w hw using fun P : Prop => objMap_underlyingSegalCounit_surjective 2 Y (y P)
  refine ⟨fun P => objMap i (w P), fun P => ⟨hp, hg, Y, i, ι, w P, hι, hY, hi, rfl,
    (congrArg (fun t => (ι.app (op (zeroIndex 2))).app (op ⦋0⦌) t) (hw P)).trans (hy P)⟩,
    fun P Q => ?_⟩
  have h1 : IsEquivalentObj X (objMap i (w P)) (objMap i (w Q)) ↔
      IsEquivalentObj ((underlyingSegal 2).obj Y) (w P) (w Q) :=
    ⟨hi.2.2.isEquivalentObj_of_map hW hi.2.1, IsEquivalentObj.map i⟩
  rw [h1, HigherMoritaSanity.isEquivalentObj_underlyingSegal_iff_of_isAlgUple_truthValues ⟨ι, hι⟩,
    hw, hw]
  refine ⟨fun h => ?_, fun h => by rw [propext h]⟩
  have h2 : algObj (PropFam.constAlg sq P) = algObj (PropFam.constAlg sq Q) :=
    (hy P).symm.trans ((congrArg (fun t => (ι.app (op (zeroIndex 2))).app (op ⦋0⦌) t) h).trans
      (hy Q))
  exact iff_of_eq (PropFam.constAlg_injective sq (algObj_injective h2))

/-- The truth values with one tensor product, disjunction, have a Morita category in which the
truth values give objects, and the objects given by `false` and by `true` are not
equivalent. -/
theorem exists_isAlgebraObject_truthValues_one :
    ∃ (X : NUpleSimplicialSpace.{u} 2) (a : Prop → X.Obj),
      (∀ P : Prop, IsAlgebraObject (PropFam.deltaProj.{u} 1) X
        (PropFam.constAlg (PropFam.isPullback_deltaProj 1) P) (a P)) ∧
        ∀ P Q : Prop, IsEquivalentObj X (a P) (a Q) ↔ (P ↔ Q) := by
  obtain ⟨Y, -, hY⟩ := HigherMoritaSanity.exists_isHigherMoritaCategory_truthValues.{u}
  exact ⟨_, exists_isAlgebraObject_isEquivalentObj_iff_truthValues hY⟩

/-- The morphisms of the Morita category are bimodules, not maps of algebras.  In every Morita
category of the truth values with one tensor product, disjunction, `false` and `true` give
objects with arrows in both directions: `true` is a bimodule over `false` and `true` on either
side, although a map of algebras, an implication, goes only from `false` to `true`.  So the
arrow found here goes from `true` to `false` if `b` is `true`, and from `false` to `true` if
`b` is `false`. -/
theorem exists_arrows_isAlgebraObject_truthValues {X : NUpleSimplicialSpace.{0} 2}
    (h : IsHigherMoritaCategory (PropFam.deltaProj.{0} 1) X) (b : Bool) :
    ∃ x y : X.Obj,
      IsAlgebraObject (PropFam.deltaProj.{0} 1) X
          (PropFam.constAlg (PropFam.isPullback_deltaProj 1) (b = true)) x ∧
        IsAlgebraObject (PropFam.deltaProj.{0} 1) X
          (PropFam.constAlg (PropFam.isPullback_deltaProj 1) (b = false)) y ∧
        Nonempty (X.homSpace x y).Obj := by
  have sq := PropFam.isPullback_deltaProj.{0} 1
  obtain ⟨hp, hg, Y, i, ⟨ι, hι⟩, hi⟩ := h
  have hY := HigherMoritaSanity.isNUpleSegal_of_isAlgUple_truthValues ⟨ι, hι⟩
  let K₁ : Fin 2 → SimplexCategory := (consFunctor 1).obj (⦋1⦌, zeroIndex 1)
  let f : Fin 2 → (zeroIndex 2 ⟶ K₁) := fun v i => match i with
    | (0 : Fin 2) => SimplexCategory.const ⦋0⦌ ⦋1⦌ v
    | (1 : Fin 2) => SimplexCategory.const ⦋0⦌ ⦋0⦌ 0
  -- the bimodule `true`: a box of `[1]` holds when it meets the end with the value `true`
  let R : (DeltaN.corolla.{0} 1 ⟶ DeltaN.of ((initFunctor 1).obj K₁)) → Prop := fun ξ =>
    if b then ((ξ 0).toOrderHom (0 : Fin 2) : ℕ) = 0 else ((ξ 0).toOrderHom (1 : Fin 2) : ℕ) ≠ 0
  have hR : ∀ ξ ξ', DeltaN.BoxLE ξ ξ' → R ξ → R ξ' := fun ξ ξ' hle hr => by
    have h0 := Fin.le_def.1 (hle 0).1
    have h1 := Fin.le_def.1 (hle 0).2
    cases b <;> simp only [R, Bool.false_eq_true, ↓reduceIte] at hr ⊢ <;> omega
  have hc : DeltaAlg.IsComposite (PropFam.deltaProj.{0} 1) _
      (PropFam.boxAlg sq ((initFunctor 1).obj K₁) R hR) := by
    refine (PropFam.isComposite_boxAlg_iff sq hR).2 fun ξ hr => ?_
    let a := DeltaN.ActCell.padded ξ
    cases b
    · refine ⟨a, fun _ => ⟨_, Nat.lt_succ_self _⟩, ?_⟩
      simp only [R, Bool.false_eq_true, ↓reduceIte] at hr ⊢
      exact fun e => hr ((congrArg Fin.val (DeltaN.ActCell.cell_last a 0)).symm.trans e)
    · refine ⟨a, fun _ => ⟨0, Nat.succ_pos _⟩, ?_⟩
      simp only [R, ↓reduceIte] at hr ⊢
      exact (congrArg Fin.val (DeltaN.ActCell.cell_zero a 0)).trans hr
  obtain ⟨c, hc'⟩ := AlgUpleSanity.exists_app_eq_const_of_isComposite _ hι K₁ _ hc
  have hend : ∀ v : Fin 2, (ι.app (op (zeroIndex 2))).app _ ((Y.map (f v).op).app _ c) =
      algObj (PropFam.constAlg sq (if b then v = 0 else v = 1)) := fun v => by
    refine (AlgUpleSanity.app_map_eq_homVertexEquiv _ hι (f v) c _ hc').1.trans
      (congrArg (homVertexEquiv _ _) ?_)
    refine (congrArg (SSet.stdSimplex.{0}.map (f v (Fin.last 1)) ≫ ·) (const_comp _ _)).trans
      ((comp_const _ _).trans (congrArg SSet.const ((pre_app_homVertexEquiv _ _ _).trans
        (congrArg (homVertexEquiv _ _)
          (Eq.trans ?_ (PropFam.overProj_comp_constAlg sq _ _).symm)))))
    refine (PropFam.nerveMap_over_map_comp_boxAlg sq
      ((DeltaN.lift 1).map ((initFunctor 1).map (f v))) R hR).trans ?_
    congr 1
    funext ξ
    have hv : ∀ j : Fin 2,
        (((ξ ≫ (DeltaN.lift 1).map ((initFunctor 1).map (f v))) 0).toOrderHom j : ℕ) = v :=
      fun _ => rfl
    refine propext ?_
    cases b
    · change (_ : ℕ) ≠ 0 ↔ _
      refine (Iff.of_eq (congrArg (· ≠ 0) (hv 1))).trans ?_
      fin_cases v <;> simp
    · change (_ : ℕ) = 0 ↔ _
      refine (Iff.of_eq (congrArg (· = 0) (hv 0))).trans ?_
      fin_cases v <;> simp
  obtain ⟨w, w', hw, hw', ⟨e⟩⟩ := exists_arrow_underlyingSegal_two c (f 0) (f 1) rfl rfl
  have key : ∀ (v : Fin 2) (u : ((underlyingSegal 2).obj Y).Obj),
      objMap ((underlyingSegalCounit 2).app Y) u = (Y.map (f v).op).app _ c →
      IsAlgebraObject (PropFam.deltaProj.{0} 1) X
        (PropFam.constAlg sq (if b then v = 0 else v = 1)) (objMap i u) := fun v u hu =>
    ⟨hp, hg, Y, i, ι, u, hι, hY, hi, rfl,
      (congrArg (fun t => (ι.app (op (zeroIndex 2))).app (op ⦋0⦌) t) hu).trans (hend v)⟩
  refine ⟨_, _, ?_, ?_, ⟨objMap (homSpaceMap i w w') e⟩⟩
  · have h := key 0 w hw
    cases b <;> simpa using h
  · have h := key 1 w' hw'
    cases b <;> simpa using h

/-! ### Morita equivalent algebras that are not isomorphic: the bicyclic monoid -/

section Bicyclic

open InfinityCat.MonoidBar

/-- The bicyclic monoid with its order, as a monoidal infinity-category: one map `a ⟶ b` when
`a ≤ b`, the product as tensor product. -/
abbrev bicyclicProj : nerve (OrderedElements (orderedBarFunctor Bicyclic.{u})) ⟶ NDelta.{u} 1 :=
  orderedBarProj Bicyclic.{u}

/-- The section given by the algebra `(i, i)` of the bicyclic monoid. -/
abbrev bicyclicSection (i : ℕ) :
    (DeltaN.{u} 1)ᵒᵖ ⥤ OrderedElements (orderedBarFunctor Bicyclic.{u}) :=
  algSection Bicyclic.{u} ⟨i, i⟩ (Bicyclic.one_le_mk i) (Bicyclic.mk_mul_self i)

/-- Different algebras `(i, i)` of the bicyclic monoid are not isomorphic: there are no maps of
algebras in both directions. -/
theorem isEmpty_bicyclicSection_iso {i j : ℕ} (h : i ≠ j) :
    IsEmpty (bicyclicSection.{u} i ≅ bicyclicSection j) := by
  refine ⟨fun e => h ?_⟩
  let e' := (OrderedElements.π (orderedBarFunctor Bicyclic.{u})).mapIso
    (e.app (op (DeltaN.corolla.{u} 1)))
  have key : ∀ (f : op (DeltaN.corolla.{u} 1) ⟶ op (DeltaN.corolla.{u} 1)) (a b : Bicyclic.{u}),
      IsIso f → (orderedBarFunctor Bicyclic.{u}).map f (fun _ => a) ≤ (fun _ => b) → a ≤ b := by
    intro f a b hf hle
    have hf1 : f.unop = 𝟙 (DeltaN.corolla.{u} 1) := funext fun k => by
      have : IsIso (f.unop k) := ⟨(inv f).unop k,
        congrFun (congrArg Quiver.Hom.unop (IsIso.inv_hom_id f)) k,
        congrFun (congrArg Quiver.Hom.unop (IsIso.hom_inv_id f)) k⟩
      exact SimplexCategory.eq_id_of_isIso (f.unop k)
    obtain rfl : f = 𝟙 _ := Quiver.Hom.unop_inj hf1
    rw [CategoryTheory.Functor.map_id] at hle
    exact hle (0 : Fin 1)
  have h1 := Bicyclic.le_iff.1 (key e'.hom ⟨i, i⟩ ⟨j, j⟩
    ⟨e'.inv, e'.hom_inv_id, e'.inv_hom_id⟩ (e.app (op (DeltaN.corolla.{u} 1))).hom.2)
  have h2 := Bicyclic.le_iff.1 (key e'.inv ⟨j, j⟩ ⟨i, i⟩
    ⟨e'.hom, e'.inv_hom_id, e'.hom_inv_id⟩ (e.app (op (DeltaN.corolla.{u} 1))).inv.2)
  simp only at h1 h2
  omega

/-- In the uple space of composite algebras of the bicyclic monoid the algebra `(i, i)` is the
constant chain, and any two of these objects are equivalent in the underlying fold Segal space:
the bimodules `(i, 0)` and `(0, i)` are inverse to each other up to equality. -/
theorem exists_objects_bicyclic :
    ∃ y : ℕ → ((underlyingSegal 2).obj (bimoduleChainSet Bicyclic.{u} ⋙ discrete)).Obj,
      (∀ i, objMap ((underlyingSegalCounit 2).app _ ≫ bimoduleEmbedding Bicyclic.{u}) (y i) =
        algObj (nerveMap (bicyclicSection i))) ∧
      ∀ i j, IsEquivalentObj ((underlyingSegal 2).obj (bimoduleChainSet Bicyclic.{u} ⋙ discrete))
        (y i) (y j) := by
  choose y hy using fun i : ℕ => objMap_underlyingSegalCounit_surjective 2
    (bimoduleChainSet Bicyclic.{u} ⋙ discrete)
    (show (bimoduleChainSet Bicyclic.{u}).obj (op (zeroIndex 2)) from OrderHom.const _
      (BimoduleChain.const ⟨i, i⟩ (Bicyclic.one_le_mk i) (Bicyclic.mk_mul_self i) _))
  refine ⟨y, fun i => (congrArg (objMap (bimoduleEmbedding Bicyclic.{u})) (hy i)).trans
    (objMap_bimoduleEmbedding_const _ _ _), fun i j => ?_⟩
  have hc := Bicyclic.isCompletion_toDelooping.{u}
  refine hc.2.2.isEquivalentObj_of_map_of_isNFoldSegal hc.1 hc.2.1.1 ?_
  rw [show objMap Bicyclic.toDelooping.{u} (y i) = objMap Bicyclic.toDelooping (y j) from
    (monoidNerveSet_subsingleton Bicyclic.{u} (zeroIndex 2) rfl).elim _ _]
  exact IsEquivalentObj.refl _ _

/-- Morita equivalent algebras that are not isomorphic give one object.  The bicyclic monoid
has a Morita category, the delooping of the monoid, with one object, given by each of its
algebras `(i, i)`, of which no two are isomorphic.  With maps of algebras as morphisms they
would be different objects. -/
theorem exists_isAlgebraObject_bicyclic :
    ∃ (X : NUpleSimplicialSpace.{u} 2) (x : X.Obj),
      (∀ i, IsAlgebraObject bicyclicProj.{u} X (nerveMap (bicyclicSection i)) x) ∧
      (∀ x' : X.Obj, x' = x) ∧
      ∀ i j, i ≠ j → IsEmpty (bicyclicSection.{u} i ≅ bicyclicSection j) := by
  obtain ⟨y, hy, -⟩ := exists_objects_bicyclic.{u}
  have := monoidNerveSet_subsingleton Bicyclic.{u} (zeroIndex 2) rfl
  refine ⟨_, objMap Bicyclic.toDelooping (y 0), fun i => ⟨isDeltaMonoidal_orderedBarProj _,
    fun k D r hr => ?_, _, Bicyclic.toDelooping, bimoduleEmbedding _, y i,
    isAlgEmbedding_bimoduleEmbedding _, isNUpleSegal_bimoduleChainSet_comp_discrete _,
    Bicyclic.isCompletion_toDelooping, this.elim _ _, hy i⟩, fun _ => this.elim _ _,
    fun _ _ h => isEmpty_bicyclicSection_iso h⟩
  obtain ⟨t, sq⟩ := hr.2
  exact hasGoodRelativeTensorProducts_of_isPullback_orderedBarProj sq
    (DeltaMonoidalSanity.isDeltaMonoidal_of_isUnderlyingMonoidal hr)

/-- In every Morita category of the bicyclic monoid, when `(i, i)` gives an object, `(j, j)`
gives one in its path component. -/
theorem exists_isAlgebraObject_bicyclic_π₀_mk_eq {X : NUpleSimplicialSpace.{u} 2} {x : X.Obj}
    {i : ℕ} (h : IsAlgebraObject bicyclicProj.{u} X (nerveMap (bicyclicSection i)) x) (j : ℕ) :
    ∃ x' : X.Obj, IsAlgebraObject bicyclicProj.{u} X (nerveMap (bicyclicSection j)) x' ∧
      SSet.π₀.mk x = SSet.π₀.mk x' := by
  obtain ⟨y, hy, he⟩ := exists_objects_bicyclic.{u}
  exact exists_isAlgebraObject_π₀_mk_eq bicyclicProj h
    (isAlgEmbedding_bimoduleEmbedding Bicyclic.{u}) (hy i) (hy j) (he i j)

end Bicyclic

/-! ### A model with several objects: a partial order and no tensor products -/

section PartialOrder

variable {P : Type u} [PartialOrder P] (p : nerve P ⟶ NDelta.{u} 0)

/-- With no tensor products (`n = 0`) the base is a point, and a map `A` from the base to the
nerve of a partial order `P` is an element of `P`, its value; every such map is an algebra.
An object `x` of an uple space `X` is the object given by `A`, in a Morita category of the
nerve of `P`, exactly when some completion map from the nerve of `P` with discrete levels to
`X` sends the value of `A` to `x`. -/
theorem isAlgebraObject_nerve_partialOrder_iff (A : NDelta.{u} 0 ⟶ nerve P)
    (X : NUpleSimplicialSpace.{u} (0 + 1)) (x : X.Obj) :
    IsAlgebraObject p X A x ↔ ∃ i : discreteSpace.obj (nerve P) ⟶ X,
      IsCompletion i ∧ objMap i (A.app (op ⦋0⦌) (NDelta.pt (zeroIndex 0))) = x := by
  constructor
  · rintro ⟨-, -, Y, i, ι, y, hι, -, hi, hx, hy⟩
    obtain ⟨e, he⟩ := AlgUpleSanity.exists_iso_comp_eq_of_isAlgEmbedding p
      (isAlgEmbedding_algChainMap p) hι
    refine ⟨e.hom ≫ i, IsCompletion.isIso_comp e.hom (isNFoldSegal_discreteSpace_nerve P) hi,
      ?_⟩
    have := (hι (zeroIndex (0 + 1))).1
    have hinj : Function.Injective ((ι.app (op (zeroIndex (0 + 1)))).app (op ⦋0⦌)) :=
      (mono_iff_injective _).1 inferInstance
    have hy' : objMap e.hom (A.app (op ⦋0⦌) (NDelta.pt (zeroIndex 0))) = y := by
      apply hinj
      have h1 : objMap (e.hom ≫ ι) (A.app (op ⦋0⦌) (NDelta.pt (zeroIndex 0))) = algObj A := by
        rw [he]
        exact objMap_algChainMap (nerve P) A
      exact h1.trans hy.symm
    exact (congrArg (objMap i) hy').trans hx
  · rintro ⟨i, hi, hx⟩
    exact ⟨isDeltaMonoidal_zero_nerve p, fun k => k.elim0, discreteSpace.obj (nerve P), i,
      algChainMap (nerve P), A.app (op ⦋0⦌) (NDelta.pt (zeroIndex 0)),
      isAlgEmbedding_algChainMap p, (isNFoldSegal_discreteSpace_nerve P).1, hi, hx,
      objMap_algChainMap (nerve P) A⟩

/-- A real example with several objects: with no tensor products, in the nerve of a partial
order with discrete levels, which is a Morita category of the nerve, every element `a` is the
object given by the algebra with value `a`. -/
theorem isAlgebraObject_nerve_partialOrder (a : P) :
    IsAlgebraObject p (discreteSpace.obj (nerve P)) (SSet.const (nerveEquiv.symm a))
      (nerveEquiv.symm a) :=
  (isAlgebraObject_nerve_partialOrder_iff p _ _ _).2 ⟨𝟙 _, (isCompletion_id_iff _).2
    ((isCompleteNFoldSegal_ofSimplicial_iff (nerve P ⋙ discrete)).2
      (isCompleteSegalSpace_nerve_partialOrder P)), const_app_pt_zero (C := nerve P) _⟩

/-- A completion map from the nerve of a partial order to the nerve of a partial order, both
with discrete levels, reflects the order on objects: if the image of `a` is at most the image
of `b`, then `a ≤ b`. -/
theorem le_of_objMap_le_of_isCompletion {Q : Type u} [PartialOrder Q]
    {i : discreteSpace.obj (nerve P) ⟶ discreteSpace.obj (nerve Q)} (hi : IsCompletion i)
    (a b : P)
    (h : nerveEquiv (objMap i (nerveEquiv.symm a)) ≤ nerveEquiv (objMap i (nerveEquiv.symm b))) :
    a ≤ b := by
  have e' := nerve.edgeMk (homOfLE h)
  have e : (nerve Q).Edge (objMap i (nerveEquiv.symm a)) (objMap i (nerveEquiv.symm b)) :=
    SSet.Edge.mk e'.edge (e'.src_eq.trans (nerveEquiv.symm_apply_apply _))
      (e'.tgt_eq.trans (nerveEquiv.symm_apply_apply _))
  obtain ⟨f'⟩ := (hi.2.2.2 (nerveEquiv.symm a) (nerveEquiv.symm b)).nonempty_obj
    ⟨(discreteSpace.homObjEquiv _ _ _).symm e⟩
  obtain ⟨f, -⟩ := nerve.edgeMk_surjective (discreteSpace.homObjEquiv _ _ _ f')
  exact leOfHom f

end PartialOrder

/-- The interval with no tensor products, the nerve of `Fin 2`: in the nerve with discrete
levels an object is the object given by a map `A` from the base exactly when it is the value
of `A`.  The interval has no symmetry, so here the hidden presentation leaves no choice: the
algebra determines its object. -/
theorem isAlgebraObject_nerve_fin_two_iff (p : nerve (Fin 2) ⟶ NDelta.{0} 0)
    (A : NDelta.{0} 0 ⟶ nerve (Fin 2)) (x : (discreteSpace.obj (nerve (Fin 2))).Obj) :
    IsAlgebraObject p (discreteSpace.obj (nerve (Fin 2))) A x ↔
      A.app (op ⦋0⦌) (NDelta.pt (zeroIndex 0)) = x := by
  rw [isAlgebraObject_nerve_partialOrder_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have key : ∀ φ : Fin 2 → Fin 2, (∀ a b, φ a ≤ φ b → a ≤ b) → ∀ a, φ a = a := by decide
    have h := key (fun a => nerveEquiv (objMap i (nerveEquiv.symm a)))
      (fun a b => le_of_objMap_le_of_isCompletion hi a b)
      (nerveEquiv (A.app (op ⦋0⦌) (NDelta.pt (zeroIndex 0))))
    exact ((congrArg (objMap i) (nerveEquiv.symm_apply_apply _)).symm.trans
      (nerveEquiv.injective h)).symm
  · rintro rfl
    exact ⟨𝟙 _, (isCompletion_id_iff _).2
      ((isCompleteNFoldSegal_ofSimplicial_iff (nerve (Fin 2) ⋙ discrete)).2
        (isCompleteSegalSpace_nerve_partialOrder (Fin 2))), rfl⟩

/-- A failing example: in the interval with no tensor products, the object `1` is not the
object given by the algebra with value `0`. -/
theorem not_isAlgebraObject_nerve_fin_two (p : nerve (Fin 2) ⟶ NDelta.{0} 0) :
    ¬ IsAlgebraObject p (discreteSpace.obj (nerve (Fin 2))) (SSet.const (nerveEquiv.symm 0))
      (nerveEquiv.symm 1) := by
  intro h
  have h1 := ((isAlgebraObject_nerve_fin_two_iff p _ _).1 h).symm.trans
    (const_app_pt_zero (C := nerve (Fin 2)) _)
  exact absurd (nerveEquiv.symm.injective h1) (by decide)

/-- A failing example: with no tensor products, no algebra of the interval gives an object of
the point.  A completion map reflects the order, and the two objects of the interval, which
are not related both ways, would become one. -/
theorem not_isAlgebraObject_nerve_fin_two_punit (p : nerve (Fin 2) ⟶ NDelta.{0} 0)
    (A : NDelta.{0} 0 ⟶ nerve (Fin 2)) (x : (discreteSpace.obj (nerve PUnit.{1})).Obj) :
    ¬ IsAlgebraObject p (discreteSpace.obj (nerve PUnit.{1})) A x := by
  intro h
  obtain ⟨i, hi, -⟩ := (isAlgebraObject_nerve_partialOrder_iff p A _ x).1 h
  exact absurd (le_of_objMap_le_of_isCompletion hi (1 : Fin 2) 0
    (le_of_eq (Subsingleton.elim _ _))) (by decide)

/-- A failing example: with no tensor products, the algebra of the point gives no object of the
interval.  A completion map is essentially surjective, and the two objects of the interval are
not equivalent. -/
theorem not_isAlgebraObject_nerve_punit_fin_two (p : nerve PUnit.{1} ⟶ NDelta.{0} 0)
    (A : NDelta.{0} 0 ⟶ nerve PUnit.{1}) (x : (discreteSpace.obj (nerve (Fin 2))).Obj) :
    ¬ IsAlgebraObject p (discreteSpace.obj (nerve (Fin 2))) A x := by
  intro h
  obtain ⟨i, hi, -⟩ := (isAlgebraObject_nerve_partialOrder_iff p A _ x).1 h
  have key : ∀ c : Fin 2, nerveEquiv (objMap i (nerveEquiv.symm PUnit.unit)) = c := fun c => by
    obtain ⟨a, ha⟩ := hi.exists_isEquivalentObj (nerveEquiv.symm c)
    obtain rfl : nerveEquiv.symm PUnit.unit = a :=
      nerveEquiv.injective (Subsingleton.elim _ _)
    rw [← nerveEquiv.symm_apply_apply (objMap i (nerveEquiv.symm PUnit.unit))] at ha
    exact (isEquivalentObj_nerve_partialOrder_iff _ _).1 ha
  exact absurd ((key 0).symm.trans (key 1)) (by decide)

/-! ### The iterated delooping of an additive commutative monoid -/

section Bar

variable (n : ℕ) (A : Type u) [AddCommMonoid A]

variable {A} in
/-- A real example that is not a partial order.  Let `A` be an additive commutative monoid in
which a sum is zero only if its first summand is, with the addition as each of `n + 1`
compatible tensor products.  Its Morita category is its `(n + 1)`-fold delooping: one object,
the elements of `A` as the cells of dimension `n + 1`, the bimodules over the unit algebra in
every direction, composed by addition, their relative tensor product.  A map from the base
gives the object of this Morita category exactly when it is an algebra with `n + 1`
compatible multiplications. -/
theorem isAlgebraObject_bar_iff (hA : ∀ a b : A, a + b = 0 → a = 0)
    (B : NDelta.{u} (n + 1) ⟶ nerve (barDelta (n + 1) A).Elements)
    (x : Obj ((extensionFunctor (n + 1)).obj (bar (n + 1) A))) :
    IsAlgebraObject (elementsDeltaProj (barDelta (n + 1) A))
        ((extensionFunctor (n + 1)).obj (bar (n + 1) A)) B x ↔
      IsDeltaAlg (𝟙 (NDelta.{u} (n + 1))) (elementsDeltaProj (barDelta (n + 1) A)) B := by
  refine ⟨fun h => isDeltaAlg_of_isAlgebraObject _ h, fun hB => ?_⟩
  obtain ⟨x', rfl⟩ := exists_eq_elementsSection (barDelta (n + 1) A) hB.1
  obtain ⟨x₁, hx₁⟩ :=
    exists_isAlgebraObject _ (HigherMoritaSanity.isHigherMoritaCategory_bar (n + 1) hA)
    (fun _ hY => HigherMoritaSanity.isNUpleSegal_of_isAlgUple_bar (n + 1) hA hY) _
    ((overProj_comp_elementsSection (barDelta (n + 1) A) x').symm ▸
      isComposite_elementsAlg (barDelta (n + 1) A) _ x' (isDeltaMonoidal_barDelta (n + 1) A)
        fun k _ _ hr => hasGoodRelativeTensorProducts_of_isUnderlyingMonoidal_elements _ k hr)
  obtain ⟨_⟩ := HigherMoritaSanity.nonempty_unique_obj_bar n A
  exact Subsingleton.elim x₁ x ▸ hx₁

variable {A} in
/-- In the Morita category of such a monoid exactly one map from the base gives an object:
zero, the unit, is the only algebra, so the Morita category has one object although the
monoid has many elements. -/
theorem existsUnique_isAlgebraObject_bar (hA : ∀ a b : A, a + b = 0 → a = 0) :
    ∃! B : NDelta.{u} (n + 1) ⟶ nerve (barDelta (n + 1) A).Elements,
      ∃ x, IsAlgebraObject (elementsDeltaProj (barDelta (n + 1) A))
        ((extensionFunctor (n + 1)).obj (bar (n + 1) A)) B x := by
  obtain ⟨hu⟩ := HigherMoritaSanity.nonempty_unique_obj_bar n A
  let x₀ : (barDelta (n + 1) A).obj (op (DeltaN.of (zeroIndex (n + 1)))) := hu.default
  refine ⟨elementsSection (barDelta (n + 1) A) x₀, ⟨hu.default,
    (isAlgebraObject_bar_iff n hA _ _).2 (isDeltaAlg_elementsSection _ _)⟩, ?_⟩
  rintro B ⟨x, hB⟩
  obtain ⟨x', rfl⟩ := exists_eq_elementsSection (barDelta (n + 1) A)
    (isDeltaAlg_of_isAlgebraObject _ hB).1
  exact congrArg (elementsSection (barDelta (n + 1) A)) (hu.uniq x')

/-- The natural numbers under addition, with any positive number of tensor products: exactly
one map from the base gives an object of their iterated delooping. -/
theorem existsUnique_isAlgebraObject_bar_nat :
    ∃! B : NDelta.{0} (n + 1) ⟶ nerve (barDelta (n + 1) ℕ).Elements,
      ∃ x, IsAlgebraObject (elementsDeltaProj (barDelta (n + 1) ℕ))
        ((extensionFunctor (n + 1)).obj (bar (n + 1) ℕ)) B x :=
  existsUnique_isAlgebraObject_bar n fun _ _ h => Nat.eq_zero_of_add_eq_zero_right h

/-- A failing example, in which equivalence in the Morita category is not isomorphism of
algebras.  In a commutative group `G` other than zero every element is an invertible bimodule
from the algebra zero to itself, and only zero is an isomorphism of algebras.  So the uple
space of composite algebras of `G`, its iterated delooping with discrete levels, is not
complete, and no map from the base gives an object of it: the object given by the algebra
zero lies in a completion, whose space of objects is not discrete. -/
theorem not_isAlgebraObject_bar_group (G : Type u) [AddCommGroup G] [Nontrivial G]
    (B : NDelta.{u} (n + 1) ⟶ nerve (barDelta (n + 1) G).Elements)
    (x : Obj ((extensionFunctor (n + 1)).obj (bar (n + 1) G))) :
    ¬ IsAlgebraObject (elementsDeltaProj (barDelta (n + 1) G))
      ((extensionFunctor (n + 1)).obj (bar (n + 1) G)) B x := fun h =>
  HigherMoritaSanity.not_isHigherMoritaCategory_bar_group n G
    (isHigherMoritaCategory_of_isAlgebraObject _ h)

end Bar

/-! ### Sets: one of several compatible multiplications is commutative -/

section Sets

open Limits FoundationalLemmas FurtherNotions.EckmannHilton

variable {n : ℕ} {k l : Fin n}

/-- The Eckmann–Hilton argument.  In sets, with the cartesian product as each of `n` compatible
tensor products, let `A` give an object of a Morita category.  Each multiplication of `A` is
commutative, if `A` has another one. -/
theorem mul_comm_of_isAlgebraObject {A : NDelta.{1} n ⟶ pullback TypeProd.proj (NDelta.cut.{1} n)}
    {X : NUpleSimplicialSpace.{1} (n + 1)} {x : X.Obj}
    (h : IsAlgebraObject (pullback.snd TypeProd.proj (NDelta.cut.{1} n)) X A x) (hkl : k ≠ l)
    {M : Type} [Monoid M] (hM : HasMultiplication A k M) (a b : M) : a * b = b * a :=
  mul_comm_of_isDeltaAlg (isDeltaAlg_of_isAlgebraObject _ h) hkl hM a b

/-- A failing example with a multiplication that is not commutative.  The bicyclic monoid is an
algebra in sets with one multiplication.  With two or more compatible multiplications no map from
the base that has the bicyclic monoid as one of them gives an object of a Morita category. -/
theorem bicyclic_sets :
    (∃ A : NDelta.{1} 1 ⟶ pullback TypeProd.proj (NDelta.cut.{1} 1),
      IsDeltaAlg (𝟙 _) (pullback.snd TypeProd.proj (NDelta.cut.{1} 1)) A ∧
        HasMultiplication A 0 Bicyclic.{0}) ∧
    ∀ (A : NDelta.{1} n ⟶ pullback TypeProd.proj (NDelta.cut.{1} n))
      (X : NUpleSimplicialSpace.{1} (n + 1)) (x : X.Obj), k ≠ l →
        HasMultiplication A k Bicyclic.{0} →
          ¬ IsAlgebraObject (pullback.snd TypeProd.proj (NDelta.cut.{1} n)) X A x :=
  ⟨⟨_, (monoidDeltaAlg Bicyclic.{0}).2, hasMultiplication_monoidDeltaMap _⟩,
    fun _ _ _ hkl hM h => Nat.one_ne_zero (congrArg Bicyclic.left
      (mul_comm_of_isAlgebraObject h hkl hM ⟨1, 0⟩ ⟨0, 1⟩))⟩

/-- The algebras with two or more compatible multiplications in sets are the commutative monoids:
these are the monoids that are one of the multiplications of such an algebra. -/
theorem exists_isDeltaAlg_hasMultiplication_iff (hkl : k ≠ l) (M : Type) [Monoid M] :
    (∃ A : NDelta.{1} n ⟶ pullback TypeProd.proj (NDelta.cut.{1} n),
      IsDeltaAlg (𝟙 _) (pullback.snd TypeProd.proj (NDelta.cut.{1} n)) A ∧
        HasMultiplication A k M) ↔ ∀ a b : M, a * b = b * a :=
  ⟨fun ⟨_, hA, hM⟩ => mul_comm_of_isDeltaAlg hA hkl hM, fun h =>
    let _ : CommMonoid M := { mul_comm := h }
    ⟨commMonoidMap M n, isDeltaAlg_commMonoidMap M n, hasMultiplication_commMonoidMap M k⟩⟩

end Sets

end MoritaObjectSanity

end HigherCat
