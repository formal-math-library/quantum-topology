import Canon.HigherCat.DualizableCore
import Canon.Lemmas.HigherCat.DualizableExamples
import Canon.HigherCat.FullyDualizableCategory.Sanity
import Canon.HigherCat.FullyDualizablePart
import Canon.HigherCat.DwyerKan.Witnesses.SegalEquivalentObj
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.Lemmas.HigherCat.CodiscreteNerve
import Canon.Lemmas.HigherCat.KanEdge
import Canon.HigherCat.Duals.Sanity
import Canon.HigherCat.GammaComplete.Sanity
import Canon.HigherCat.Duals.Witnesses.VectDuals
import Canon.HigherCat.InvertibleObj.Sanity
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Tests of the space of fully dualizable objects

For a symmetric monoidal `(∞, n)`-category `A`, a symmetric monoidal complete n-fold Segal
space, the space of fully dualizable objects is the full simplicial subset of the space of
objects of `A⟨1⟩` on the fully dualizable objects.

* It is an `∞`-groupoid: a Kan complex, a union of path components of the space of objects.
  Two of its objects are joined by a path exactly when they are equivalent in `A⟨1⟩`, so the
  morphisms that are not invertible are discarded and the invertible ones are kept.
* It is the source's underlying `∞`-groupoid of `C^fd`: its objects are the objects in the path
  component of an image of a symmetric monoidal object with duals, hence of the image of a
  universal one when there is one, and it is everything when `A` has duals.
* Examples. For a partially ordered commutative monoid it consists of the elements with a dual:
  all of the ordered integers, although the inequality `0 ≤ 1` between two of them is discarded,
  and the point `0` of the natural numbers. For the vector spaces over a field under the tensor
  product, the example of the source, it consists of the finite-dimensional spaces and their
  isomorphisms. For the category of the line and the zero space with identity 2-morphisms added
  it has the line alone, although both objects have duals. For a symmetric monoidal
  `∞`-groupoid it consists of invertible objects. A contractible space of two points keeps the
  path between them.
-/

namespace HigherCat

universe u

open CategoryTheory Simplicial Opposite

open NUpleSimplicialSpace (extensionFunctor)

/-- The first vertex of an edge is its source. -/
theorem vertex_zero_edge {K : SSet.{u}} {x y : K _⦋0⦌} (e : SSet.Edge x y) :
    vertex e.edge (0 : Fin 2) = x := by
  refine Eq.trans ?_ e.src_eq
  exact congrArg (fun g => K.map (Quiver.Hom.op g) e.edge) (SimplexCategory.Hom.ext_zero_left _ _ rfl)

/-! ### Vertices, simplices and maps into the space of fully dualizable objects -/

section General

variable {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
  (hA : IsSymmetricMonoidalComplete A)

/-- The vertices of the space of fully dualizable objects are the fully dualizable objects. -/
theorem mem_fullyDualizableCore_vertex_iff (x : (A.obj (1 : ℕ)).Obj) :
    x ∈ (fullyDualizableCore A hA).obj (op ⦋0⦌) ↔ IsFullyDualizable A x := by
  constructor
  · intro h
    have h' := h (𝟙 _)
    rwa [op_id, CategoryTheory.Functor.map_id] at h'
  · intro h v
    obtain rfl : v = 𝟙 _ := Subsingleton.elim _ _
    rwa [op_id, CategoryTheory.Functor.map_id]

/-- The space of fully dualizable objects is a full simplicial subset: a simplex of the space
of objects belongs to it exactly when each of its vertices does. -/
theorem mem_fullyDualizableCore_iff_forall_vertex_mem {Δ : SimplexCategory}
    (s : (A.obj (1 : ℕ)).core.obj (op Δ)) :
    s ∈ (fullyDualizableCore A hA).obj (op Δ) ↔
      ∀ i : Fin (Δ.len + 1), vertex s i ∈ (fullyDualizableCore A hA).obj (op ⦋0⦌) := by
  constructor
  · intro h i
    exact (fullyDualizableCore A hA).map (SimplexCategory.const ⦋0⦌ Δ i).op h
  · intro h v
    obtain ⟨i, rfl⟩ : ∃ i, v = SimplexCategory.const ⦋0⦌ Δ i :=
      ⟨v.toOrderHom 0, SimplexCategory.Hom.ext_zero_left _ _ rfl⟩
    exact (mem_fullyDualizableCore_vertex_iff A hA _).1 (h i)

/-- The degenerate simplices on a fully dualizable object are simplices of the space of fully
dualizable objects. -/
theorem map_const_mem_fullyDualizableCore {x : (A.obj (1 : ℕ)).Obj}
    (hx : IsFullyDualizable A x) (Δ : SimplexCategory) :
    (A.obj (1 : ℕ)).core.map (SimplexCategory.const Δ ⦋0⦌ 0).op x ∈
      (fullyDualizableCore A hA).obj (op Δ) :=
  (fullyDualizableCore A hA).map (SimplexCategory.const Δ ⦋0⦌ 0).op
    ((mem_fullyDualizableCore_vertex_iff A hA x).2 hx)

/-- A map of simplicial sets into the space of objects of `A⟨1⟩` factors through the space of
fully dualizable objects exactly when it sends every vertex to a fully dualizable object, and
the factorization is then unique. -/
theorem existsUnique_comp_ι_eq_iff {K : SSet.{u}} (f : K ⟶ (A.obj (1 : ℕ)).core) :
    (∃! φ : K ⟶ (fullyDualizableCore A hA : SSet.{u}), φ ≫ (fullyDualizableCore A hA).ι = f) ↔
      ∀ x : K _⦋0⦌, IsFullyDualizable A (f.app (op ⦋0⦌) x) := by
  constructor
  · rintro ⟨φ, rfl, -⟩ x
    exact (mem_fullyDualizableCore_vertex_iff A hA _).1 (φ.app (op ⦋0⦌) x).2
  · intro h
    have hf : SSet.Subcomplex.range f ≤ fullyDualizableCore A hA := by
      rintro Δ _ ⟨s, rfl⟩ v
      have h' := h (K.map v.op s)
      rwa [NatTrans.naturality_apply] at h'
    exact ⟨SSet.Subcomplex.lift f hf, SSet.Subcomplex.lift_ι f hf, fun ψ hψ =>
      (cancel_mono (fullyDualizableCore A hA).ι).1 (hψ.trans (SSet.Subcomplex.lift_ι f hf).symm)⟩

/-- The space of fully dualizable objects is the whole space of objects exactly when every
object is fully dualizable. -/
theorem fullyDualizableCore_eq_top_iff :
    fullyDualizableCore A hA = ⊤ ↔ ∀ x : (A.obj (1 : ℕ)).Obj, IsFullyDualizable A x := by
  constructor
  · intro h x
    rw [← mem_fullyDualizableCore_vertex_iff A hA, h]
    trivial
  · intro h
    refine top_le_iff.1 ?_
    rintro Δ s - v
    exact h _

/-- For a symmetric monoidal n-fold Segal space with duals, the space of fully dualizable
objects is the whole space of objects. -/
theorem fullyDualizableCore_eq_top_of_hasDuals (h : HasDuals A) :
    fullyDualizableCore A hA = ⊤ :=
  (fullyDualizableCore_eq_top_iff A hA).2 (isFullyDualizable_of_hasDuals A hA.1 h)

/-- A natural transformation into `A` from a symmetric monoidal n-fold Segal space with duals
sends the whole space of objects of its source into the space of fully dualizable objects of
`A`: symmetric monoidal functors out of an object with duals take their values in the fully
dualizable part. -/
theorem range_app_le_fullyDualizableCore {D : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (hD : IsSymmetricMonoidal D) (h : HasDuals D) (F : D ⟶ A) :
    SSet.Subcomplex.range ((F.app (1 : ℕ)).app (op (zeroIndex n))) ≤ fullyDualizableCore A hA := by
  rintro Δ _ ⟨s, rfl⟩ v
  have hnat : (A.obj (1 : ℕ)).core.map v.op (((F.app (1 : ℕ)).app (op (zeroIndex n))).app Δ s) =
      ((F.app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌) ((D.obj (1 : ℕ)).core.map v.op s) :=
    (NatTrans.naturality_apply ((F.app (1 : ℕ)).app (op (zeroIndex n))) v.op s).symm
  have hmem : IsFullyDualizable A
      ((A.obj (1 : ℕ)).core.map v.op (((F.app (1 : ℕ)).app (op (zeroIndex n))).app Δ s)) := by
    rw [hnat]
    exact ⟨D, F, _, hD, h, IsEquivalentObj.refl _ _⟩
  exact hmem

/-- An object equal to the image of an object under a natural transformation from a symmetric
monoidal n-fold Segal space with duals is a vertex of the space of fully dualizable objects. -/
theorem app_mem_fullyDualizableCore {D : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (hD : IsSymmetricMonoidal D) (h : HasDuals D) (F : D ⟶ A) (d : (D.obj (1 : ℕ)).Obj) :
    ((F.app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌) d ∈
      (fullyDualizableCore A hA).obj (op ⦋0⦌) :=
  range_app_le_fullyDualizableCore A hA hD h F _ ⟨d, rfl⟩

/-- The space of fully dualizable objects is a union of equivalence classes of objects: an
object equivalent in `A⟨1⟩` to a vertex of it is a vertex of it. -/
theorem mem_fullyDualizableCore_of_isEquivalentObj
    {x y : (A.obj (1 : ℕ)).Obj} (hxy : IsEquivalentObj (A.obj (1 : ℕ)) x y)
    (hx : x ∈ (fullyDualizableCore A hA).obj (op ⦋0⦌)) :
    y ∈ (fullyDualizableCore A hA).obj (op ⦋0⦌) := by
  obtain ⟨D, F, d, hD, hdual, he⟩ := (mem_fullyDualizableCore_vertex_iff A hA x).1 hx
  exact (mem_fullyDualizableCore_vertex_iff A hA y).2
    ⟨D, F, d, hD, hdual, IsEquivalentObj.trans_of_isNFoldSegal (hA.1.1 _) he hxy⟩

/-- The objects of the space of fully dualizable objects are the objects in the path component,
in the space of objects, of the image of an object under a natural transformation from a
symmetric monoidal object with duals. -/
theorem mem_fullyDualizableCore_iff_exists_π₀_mk_eq (x : (A.obj (1 : ℕ)).Obj) :
    x ∈ (fullyDualizableCore A hA).obj (op ⦋0⦌) ↔
      ∃ (D : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (F : D ⟶ A) (d : (D.obj (1 : ℕ)).Obj),
        IsSymmetricMonoidal D ∧ HasDuals D ∧
          SSet.π₀.mk (((F.app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌) d) =
            SSet.π₀.mk x := by
  rw [mem_fullyDualizableCore_vertex_iff]
  constructor
  · rintro ⟨D, F, d, hD, hdual, he⟩
    exact ⟨D, F, d, hD, hdual, (isEquivalentObj_iff_of_isCompleteNFoldSegal (hA.2 _) _ _).1 he⟩
  · rintro ⟨D, F, d, hD, hdual, he⟩
    exact ⟨D, F, d, hD, hdual, (isEquivalentObj_iff_of_isCompleteNFoldSegal (hA.2 _) _ _).2 he⟩

/-- The source's description by the fully dualizable part: if every natural transformation into
`A` from a symmetric monoidal object with duals factors through one, `i : D₀ ⟶ A`, then the
space of fully dualizable objects has as vertices the objects in the path components that `i`
meets. -/
theorem mem_fullyDualizableCore_iff_of_universal
    {D₀ : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (i : D₀ ⟶ A)
    (hD₀ : IsSymmetricMonoidal D₀) (h₀ : HasDuals D₀)
    (hi : ∀ (D : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (F : D ⟶ A),
      IsSymmetricMonoidal D → HasDuals D → ∃ f : D ⟶ D₀, f ≫ i = F)
    (x : (A.obj (1 : ℕ)).Obj) :
    x ∈ (fullyDualizableCore A hA).obj (op ⦋0⦌) ↔
      ∃ d : (D₀.obj (1 : ℕ)).Obj,
        SSet.π₀.mk (((i.app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌) d) = SSet.π₀.mk x := by
  rw [mem_fullyDualizableCore_iff_exists_π₀_mk_eq]
  constructor
  · rintro ⟨D, F, d, hD, hdual, he⟩
    obtain ⟨f, rfl⟩ := hi D F hD hdual
    exact ⟨((f.app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌) d, he⟩
  · rintro ⟨d, he⟩
    exact ⟨D₀, i, d, hD₀, h₀, he⟩

/-- The two ends of an edge of the space of objects are both fully dualizable or neither is. -/
theorem mem_fullyDualizableCore_iff_of_π₀_mk_eq {x y : (A.obj (1 : ℕ)).Obj}
    (h : SSet.π₀.mk x = SSet.π₀.mk y) :
    x ∈ (fullyDualizableCore A hA).obj (op ⦋0⦌) ↔
      y ∈ (fullyDualizableCore A hA).obj (op ⦋0⦌) := by
  simp only [mem_fullyDualizableCore_iff_exists_π₀_mk_eq]
  rw [h]

/-- The space of fully dualizable objects is a union of path components: a simplex belongs to
it as soon as one of its vertices does. -/
theorem mem_fullyDualizableCore_iff_vertex_mem {Δ : SimplexCategory}
    (s : (A.obj (1 : ℕ)).core.obj (op Δ)) (i : Fin (Δ.len + 1)) :
    s ∈ (fullyDualizableCore A hA).obj (op Δ) ↔
      vertex s i ∈ (fullyDualizableCore A hA).obj (op ⦋0⦌) := by
  rw [mem_fullyDualizableCore_iff_forall_vertex_mem]
  exact ⟨fun h => h i, fun h j =>
    (mem_fullyDualizableCore_iff_of_π₀_mk_eq A hA (π₀_mk_vertex_eq s j i)).2 h⟩

/-- A symmetric monoidal functor takes fully dualizable objects to fully dualizable objects: the
induced map of spaces of objects restricts to the spaces of fully dualizable objects. -/
theorem range_le_fullyDualizableCore_of_natTrans {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (hB : IsSymmetricMonoidalComplete B) (G : B ⟶ A) :
    SSet.Subcomplex.range
        ((fullyDualizableCore B hB).ι ≫ (G.app (1 : ℕ)).app (op (zeroIndex n))) ≤
      fullyDualizableCore A hA := by
  rintro Δ _ ⟨⟨s, hs⟩, rfl⟩ v
  obtain ⟨D, F, d, hD, hdual, he⟩ := hs v
  exact ⟨D, F ≫ G, d, hD, hdual, Eq.mpr (congrArg (IsEquivalentObj _ _)
    (NatTrans.naturality_apply ((G.app (1 : ℕ)).app (op (zeroIndex n))) v.op s).symm)
    (IsEquivalentObj.map (G.app (1 : ℕ)) he)⟩

/-- The space of fully dualizable objects discards exactly the morphisms that are not
invertible: two of its objects are joined by a path in it exactly when they are equivalent in
the underlying `(∞, n)`-category. -/
theorem exists_mem_edge_iff_isEquivalentObj {x y : (A.obj (1 : ℕ)).Obj}
    (hx : x ∈ (fullyDualizableCore A hA).obj (op ⦋0⦌)) :
    (∃ e : SSet.Edge (X := (A.obj (1 : ℕ)).core) x y,
        e.edge ∈ (fullyDualizableCore A hA).obj (op ⦋1⦌)) ↔
      IsEquivalentObj (A.obj (1 : ℕ)) x y := by
  refine ⟨fun ⟨e, _⟩ => isEquivalentObj_of_edge _ e, fun h => ?_⟩
  have : SSet.KanComplex (A.obj (1 : ℕ)).core := (hA.2 _).2.1 (zeroIndex n)
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq (A.obj (1 : ℕ)).core
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal (hA.2 _) x y).1 h)
  refine ⟨e, (mem_fullyDualizableCore_iff_vertex_mem A hA e.edge (0 : Fin 2)).2 ?_⟩
  exact (vertex_zero_edge e).symm ▸ hx

/-- The space of fully dualizable objects is an `∞`-groupoid, a Kan complex. -/
theorem kanComplex_fullyDualizableCore : SSet.KanComplex (fullyDualizableCore A hA : SSet.{u}) := by
  have : SSet.KanComplex (A.obj (1 : ℕ)).core := (hA.2 _).2.1 (zeroIndex n)
  rw [SSet.KanComplex.iff]
  intro m i f hf
  have hf' : SSet.horn.IsCompatible fun j hj => f j hj ≫ (fullyDualizableCore A hA).ι := by
    cases m with
    | zero => trivial
    | succ m =>
      intro j k hj hk hjk
      simp only [← Category.assoc]
      exact congrArg (· ≫ (fullyDualizableCore A hA).ι) (hf j k hj hk hjk)
  obtain ⟨φ, hφ⟩ := hf'.exists_lift_of_kanComplex
  have hmem : SSet.Subcomplex.range φ ≤ fullyDualizableCore A hA := by
    obtain ⟨j, hj⟩ := exists_ne i
    rw [SSet.Subcomplex.range_eq_ofSimplex, SSet.Subcomplex.ofSimplex_le_iff]
    refine (mem_fullyDualizableCore_iff_vertex_mem A hA _
      ((SimplexCategory.δ j).toOrderHom 0)).2 ?_
    have h := congrArg SSet.yonedaEquiv (hφ j hj)
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp] at h
    have h0 := (fullyDualizableCore A hA).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op
      (SSet.yonedaEquiv (f j hj)).2
    have e : vertex (SSet.yonedaEquiv φ) ((SimplexCategory.δ j).toOrderHom 0) =
        vertex ((A.obj (1 : ℕ)).core.δ j (SSet.yonedaEquiv φ)) (0 : Fin (m + 1)) := by
      rw [SimplicialObject.δ]
      unfold vertex
      rw [← Functor.map_comp_apply, ← op_comp]
      exact congrArg (fun g => (A.obj (1 : ℕ)).core.map (Quiver.Hom.op g) (SSet.yonedaEquiv φ))
        (SimplexCategory.Hom.ext_zero_left _ _ rfl)
    rw [e, h]
    exact h0
  refine ⟨SSet.Subcomplex.lift φ hmem, fun j hj => ?_⟩
  rw [← cancel_mono (fullyDualizableCore A hA).ι, Category.assoc, SSet.Subcomplex.lift_ι]
  exact hφ j hj

/-- For a symmetric monoidal 3-category the objects of its fully dualizable part lie in the
space of fully dualizable objects. -/
theorem range_fullyDualizablePart_le_fullyDualizableCore
    {B D : SegalGamma ⥤ NUpleSimplicialSpace.{u} 3} {ι : D ⟶ B} (h : IsFullyDualizablePart ι) :
    SSet.Subcomplex.range ((ι.app (1 : ℕ)).app (op (zeroIndex 3))) ≤
      fullyDualizableCore B h.1 :=
  have hD := (isFullyDualizableCategory_iff_hasDuals D (by decide)).1 h.2.1.2
  range_app_le_fullyDualizableCore B h.1 hD.1.1 hD.2 ι

end General

/-! ### Preordered commutative monoids -/

/-- An inequality is an arrow of the Segal space of a preordered commutative monoid. -/
theorem nonempty_homSpace_orderedGamma {M : Type u} [CommMonoid M] [Preorder M] [MulLeftMono M]
    {a b : M} (h : a ≤ b) :
    Nonempty (((orderedGamma M).obj (1 : ℕ)).homSpace
      (orderedGamma.object a) (orderedGamma.object b)).Obj := by
  obtain ⟨e⟩ := nonempty_homSpace_discreteSpace_obj_iso (orderNerve (MonoidChain M 1))
    (orderedGamma.object a) (orderedGamma.object b) (zeroIndex 0)
  refine ⟨e.inv.app (op ⦋0⦌) (SSet.Edge.mk (orderNerve.edge
    (monoidNerve.chain (k := 1) (orderedGamma.object a))
    (monoidNerve.chain (k := 1) (orderedGamma.object b)) ((MonoidChain.le_iff_one _ _).2 ?_)) ?_ ?_)⟩
  · exact (monoidNerve.chain_arrow a).trans_le (h.trans_eq (monoidNerve.chain_arrow b).symm)
  · apply orderNerve.pt_injective
    rfl
  · apply orderNerve.pt_injective
    rfl

/-- The space of objects of a preordered commutative monoid has only constant edges. -/
theorem eq_of_edge_orderedGamma {M : Type u} [CommMonoid M] [Preorder M] [MulLeftMono M]
    {x y : ((orderedGamma M).obj (1 : ℕ)).core _⦋0⦌} (e : SSet.Edge x y) : x = y :=
  e.src_eq.symm.trans e.tgt_eq


section Ordered

variable (M : Type u) [CommMonoid M] [Preorder M] [MulLeftMono M]
  (hM : IsSymmetricMonoidalComplete (orderedGamma M))

/-- In a preordered commutative monoid, the object given by an element `x` is a vertex of the
space of fully dualizable objects exactly when `x` has a dual: an element `y` with `1 ≤ x * y`
and `x * y ≤ 1`. -/
theorem object_mem_fullyDualizableCore_orderedGamma_iff (x : M) :
    orderedGamma.object x ∈ (fullyDualizableCore (orderedGamma M) hM).obj (op ⦋0⦌) ↔
      ∃ y, 1 ≤ x * y ∧ x * y ≤ 1 :=
  (mem_fullyDualizableCore_vertex_iff _ _ _).trans (isFullyDualizable_orderedGamma_iff M x)

/-- For a preordered commutative monoid, the space of fully dualizable objects is the whole
space of objects exactly when the monoid has duals. -/
theorem fullyDualizableCore_orderedGamma_eq_top_iff :
    fullyDualizableCore (orderedGamma M) hM = ⊤ ↔ HasDuals (orderedGamma M) := by
  rw [fullyDualizableCore_eq_top_iff, hasDuals_orderedGamma_iff]
  constructor
  · intro h x
    exact (isFullyDualizable_orderedGamma_iff M x).1 (h _)
  · intro h c
    rw [← orderedGamma.object_element c]
    exact (isFullyDualizable_orderedGamma_iff M _).2 (h _)

/-- The space of objects of a preordered commutative monoid is discrete: a simplex is its first
vertex. -/
theorem orderedGamma_core_eq_of_vertex_eq {Δ : SimplexCategory}
    {s t : ((orderedGamma M).obj (1 : ℕ)).core.obj (op Δ)} (h : vertex s 0 = vertex t 0) :
    s = t :=
  h

/-- In a preordered commutative monoid, a simplex of the space of objects is a simplex of the
space of fully dualizable objects exactly when the element of its first vertex has a dual. -/
theorem mem_fullyDualizableCore_orderedGamma_iff {Δ : SimplexCategory}
    (s : ((orderedGamma M).obj (1 : ℕ)).core.obj (op Δ)) :
    s ∈ (fullyDualizableCore (orderedGamma M) hM).obj (op Δ) ↔
      ∃ y, 1 ≤ orderedGamma.element (vertex s 0) * y ∧
        orderedGamma.element (vertex s 0) * y ≤ 1 := by
  rw [← object_mem_fullyDualizableCore_orderedGamma_iff M hM, orderedGamma.object_element,
    mem_fullyDualizableCore_iff_forall_vertex_mem]
  exact ⟨fun h => h 0, fun h _ => h⟩

/-- Every object of the ordered group of integers under addition is fully dualizable: the
space of fully dualizable objects is the whole space of objects. -/
theorem fullyDualizableCore_orderedGamma_int :
    fullyDualizableCore (orderedGamma (Multiplicative ℤ))
        (isSymmetricMonoidalComplete_orderedGamma_partialOrder _) = ⊤ :=
  fullyDualizableCore_eq_top_of_hasDuals _ _ hasDuals_orderedGamma_int

/-- The morphisms that are not invertible are discarded: in the ordered integers `0` and `1`
are fully dualizable and there is a morphism from `0` to `1`, but no edge of the space of
objects joins them. -/
theorem nonempty_homSpace_and_isEmpty_edge_int :
    orderedGamma.object (Multiplicative.ofAdd (0 : ℤ)) ∈
        (fullyDualizableCore (orderedGamma (Multiplicative ℤ))
          (isSymmetricMonoidalComplete_orderedGamma_partialOrder _)).obj (op ⦋0⦌) ∧
      orderedGamma.object (Multiplicative.ofAdd (1 : ℤ)) ∈
        (fullyDualizableCore (orderedGamma (Multiplicative ℤ))
          (isSymmetricMonoidalComplete_orderedGamma_partialOrder _)).obj (op ⦋0⦌) ∧
      Nonempty (((orderedGamma (Multiplicative ℤ)).obj (1 : ℕ)).homSpace
        (orderedGamma.object (Multiplicative.ofAdd (0 : ℤ)))
        (orderedGamma.object (Multiplicative.ofAdd (1 : ℤ)))).Obj ∧
      IsEmpty (SSet.Edge (X := ((orderedGamma (Multiplicative ℤ)).obj (1 : ℕ)).core)
        (orderedGamma.object (Multiplicative.ofAdd (0 : ℤ)))
        (orderedGamma.object (Multiplicative.ofAdd (1 : ℤ)))) := by
  refine ⟨?_, ?_, nonempty_homSpace_orderedGamma (show (0 : ℤ) ≤ 1 by decide), ⟨fun e => ?_⟩⟩
  · rw [fullyDualizableCore_orderedGamma_int]
    trivial
  · rw [fullyDualizableCore_orderedGamma_int]
    trivial
  · have h := congrArg orderedGamma.element (eq_of_edge_orderedGamma e)
    rw [orderedGamma.element_object, orderedGamma.element_object] at h
    exact absurd h (by decide)

/-- In the ordered monoid of natural numbers under addition, the object `m` is a vertex of the
space of fully dualizable objects exactly when `m = 0`. -/
theorem object_mem_fullyDualizableCore_orderedGamma_nat_iff (m : ℕ) :
    orderedGamma.object (Multiplicative.ofAdd m) ∈
        (fullyDualizableCore (orderedGamma (Multiplicative ℕ))
        (isSymmetricMonoidalComplete_orderedGamma_partialOrder _)).obj (op ⦋0⦌) ↔ m = 0 := by
  rw [object_mem_fullyDualizableCore_orderedGamma_iff]
  constructor
  · rintro ⟨y, h1, h2⟩
    have h3 := congrArg Multiplicative.toAdd (le_antisymm h2 h1)
    rw [toAdd_mul, toAdd_ofAdd, toAdd_one] at h3
    omega
  · rintro rfl
    exact ⟨1, le_rfl, le_rfl⟩

/-- The space of fully dualizable objects of the natural numbers under addition is not the
whole space of objects, although the natural numbers are a symmetric monoidal category: the
object `1` is missing. -/
theorem fullyDualizableCore_orderedGamma_nat_ne_top :
    fullyDualizableCore (orderedGamma (Multiplicative ℕ))
        (isSymmetricMonoidalComplete_orderedGamma_partialOrder _) ≠ ⊤ := by
  intro h
  have h1 : orderedGamma.object (Multiplicative.ofAdd 1) ∈
      (fullyDualizableCore (orderedGamma (Multiplicative ℕ))
        (isSymmetricMonoidalComplete_orderedGamma_partialOrder _)).obj (op ⦋0⦌) := by
    rw [h]
    trivial
  exact absurd ((object_mem_fullyDualizableCore_orderedGamma_nat_iff 1).1 h1) one_ne_zero

/-- The space of fully dualizable objects of the natural numbers under addition is a point:
in each degree its only simplex is the degenerate simplex on the object `0`. -/
theorem existsUnique_mem_fullyDualizableCore_orderedGamma_nat (Δ : SimplexCategory) :
    ∃! s, s ∈ (fullyDualizableCore (orderedGamma (Multiplicative ℕ))
        (isSymmetricMonoidalComplete_orderedGamma_partialOrder _)).obj (op Δ) := by
  have key : ∀ s : ((orderedGamma (Multiplicative ℕ)).obj (1 : ℕ)).core.obj (op Δ),
      s ∈ (fullyDualizableCore (orderedGamma (Multiplicative ℕ))
        (isSymmetricMonoidalComplete_orderedGamma_partialOrder _)).obj (op Δ) →
        vertex s 0 = orderedGamma.object (Multiplicative.ofAdd 0) := by
    intro s hs
    have h0 := (mem_fullyDualizableCore_iff_forall_vertex_mem _ _ s).1 hs 0
    obtain ⟨m, hm⟩ : ∃ m : ℕ, vertex s 0 = orderedGamma.object (Multiplicative.ofAdd m) :=
      ⟨Multiplicative.toAdd (orderedGamma.element (vertex s 0)),
        (orderedGamma.object_element _).symm⟩
    have h1 : orderedGamma.object (Multiplicative.ofAdd m) ∈
        (fullyDualizableCore (orderedGamma (Multiplicative ℕ))
        (isSymmetricMonoidalComplete_orderedGamma_partialOrder _)).obj (op ⦋0⦌) := by
      rw [← hm]
      exact h0
    rw [hm, (object_mem_fullyDualizableCore_orderedGamma_nat_iff m).1 h1]
  refine ⟨_, map_const_mem_fullyDualizableCore _ _
    ((mem_fullyDualizableCore_vertex_iff _ _ _).1
      ((object_mem_fullyDualizableCore_orderedGamma_nat_iff 0).2 rfl)) Δ, fun s hs => ?_⟩
  exact orderedGamma_core_eq_of_vertex_eq _ ((key s hs).trans (key _
    (map_const_mem_fullyDualizableCore _ _ ((mem_fullyDualizableCore_vertex_iff _ _ _).1
      ((object_mem_fullyDualizableCore_orderedGamma_nat_iff 0).2 rfl)) Δ)).symm)

end Ordered

/-! ### The line and the zero space -/

section ZeroLine

/-- In the symmetric monoidal category of the line and the zero space every object is fully
dualizable, the zero space being its own dual: the space of fully dualizable objects is the
whole space of objects. -/
theorem fullyDualizableCore_zeroLineGamma : fullyDualizableCore zeroLineGamma
    isSymmetricMonoidalComplete_zeroLineGamma = ⊤ :=
  (fullyDualizableCore_eq_top_iff _ _).2 isFullyDualizable_zeroLineGamma

/-- Regarded as a symmetric monoidal 2-category with only identity 2-morphisms, the category of
the line and the zero space has the line as its only fully dualizable object: an object is a
vertex of the space of fully dualizable objects exactly when it is the line. -/
theorem mem_fullyDualizableCore_extension_zeroLineGamma_iff
    (x : ((zeroLineNerve _⦋1⦌) _⦋0⦌) _⦋0⦌) :
    x ∈ (fullyDualizableCore (zeroLineGamma ⋙ extensionFunctor 1)
        isSymmetricMonoidalComplete_zeroLineGamma_comp_extensionFunctor).obj (op ⦋0⦌) ↔
      zeroLineNerve.isLine x 0 1 = true :=
  (mem_fullyDualizableCore_vertex_iff _ _ _).trans (isFullyDualizable_extension_zeroLineGamma_iff x)

/-- Having a dual does not put an object into the space of fully dualizable objects. In the
category of the line and the zero space regarded as a symmetric monoidal 2-category with only
identity 2-morphisms, every object has a dual, and yet the space of fully dualizable objects is
not the whole space of objects: the zero space is missing. -/
theorem fullyDualizableCore_extension_zeroLineGamma_ne_top :
    fullyDualizableCore (zeroLineGamma ⋙ extensionFunctor 1)
        isSymmetricMonoidalComplete_zeroLineGamma_comp_extensionFunctor ≠ ⊤ := by
  intro h
  have h1 : zeroLineNerve.zeroPoint 1 ∈
      (fullyDualizableCore (zeroLineGamma ⋙ extensionFunctor 1)
        isSymmetricMonoidalComplete_zeroLineGamma_comp_extensionFunctor).obj (op ⦋0⦌) := by
    rw [h]
    trivial
  exact not_isFullyDualizable_extension_zeroLineGamma_zeroPoint
    ((mem_fullyDualizableCore_vertex_iff _ _ _).1 h1)

end ZeroLine

/-! ### Vector spaces -/

section Vect

variable (K : Type u) [Field K]

/-- The fully dualizable vector spaces are the finite-dimensional ones: an object of the
symmetric monoidal category of vector spaces over a field is a vertex of the space of fully
dualizable objects exactly when its underlying vector space is finite-dimensional. -/
theorem mem_fullyDualizableCore_vectGamma_iff (x : ((vectGamma K).obj (1 : ℕ)).Obj) :
    x ∈ (fullyDualizableCore (vectGamma K) (GammaCompleteSanity.isSymmetricMonoidalComplete_vectGamma K)).obj (op ⦋0⦌) ↔
      Module.Finite K (vectGamma.space K x) :=
  (mem_fullyDualizableCore_vertex_iff _ _ _).trans (isFullyDualizable_vectGamma_iff K x)

/-- The object given by a vector space `V` is a vertex of the space of fully dualizable objects
of the vector spaces exactly when `V` is finite-dimensional. -/
theorem object_mem_fullyDualizableCore_vectGamma_iff (V : ModuleCat.{u} K) :
    vectGamma.object K V ∈ (fullyDualizableCore (vectGamma K) (GammaCompleteSanity.isSymmetricMonoidalComplete_vectGamma K)).obj (op ⦋0⦌) ↔
      Module.Finite K V :=
  (mem_fullyDualizableCore_vertex_iff _ _ _).trans (isFullyDualizable_vectGamma_object_iff K V)

/-- The coordinate spaces `Kⁿ` are vertices of the space of fully dualizable objects of the
vector spaces. -/
theorem object_pi_mem_fullyDualizableCore_vectGamma (n : ℕ) :
    vectGamma.object K (ModuleCat.of K (Fin n → K)) ∈
      (fullyDualizableCore (vectGamma K) (GammaCompleteSanity.isSymmetricMonoidalComplete_vectGamma K)).obj (op ⦋0⦌) :=
  (object_mem_fullyDualizableCore_vectGamma_iff K _).2 inferInstance

/-- The space of polynomials in one variable is not a vertex of the space of fully dualizable
objects of the vector spaces. -/
theorem object_polynomial_notMem_fullyDualizableCore_vectGamma :
    vectGamma.object K (ModuleCat.of K (Polynomial K)) ∉
      (fullyDualizableCore (vectGamma K) (GammaCompleteSanity.isSymmetricMonoidalComplete_vectGamma K)).obj (op ⦋0⦌) := fun h =>
  Polynomial.not_finite ((object_mem_fullyDualizableCore_vectGamma_iff K _).1 h)

/-- The space of fully dualizable objects of the vector spaces over a field is neither empty
nor the whole space of objects. -/
theorem fullyDualizableCore_vectGamma_ne_bot_and_ne_top :
    fullyDualizableCore (vectGamma K) (GammaCompleteSanity.isSymmetricMonoidalComplete_vectGamma K) ≠ ⊥ ∧ fullyDualizableCore (vectGamma K) (GammaCompleteSanity.isSymmetricMonoidalComplete_vectGamma K) ≠ ⊤ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h0 := object_pi_mem_fullyDualizableCore_vectGamma K 0
    rw [h] at h0
    exact h0
  · refine object_polynomial_notMem_fullyDualizableCore_vectGamma K ?_
    rw [h]
    trivial

/-- The finite-dimensional vector spaces have duals: their space of fully dualizable objects
is their whole space of objects. -/
theorem fullyDualizableCore_fdVectGamma : fullyDualizableCore (fdVectGamma K)
    (GammaCompleteSanity.isSymmetricMonoidalComplete_fdVectGamma K) = ⊤ :=
  fullyDualizableCore_eq_top_of_hasDuals _ _
    (hasDuals_fdVectGamma K)

/-- The fully dualizable part of the vector spaces is the full subcategory of the
finite-dimensional ones: the vertices of the space of fully dualizable objects of the vector
spaces are exactly the images of the objects of the finite-dimensional vector spaces under
their inclusion. -/
theorem mem_fullyDualizableCore_vectGamma_iff_mem_range (x : ((vectGamma K).obj (1 : ℕ)).Obj) :
    x ∈ (fullyDualizableCore (vectGamma K) (GammaCompleteSanity.isSymmetricMonoidalComplete_vectGamma K)).obj (op ⦋0⦌) ↔
      x ∈ Set.range ((((fdVectIncl K).app (1 : ℕ)).app (op (zeroIndex 1))).app (op ⦋0⦌)) := by
  constructor
  · intro h
    have hfin := (mem_fullyDualizableCore_vectGamma_iff K x).1 h
    have hfd : TensorFamily.finiteDimensional K 1 (vectGamma.tuple K x) :=
      TensorFamily.finite_V _ fun β => by
        rw [← TensorFamily.singleton_one_eq β]
        exact hfin
    exact ⟨isoNervePoint (⟨vectGamma.tuple K x, hfd⟩ :
        (TensorFamily.finiteDimensional K 1).FullSubcategory),
      (isoNerveMap_app_isoNervePoint _ _).trans (vectGamma.isoNervePoint_tuple K x)⟩
  · rintro ⟨d, rfl⟩
    exact app_mem_fullyDualizableCore _ _ (isSymmetricMonoidal_fdVectGamma K)
      (hasDuals_fdVectGamma K) (fdVectIncl K) d

/-- In the vector spaces the space of fully dualizable objects keeps the isomorphisms and
discards the other linear maps: two of its objects, given by `V` and `W`, are joined by an edge
of it exactly when `V` is linearly equivalent to `W`. -/
theorem exists_mem_edge_vectGamma_iff {V W : ModuleCat.{u} K} (hV : Module.Finite K V) :
    (∃ e : SSet.Edge (X := ((vectGamma K).obj (1 : ℕ)).core) (vectGamma.object K V)
        (vectGamma.object K W), e.edge ∈ (fullyDualizableCore (vectGamma K)
          (GammaCompleteSanity.isSymmetricMonoidalComplete_vectGamma K)).obj (op ⦋1⦌)) ↔
      Nonempty (V ≃ₗ[K] W) :=
  (exists_mem_edge_iff_isEquivalentObj _ _
      ((object_mem_fullyDualizableCore_vectGamma_iff K V).2 hV)).trans
    (isEquivalentObj_vectGamma_object_iff K V W)

end Vect

/-! ### Symmetric monoidal `∞`-groupoids -/

section Groupoid

/-- In a symmetric monoidal `∞`-groupoid the fully dualizable objects are invertible: a vertex
of the space of fully dualizable objects of a functor from Segal's category to spaces is an
invertible object. -/
theorem isInvertibleObj_of_mem_fullyDualizableCore
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 0} {hA : IsSymmetricMonoidalComplete A}
    {x : (A.obj (1 : ℕ)).Obj} (h : x ∈ (fullyDualizableCore A hA).obj (op ⦋0⦌)) : IsInvertibleObj A x := by
  obtain ⟨D, F, d, -, hD, he⟩ := (mem_fullyDualizableCore_vertex_iff A hA x).1 h
  exact InvertibleObjSanity.isInvertibleObj_of_isEquivalentObj A
    (fun _ _ _ h₁ h₂ => Eq.trans h₁ h₂) he
    (InvertibleObjSanity.isInvertibleObj_objMap_app F (isInvertibleObj_of_hasDuals D hD d))

variable (M : Type u) [AddCommMonoid M]

/-- The fully dualizable part of a commutative monoid is its group of invertible elements: in
a commutative monoid regarded as a symmetric monoidal `∞`-groupoid with only constant paths, an
element is a vertex of the space of fully dualizable objects exactly when it has an inverse. -/
theorem mem_fullyDualizableCore_monoidGamma_zero_iff (x : Fin 1 → M) :
    x ∈ (fullyDualizableCore (monoidGamma 0 M)
        (GammaCompleteSanity.isSymmetricMonoidalComplete_monoidGamma 0 M)).obj (op ⦋0⦌) ↔ IsAddUnit (x 0) := by
  constructor
  · intro h
    exact (InvertibleObjSanity.isInvertibleObj_monoidGamma_iff 0 M x).1
      (isInvertibleObj_of_mem_fullyDualizableCore h)
  · rintro ⟨a, ha⟩
    have hx : x = fun _ => (a : M) := funext fun j => by
      obtain rfl : j = 0 := Subsingleton.elim _ _
      exact ha.symm
    subst hx
    exact app_mem_fullyDualizableCore (monoidGamma 0 M) _
      (isSymmetricMonoidal_monoidGamma 0 (AddUnits M))
      ((hasDuals_monoidGamma_iff (AddUnits M) 0).2 fun y => AddGroup.isAddUnit y)
      (Functor.whiskerRight ((flipFunctor _ _ _).map (Functor.whiskerRight
        ((Functor.const SimplexCategoryᵒᵖ).map (AddCommMonCat.ofHom (AddUnits.coeHom M)))
        gammaSet)) (Functor.const _))
      (fun _ => a : Fin 1 → AddUnits M)

/-- In the natural numbers under addition, regarded as a symmetric monoidal `∞`-groupoid, the
only fully dualizable object is `0`. -/
theorem mem_fullyDualizableCore_monoidGamma_zero_nat_iff (x : Fin 1 → ℕ) :
    x ∈ (fullyDualizableCore (monoidGamma 0 ℕ)
        (GammaCompleteSanity.isSymmetricMonoidalComplete_monoidGamma 0 ℕ)).obj (op ⦋0⦌) ↔ x 0 = 0 := by
  rw [mem_fullyDualizableCore_monoidGamma_zero_iff]
  exact ⟨fun h => by obtain ⟨y, hy⟩ := h.exists_neg; omega,
    fun h => by rw [h]; exact isAddUnit_zero⟩

/-- An abelian group is a Picard `∞`-groupoid, and has duals in every dimension in which it is
regarded: for the integers under addition, with only identity morphisms, the space of fully
dualizable objects is the whole space of objects, in every dimension. -/
theorem fullyDualizableCore_monoidGamma_int (n : ℕ) :
    fullyDualizableCore (monoidGamma n ℤ)
      (GammaCompleteSanity.isSymmetricMonoidalComplete_monoidGamma n ℤ) = ⊤ :=
  fullyDualizableCore_eq_top_of_hasDuals _ _ (hasDuals_monoidGamma_int n)

end Groupoid

/-! ### A space of objects that is not discrete -/

section Codiscrete

variable (n : ℕ)

/-- Both objects of the constant functor on the contractible Kan complex with two vertices are
fully dualizable: each is the image of the object of the trivial symmetric monoidal category. -/
theorem isFullyDualizable_const_nerve_codiscrete
    (x : (((Functor.const SegalGamma).obj
      (NUpleSimplicialSpace.const n (nerve (Codiscrete (ULift.{u} Bool))))).obj (1 : ℕ)).Obj) :
    IsFullyDualizable ((Functor.const SegalGamma).obj
      (NUpleSimplicialSpace.const n (nerve (Codiscrete (ULift.{u} Bool))))) x := by
  refine ⟨(Functor.const SegalGamma).obj
      (NUpleSimplicialSpace.const n (discrete.obj PUnit.{u + 1})),
    (Functor.const SegalGamma).map ((Functor.const _).map (SSet.const x)), PUnit.unit,
    isSymmetricMonoidal_const_point n, hasDuals_const_point n, ?_⟩
  have h : ((((Functor.const SegalGamma).map ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).map
      (SSet.const (X := discrete.obj PUnit.{u + 1}) x))).app (1 : ℕ)).app
        (op (zeroIndex n))).app (op ⦋0⦌) PUnit.unit = x := by
    show (nerve (Codiscrete (ULift.{u} Bool))).map
      (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id,
      CategoryTheory.Functor.map_id]
    rfl
  rw [h]
  exact IsEquivalentObj.refl _ _

/-- The space of fully dualizable objects contains the paths between fully dualizable objects,
not only the objects: for the constant functor on the nerve of the groupoid with two isomorphic
objects, a symmetric monoidal `(∞, n)`-category equivalent to the trivial one, it is the whole
nerve, with the edges between the two different objects. -/
theorem fullyDualizableCore_const_nerve_codiscrete :
    fullyDualizableCore ((Functor.const SegalGamma).obj
        (NUpleSimplicialSpace.const n (nerve (Codiscrete (ULift.{u} Bool)))))
      (isSymmetricMonoidalComplete_const_nerve_codiscrete n) = ⊤ :=
  (fullyDualizableCore_eq_top_iff _ _).2 (isFullyDualizable_const_nerve_codiscrete n)

end Codiscrete

end HigherCat
