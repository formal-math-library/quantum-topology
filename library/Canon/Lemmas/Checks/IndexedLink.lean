/-
Links as families of disjoint knots, and the sublink indexed by a subset.
-/
import Canon.Knot.Basic

/-!
# Sublinks of indexed links

In Budney's text a link indexed by a finite set `A` is a family of pairwise disjoint knots `L a`,
`a ∈ A`, and a subset `A'` of `A` has the sublink formed by the knots `L a` with `a ∈ A'`.  The
links `Knot.Link` are the families indexed by the sets `Fin n`, and `Knot.Link.sublink L f` is the
sublink indexed by the image of `f`, read through the numbering `f` of this image.

## Main definitions

* `Checks.IndexedLink I M A`: families of disjoint knots in `M` indexed by `A`.
* `Checks.IndexedLink.sublink L A'`: the sublink indexed by the subset `A'`.
* `Checks.IndexedLink.equivLink`: families indexed by `Fin n` are the links with `n` components.

## Main results

* `Checks.IndexedLink.equivLink_sublink`: the two notions of sublink agree.
* `Checks.IndexedLink.exists_equivLink_sublink`: every sublink indexed by a subset arises.
-/

open Set Knot
open scoped Manifold ContDiff

namespace Checks

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {A B : Type*} {m n : ℕ}

variable (I M A) in
/-- A link indexed by the set `A`: a family of pairwise disjoint knots. -/
@[ext] structure IndexedLink where
  /-- The knot with the index `a`. -/
  knot : A → Link I M 1
  disjoint : Pairwise fun a b => Disjoint (knot a).carrier (knot b).carrier

namespace IndexedLink

/-- The sublink indexed by a subset `A'` of the index set: only the knots with an index in `A'`
are kept. -/
def sublink (L : IndexedLink I M A) (A' : Set A) : IndexedLink I M A' where
  knot a := L.knot a
  disjoint _ _ h := L.disjoint (Subtype.coe_injective.ne h)

/-- The same family of knots with its indices renamed by a bijection. -/
def rename (L : IndexedLink I M A) (e : B ≃ A) : IndexedLink I M B where
  knot b := L.knot (e b)
  disjoint _ _ h := L.disjoint (e.injective.ne h)

/-- Links with `n` components are the families of disjoint knots indexed by `Fin n`. -/
def equivLink [IsManifold I ∞ M] [T2Space M] : Link I M n ≃ IndexedLink I M (Fin n) where
  toFun L :=
    { knot := L.component
      disjoint := fun i j hij => Set.disjoint_left.2 fun x hx hy => by
        obtain ⟨_, s, rfl⟩ := mem_iUnion.1 hx
        obtain ⟨_, t, h⟩ := mem_iUnion.1 hy
        exact hij (L.injective h.symm).1 }
  invFun L :=
    { toFun := fun i => L.knot i 0
      contMDiff' := fun i => (L.knot i).contMDiff 0
      periodic' := fun i => (L.knot i).periodic 0
      mfderiv_ne_zero' := fun i => (L.knot i).mfderiv_ne_zero 0
      injective' := fun i j s t h => by
        obtain rfl : i = j := by_contra fun hij =>
          Set.disjoint_left.1 (L.disjoint hij) (mem_iUnion.2 ⟨0, s, rfl⟩)
            (mem_iUnion.2 ⟨0, t, h.symm⟩)
        exact ⟨rfl, ((L.knot i).injective h).2⟩ }
  left_inv _ := rfl
  right_inv L := IndexedLink.ext (funext fun i => Link.ext fun j t => by
    rw [Subsingleton.elim j 0]
    rfl)

variable [IsManifold I ∞ M] [T2Space M]

/-- **The sublink along an injection `f` is the sublink indexed by the image of `f`**, its
indices being numbered by `f`. -/
theorem equivLink_sublink (L : Link I M n) (f : Fin m ↪ Fin n) :
    equivLink (L.sublink f) =
      ((equivLink L).sublink (range f)).rename (Equiv.ofInjective f f.injective) :=
  rfl

/-- Every subset `A'` of the index set of a link has its sublink among the sublinks along
injections, for each numbering of `A'`. -/
theorem exists_equivLink_sublink (L : Link I M n) (A' : Set (Fin n)) (e : Fin m ≃ A') :
    ∃ f : Fin m ↪ Fin n, range f = A' ∧
      equivLink (L.sublink f) = ((equivLink L).sublink A').rename e :=
  ⟨e.toEmbedding.trans (Function.Embedding.subtype _), by
    rw [Function.Embedding.coe_trans, range_comp]
    simp, rfl⟩

end IndexedLink

end Checks
