import Canon.AlgebraicTopology.SemiSimplicialObject.Basic
import Canon.DouglasReutter.State

/-!
# The semisimplicial set of labelled simplices of a prefusion 2-category

A labelling of the simplex with vertices `0 < 1 < ⋯ < n` in a semistrict monoidal 2-category
puts a simple object `[ab]` on every edge and a simple 1-morphism `[abc] : [ab] □ [bc] ⟶ [ac]`
on every triangle.  Labellings restrict along increasing maps of vertices.  For `n ≤ 2` they
are the point, the simple objects and the quadruples `(A, X, Y, f)`: the 2-truncated
semisimplicial set `ΔC` of Douglas and Reutter, of which their states are the maps out of the
2-skeleton of a complex.  A state labels every simplex of its complex in this way.

## Main definitions

* `DouglasReutter.SimplexLabel M n`: the states of the standard `n`-simplex.
* `DouglasReutter.truncatedSimplexSet M`: the 2-truncated semisimplicial set `ΔC`.
* `DouglasReutter.State.simplexLabel`: the labels `[ab]` and `[abc]` of a state at a simplex.
-/

namespace DouglasReutter

open CategoryTheory Bicategory SemistrictMonoidal PreAbstractSimplicialComplex Opposite

universe w v u u₁

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)]

/-- A state of the standard ordered simplex with vertices `0 < 1 < ⋯ < n`, its labels written
as the source writes them: a simple object `[ab]` for every 1-simplex `a < b` and a simple
1-morphism `[abc]` from `[ab] □ [bc]` to `[ac]` for every 2-simplex `a < b < c`.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.86
See more: douglas-reutter-fusion-2-categories-4-manifolds p.63
Convention: the states of the simplex with all its faces, in the concrete form the source gives to a state (a function on 1-simplices and one on 2-simplices compatible with faces); the simplex has any dimension, the sources' being 3, 4 and 5. -/
structure SimplexLabel (M : SemistrictMonoidal B) (n : ℕ) where
  /-- The object on the 1-simplex `a < b`. -/
  obj (a b : Fin (n + 1)) : a < b → {A : B // IsSimple A}
  /-- The 1-morphism on the 2-simplex `a < b < c`. -/
  hom (a b c : Fin (n + 1)) (hab : a < b) (hbc : b < c) :
    {f : M.tensorObj (obj a b hab).1 (obj b c hbc).1 ⟶ (obj a c (hab.trans hbc)).1 // Simple f}

variable {M : SemistrictMonoidal B}

/-- The restriction of a labelling along an increasing map of vertices. -/
def SimplexLabel.face {m n : ℕ} (j : Fin (m + 1) ↪o Fin (n + 1)) (σ : SimplexLabel M n) :
    SimplexLabel M m :=
  ⟨fun a b h => σ.obj (j a) (j b) (j.lt_iff_lt.2 h),
    fun a b c hab hbc => σ.hom (j a) (j b) (j c) (j.lt_iff_lt.2 hab) (j.lt_iff_lt.2 hbc)⟩

variable (M) in
/-- The semisimplicial set of the labellings of all simplices. -/
def simplexSet : SemiSimplicialObject (Type (max u v)) where
  obj n := SimplexLabel M n.unop.len
  map f := TypeCat.ofHom (SimplexLabel.face (SemiSimplexCategory.homEquiv f.unop))
  map_id _ := rfl
  map_comp f g := by
    ext σ
    simp only [unop_comp, SemiSimplexCategory.homEquiv_comp]
    rfl

variable (M) in
/-- The *2-truncated semisimplicial set* `ΔC` of a prefusion 2-category `C` with tensor product
`□`, a contravariant functor on the ordinals `[0]`, `[1]`, `[2]` and their increasing maps.
Its value at `[0]` is a point, at `[1]` the simple objects, and at `[2]` the quadruples
`(A, X, Y, f)` of three simple objects and a simple 1-morphism `f : A □ X ⟶ Y`, which sit on
the edges `01`, `12`, `02` and on the triangle.  An increasing map sends a labelling to its
restriction, so the three faces of `(A, X, Y, f)` at `[1]` are `A`, `X` and `Y`.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.63 -/
def truncatedSimplexSet :
    (ObjectProperty.FullSubcategory fun n : SemiSimplexCategory => n.len ≤ 2)ᵒᵖ ⥤
      Type (max u v) :=
  (ObjectProperty.ι _).op ⋙ simplexSet M

variable {V : Type u₁} [LinearOrder V] {K : PreAbstractSimplicialComplex V}

/-- The *state labels* `[ab]` and `[abc]` of a state `Γ` at a simplex `τ` of its complex with
the vertices `τ 0 < ⋯ < τ p`: for `a < b` the object of `Γ` on the edge `(τ a, τ b)`, and for
`a < b < c` the 1-morphism of `Γ` on the triangle `(τ a, τ b, τ c)`.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.63
Convention: the simplex has any dimension, the source's cases being tetrahedra and 4-simplices. -/
def State.simplexLabel (Γ : State M K) {p : ℕ} (τ : Fin (p + 1) ↪o V)
    (hτ : Finset.univ.map τ.toEmbedding ∈ K.faces) : SimplexLabel M p :=
  ⟨fun a b h =>
    ⟨Γ.obj ⟨(τ a, τ b), τ.lt_iff_lt.2 h,
      mem_faces_of_subset hτ (by intro x; simp; rintro (rfl | rfl) <;> exact ⟨_, rfl⟩)
        ⟨τ a, by simp⟩⟩, Γ.isSimple_obj _⟩,
    fun a b c hab hbc =>
    ⟨Γ.hom ⟨(τ a, τ b, τ c), τ.lt_iff_lt.2 hab, τ.lt_iff_lt.2 hbc,
      mem_faces_of_subset hτ (by intro x; simp; rintro (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩)
        ⟨τ a, by simp⟩⟩, Γ.simple_hom _⟩⟩

end DouglasReutter
