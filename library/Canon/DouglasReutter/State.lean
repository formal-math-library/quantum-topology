import Canon.CategoryTheory.Bicategory.Semistrict.Prefusion
import Canon.SimplicialComplex.OrdFourSimplex

/-!
# States of an ordered complex in a prefusion 2-category

The state sum of Douglas and Reutter for a spherical prefusion 2-category labels the edges of
an ordered triangulation with simple objects and its triangles with simple 1-morphisms.  This
file defines these states, the simplicial skeletons from which the labels are taken, the two
composite 1-morphisms of a state at a tetrahedron, the spaces of 2-morphisms between them and
their pairing.

## Main definitions

* `DouglasReutter.Skeleton M`: a simplicial skeleton of a prefusion 2-category.
* `DouglasReutter.State M K`: the states of an ordered complex `K`.
* `DouglasReutter.State.assocLabels`: the two 1-morphisms `[(012)3]` and `[0(123)]` of a state
  at a tetrahedron.
* `DouglasReutter.State.AssocSpace`: the associator state spaces `V⁺` and `V⁻`.
* `DouglasReutter.State.pairing`: the pairing of `V⁻` and `V⁺`.
-/

namespace DouglasReutter

open CategoryTheory Bicategory SemistrictMonoidal PreAbstractSimplicialComplex

universe w' w v u u₁

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)]

/-- A *simplicial skeleton* of a prefusion 2-category with tensor product `□`: a set `obj` of
simple objects and, for objects `A`, `X`, `Y`, a set `hom A X Y` of simple 1-morphisms from
`A □ X` to `Y`, closed under the face maps (the three objects of a chosen 1-morphism are
chosen), such that every simple object is equivalent to exactly one object of `obj`, and for
`A`, `X`, `Y` in `obj` every simple 1-morphism from `A □ X` to `Y` is isomorphic to exactly one
1-morphism of `hom A X Y`.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.68 -/
structure Skeleton (M : SemistrictMonoidal B) where
  /-- The chosen simple objects. -/
  obj : Set B
  /-- The chosen simple 1-morphisms from `A □ X` to `Y`. -/
  hom (A X Y : B) : Set (M.tensorObj A X ⟶ Y)
  isSimple_of_mem {A : B} : A ∈ obj → IsSimple A
  simple_of_mem {A X Y : B} {f : M.tensorObj A X ⟶ Y} : f ∈ hom A X Y → Simple f
  mem_obj_of_mem_hom {A X Y : B} {f : M.tensorObj A X ⟶ Y} :
    f ∈ hom A X Y → A ∈ obj ∧ X ∈ obj ∧ Y ∈ obj
  existsUnique_obj (A : B) : IsSimple A →
    ∃! X : B, X ∈ obj ∧ Nonempty (Bicategory.Equivalence A X)
  existsUnique_hom {A X Y : B} (f : M.tensorObj A X ⟶ Y) : A ∈ obj → X ∈ obj → Y ∈ obj →
    Simple f → ∃! g : M.tensorObj A X ⟶ Y, g ∈ hom A X Y ∧ Nonempty (f ≅ g)

/-- The composite `t₀₂₃ ∘ (t₀₁₂ □ C)` of 1-morphisms `t₀₁₂ : A □ X ⟶ D` and `t₀₂₃ : D □ C ⟶ E`
of a semistrict monoidal 2-category, from `A □ (X □ C)` to `E`. -/
def assocLeft (M : SemistrictMonoidal B) {A X C D E : B} (t₀₁₂ : M.tensorObj A X ⟶ D)
    (t₀₂₃ : M.tensorObj D C ⟶ E) : M.tensorObj A (M.tensorObj X C) ⟶ E :=
  eqToHom (M.tensorObj_assoc A X C).symm ≫ (M.tensorRight C).obj t₀₁₂ ≫ t₀₂₃

/-- The composite `t₀₁₃ ∘ (A □ t₁₂₃)` of 1-morphisms `t₁₂₃ : X □ C ⟶ D` and `t₀₁₃ : A □ D ⟶ E`
of a semistrict monoidal 2-category, from `A □ (X □ C)` to `E`. -/
def assocRight (M : SemistrictMonoidal B) {A X C D E : B} (t₁₂₃ : M.tensorObj X C ⟶ D)
    (t₀₁₃ : M.tensorObj A D ⟶ E) : M.tensorObj A (M.tensorObj X C) ⟶ E :=
  (M.tensorLeft A).obj t₁₂₃ ≫ t₀₁₃

variable {V : Type u₁} [LinearOrder V]

/-- A *state* of a complex `K` with linearly ordered vertices in a prefusion 2-category with
tensor product `□`: a simple object `obj e` for every edge `e` of `K` and, for every triangle
`t` of `K` with vertices `x < y < z`, a simple 1-morphism `hom t` from
`obj (x, y) □ obj (y, z)` to `obj (x, z)`.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.63
See more: douglas-reutter-fusion-2-categories-4-manifolds p.62 -/
structure State (M : SemistrictMonoidal B) (K : PreAbstractSimplicialComplex V) where
  /-- The simple object on an edge. -/
  obj : K.OrdEdge → B
  /-- The simple 1-morphism on a triangle `x < y < z`, from `obj (x, y) □ obj (y, z)` to
  `obj (x, z)`. -/
  hom (t : K.OrdTriangle) : M.tensorObj (obj t.edge2) (obj t.edge0) ⟶ obj t.edge1
  isSimple_obj (e : K.OrdEdge) : IsSimple (obj e)
  simple_hom (t : K.OrdTriangle) : Simple (hom t)

namespace State

variable {M : SemistrictMonoidal B} {K : PreAbstractSimplicialComplex V} (Γ : State M K)

/-- A state takes its values in a simplicial skeleton when its objects and 1-morphisms are
chosen ones. -/
def IsIn (ω : Skeleton M) : Prop :=
  (∀ e : K.OrdEdge, Γ.obj e ∈ ω.obj) ∧ ∀ t : K.OrdTriangle, Γ.hom t ∈ ω.hom _ _ _

/-- The *state labels of the associated 3-simplices* of a state at a tetrahedron with vertices
`0 < 1 < 2 < 3`: the pair of the two 1-morphisms

`[(012)3] = [023] ∘ ([012] □ [23])` and `[0(123)] = [013] ∘ ([01] □ [123])`,

both from `[01] □ [12] □ [23]` to `[03]`, where `[ij]` is the object of the edge `(i, j)` and
`[ijk]` the 1-morphism of the triangle `(i, j, k)`, and `[012] □ [23]` and `[01] □ [123]` are
the products of a 1-morphism with an object.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.64 -/
def assocLabels (κ : K.OrdTetrahedron) :
    (M.tensorObj (Γ.obj κ.face3.edge2) (M.tensorObj (Γ.obj κ.face3.edge0) (Γ.obj κ.face0.edge0)) ⟶
        Γ.obj κ.face1.edge1) ×
      (M.tensorObj (Γ.obj κ.face3.edge2)
        (M.tensorObj (Γ.obj κ.face3.edge0) (Γ.obj κ.face0.edge0)) ⟶ Γ.obj κ.face1.edge1) :=
  (assocLeft M (Γ.hom κ.face3) (Γ.hom κ.face1), assocRight M (Γ.hom κ.face0) (Γ.hom κ.face2))

/-- The state label at a tetrahedron from which the 2-morphisms of a sign start: `[(012)3]` for
the sign `true` and `[0(123)]` for the sign `false`. -/
def signLabel (s : Bool) (κ : K.OrdTetrahedron) :=
  cond s (Γ.assocLabels κ).1 (Γ.assocLabels κ).2

/-- The *associator state spaces* `V⁺(Γ, κ)` and `V⁻(Γ, κ)` of a state `Γ` at a tetrahedron
`κ`, as the space `V^s(Γ, κ)` of a sign `s`: for `s = true` the positive associator state
space `V⁺(Γ, κ)`, the 2-morphisms from `[(012)3]` to `[0(123)]`, and for `s = false` the
negative associator state space `V⁻(Γ, κ)`, the 2-morphisms from `[0(123)]` to `[(012)3]`.
Both are hom-spaces of the category of 1-morphisms from `[01] □ [12] □ [23]` to `[03]`, and so
vector spaces when that category is linear over a field.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.64 -/
abbrev AssocSpace (s : Bool) (κ : K.OrdTetrahedron) : Type w :=
  Γ.signLabel s κ ⟶ Γ.signLabel (!s) κ

variable {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)]

variable [IsAlgClosed k] (h : M.IsPrefusion k) {P : M.PlanarPivotal} (S : Pivotal P)

/-- The *pairing* `⟨·,·⟩_{Γ,κ}` of the associator state spaces `V⁻(Γ, κ)` and `V⁺(Γ, κ)` of a
state `Γ` of a spherical prefusion 2-category at a tetrahedron `κ`: the trace pairing of the
2-morphisms between `[0(123)]` and `[(012)3]`, which sends `α` in `V⁻` and `β` in `V⁺` to the
trace of the composite of `β` followed by `α`.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.64
See more: douglas-reutter-fusion-2-categories-4-manifolds p.72
See more: douglas-reutter-fusion-2-categories-4-manifolds p.74 -/
noncomputable def pairing (κ : K.OrdTetrahedron) :
    Γ.AssocSpace false κ →ₗ[k] Γ.AssocSpace true κ →ₗ[k] k :=
  h.tracePairing S ((Γ.assocLabels κ).2) ((Γ.assocLabels κ).1)

end State

end DouglasReutter
