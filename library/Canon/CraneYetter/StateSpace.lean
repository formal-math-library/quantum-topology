/-
The state space of the Crane–Yetter theory of a triangulated three-manifold.
-/
import Canon.CraneYetter.InvariantValue
import Canon.FiniteGauge.Cylinder

/-!
# The state space of the Crane–Yetter theory

The state sum of Crane, Kauffman and Yetter, evaluated on a triangulated cylinder over a
triangulated closed oriented 3-manifold with the states of both ends held fixed, is an operator
on the functions of the states of the manifold. The space that the theory assigns to the
manifold is the image of this operator.

A state of the 3-manifold labels every triangle by a simple object and picks a vector of a basis
of the fusion space at every tetrahedron, as for `CraneYetter.IsInvariantValue`. The bases depend
only on the four labels, so that the two ends of a cylinder carry the bases of the manifold.

## Main definitions

* `CraneYetter.State`: the states of a triangulated 3-manifold.
* `CraneYetter.IsSimpleLabelling`: the labels are the simple objects of a semisimple ribbon
  category.
* `CraneYetter.cylinderOperator`: the state sum of a cylinder as an operator on their functions.
* `CraneYetter.stateSpace`: its image.
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex

universe w v u w'

namespace CraneYetter

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {T : TriangulationB X}
  {W : TriangulationB Y}

/-- The image of an ordered triangle under an order embedding of vertices that maps simplices to
simplices. -/
def mapTriangle (φ : Fin T.numVertices ↪o Fin W.numVertices)
    (hφ : ∀ s ∈ T.faces, s.map φ.toEmbedding ∈ W.faces)
    (t : T.complex.toPreAbstractSimplicialComplex.OrdTriangle) :
    W.complex.toPreAbstractSimplicialComplex.OrdTriangle :=
  ⟨(φ t.1.1, φ t.1.2.1, φ t.1.2.2), φ.strictMono t.2.1, φ.strictMono t.2.2.1, by
    have h := hφ _ t.2.2.2
    simp only [Finset.map_insert, Finset.map_singleton] at h
    exact h⟩

/-- The image of an ordered tetrahedron under an order embedding of vertices that maps simplices
to simplices. -/
def mapTetrahedron (φ : Fin T.numVertices ↪o Fin W.numVertices)
    (hφ : ∀ s ∈ T.faces, s.map φ.toEmbedding ∈ W.faces)
    (t : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron) :
    W.complex.toPreAbstractSimplicialComplex.OrdTetrahedron :=
  ⟨(φ t.1.1, φ t.1.2.1, φ t.1.2.2.1, φ t.1.2.2.2), φ.strictMono t.2.1, φ.strictMono t.2.2.1,
    φ.strictMono t.2.2.2.1, by
      have h := hφ _ t.2.2.2.2
      simp only [Finset.map_insert, Finset.map_singleton] at h
      exact h⟩

/-- The states of a triangulated 3-manifold for the labels `I` and index sets `ι a b c d` of the
bases at a tetrahedron with labels `a`, `b`, `c`, `d` on the faces opposite to its fourth,
second, third and first vertex: a label on every triangle and an index at every tetrahedron. -/
abbrev State (T : TriangulationB X) {I : Type*} (ι : I → I → I → I → Type*) : Type _ :=
  Σ l : T.complex.toPreAbstractSimplicialComplex.OrdTriangle → I,
    ∀ τ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
      ι (l τ.face3) (l τ.face1) (l τ.face2) (l τ.face0)

/-- A triangulation has finitely many states for finitely many labels and finite bases. -/
noncomputable instance {I : Type*} [Finite I] {ι : I → I → I → I → Type*}
    [∀ a b c d, Finite (ι a b c d)] : Fintype (State T ι) :=
  have : Finite T.complex.toPreAbstractSimplicialComplex.OrdTriangle := Subtype.finite
  have : Finite T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron := Subtype.finite
  Fintype.ofFinite _

/-- The restriction of a state to an embedded triangulation. -/
def restrictState {I : Type*} {ι : I → I → I → I → Type*}
    (φ : Fin T.numVertices ↪o Fin W.numVertices)
    (hφ : ∀ s ∈ T.faces, s.map φ.toEmbedding ∈ W.faces) (s : State W ι) : State T ι :=
  ⟨fun t => s.1 (mapTriangle φ hφ t), fun τ => s.2 (mapTetrahedron φ hφ τ)⟩

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- The objects `S` are the labels of the theory: `C` with the twist `θ` is a semisimple ribbon
category over `k` with bilinear tensor product, the `S a` are simple objects, one in each
isomorphism class, and their endomorphisms are the scalars.

In a premodular category, where `CraneYetter.stateSpace` takes its labels, every object is then a
direct sum of labels and there are no nonzero maps between different ones
(`CraneYetter.isSimpleLabelling_iff_exists_iso_biproduct`). Over an algebraically closed field the
condition says there exactly that the labels represent the isomorphism classes of the objects with
scalar endomorphisms (`CraneYetter.isSimpleLabelling_iff_of_isPremodular`). -/
def IsSimpleLabelling (θ : 𝟭 C ≅ 𝟭 C) {I : Type*} (S : I → C) : Prop :=
  IsRibbon θ ∧ (∃ _ : MonoidalPreadditive C, MonoidalLinear k C) ∧ IsSemisimple C ∧
    (∀ a, Simple (S a)) ∧ (∀ a b, Nonempty (S a ≅ S b) → a = b) ∧
    (∀ X : C, Simple X → ∃ a, Nonempty (X ≅ S a)) ∧
    ∀ a, Module.finrank k (S a ⟶ S a) = 1

open Classical in
/-- The state sum of an oriented triangulated cylinder `Z` over `T` as an operator on the
functions of the states of `T`, from the bottom end to the top end:

`(Z f) γ = D^((V - v) - (E - e)) ∑_s ∏_t d(l t) ∏_ξ 15j_ξ(s) f(s at the bottom)`,

over the states `s` of the cylinder that are `γ` at the top. The product of the dimensions leaves
out the triangles of the top end, and `V`, `v`, `E`, `e` count the vertices and the edges of the
cylinder and of `T`, so that stacking cylinders multiplies their operators. -/
noncomputable def cylinderOperator (θ : 𝟭 C ≅ 𝟭 C) {I : Type*} (S : I → C)
    {ι : I → I → I → I → Type*}
    (B : ∀ a b c d, Module.Basis (ι a b c d) k (S a ⊗ S b ⟶ S c ⊗ S d))
    (Z : T.Cylinder) {o : T.Orientation 3} (ε : Z.Orientation o) :
    Matrix (State T ι) (State T ι) k :=
  Matrix.of fun γ β =>
    (∑ᶠ a : I, ribbonScalarDim k θ (S a) ^ 2) ^
        (((Z.toTriangulationB.numVertices : ℤ) - T.numVertices) -
          ((Nat.card Z.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdEdge : ℤ) -
            Nat.card T.complex.toPreAbstractSimplicialComplex.OrdEdge)) *
      ∑ᶠ s : State Z.toTriangulationB ι,
        if restrictState Z.top Z.top_mem s = γ ∧ restrictState Z.bottom Z.bottom_mem s = β then
          (∏ᶠ t : Z.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdTriangle,
              if t ∈ Set.range (mapTriangle Z.top Z.top_mem) then 1
              else ribbonScalarDim k θ (S (s.1 t))) *
            ∏ᶠ ξ : Z.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdFourSimplex,
              IsInvariantValue.symbol k θ S
                (fun l τ => B (l τ.face3) (l τ.face1) (l τ.face2) (l τ.face0)) s.1 s.2 ξ
                (∃ t : Z.toTriangulationB.Simplex 4,
                  (∀ i, t.vertex i = ξ.toFun i) ∧ ε.sign t = 1)
        else 0

open Classical in
/-- The state space of the Crane–Yetter theory of the premodular category `C` with twist `θ` on a
triangulated closed oriented 3-manifold: for the simple objects `S` of `C`
(`CraneYetter.IsSimpleLabelling`), bases `B` of the fusion spaces and a triangulated cylinder `Z`
with orientation `ε` over the triangulation `T` oriented by `o`, the image of the state sum of
the cylinder, among the functions of the states of `T`.

Convention: finitely many simples, scalar End; only Homs of ⊗s of two simples enter. For simple unit, closed oriented 3-manifolds; negative powers of D=0 are 0. Image of cylinder sum, top factors left out; bases and cylinder change it only up to iso (a theorem). 

For a unitary premodular category the space depends on the manifold alone, up to isomorphism: two
triangulations of class `C¹` of homeomorphic manifolds, product cylinders over them and any bases
give isomorphic spaces (`LatticeConjectures.nonempty_stateSpace_linearEquiv_of_homeomorph`), and for
a smooth manifold they are its skein module
(`LatticeConjectures.nonempty_stateSpace_linearEquiv_skeinModule`). In every premodular category
over `ℂ` other bases of the fusion spaces give a space of the same dimension, on the prism over a
triangulation of class `C¹` (`LatticeConjectures.finrank_stateSpace_prism_eq_of_bases`). For a
unitary category the state sum of a product cylinder is idempotent
(`LatticeConjectures.isIdempotentElem_cylinderOperator`), so the space consists of the functions
that it fixes, and its trace is the dimension of the space
(`LatticeConjectures.finrank_stateSpace_eq_trace`).

See more: crane-kauffman-yetter-state-sum p.39
See more: barenz-barrett-dichromatic-state-sum p.50 -/
noncomputable def stateSpace (θ : 𝟭 C ≅ 𝟭 C) {I : Type*} [Finite I] (S : I → C)
    (_hS : IsSimpleLabelling k θ S) {ι : I → I → I → I → Type*} [∀ a b c d, Finite (ι a b c d)]
    (B : ∀ a b c d, Module.Basis (ι a b c d) k (S a ⊗ S b ⟶ S c ⊗ S d))
    (Z : T.Cylinder) {o : T.Orientation 3} (ε : Z.Orientation o)
    (_hC : IsPremodular k θ := by assumption) :
    ModuleCat k :=
  ModuleCat.of k (LinearMap.range (Matrix.toLin' (cylinderOperator k θ S B Z ε)))

end CraneYetter
