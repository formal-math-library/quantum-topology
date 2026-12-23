/-
Tests for the state sum of Crane, Kauffman and Yetter on a triangulation of an oriented
4-manifold.
-/
import Canon.CraneYetter.FifteenJ.Witnesses.EndCrossing
import Canon.CraneYetter.Invariant
import Canon.Lemmas.CraneYetter.Balance
import Canon.Lemmas.CraneYetter.Colouring
import Canon.Lemmas.CraneYetter.NoTriangles
import Canon.Lemmas.CraneYetter.SimplexBoundary
import Canon.Lemmas.CraneYetter.QuantumSl2
import Canon.Lemmas.CraneYetter.Representatives
import Canon.Lemmas.CraneYetter.Unit
import Canon.Lemmas.CraneYetter.Vec
import Canon.Lemmas.CraneYetter.VecG
import Canon.Lemmas.FurtherTheory.CraneYetter.CyclicThreeSum
import Canon.Lemmas.FurtherTheory.CraneYetter.ProjectivePlaneValue
import Canon.Lemmas.FurtherTheory.SmoothTriangulation.Exists
import Canon.Lemmas.Manifold.SphereTriangulation
import Canon.Lemmas.FurtherProofs.CraneYetter.NonsplitRepresentatives
import Canon.Lemmas.StateSum.Examples
import Canon.Lemmas.TensorCat.RibbonScalarDim
import Canon.Lemmas.TensorCat.VecG.Modular
import Canon.Lemmas.Triangulation.FundamentalOrientation
import Canon.Lemmas.Triangulation.OrientationCycle
import Canon.Lemmas.Triangulation.SimplexBoundaryOrientation
import Canon.Lemmas.Triangulation.SubdividedEdge
import Canon.Manifold.FundamentalCycle.Sanity
import Canon.StateSum.ManifoldInvariant.Sanity
import Mathlib.Algebra.Field.ZMod

/-!
# Tests for the Crane–Yetter state sum

The relation `CraneYetter.IsStateSum` of being a state sum of a triangulation of an oriented
manifold and the sum `CraneYetter.IsStateSum.stateSum` it is built from are tested as follows.

* An ordered 4-simplex of the complex of a triangulation is the increasing enumeration of
  the vertices of exactly one 4-simplex of the triangulation; its sign is the one that the
  generalised 15j symbol reads (the sign convention is tested with `CraneYetter.fifteenJ`).
* The boundary of the 5-simplex, which triangulates a 4-sphere: its ordered 4-simplices omit
  one vertex each.
* Values of the sum. A triangulation without triangles has the state sum `N ^ (n₀ - n₁)`:
  `1` for the empty triangulation, `N ^ 2` for the two end points of a segment, `1` for the
  boundary of a triangle, and `N` both for the unit interval as one edge and for its
  subdivision into two edges. With the unit object on every label an oriented triangulation
  of dimension four has the state sum `(d²) ^ (n₀ - n₁) d ^ n₂ d⁻¹ ^ n₃ d ^ n₄`, where `d`
  is the dimension of the unit object, when the category is semisimple and the twist a
  ribbon structure, or when there are no 4-simplices. For the pointed category of a
  bicharacter on a finite abelian group `G` the boundary of the 5-simplex has the state sum
  `|G|`, whichever bases are used.
* One tetrahedron and the fusion rules. For a pre-modular category over an algebraically
  closed field with `N ≠ 0`, a simple object `S a` in each class and any bases, a space
  triangulated by one tetrahedron has the state sum `∑_a dim S a`: the weights add up to
  `N ^ (4 - 6) ∑_t (∑_{p,r} N_{pr}^t dim S p dim S r)² (dim S t)⁻¹`, and
  `∑_{p,r} N_{pr}^t dim S p dim S r = N dim S t` for the multiplicities `N_{pr}^t` of the
  fusion rules. For quantum `sl₂` at `q = exp(2πi/8)`, whose simple objects have the
  dimensions `1`, `√2`, `1`, this is `2 + √2`.
* The crossings at the ends of the dumbbells. For a pre-modular category and simple objects
  with the scalars as endomorphisms, the state sum is unchanged when the legs of every
  dumbbell meet its basis vectors through the inverse of the braiding in the opposite order
  instead of the braiding that the 15j symbol uses, at the upper ends, at the lower ends or
  at both.
* What a manifold with a triangulation that has a state sum must be: of dimension four,
  compact, and with a fundamental cycle without boundary; and the category must be
  pre-modular with `N ≠ 0` and simple objects with non-zero dimensions and the scalars as
  endomorphisms. So the triangulations of Euclidean 4-space and of the manifolds of dimension
  three have no state sum; and graded vector spaces of the group of order two in characteristic
  two, where `N = 2 = 0`, and the real representations of the group of fourth roots of unity,
  one of which has the complex numbers as endomorphisms, have no state sum at all.
* The state sum of any oriented triangulation whose chain is a fundamental cycle is a state
  sum of that triangulation, whichever representatives and bases are used.
* Reversing the orientation of the manifold: the state sums of a triangulation of the
  reversed manifold are its state sums for the manifold itself taken with all the signs
  reversed, so with each network replaced by its mirror image.
* A pre-modular category with one class of simple objects gives every state sum the value
  `1`, so that any two state sums of any two triangulations of an oriented manifold agree:
  here the independence of the choices is proved. For finite-dimensional vector spaces every
  oriented triangulation of dimension four whose chain is a fundamental cycle has the state
  sum `1` and no other.
* The empty manifold of dimension four: its triangulation has the state sum `1` and no
  other, for every pre-modular category with representatives as the definition asks: for
  finite-dimensional vector spaces with the trivial twist, for the graded vector spaces
  of a finite abelian group with the twist of a character with values `±1`, whose simple
  objects have the dimensions `±1`, exactly when the order of the group is not zero in the
  field, and for quantum `sl₂` over the complex numbers at `q = exp(2πi/8)`.
* The 4-sphere with its standard orientation, triangulated by the boundary of the 5-simplex:
  the state sum of that boundary is a state sum of this triangulation; for
  finite-dimensional vector spaces its state sum is `1` and no other; for the graded vector
  spaces of a finite abelian group the triangulation has a state sum exactly when the order
  of the group is not zero in the field; for quantum `sl₂` at `q = exp(2πi/8)` it has one.
* The complex projective plane, which tells its two orientations apart: for the graded vector
  spaces of `ℤ/3` with the twists `1`, `ω`, `ω`, where `ω = exp(2πi/3)`, some triangulation has
  the state sum `3 (1 + 2 ω)` and no other for the complex orientation, and `3 (1 + 2 ω²)` and no
  other for the reversed one.
-/

namespace CraneYetter

universe w v u w'

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex
open scoped Manifold

section OrdFourSimplex

variable {X : Type w} [TopologicalSpace X] {T : TriangulationB X}

/-- An ordered 4-simplex of the complex of a triangulation is the increasing enumeration of the
vertices of one and only one 4-simplex of the triangulation. -/
theorem existsUnique_simplex_vertex_eq
    (ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex) :
    ∃! s : T.Simplex 4, ∀ i, s.vertex i = ξ.toFun i := by
  have h : ∀ i, (ordFourSimplexEquiv.symm ξ).vertex i = ξ.toFun i := fun i => by
    rw [← toFun_ordFourSimplexEquiv, Equiv.apply_symm_apply]
  exact ⟨ordFourSimplexEquiv.symm ξ, h, fun _ hs =>
    simplex_eq_of_vertex_eq fun i => (hs i).trans (h i).symm⟩

end OrdFourSimplex

section SimplexBoundary

open TriangulationB.simplexBoundaryB

/-- The vertices of the ordered 4-simplex of the boundary of the 5-simplex that omits the
vertex `a` are the vertices other than `a`, in increasing order. -/
theorem toFun_ordFourSimplexEquiv_facet (a : Fin 6) (i : Fin 5) :
    (ordFourSimplexEquiv (facet (n := 4) a)).toFun i = a.succAbove i := by
  rw [toFun_ordFourSimplexEquiv, facet_vertex]

/-- Every ordered 4-simplex of the boundary of the 5-simplex omits exactly one vertex. -/
theorem exists_eq_ordFourSimplexEquiv_facet
    (ξ : (TriangulationB.simplexBoundaryB 4).complex.toPreAbstractSimplicialComplex.OrdFourSimplex) :
    ∃ a : Fin 6, ξ = ordFourSimplexEquiv (facet (n := 4) a) := by
  obtain ⟨s, rfl⟩ := ordFourSimplexEquiv.surjective ξ
  exact ⟨(facetEquiv 4).symm s, by rw [← facetEquiv_apply, Equiv.apply_symm_apply]⟩

end SimplexBoundary

section StateSum

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  {X : Type*} [TopologicalSpace X] {T : TriangulationB X}

/-- Value. A triangulation without triangles has the state sum `N ^ (n₀ - n₁)`, where `N` adds
up the squared dimensions of the objects of the labels and `n₀`, `n₁` count the vertices and
the edges: it has one colouring, the empty one, and no triangle, tetrahedron or 4-simplex
contributes. -/
theorem stateSum_of_isEmpty_ordTriangle (θ : 𝟭 C ≅ 𝟭 C) {I : Type*} (S : I → C)
    {ι : I → I → I → Type*} (B : ∀ a b c : I, Module.Basis (ι a b c) k (S a ⊗ S b ⟶ S c))
    (oT : T.Orientation 4) [IsEmpty T.complex.toPreAbstractSimplicialComplex.OrdTriangle] :
    IsStateSum.stateSum k θ S B oT = (∑ᶠ a : I, ribbonScalarDim k θ (S a) ^ 2) ^
      ((T.numVertices : ℤ) -
        (Nat.card T.complex.toPreAbstractSimplicialComplex.OrdEdge : ℤ)) := by
  have := StateSum.isEmpty_ordTetrahedron_of_isEmpty_ordTriangle
    (K := T.complex.toPreAbstractSimplicialComplex)
  have := isEmpty_ordFourSimplex_of_isEmpty_ordTriangle
    (K := T.complex.toPreAbstractSimplicialComplex)
  let _ := Colouring.uniqueOfIsEmpty (K := T.complex.toPreAbstractSimplicialComplex) (I := I)
    (ι := ι)
  have hv : {v : Fin T.numVertices | ({v} : Finset _) ∈ T.complex.faces} = Set.univ :=
    Set.eq_univ_of_forall fun v => T.singleton_mem v
  rw [IsStateSum.stateSum, finsum_unique, finprod_of_isEmpty, finprod_of_isEmpty,
    finprod_of_isEmpty, mul_one, mul_one, mul_one, hv, Set.ncard_univ, Nat.card_fin]

/-- Value. A triangulation without faces has the state sum `1`: it has one colouring, the
empty one, whose weight is `N ^ 0` times empty products. -/
theorem stateSum_eq_one_of_faces_eq_empty (θ : 𝟭 C ≅ 𝟭 C) {I : Type*} (S : I → C)
    {ι : I → I → I → Type*} (B : ∀ a b c : I, Module.Basis (ι a b c) k (S a ⊗ S b ⟶ S c))
    (oT : T.Orientation 4) (hT : T.complex.faces = ∅) : IsStateSum.stateSum k θ S B oT = 1 := by
  have hno : ∀ s ∈ T.complex.toPreAbstractSimplicialComplex.faces, s.card ≤ 1 := fun s hs => by
    rw [hT] at hs
    exact absurd hs (Set.notMem_empty s)
  have := StateSum.isEmpty_ordEdge_of_card_le_one hno
  have := isEmpty_ordTriangle_of_card_le_two fun s hs => (hno s hs).trans one_le_two
  have hv : T.numVertices = 0 := by
    by_contra h0
    have hv' : ({⟨0, Nat.pos_of_ne_zero h0⟩} : Finset (Fin T.numVertices)) ∈ T.complex.faces :=
      T.singleton_mem _
    rw [hT] at hv'
    exact hv'
  rw [stateSum_of_isEmpty_ordTriangle, Nat.card_of_isEmpty, hv]
  simp

/-- Value. The two end points of a segment, the boundary of the 1-simplex, have the state sum
`N ^ 2`: the vertices contribute the positive powers of `N`. -/
theorem stateSum_simplexBoundary_zero (θ : 𝟭 C ≅ 𝟭 C) {I : Type*} (S : I → C)
    {ι : I → I → I → Type*} (B : ∀ a b c : I, Module.Basis (ι a b c) k (S a ⊗ S b ⟶ S c))
    (oT : (TriangulationB.simplexBoundaryB 0).Orientation 4) :
    IsStateSum.stateSum k θ S B oT = (∑ᶠ a : I, ribbonScalarDim k θ (S a) ^ 2) ^ 2 := by
  have hcard : ∀ s ∈ (TriangulationB.simplexBoundaryB 0).complex.faces, s.card ≤ 1 :=
    fun s hs => by
      have h2 : s.card < Fintype.card (Fin 2) :=
        Finset.card_lt_card (Finset.ssubset_univ_iff.2 hs.2)
      rw [Fintype.card_fin] at h2
      omega
  have := StateSum.isEmpty_ordEdge_of_card_le_one hcard
  have := isEmpty_ordTriangle_of_card_le_two fun s hs => (hcard s hs).trans one_le_two
  have hn : (TriangulationB.simplexBoundaryB 0).numVertices = 2 := rfl
  rw [stateSum_of_isEmpty_ordTriangle, Nat.card_of_isEmpty, hn]
  norm_num

/-- Value. The boundary of a triangle, a circle with three vertices and three edges, has the
state sum `N ^ (3 - 3) = 1`: the edges contribute the negative powers of `N`. -/
theorem stateSum_simplexBoundary_one (θ : 𝟭 C ≅ 𝟭 C) {I : Type*} (S : I → C)
    {ι : I → I → I → Type*} (B : ∀ a b c : I, Module.Basis (ι a b c) k (S a ⊗ S b ⟶ S c))
    (oT : (TriangulationB.simplexBoundaryB 1).Orientation 4) :
    IsStateSum.stateSum k θ S B oT = 1 := by
  have hcard : ∀ s ∈ (TriangulationB.simplexBoundaryB 1).complex.faces, s.card ≤ 2 :=
    fun s hs => by
      have h2 : s.card < Fintype.card (Fin 3) :=
        Finset.card_lt_card (Finset.ssubset_univ_iff.2 hs.2)
      rw [Fintype.card_fin] at h2
      omega
  have := isEmpty_ordTriangle_of_card_le_two hcard
  have hn : (TriangulationB.simplexBoundaryB 1).numVertices = 3 := rfl
  have he : Nat.card
      (TriangulationB.simplexBoundaryB 1).complex.toPreAbstractSimplicialComplex.OrdEdge = 3 := by
    have e : (TriangulationB.simplexBoundaryB 1).complex.toPreAbstractSimplicialComplex.OrdEdge ≃
        {p : Fin 3 × Fin 3 // p.1 < p.2} :=
      { toFun := fun e => ⟨e.1, e.2.1⟩
        invFun := fun p => ⟨p.1, p.2, Finset.insert_nonempty _ _, fun h => by
          have h1 : ({p.1.1, p.1.2} : Finset (Fin 3)).card = Fintype.card (Fin 3) :=
            congrArg Finset.card h
          rw [Fintype.card_fin] at h1
          have h2 := Finset.card_le_two (a := p.1.1) (b := p.1.2)
          omega⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card]
    decide
  rw [stateSum_of_isEmpty_ordTriangle, he, hn]
  simp

/-- Value (a subdivision). The unit interval is triangulated by one edge, through the map
sending the point with barycentric coordinates `(1 - t, t)` to `t`, and by two edges with the
vertices at `0`, `1 / 2` and `1`, through the map `(x₀, x₁, x₂) ↦ x₁ / 2 + x₂`, affine on each
edge. The second triangulation subdivides the first, with three vertices against two, and
the two have the same state sum `N ^ (3 - 2) = N ^ (2 - 1) = N`: the power of `N` does not
see the subdivision of an edge. -/
theorem exists_stateSum_subdivision_unitInterval (θ : 𝟭 C ≅ 𝟭 C) {I : Type*}
    (S : I → C) {ι : I → I → I → Type*}
    (B : ∀ a b c : I, Module.Basis (ι a b c) k (S a ⊗ S b ⟶ S c)) :
    ∃ (K : AbstractSimplicialComplex (Fin 3)) (g : K.stdRealization ≃ₜ unitInterval)
      (h : (⊤ : AbstractSimplicialComplex (Fin 2)).stdRealization ≃ₜ unitInterval),
      K.faces = {s | s.Nonempty ∧ (s ⊆ {0, 1} ∨ s ⊆ {1, 2})} ∧
        (∀ x, (g x : ℝ) = (x : Fin 3 → ℝ) 1 / 2 + (x : Fin 3 → ℝ) 2) ∧
        (∀ y, (h y : ℝ) = (y : Fin 2 → ℝ) 1) ∧
        ∀ (oT : (TriangulationB.ofHomeomorph K g).Orientation 4)
          (oT' : (TriangulationB.ofHomeomorph ⊤ h).Orientation 4),
          IsStateSum.stateSum k θ S B oT = ∑ᶠ a : I, ribbonScalarDim k θ (S a) ^ 2 ∧
            IsStateSum.stateSum k θ S B oT' = ∑ᶠ a : I, ribbonScalarDim k θ (S a) ^ 2 := by
  refine ⟨TriangulationB.twoEdges, TriangulationB.twoEdgesHomeomorph,
    TriangulationB.edgeHomeomorph, TriangulationB.faces_twoEdges,
    TriangulationB.coe_twoEdgesHomeomorph, TriangulationB.coe_edgeHomeomorph,
    fun oT oT' => ⟨?_, ?_⟩⟩
  · have hcard : ∀ s ∈ (TriangulationB.ofHomeomorph TriangulationB.twoEdges
        TriangulationB.twoEdgesHomeomorph).complex.faces, s.card ≤ 2 := by
      rintro s ⟨-, h | h⟩
      · exact (Finset.card_le_card h).trans Finset.card_le_two
      · exact (Finset.card_le_card h).trans Finset.card_le_two
    have := isEmpty_ordTriangle_of_card_le_two hcard
    have hn : (TriangulationB.ofHomeomorph TriangulationB.twoEdges
        TriangulationB.twoEdgesHomeomorph).numVertices = 3 := rfl
    have he : Nat.card (TriangulationB.ofHomeomorph TriangulationB.twoEdges
        TriangulationB.twoEdgesHomeomorph).complex.toPreAbstractSimplicialComplex.OrdEdge =
        2 := by
      have e : (TriangulationB.ofHomeomorph TriangulationB.twoEdges
          TriangulationB.twoEdgesHomeomorph).complex.toPreAbstractSimplicialComplex.OrdEdge ≃
          {p : Fin 3 × Fin 3 // p.1 < p.2 ∧ (({p.1, p.2} : Finset (Fin 3)).Nonempty ∧
            (({p.1, p.2} : Finset (Fin 3)) ⊆ {0, 1} ∨
              ({p.1, p.2} : Finset (Fin 3)) ⊆ {1, 2}))} :=
        Equiv.refl _
      rw [Nat.card_congr e, Nat.card_eq_fintype_card]
      decide
    rw [stateSum_of_isEmpty_ordTriangle, he, hn]
    norm_num
  · have hcard : ∀ s ∈ (TriangulationB.ofHomeomorph ⊤
        TriangulationB.edgeHomeomorph).complex.faces, s.card ≤ 2 :=
      fun s _ => (Finset.card_le_univ s).trans (by rw [Fintype.card_fin])
    have := isEmpty_ordTriangle_of_card_le_two hcard
    have hn : (TriangulationB.ofHomeomorph ⊤ TriangulationB.edgeHomeomorph).numVertices = 2 :=
      rfl
    have he : Nat.card (TriangulationB.ofHomeomorph ⊤
        TriangulationB.edgeHomeomorph).complex.toPreAbstractSimplicialComplex.OrdEdge = 1 := by
      have e : (TriangulationB.ofHomeomorph ⊤
          TriangulationB.edgeHomeomorph).complex.toPreAbstractSimplicialComplex.OrdEdge ≃
          {p : Fin 2 × Fin 2 // p.1 < p.2} :=
        { toFun := fun e => ⟨e.1, e.2.1⟩
          invFun := fun p => ⟨p.1, p.2, Finset.insert_nonempty _ _⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Nat.card_congr e, Nat.card_eq_fintype_card]
      decide
    rw [stateSum_of_isEmpty_ordTriangle, he, hn]
    norm_num

end StateSum

section Values

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- Value (homogeneity). Let every label carry the unit object, whose endomorphisms are the
scalars, let there be one label and one vector in each basis, and let `d` be the dimension
of the unit object for the automorphism `θ`. For every oriented triangulation of dimension
four with `n₀` vertices, `n₁` edges, `n₂` triangles, `n₃` tetrahedra and `n₄` 4-simplices,
if the category is semisimple and `θ` is a ribbon structure (then `d = 1`), or if there are
no 4-simplices, the state sum is `(d²) ^ (n₀ - n₁) d ^ n₂ d⁻¹ ^ n₃ d ^ n₄`: a triangle
contributes `d`, a tetrahedron `d⁻¹`, and the 15j symbols contribute `d` each, the scalars
of the two dumbbells of a tetrahedron, one in each of the two 4-simplices that contain it,
being inverse to each other whichever bases are used. -/
theorem stateSum_unit [MonoidalPreadditive C] [MonoidalLinear k C] {I : Type*} [Unique I]
    {ι : I → I → I → Type*} [∀ a b c, Unique (ι a b c)]
    (B : ∀ a b c : I, Module.Basis (ι a b c) k (𝟙_ C ⊗ 𝟙_ C ⟶ 𝟙_ C))
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C)))) (θ : 𝟭 C ≅ 𝟭 C)
    {X : Type*} [TopologicalSpace X] {T : TriangulationB X} (oT : T.Orientation 4)
    (h : IsSemisimple C ∧ IsRibbon θ ∨
      IsEmpty T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex)
    (d : k) (hd : ribbonScalarDim k θ (𝟙_ C) = d) :
    IsStateSum.stateSum k θ (fun _ : I => 𝟙_ C) B oT =
      (d ^ 2) ^
          ((T.numVertices : ℤ) -
            (Nat.card T.complex.toPreAbstractSimplicialComplex.OrdEdge : ℤ)) *
        d ^ Nat.card T.complex.toPreAbstractSimplicialComplex.OrdTriangle *
        d⁻¹ ^ Nat.card T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron *
        d ^ Nat.card T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex := by
  subst hd
  have := Colouring.unique (K := T.complex.toPreAbstractSimplicialComplex) (I := I) (ι := ι)
  have hv : {v : Fin T.numVertices |
      ({v} : Finset _) ∈ T.complex.toPreAbstractSimplicialComplex.faces} = Set.univ :=
    Set.eq_univ_of_forall fun v => T.singleton_mem v
  have h15 : ∀ c : Colouring T.complex.toPreAbstractSimplicialComplex I ι,
      ∏ᶠ ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex,
          fifteenJ k θ (fun _ : I => 𝟙_ C) B oT c ξ =
        ribbonScalarDim k θ (𝟙_ C) ^
          Nat.card T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex := by
    intro c
    rcases h with ⟨hC, hθ⟩ | hempty
    · exact finprod_fifteenJ_unit k B hunit oT c hθ
    · rw [finprod_of_isEmpty, Nat.card_of_isEmpty, pow_zero]
  unfold IsStateSum.stateSum
  rw [finsum_unique, finsum_unique, h15,
    finprod_const_eq_pow_card, finprod_const_eq_pow_card, hv, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin]

end Values

section Tetrahedron

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- Value (one tetrahedron, by the fusion rules). Let the category be pre-modular over an
algebraically closed field, with a simple object `S a` in each class `a` of simple objects,
any bases, and `N ≠ 0`. A space triangulated by one tetrahedron, which has four vertices, six
edges, four triangles and no 4-simplex, has the state sum `∑_a dim S a`, the sum of the
dimensions of the simple objects. Indeed the weights of the colourings add up to
`N ^ (4 - 6) ∑_t (∑_{p,r} N_{pr}^t dim S p dim S r)² (dim S t)⁻¹`, where `N_{pr}^t` is the
dimension of the space of morphisms `S p ⊗ S r ⟶ S t`, and
`∑_{p,r} N_{pr}^t dim S p dim S r = N dim S t`, because the dimension is additive over
direct sums, multiplicative over tensor products and the same for an object and its dual. -/
theorem stateSum_tetrahedron {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsPremodular k θ) (S : SimpleClass C → C)
    (hS : ∀ a, ∃ _ : Simple (S a), SimpleClass.mk (S a) = a)
    {ι : SimpleClass C → SimpleClass C → SimpleClass C → Type*}
    (B : ∀ a b c : SimpleClass C, Module.Basis (ι a b c) k (S a ⊗ S b ⟶ S c))
    (hN : (∑ᶠ a, ribbonScalarDim k θ (S a) ^ 2) ≠ 0) {X : Type*} [TopologicalSpace X]
    (h : (⊤ : AbstractSimplicialComplex (Fin 4)).stdRealization ≃ₜ X)
    (oT : (TriangulationB.ofHomeomorph ⊤ h).Orientation 4) :
    IsStateSum.stateSum k θ S B oT = ∑ᶠ a, ribbonScalarDim k θ (S a) := by
  have hC : IsFusion k C := hθ.1
  refine (tetrahedron.finsum_colouring_of_isRibbon hθ.2
    (SimpleClass.nonempty_iso_out_of_mk_eq hS) B _
    (fun t => (ribbonScalarDim k θ (S t))⁻¹) (fun c ξ => fifteenJ k θ S B oT c ξ)).trans ?_
  rw [tetrahedron.ncard_vertices, tetrahedron.natCard_ordEdge]
  have hz : (∑ᶠ a, ribbonScalarDim k θ (S a) ^ 2) ^ ((4 : ℕ) - (6 : ℕ) : ℤ) *
      (∑ᶠ a, ribbonScalarDim k θ (S a) ^ 2) ^ 2 = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ hN]
    norm_num
  rw [hz, one_mul]
  refine finsum_congr fun t => ?_
  by_cases h0 : ribbonScalarDim k θ (S t) = 0
  · rw [h0]; simp
  · field_simp

/-- Value (quantum `sl₂`). For the quotient category of quantum `sl₂` at `s = exp(2πi/16)`,
that is at `q = s ^ 2 = exp(2πi/8)`, with its twist, which is pre-modular with three classes
of simple objects, of dimensions `1`, `√2`, `1`, so that `N = 4`: with a simple object in each
class and any bases, a space triangulated by one tetrahedron has the state sum `2 + √2`. -/
theorem stateSum_tetrahedron_quantumSl2 {s : ℂˣ}
    (hs : (s : ℂ) = Complex.exp (2 * Real.pi * Complex.I / 16))
    (S : SimpleClass (QuantumSl2.FundamentalQuotient s) → QuantumSl2.FundamentalQuotient s)
    (hS : ∀ a, ∃ _ : Simple (S a), SimpleClass.mk (S a) = a)
    {ι : SimpleClass (QuantumSl2.FundamentalQuotient s) →
      SimpleClass (QuantumSl2.FundamentalQuotient s) →
      SimpleClass (QuantumSl2.FundamentalQuotient s) → Type*}
    (B : ∀ a b c : SimpleClass (QuantumSl2.FundamentalQuotient s),
      Module.Basis (ι a b c) ℂ (S a ⊗ S b ⟶ S c))
    {X : Type*} [TopologicalSpace X]
    (h : (⊤ : AbstractSimplicialComplex (Fin 4)).stdRealization ≃ₜ X)
    (oT : (TriangulationB.ofHomeomorph ⊤ h).Orientation 4) :
    IsStateSum.stateSum ℂ (QuantumSl2.FundamentalQuotient.twist s) S B oT =
      2 + (Real.sqrt 2 : ℂ) := by
  have hS' := SimpleClass.nonempty_iso_out_of_mk_eq hS
  refine (tetrahedron.finsum_colouring_quantumSl2_complex hs hS' B _ (fun x => x⁻¹)
    (fun c ξ => fifteenJ ℂ (QuantumSl2.FundamentalQuotient.twist s) S B oT c ξ)).trans ?_
  rw [tetrahedron.mul_sixteen_mul_eq_iff, tetrahedron.ncard_vertices,
    tetrahedron.natCard_ordEdge,
    tetrahedron.finsum_comp_ribbonScalarDim_quantumSl2_complex hs hS' (fun x => x ^ 2),
    tetrahedron.ofReal_sqrt_two_sq]
  norm_num

/-- Example (the value is attained). The complex numbers have the unit `s = exp(2πi/16)`, the
quotient category of quantum `sl₂` at `s` has a simple object in each class and bases of the
coupling spaces, and the tetrahedron with the vertices `0, 1, 2, 3`, which triangulates its
own realisation and has no 4-simplex, has an orientation of dimension four: with these, the
state sum is `2 + √2`. -/
theorem exists_stateSum_tetrahedron_quantumSl2 :
    ∃ (s : ℂˣ)
      (S : SimpleClass (QuantumSl2.FundamentalQuotient s) → QuantumSl2.FundamentalQuotient s)
      (B : ∀ a b c : SimpleClass (QuantumSl2.FundamentalQuotient s),
        Module.Basis (Fin (Module.finrank ℂ (S a ⊗ S b ⟶ S c))) ℂ (S a ⊗ S b ⟶ S c))
      (oT : (TriangulationB.ofHomeomorph (⊤ : AbstractSimplicialComplex (Fin 4))
        (Homeomorph.refl _)).Orientation 4),
      (s : ℂ) = Complex.exp (2 * Real.pi * Complex.I / 16) ∧
        (∀ a, ∃ _ : Simple (S a), SimpleClass.mk (S a) = a) ∧
        IsStateSum.stateSum ℂ (QuantumSl2.FundamentalQuotient.twist s) S B oT =
          2 + (Real.sqrt 2 : ℂ) := by
  have hs : ((tetrahedron.sixteenthRoot : ℂˣ) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I / 16) := rfl
  obtain ⟨S, B, hS, -⟩ := exists_representatives_quantumSl2 hs
  exact ⟨tetrahedron.sixteenthRoot, S, B, tetrahedron.orientation (Homeomorph.refl _), hs, hS,
    stateSum_tetrahedron_quantumSl2 hs S hS B _ _⟩

end Tetrahedron

section EndCrossing

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- Property (the crossings at the ends of the dumbbells are a harmless choice). For a
pre-modular category and simple objects with the scalars as endomorphisms on the labels,
the state sum of an oriented triangulation is the same sum with the symbols
`CraneYetter.symbolOf` of the 4-simplices in place of the 15j symbols in every weight. In
these symbols the two legs at the upper end of every dumbbell (`up`), at its lower end
(`lo`) or at both meet the basis vector through the inverse of their braiding in the
opposite order, the other crossing of the same two strands. So the state sum does not
depend on the crossing by which `CraneYetter.fifteenJ` joins the legs of a dumbbell to the
basis vectors of a colouring. -/
theorem stateSum_eq_finsum_symbolOf {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsPremodular k θ) {I : Type*}
    (S : I → C) {ι : I → I → I → Type*}
    (B : ∀ a b c : I, Module.Basis (ι a b c) k (S a ⊗ S b ⟶ S c)) (hS : ∀ a, Simple (S a))
    (hend : ∀ a, Module.finrank k (S a ⟶ S a) = 1) {X : Type w'} [TopologicalSpace X]
    {T : TriangulationB X} (oT : T.Orientation 4) (up lo : Bool) :
    IsStateSum.stateSum k θ S B oT =
      ∑ᶠ c : Colouring T.complex.toPreAbstractSimplicialComplex I ι,
        (∑ᶠ a : I, ribbonScalarDim k θ (S a) ^ 2) ^
            ((Set.ncard {v : Fin T.numVertices | ({v} : Finset _) ∈ T.complex.faces} : ℤ) -
              (Nat.card T.complex.toPreAbstractSimplicialComplex.OrdEdge : ℤ)) *
          (∏ᶠ σ : T.complex.toPreAbstractSimplicialComplex.OrdTriangle,
            ribbonScalarDim k θ (S (c.face σ))) *
          (∏ᶠ τ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
            (ribbonScalarDim k θ (S (c.tet τ)))⁻¹) *
          ∏ᶠ ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex,
            symbolOf k θ S B c up lo ξ
              (∃ s : T.Simplex 4, (∀ i, s.vertex i = ξ.toFun i) ∧ oT.sign s = 1) := by
  have hC : IsFusion k C := hθ.1
  have := hC.monoidalPreadditiveB
  have := hC.monoidalLinear
  obtain ⟨t, ht⟩ := exists_units_smul_id_of_simple S θ hS hend
  unfold IsStateSum.stateSum
  refine finsum_congr fun c => ?_
  rw [finprod_fifteenJ_eq_finprod_symbolOf S B oT c hθ.2 t ht up lo]

end EndCrossing

section Relation

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type w'} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {T T' : TriangulationB M} {z z' : k}

/-- Property. A manifold with a triangulation that has a state sum has dimension four. -/
theorem IsStateSum.finrank_eq (h : IsStateSum k θ M o T z) :
    Module.finrank ℝ E = 4 := by
  obtain ⟨S, B, oT, -, -, -, -, -, -, hfc, -⟩ := h
  exact hfc.finrank_eq

omit [IsManifold I 1 M] in
/-- Property. A triangulated manifold is compact: the triangulation is finite. -/
theorem compactSpace_of_triangulation (T : TriangulationB M) : CompactSpace M := by
  have : CompactSpace T.complex.stdRealization := inferInstance
  exact T.toHomeomorph.compactSpace

/-- Property (closed manifolds). A manifold with a triangulation that has a state sum has a
fundamental cycle whose boundary vanishes, not only one whose boundary lies in the boundary
of the manifold: the signed sum of the 4-simplices of an oriented triangulation is a cycle. -/
theorem IsStateSum.exists_isFundamentalCycle_boundary_eq_zero
    (h : IsStateSum k θ M o T z) :
    ∃ c : AlgebraicTopology.singularChain M 4,
      Manifold.IsFundamentalCycle o c ∧ AlgebraicTopology.singularChainBoundary M 4 c = 0 := by
  obtain ⟨S, B, oT, -, -, -, -, -, -, hfc, -⟩ := h
  exact ⟨_, hfc, oT.singularChainBoundary_singularChain⟩

/-- Property. Only pre-modular categories, braided fusion categories with a ribbon structure,
have state sums. -/
theorem IsStateSum.isPremodular (h : IsStateSum k θ M o T z) :
    IsPremodular k θ := by
  obtain ⟨S, B, oT, hθ, -⟩ := h
  exact hθ

/-- Property. Only categories whose dimension `N`, which adds up the squared dimensions of the
simple objects, is not zero have state sums. -/
theorem IsStateSum.premodularDim_ne_zero (h : IsStateSum k θ M o T z) :
    premodularDim k θ ≠ 0 := by
  obtain ⟨S, B, oT, hθ, hS, -, -, -, hN, -⟩ := h
  rw [hθ.premodularDim_eq, premodularDimAux]
  have hcongr : ∀ a : SimpleClass C,
      ribbonScalarDim k θ a.out ^ 2 = ribbonScalarDim k θ (S a) ^ 2 := fun a => by
    obtain ⟨hs, ha⟩ := hS a
    obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso (S a)
    rw [ha] at e
    rw [ribbonScalarDim_eq_of_iso k θ e]
  rwa [finsum_congr hcongr]

/-- Property. When a state sum exists, every simple object has a non-zero dimension. -/
theorem IsStateSum.ribbonScalarDim_ne_zero (h : IsStateSum k θ M o T z)
    (X : C) [Simple X] : ribbonScalarDim k θ X ≠ 0 := by
  obtain ⟨S, B, oT, -, hS, -, -, hdim, -⟩ := h
  obtain ⟨hs, ha⟩ := hS (SimpleClass.mk X)
  obtain ⟨e⟩ := (SimpleClass.mk_eq_mk_iff (S (SimpleClass.mk X)) X).1 ha
  rw [← ribbonScalarDim_eq_of_iso k θ e]
  exact hdim _

/-- Property. When a state sum exists, the endomorphisms of every simple object are the
scalars. -/
theorem IsStateSum.finrank_end_eq_one (h : IsStateSum k θ M o T z) (X : C) [Simple X] :
    Module.finrank k (X ⟶ X) = 1 := by
  obtain ⟨S, B, oT, -, hS, -, hend, -⟩ := h
  obtain ⟨hs, ha⟩ := hS (SimpleClass.mk X)
  obtain ⟨e⟩ := (SimpleClass.mk_eq_mk_iff (S (SimpleClass.mk X)) X).1 ha
  rw [← (Linear.homCongr k e e).finrank_eq]
  exact hend _

/-- Non-example. The real representations of the group of fourth roots of unity, with the trivial
twist, have no state sum: multiplication by `i` on the plane is no real multiple of the
identity. -/
theorem not_isStateSum_fdRep_rootsOfUnity {z : ℝ} :
    ¬ IsStateSum ℝ (Iso.refl (𝟭 (FDRep ℝ (rootsOfUnity 4 ℂ)))) M o T z := fun h =>
  have := Checks.NonsplitConformed.simple_rootPlane
  FurtherProofs.CraneYetter.finrank_end_rootPlane_ne_one
    (h.finrank_end_eq_one Checks.NonsplitConformed.rootPlane)

/-- Property. The state sum of an oriented triangulation of `M` whose chain is a fundamental
cycle of `(M, o)` is a state sum of that triangulation of `(M, o)`, whichever
representatives `S` of the simple objects and whichever bases `B` of the coupling spaces it
is computed with. -/
theorem isStateSum_of_triangulation (hθ : IsPremodular k θ)
    (S : SimpleClass C → C)
    (B : ∀ a b c : SimpleClass C,
      Module.Basis (Fin (Module.finrank k (S a ⊗ S b ⟶ S c))) k (S a ⊗ S b ⟶ S c))
    (hS : ∀ a, ∃ _ : Simple (S a), SimpleClass.mk (S a) = a) (h1 : ∃ a, S a = 𝟙_ C)
    (hend : ∀ a, Module.finrank k (S a ⟶ S a) = 1)
    (hdim : ∀ a, ribbonScalarDim k θ (S a) ≠ 0)
    (hN : (∑ᶠ a, ribbonScalarDim k θ (S a) ^ 2) ≠ 0) (T : TriangulationB M)
    (oT : T.Orientation 4) (hfc : Manifold.IsFundamentalCycle o oT.singularChain) :
    IsStateSum k θ M o T (IsStateSum.stateSum k θ S B oT) :=
  ⟨S, B, oT, hθ, hS, h1, hend, hdim, hN, hfc, rfl⟩

/-- Orientation reversal: the state sums of a triangulation of the manifold with the reversed
orientation are its state sums for the manifold itself taken with all the signs reversed, so
that every network is replaced by its mirror image. -/
theorem isStateSum_neg_iff :
    IsStateSum k θ M (-o) T z ↔
      ∃ (S : SimpleClass C → C)
          (B : ∀ a b c : SimpleClass C,
            Module.Basis (Fin (Module.finrank k (S a ⊗ S b ⟶ S c))) k (S a ⊗ S b ⟶ S c))
          (oT : T.Orientation 4),
        IsPremodular k θ ∧
          (∀ a, ∃ _ : Simple (S a), SimpleClass.mk (S a) = a) ∧
          (∃ a, S a = 𝟙_ C) ∧
          (∀ a, Module.finrank k (S a ⟶ S a) = 1) ∧
          (∀ a, ribbonScalarDim k θ (S a) ≠ 0) ∧
          (∑ᶠ a, ribbonScalarDim k θ (S a) ^ 2) ≠ 0 ∧
          Manifold.IsFundamentalCycle o oT.singularChain ∧
          z = IsStateSum.stateSum k θ S B oT.negSigns := by
  constructor
  · rintro ⟨S, B, oT, h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨S, B, oT.negSigns, h1, h2, h3, h4, h5, h6, ?_, ?_⟩
    · rw [TriangulationB.Orientation.singularChain_negSigns]
      exact Manifold.isFundamentalCycle_neg_iff.1 h7
    · rwa [TriangulationB.Orientation.negSigns_negSigns]
  · rintro ⟨S, B, oT, h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨S, B, oT.negSigns, h1, h2, h3, h4, h5, h6, ?_, h8⟩
    rw [TriangulationB.Orientation.singularChain_negSigns, Manifold.isFundamentalCycle_neg_iff,
      neg_neg]
    exact h7

/-- Non-example. Euclidean 4-space, which is not compact, has no finite triangulation, so
nothing is a state sum of a triangulation of it. -/
theorem not_isStateSum_euclideanSpace
    (o : Manifold.Orientation (𝓡 4) (EuclideanSpace ℝ (Fin 4)))
    (T : TriangulationB (EuclideanSpace ℝ (Fin 4))) :
    ¬ IsStateSum k θ (EuclideanSpace ℝ (Fin 4)) o T z := fun _ =>
  not_compactSpace_iff.2 inferInstance (compactSpace_of_triangulation T)

/-- Non-example. A triangulation of a 3-manifold has no state sum: a manifold modelled on
Euclidean 3-space has dimension three. -/
theorem not_isStateSum_of_finrank_eq_three {M : Type w'} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    (o : Manifold.Orientation (𝓡 3) M) (T : TriangulationB M) :
    ¬ IsStateSum k θ M o T z := fun h => by
  have h4 := h.finrank_eq
  rw [finrank_euclideanSpace_fin] at h4
  omega

/-- Non-example. A category whose dimension `N` is zero has no state sum, of any
triangulation of any manifold. -/
theorem not_isStateSum_of_premodularDim_eq_zero (h0 : premodularDim k θ = 0) :
    ¬ IsStateSum k θ M o T z :=
  fun h => h.premodularDim_ne_zero h0

/-- Value. A triangulation of the empty manifold of dimension four has the state sum `1`, the
empty product, and no other, for every pre-modular category that has representatives `S` of
its simple objects with scalar endomorphisms, non-zero dimensions and `N ≠ 0`, and bases `B`
of the coupling spaces: the triangulation is empty, with one colouring of weight `1`. -/
theorem isStateSum_iff_eq_one_of_isEmpty [IsEmpty M] (hE : Module.finrank ℝ E = 4)
    (hθ : IsPremodular k θ) (S : SimpleClass C → C)
    (B : ∀ a b c : SimpleClass C,
      Module.Basis (Fin (Module.finrank k (S a ⊗ S b ⟶ S c))) k (S a ⊗ S b ⟶ S c))
    (hS : ∀ a, ∃ _ : Simple (S a), SimpleClass.mk (S a) = a) (h1 : ∃ a, S a = 𝟙_ C)
    (hend : ∀ a, Module.finrank k (S a ⟶ S a) = 1)
    (hdim : ∀ a, ribbonScalarDim k θ (S a) ≠ 0)
    (hN : (∑ᶠ a, ribbonScalarDim k θ (S a) ^ 2) ≠ 0) :
    IsStateSum k θ M o T z ↔ z = 1 := by
  constructor
  · rintro ⟨S', B', oT, -, -, -, -, -, -, -, rfl⟩
    exact stateSum_eq_one_of_faces_eq_empty k θ S' B' oT (StateSum.faces_eq_empty_of_isEmpty T)
  · rintro rfl
    have hfaces : T.faces = ∅ := StateSum.faces_eq_empty_of_isEmpty T
    have hmem : ∀ s : Finset (Fin T.numVertices), s ∉ T.complex.faces := fun s hs =>
      Set.notMem_empty s (hfaces ▸ hs)
    let oT : T.Orientation 4 :=
      { sign := fun s => absurd s.2.1 (hmem _)
        boundary_eq_zero := fun _ ht => absurd ht (hmem _) }
    refine ⟨S, B, oT, hθ, hS, h1, hend, hdim, hN, ?_, ?_⟩
    · have h0 : oT.singularChain = 0 :=
        Finset.sum_eq_zero fun s _ => absurd s.2.1 (hmem _)
      rw [h0]
      exact ⟨hE, by simp, fun x => isEmptyElim x⟩
    · exact (stateSum_eq_one_of_faces_eq_empty k θ S B _ hfaces).symm

end Relation

section OneClass

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type w'} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {T : TriangulationB M} {θ : 𝟭 C ≅ 𝟭 C}
  {z : k}

/-- Value. For a pre-modular category in which all simple objects are isomorphic, such as
the finite-dimensional vector spaces, every state sum of every oriented manifold is `1`: each
colouring has the unit object on every triangle and tetrahedron, the dumbbells of a
tetrahedron in the two 4-simplices that contain it are inverse scalars, and these cancel
because the signed sum of the 4-simplices is a cycle. -/
theorem IsStateSum.eq_one_of_subsingleton [Subsingleton (SimpleClass C)]
    (h : IsStateSum k θ M o T z) : z = 1 := by
  obtain ⟨S, B, oT, hC, -, ⟨a₀, ha₀⟩, -, -, -, -, rfl⟩ := h
  obtain rfl : S = fun _ => 𝟙_ C := funext fun a => by rw [Subsingleton.elim a a₀, ha₀]
  have := hC.1.monoidalPreadditiveB
  have := hC.1.monoidalLinear
  have hunit := hC.1.unit_end
  have hfin : Module.finrank k (𝟙_ C ⊗ 𝟙_ C ⟶ 𝟙_ C) = 1 := by
    rw [(Linear.homCongr k (λ_ (𝟙_ C)) (Iso.refl (𝟙_ C))).finrank_eq]
    exact (bijective_algebraMap_end_iff_finrank _).1 hunit
  have hd1 : ribbonScalarDim k θ (𝟙_ C) = 1 :=
    hC.2.1.ribbonScalarDim_unit k (id_ne_zero_of_bijective_algebraMap hunit)
  have hι : Unique (Fin (Module.finrank k (𝟙_ C ⊗ 𝟙_ C ⟶ 𝟙_ C))) := by
    rw [hfin]
    infer_instance
  have : Unique (SimpleClass C) := uniqueOfSubsingleton a₀
  rw [stateSum_unit B hunit θ oT (Or.inl ⟨hC.1.toIsSemisimple, hC.2⟩) 1 hd1]
  simp

/-- Property (the independence of the choices, for one class of simple objects). For a
pre-modular category in which all simple objects are isomorphic, the state sums of any two
triangulations of an oriented manifold, formed with any simple objects and bases, are
equal: here the independence that the source asserts in general is proved. -/
theorem IsStateSum.eq_of_subsingleton [Subsingleton (SimpleClass C)] {T' : TriangulationB M}
    {z' : k} (h : IsStateSum k θ M o T z) (h' : IsStateSum k θ M o T' z') : z = z' := by
  rw [h.eq_one_of_subsingleton, h'.eq_one_of_subsingleton]

end OneClass

section Examples

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type w'} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {T : TriangulationB M}

/-- Example. For finite-dimensional vector spaces over a field with the trivial twist, a
pre-modular category with one class of simple objects and `N = 1`, a triangulation of the
empty 4-manifold has the state sum `1` and no other. -/
theorem isStateSum_fgModuleCat_iff_of_isEmpty (K : Type u) [Field K] [IsEmpty M]
    (hE : Module.finrank ℝ E = 4) (z : K) :
    IsStateSum K (Iso.refl (𝟭 (FGModuleCat.{u} K))) M o T z ↔ z = 1 := by
  obtain ⟨S, B, hS, h1, hend, hdim, hN⟩ := fgModuleCat_exists_representatives K
  exact isStateSum_iff_eq_one_of_isEmpty hE
    (isPremodular_refl_of_symmetric K fgModuleCat_isFusion) S B hS h1 hend hdim hN

/-- Example (every triangulated manifold). For finite-dimensional vector spaces over a field
with the trivial twist, every triangulation of an oriented manifold `M` that has signs on
its 4-simplices whose chain is a fundamental cycle has the state sum `1` and no other. -/
theorem isStateSum_fgModuleCat_iff (K : Type u) [Field K] (T : TriangulationB M)
    (oT : T.Orientation 4) (hfc : Manifold.IsFundamentalCycle o oT.singularChain) (z : K) :
    IsStateSum K (Iso.refl (𝟭 (FGModuleCat.{u} K))) M o T z ↔ z = 1 := by
  have hsub : Subsingleton (SimpleClass (FGModuleCat.{u} K)) :=
    (fgModuleCatSimpleClassUnique K).instSubsingleton
  obtain ⟨S, B, hS, h1, hend, hdim, hN⟩ := fgModuleCat_exists_representatives K
  have h := isStateSum_of_triangulation
    (isPremodular_refl_of_symmetric K fgModuleCat_isFusion) S B hS h1 hend hdim hN T oT hfc
  refine ⟨fun hz => hz.eq_one_of_subsingleton, ?_⟩
  rintro rfl
  rwa [← h.eq_one_of_subsingleton]

/-- Non-example. Finite-dimensional vector spaces have no state sum of a triangulation of a
manifold of dimension three, such as the empty 3-manifold. -/
theorem not_isStateSum_fgModuleCat_of_finrank_eq_three (K : Type u) [Field K]
    {M : Type w'} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) 1 M] (o : Manifold.Orientation (𝓡 3) M) (T : TriangulationB M) (z : K) :
    ¬ IsStateSum K (Iso.refl (𝟭 (FGModuleCat.{u} K))) M o T z :=
  not_isStateSum_of_finrank_eq_three o T

open groupCohomology in
/-- Example with dimensions other than `1`. Graded vector spaces of a finite abelian group `G`
with the braiding of an abelian 3-cocycle `(ω, c)` and the twist `θ_g = c g g * χ g` of a
character `χ` with values of square `1` form a pre-modular category whose simple objects
`δ_g` have the dimensions `χ g`, so that `N` is the order of `G`: a triangulation of the
empty 4-manifold has a state sum exactly when the order of `G` is not zero in the field,
and then it is `1`. -/
theorem isStateSum_vecG_charAut_iff_of_isEmpty {K : Type u} [Field K] {G : Type v}
    [CommGroup G] [Finite G] (ζ : mulAbelianCocycles₃ G Kˣ) (χ : G →* Kˣ)
    (hχ : ∀ g, χ g ^ 2 = 1) [IsEmpty M] (hE : Module.finrank ℝ E = 4) (z : K) :
    IsStateSum K (VecG.twist ζ ≪≫ VecG.charAut _ χ) M o T z ↔
      (Nat.card G : K) ≠ 0 ∧ z = 1 := by
  have hθ : IsPremodular K (VecG.twist ζ ≪≫ VecG.charAut _ χ) :=
    ⟨inferInstance, VecG.isRibbon_twist_trans_charAut ζ χ hχ⟩
  constructor
  · intro h
    obtain ⟨S, B, oT, -, hS, -, -, -, hN, -, -⟩ := id h
    rw [VecG.finsum_ribbonScalarDim_sq_twist_trans_charAut ζ χ hχ S hS] at hN
    obtain ⟨S', B', hS', h1, hend, hdim, hN'⟩ :=
      VecG.exists_representatives_twist_trans_charAut ζ χ hχ hN
    exact ⟨hN, (isStateSum_iff_eq_one_of_isEmpty hE hθ S' B' hS' h1 hend hdim hN').1 h⟩
  · rintro ⟨hG, rfl⟩
    obtain ⟨S, B, hS, h1, hend, hdim, hN⟩ :=
      VecG.exists_representatives_twist_trans_charAut ζ χ hχ hG
    exact (isStateSum_iff_eq_one_of_isEmpty hE hθ S B hS h1 hend hdim hN).2 rfl

/-- Example (the 4-sphere). The unit sphere of `ℝ⁵` with its standard orientation is
triangulated by the radial projection of the boundary of a 5-simplex around the origin. For
every pre-modular category with representatives `S` and bases `B` as the definition asks, the
state sum of the boundary of the 5-simplex, in which the 4-simplex omitting the vertex `a` has
the sign `(-1) ^ a`, is a state sum of this triangulation of the 4-sphere. -/
theorem isStateSum_sphere {k : Type w} [Field k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsPremodular k θ) (S : SimpleClass C → C)
    (B : ∀ a b c : SimpleClass C,
      Module.Basis (Fin (Module.finrank k (S a ⊗ S b ⟶ S c))) k (S a ⊗ S b ⟶ S c))
    (hS : ∀ a, ∃ _ : Simple (S a), SimpleClass.mk (S a) = a) (h1 : ∃ a, S a = 𝟙_ C)
    (hend : ∀ a, Module.finrank k (S a ⟶ S a) = 1)
    (hdim : ∀ a, ribbonScalarDim k θ (S a) ≠ 0)
    (hN : (∑ᶠ a, ribbonScalarDim k θ (S a) ^ 2) ≠ 0) :
    IsStateSum k θ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
      (Manifold.sphereOrientation 4) (Manifold.sphereTriangulation 4)
      (IsStateSum.stateSum k θ S B (TriangulationB.simplexBoundaryB.orientation 4)) :=
  isStateSum_of_triangulation hθ S B hS h1 hend hdim hN (Manifold.sphereTriangulation 4)
    (Manifold.sphereTriangulationOrientation 4) (Manifold.isFundamentalCycle_sphereTriangulation 4)

/-- Example (the 4-sphere, vector spaces). For finite-dimensional vector spaces over a field
with the trivial twist, the triangulation of the 4-sphere with its standard orientation by
the boundary of the 5-simplex has the state sum `1` and no other. -/
theorem isStateSum_sphere_fgModuleCat_iff (K : Type u) [Field K] (z : K) :
    IsStateSum K (Iso.refl (𝟭 (FGModuleCat.{u} K)))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) (Manifold.sphereOrientation 4)
      (Manifold.sphereTriangulation 4) z ↔
      z = 1 :=
  isStateSum_fgModuleCat_iff K (Manifold.sphereTriangulation 4)
    (Manifold.sphereTriangulationOrientation 4) (Manifold.isFundamentalCycle_sphereTriangulation 4)
    z

open groupCohomology in
/-- Example (the 4-sphere, dimensions other than `1`). For the graded vector spaces of a finite
abelian group `G` with the braiding of an abelian 3-cocycle `(ω, c)` and the twist
`θ_g = c g g * χ g` of a character `χ` with values of square `1`, the triangulation of the
4-sphere by the boundary of the 5-simplex has a state sum exactly when the order of `G` is
not zero in the field. -/
theorem exists_isStateSum_sphere_vecG_charAut_iff {K : Type u} [Field K]
    {G : Type v} [CommGroup G] [Finite G] (ζ : mulAbelianCocycles₃ G Kˣ) (χ : G →* Kˣ)
    (hχ : ∀ g, χ g ^ 2 = 1) :
    (∃ z, IsStateSum K (VecG.twist ζ ≪≫ VecG.charAut _ χ)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) (Manifold.sphereOrientation 4)
      (Manifold.sphereTriangulation 4) z) ↔
      (Nat.card G : K) ≠ 0 := by
  constructor
  · rintro ⟨z, S, B, oT, -, hS, -, -, -, hN, -, -⟩
    rwa [VecG.finsum_ribbonScalarDim_sq_twist_trans_charAut ζ χ hχ S hS] at hN
  · intro hG
    obtain ⟨S, B, hS, h1, hend, hdim, hN⟩ :=
      VecG.exists_representatives_twist_trans_charAut ζ χ hχ hG
    exact ⟨_, isStateSum_sphere ⟨inferInstance, VecG.isRibbon_twist_trans_charAut ζ χ hχ⟩
      S B hS h1 hend hdim hN⟩

/-- Example (quantum `sl₂`). For the quotient category of quantum `sl₂` over the complex
numbers at `s = exp(2πi/16)`, that is at `q = s ^ 2 = exp(2πi/8)`, with its twist, a
pre-modular category with three classes of simple objects, of dimensions `1`, `√2`, `1`, and
`N = 4`, a triangulation of the empty 4-manifold has the state sum `1` and no other. -/
theorem isStateSum_quantumSl2_iff_of_isEmpty {s : ℂˣ}
    (hs : (s : ℂ) = Complex.exp (2 * Real.pi * Complex.I / 16)) [IsEmpty M]
    (hE : Module.finrank ℝ E = 4) (z : ℂ) :
    IsStateSum ℂ (QuantumSl2.FundamentalQuotient.twist s) M o T z ↔ z = 1 := by
  have h4 := QuantumSl2.FundamentalQuotient.isPrimitiveRoot_pow_four_of_eq_exp_sixteenth hs
  obtain ⟨S, B, hS, h1, hend, hdim, hN⟩ := exists_representatives_quantumSl2 hs
  exact isStateSum_iff_eq_one_of_isEmpty hE
    ⟨QuantumSl2.FundamentalQuotient.isFusion (by decide) h4,
      QuantumSl2.FundamentalQuotient.isRibbon_twist (by decide) h4⟩ S B hS h1 hend hdim hN

/-- Example (quantum `sl₂`, the 4-sphere). For the quotient category of quantum `sl₂` over
the complex numbers at `s = exp(2πi/16)` with its twist, the triangulation of the 4-sphere
with its standard orientation by the boundary of the 5-simplex has a state sum. -/
theorem exists_isStateSum_sphere_quantumSl2 {s : ℂˣ}
    (hs : (s : ℂ) = Complex.exp (2 * Real.pi * Complex.I / 16)) :
    ∃ z, IsStateSum ℂ (QuantumSl2.FundamentalQuotient.twist s)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) (Manifold.sphereOrientation 4)
      (Manifold.sphereTriangulation 4) z := by
  have h4 := QuantumSl2.FundamentalQuotient.isPrimitiveRoot_pow_four_of_eq_exp_sixteenth hs
  obtain ⟨S, B, hS, h1, hend, hdim, hN⟩ := exists_representatives_quantumSl2 hs
  exact ⟨_, isStateSum_sphere
    ⟨QuantumSl2.FundamentalQuotient.isFusion (by decide) h4,
      QuantumSl2.FundamentalQuotient.isRibbon_twist (by decide) h4⟩ S B hS h1 hend hdim hN⟩

open groupCohomology in
/-- Non-example. Graded vector spaces of the group of order two over the field with two
elements, with the trivial braiding and twist, form a pre-modular category of dimension
`N = 2 = 0`; it has no state sum, not even of the empty triangulation. -/
theorem not_isStateSum_vecG_zmod_two (z : ZMod 2) :
    ¬ IsStateSum (ZMod 2)
      (VecG.twist (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) (ZMod 2)ˣ)) M o T z := by
  refine not_isStateSum_of_premodularDim_eq_zero ?_
  rw [VecG.premodularDim_twist, Nat.card_eq_fintype_card]
  decide

end Examples

section ProjectivePlane

open Kirby FurtherTheory
open TensorCat.VecG (twist cyclicThreeComplex cubeRootUnit)

/-- Value (the complex projective plane, on which the orientation matters). The graded complex
vector spaces of `ℤ/3` with the braiding `ω ^ (x y)`, where `ω = exp(2πi/3)`, have three classes of
simple objects, of dimension `1` and with the twists `1`, `ω`, `ω`. With them some triangulation of
the complex projective plane has the state sum `3 (1 + 2 ω)` and no other for the complex
orientation, and `3 (1 + 2 ω²)` and no other for the reversed one. -/
theorem exists_isStateSum_projectivePlane_iff :
    ∃ T : TriangulationB ProjectivePlane, ∀ z : ℂ,
      (IsStateSum ℂ (twist cyclicThreeComplex) ProjectivePlane ProjectivePlane.orientation T z ↔
          z = 3 * (1 + 2 * cubeRootUnit)) ∧
        (IsStateSum ℂ (twist cyclicThreeComplex) ProjectivePlane (-ProjectivePlane.orientation) T z ↔
          z = 3 * (1 + 2 * cubeRootUnit ^ 2)) := by
  have hθ := VecG.isPremodular_twist cyclicThreeComplex
  have := hθ.1
  have h3 : (Nat.card (Multiplicative (ZMod 3)) : ℂ) = 3 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    norm_num
  obtain ⟨T, hT⟩ := SmoothTriangulation.exists_isOfClass_one (𝓡 4) ProjectivePlane
  obtain ⟨S, B, hS, h1, hend, hdim⟩ :=
    exists_representatives_of_isFusion ℂ (twist cyclicThreeComplex)
  have hex (o : Manifold.Orientation (𝓡 4) ProjectivePlane) :
      ∃ z, IsStateSum ℂ (twist cyclicThreeComplex) ProjectivePlane o T z := by
    obtain ⟨oT, hoT⟩ := hT.exists_orientation_isFundamental o finrank_euclideanSpace_fin
    refine ⟨_, isStateSum_of_triangulation hθ S B hS h1 hend hdim ?_ T oT
      (oT.isFundamentalCycle_singularChain_iff.2 hoT)⟩
    rw [LineStateSum.finsum_ribbonScalarDim_sq_line hS, h3]
    norm_num
  have hpos {z : ℂ} (h : IsStateSum ℂ (twist cyclicThreeComplex) ProjectivePlane
      ProjectivePlane.orientation T z) : z = 3 * (1 + 2 * cubeRootUnit) := by
    rw [LineStateSum.eq_premodularDim_mul_gaussSum LineStateSum.cyclicThreeComplex_fst h,
      LineStateSum.gaussSum_cyclicThree.1, VecG.premodularDim_twist, h3]
  have hneg {z : ℂ} (h : IsStateSum ℂ (twist cyclicThreeComplex) ProjectivePlane
      (-ProjectivePlane.orientation) T z) : z = 3 * (1 + 2 * cubeRootUnit ^ 2) := by
    rw [LineStateSum.eq_premodularDim_mul_gaussSum_neg LineStateSum.cyclicThreeComplex_fst h,
      LineStateSum.gaussSum_cyclicThree.2, VecG.premodularDim_twist, h3]
  refine ⟨T, fun z => ⟨⟨hpos, ?_⟩, hneg, ?_⟩⟩
  · rintro rfl
    obtain ⟨z, hz⟩ := hex ProjectivePlane.orientation
    rwa [← hpos hz]
  · rintro rfl
    obtain ⟨z, hz⟩ := hex (-ProjectivePlane.orientation)
    rwa [← hneg hz]

end ProjectivePlane

section Sphere

open TriangulationB.simplexBoundaryB

variable {G : Type u} {k : Type v} [AddCommGroup G] [Field k] (b : Bicharacter G k)
  {ι : G → G → G → Type*}
  (B : ∀ x y z : G, Module.Basis (ι x y z) k
    ((TensorCat.Pointed.mk x : TensorCat.Pointed b) ⊗ TensorCat.Pointed.mk y ⟶
      TensorCat.Pointed.mk z))

/-- Value (the 4-sphere). The boundary of the 5-simplex triangulates a 4-sphere; oriented by
the signs `(-1) ^ a` of the 4-simplices, its state sum for the pointed category of a
bicharacter `b` on a finite abelian group `G`, with the object of degree `g` on the label
`g`, the twist `θ_g = b(g, g)` and any bases, is `|G|`: the value `N = N ^ (χ / 2)` of the
invariant of Crane, Kauffman and Yetter on the 4-sphere. There are `|G| ^ 10` colourings,
the 2-cocycles on the triangles, each of weight `N ^ (6 - 15)`: in the product of the six
15j symbols the dumbbells cancel in pairs and the six crossings `b(g₀₁₂, g₂₃₄)` cancel by
the cocycle relations of two tetrahedra. The value is stated for the sum itself: the
category `Pointed b`, whose objects are all the graded families, is not a fusion category
(`TensorCat.Pointed.not_isFusion`), so no scalar is in the relation `CraneYetter.IsStateSum`
for it. -/
theorem stateSum_simplexBoundary_pointed [Finite G] :
    IsStateSum.stateSum k (Pointed.quadraticTwist b) TensorCat.Pointed.mk B (orientation 4) =
      (Nat.card G : k) := by
  have hfin : Finite (Colouring simplexBoundaryB.complex G ι) :=
    Finite.of_injective _ (simplexBoundaryB.restrict_injective B)
  have hN : ∑ᶠ a : G, (1 : k) ^ 2 = (Nat.card G : k) := by
    rw [one_pow, finsum_const_eq_card_nsmul, nsmul_eq_mul, mul_one]
  change (∑ᶠ c : Colouring simplexBoundaryB.complex G ι,
    (∑ᶠ a : G, ribbonScalarDim k (Pointed.quadraticTwist b) (TensorCat.Pointed.mk a) ^ 2) ^
        ((Set.ncard {v : Fin 6 | ({v} : Finset (Fin 6)) ∈ simplexBoundaryB.complex.faces} : ℤ) -
          (Nat.card simplexBoundaryB.complex.OrdEdge : ℤ)) *
      (∏ᶠ σ : simplexBoundaryB.complex.OrdTriangle,
        ribbonScalarDim k (Pointed.quadraticTwist b) (TensorCat.Pointed.mk (c.face σ))) *
      (∏ᶠ τ : simplexBoundaryB.complex.OrdTetrahedron,
        (ribbonScalarDim k (Pointed.quadraticTwist b) (TensorCat.Pointed.mk (c.tet τ)))⁻¹) *
      ∏ᶠ ξ : simplexBoundaryB.complex.OrdFourSimplex,
        fifteenJ k (Pointed.quadraticTwist b) TensorCat.Pointed.mk B (orientation 4) c ξ) = _
  simp_rw [Pointed.ribbonScalarDim_quadraticTwist, simplexBoundaryB.finprod_fifteenJ B]
  rw [hN, simplexBoundaryB.ncard_vertices, simplexBoundaryB.natCard_ordEdge,
    finsum_const_eq_card_nsmul, simplexBoundaryB.natCard_colouring B]
  simp only [finprod_one, inv_one, mul_one, nsmul_eq_mul, Nat.cast_pow]
  by_cases hn : (Nat.card G : k) = 0
  · simp [hn]
  · rw [← zpow_natCast, ← zpow_add₀ hn]
    norm_num

end Sphere

end CraneYetter
