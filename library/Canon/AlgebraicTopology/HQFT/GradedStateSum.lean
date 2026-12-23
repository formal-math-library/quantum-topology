/-
The state sum of a spherical graded fusion category on a closed manifold with a map to `K(G, 1)`.
-/
import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Canon.AlgebraicTopology.HQFT.XManifold
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Manifold.FundamentalCycle
import Canon.StateSum.Spherical
import Canon.TensorCat.GFusion
import Canon.Triangulation.FundamentalClass
import Canon.Lemmas.Triangulation.NegSigns
import Canon.Triangulation.TwistedBoundary
import Canon.StateSum.ManifoldInvariant
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# State sums with holonomies in a group

Turaev and Virelizier attach to an additive spherical `G`-fusion category a homotopy quantum
field theory with target `K(G, 1)`.  On a closed 3-manifold with a map to the target it is a
state sum over a triangulation in which each edge is coloured by a simple object whose degree is
the holonomy of the edge.

## Main definitions

* `HQFT.ManifoldOrientation.toOrientation`: an orientation given by signs relative to the
  preferred charts, as orientations of the tangent spaces.
* `HQFT.IsGradedStateSum`: the state sum invariant of a closed oriented 3-manifold with a map to
  a pointed space whose fundamental group is identified with the grading group.
-/

open CategoryTheory MonoidalCategory TensorCat
open scoped Manifold

universe u w w' v₁ u₁ v'

noncomputable section

namespace HQFT

/-- The orientation of the tangent spaces of an orientation by signs relative to the preferred
charts: at a point of sign `1` it is the standard orientation of the model space `ℝⁿ` read in the
preferred chart there, and at a point of sign `-1` the opposite one. Every orientation arises in
this way from exactly one choice of signs: `HQFT.ManifoldOrientation.bijective_toOrientation`.

See more: standard textbooks
Convention: the tangent space at a point is identified with the model space by the preferred chart at that point, as in Mathlib; `ℝⁿ` has the orientation of its standard basis. -/
def ManifoldOrientation.toOrientation {n : ℕ} {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] (o : ManifoldOrientation I M) :
    Manifold.Orientation I M where
  toFun m :=
    if o.sign m = 1 then
      ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm)).orientation
    else
      -((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm)).orientation
  locally_const x₀ := by
    filter_upwards [o.eventually_coherent x₀, chart_source_mem_nhds H x₀] with x hpos hx
    refine ⟨Manifold.tangentCoordChangeEquiv (I := I) hx, fun v => rfl, ?_⟩
    set e := ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm)).orientation
    set A : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      Manifold.tangentCoordChangeEquiv (I := I) hx
    change _root_.Orientation.map _ A (if o.sign x = 1 then e else -e) =
      if o.sign x₀ = 1 then e else -e
    have hcard : Fintype.card (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := Fintype.card_fin _
    have hinv : (tangentCoordChange I x₀ x x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) =
        A.symm.toLinearMap := rfl
    rw [hinv] at hpos
    have hmul : LinearMap.det A.toLinearMap * LinearMap.det A.symm.toLinearMap = 1 :=
      LinearEquiv.det_mul_det_symm A
    have hneg : ∀ a b : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin (Module.finrank ℝ
        (EuclideanSpace ℝ (Fin n)))), -a = b ↔ a = -b :=
      fun a b => ⟨fun h => h ▸ (neg_neg a).symm, fun h => h ▸ neg_neg b⟩
    have hpos_iff : 0 < LinearMap.det A.symm.toLinearMap ↔ 0 < LinearMap.det A.toLinearMap :=
      ⟨fun h => pos_of_mul_pos_left (hmul ▸ one_pos) h.le,
        fun h => pos_of_mul_pos_right (hmul ▸ one_pos) h.le⟩
    have hneg_iff : LinearMap.det A.symm.toLinearMap < 0 ↔ LinearMap.det A.toLinearMap < 0 :=
      ⟨fun h => neg_of_mul_pos_left (hmul ▸ one_pos) h.le,
        fun h => neg_of_mul_pos_right (hmul ▸ one_pos) h.le⟩
    rcases Int.units_eq_one_or (o.sign x₀) with h0 | h0 <;>
      rcases Int.units_eq_one_or (o.sign x) with h1 | h1 <;>
      simp only [h0, h1, if_true, show ¬(-1 : ℤˣ) = 1 by decide, if_false,
        _root_.Orientation.map_neg, hneg] at hpos ⊢ <;>
      norm_num at hpos
    · exact (_root_.Orientation.map_eq_iff_det_pos e A hcard).2 (hpos_iff.1 hpos)
    · exact (_root_.Orientation.map_eq_neg_iff_det_neg e A hcard).2 (hneg_iff.1 hpos)
    · exact (_root_.Orientation.map_eq_neg_iff_det_neg e A hcard).2 (hneg_iff.1 hpos)
    · exact ((_root_.Orientation.map_eq_iff_det_pos e A hcard).2 (hpos_iff.1 hpos)).trans
        (neg_neg e).symm

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]

/-- The function `α` gives the holonomies of the map `g` along the edges of the triangulation:
for every edge `i < j` the map `g` sends the edge, run from `i` at time `0` to `j` at time `1`,
to a loop at `x` whose class corresponds to `α (i, j)` under `φ`.  In particular `g` sends the
ends of the edges to `x`. -/
def HasEdgeHolonomy {M : Type u} [TopologicalSpace M] (T : TriangulationB M) (g : C(M, X))
    (φ : FundamentalGroup.Concat X x ≃* G)
    (α : T.complex.toPreAbstractSimplicialComplex.OrdEdge → G) : Prop :=
  ∀ e : T.complex.toPreAbstractSimplicialComplex.OrdEdge, ∃ p : Path x x,
    (∀ t, p t = g (T.edgePath (v := e.1.1) (w := e.1.2) e.2.2 t)) ∧
      φ (FundamentalGroup.Concat.mk p) = α e

/-- The condition of `HQFT.HasEdgeHolonomy` with the edge read as a singular 1-simplex in the
increasing order of its vertices, parametrised by `stdSimplexHomeomorphUnitInterval`. -/
def IsEdgeHolonomy {M : Type u} [TopologicalSpace M] (T : TriangulationB M) (g : C(M, X))
    (φ : FundamentalGroup.Concat X x ≃* G)
    (α : T.complex.toPreAbstractSimplicialComplex.OrdEdge → G) : Prop :=
  ∀ e : T.complex.toPreAbstractSimplicialComplex.OrdEdge, ∃ p : Path x x,
    (∀ t, p t = g (TriangulationB.Simplex.toSingular
      (⟨{e.1.1, e.1.2}, e.2.2, Finset.card_pair e.2.1.ne⟩ : T.Simplex 1)
        (stdSimplexHomeomorphUnitInterval.symm t))) ∧
      φ (FundamentalGroup.Concat.mk p) = α e

section StateSum

variable (k : Type w) [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]

/-- The state sum of a graded category on a triangulation `T`, oriented by `oT`, with holonomies
`α`, for the representatives `S a` of the simple objects of degree `a`: the sum over the
colourings of the edges of the contraction of the tetrahedra times the dimensions of the colours,
times `dim(C₁)` to minus the number of vertices.

The edge `i < j` gets a colour of degree `(α (i, j))⁻¹`, the degree of the edge run from `j` to
`i`.  In the model of Barrett and Westbury the triangle `i < j < l` with colours `a`, `b`, `c` on
`jl`, `il`, `ij` carries `Hom(b, a ⊗ c)`, which for these colours is the space of the triangle
oriented as `i, l, j`.  So the contraction is their sum for the signs opposite to `oT`. -/
def gradedStateSum (n : G → ℕ) (S : ∀ a, Fin (n a) → C)
    (hS : ∀ a i, IsSimpleObject k (S a i)) {M : Type u} [TopologicalSpace M]
    (T : TriangulationB M) (oT : T.Orientation 3)
    (α : T.complex.toPreAbstractSimplicialComplex.OrdEdge → G) : k :=
  (PivotalCategoryB.categoryDim k (S 1))⁻¹ ^ T.numVertices *
    ∑ᶠ ℓ : ∀ e, Fin (n (α e)⁻¹),
      StateSum.simplicialInvariant (StateSum.categoryModel k C)
          T.complex.toPreAbstractSimplicialComplex oT.negSigns.positiveOrderings
          (fun e => ⟨S _ (ℓ e), hS _ (ℓ e)⟩) *
        ∏ᶠ e, StateSum.sphericalTrace k (S _ (ℓ e)) (𝟙 _)

/-- The scalar `z` is the **state sum invariant** `τ_C(M, g)` of the closed oriented 3-manifold
`(M, o)` with the map `g` to `(X, x)`, for the additive spherical `G`-fusion category `C` with
`dim(C₁) ≠ 0` and the identification `φ` of `π₁(X, x)` with `G`. The theory with these values, with
all orientations reversed, has the invariants `|M, g|_C` of Turaev and Virelizier as values
(`HQFT.exists_stateSumHQFT_and_opposite`), so the main theorem holds for either orientation.

Convention: by triangulations; faces oriented as boundaries, so Barrett–Westbury's sum on -M; in their order triangle i<j<l, jl, il, ij coloured a, b, c of degree α_jl⁻¹, α_il⁻¹, α_ij⁻¹, has Hom(b, a⊗c): α_il = α_ij α_jl; a relation, no value unless C is G-fusion, dim C₁≠0, data exist and agree. 

The invariant of Turaev and Virelizier is the sum for `-o`, on the skeletons dual to triangulations
(`HQFT.isGradedStateSum_iff_skeletonSum`), in general another scalar
(`HQFT.exists_isGradedStateSum_not_isSkeletonSum`).

One chooses a triangulation of `M`, a map `g'` homotopic to `g` that sends the vertices to `x`,
with holonomy `α_e` on an oriented edge `e`, and representatives of the simple objects in each
degree.  A colouring gives each oriented edge `e` a representative `c(e)` of degree `α_e`, the
opposite edge the dual colour.  The invariant is `dim(C₁)^(-|V|)` times the sum over the
colourings of `∏_e dim c(e)` times the contraction of the tetrahedra, a triangle with edges
`e₁, e₂, e₃` carrying `Hom(1, c(e₁) ⊗ c(e₂) ⊗ c(e₃))`.  The relation says that `z` is the only
scalar so obtained.  Any representatives will do, the unit object among them or not:
`HQFT.isGradedStateSum_iff_representatives`.

See more: turaev-virelizier-3-dimensional-homotopy p.2 -/
def IsGradedStateSum (γ : Grading G C) (φ : FundamentalGroup.Concat X x ≃* G) {M : Type u}
    [TopologicalSpace M] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I 1 M]
    (o : Manifold.Orientation I M) (g : C(M, X)) (z : k) : Prop :=
  ∀ z' : k, (∃ (T : TriangulationB M) (oT : T.Orientation 3) (g' : C(M, X))
    (α : T.complex.toPreAbstractSimplicialComplex.OrdEdge → G) (n : G → ℕ)
    (S : ∀ a, Fin (n a) → C) (hS : ∀ a, γ.IsRepresentativeSimples k a (S a)),
      γ.IsGFusion k ∧ PivotalCategoryB.categoryDim k (S 1) ≠ 0 ∧
      T.complex.toPreAbstractSimplicialComplex.IsSingularManifold ∧
      Manifold.IsFundamentalCycle o oT.singularChain ∧ g.Homotopic g' ∧
      HasEdgeHolonomy T g' φ α ∧
      z' = gradedStateSum k n S (fun a i => (hS a).end_scalar i) T oT α) ↔ z' = z

end StateSum

end HQFT
