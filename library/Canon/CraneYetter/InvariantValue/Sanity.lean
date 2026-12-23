/-
Tests for the Crane–Yetter–Kauffman invariant as a sum over states.
-/
import Canon.CraneYetter.Invariant.Sanity
import Canon.CraneYetter.InvariantValue
import Canon.Lemmas.Algebra.SumPiUpdate
import Canon.Lemmas.CraneYetter.BasisIndependence
import Canon.Lemmas.CraneYetter.LineStates
import Canon.Lemmas.CraneYetter.StateObjects
import Canon.Lemmas.CraneYetter.StatePointed
import Canon.Lemmas.CraneYetter.TraceDual
import Canon.Lemmas.CraneYetter.TracePairing
import Canon.Lemmas.FurtherTheory.CraneYetter.CyclicThreeSum
import Canon.Lemmas.FurtherTheory.CraneYetter.ProjectivePlaneValue
import Canon.Lemmas.FurtherTheory.SmoothTriangulation.Exists
import Canon.Lemmas.Manifold.OrientationSignUnique
import Canon.Lemmas.TensorCat.PointedHomBasis
import Canon.Lemmas.TensorCat.SplitSimple
import Canon.Lemmas.Triangulation.CofaceBound
import Canon.Lemmas.Triangulation.FundamentalOrientation

/-!
# Tests for the Crane–Yetter–Kauffman invariant as a sum over states

The relation `CraneYetter.IsInvariantValue` between a triangulation of an oriented manifold
and a scalar, and the pieces `dualVector`, `symbol` and `stateSum` it is built from, are
tested as follows.

## The dual vector and the symbol

* `IsInvariantValue.dualVector_eq_of_forall_iff`: the one morphism that satisfies the
  equations of the dual vector is the dual vector.
* `IsInvariantValue.dualVector_of_unique`: on an object with scalar endomorphisms and
  dimension `d ≠ 0`, the dual vector of the basis vector `x • 𝟙` is `(x d)⁻¹ • 𝟙`.
* `IsInvariantValue.dualVector_eq_zero_of_dim_eq_zero`: on an object of dimension zero no
  morphism is dual to a basis vector, and the dual vector is the default `0`.
* `IsInvariantValue.eq_dualVector_iff_of_isPremodular`,
  `IsInvariantValue.trace_comp_dualVector`: in a ribbon fusion category whose simple objects
  have the scalars as endomorphisms the trace pairing is perfect, so that the dual vector is
  the one morphism that satisfies its equations and the default is not reached.
* `IsInvariantValue.symbol_of_positive`: the symbol of a positive 4-simplex is the trace of
  the composite of three basis vectors, the two crossings of the strand `123` and the two
  dual vectors themselves.
* `IsInvariantValue.symbol_const`: with one object on all labels the symbol of a positive
  4-simplex is the product of three basis scalars and two dual scalars, that of a negative
  one the product of two basis scalars and three dual scalars, times a dimension.
* `IsInvariantValue.symbol_pointed_of_positive`,
  `IsInvariantValue.symbol_pointed_of_not_positive`: in the pointed category of a
  bicharacter `b` the symbol of a positive 4-simplex, for basis vectors of scalar `1`, is
  the value `b(l₁₂₃, l₀₃₄) b(l₁₂₃, l₁₃₄)⁻¹` of the two crossings of the strand `123`, and
  that of a negative one is its inverse.
* `IsInvariantValue.symbol_bicharThree_coboundaryState`: for the bicharacter `2 ^ (x y)` on
  `ℤ/3` over `ℤ/7`, which is not symmetric, a state of the 4-simplex with the labels `1`, `1`,
  `0` on the triangles `123`, `034`, `134` has the symbol `2` when the 4-simplex is positive
  and `4` when it is negative.

## Values of the sum over the states

* `IsInvariantValue.stateSum_of_isEmpty_ordTriangle`: without triangles the sum is
  `D ^ (n₀ - n₁)`.
* `IsInvariantValue.stateSum_of_isEmpty_ordTetrahedron`: without tetrahedra it is
  `D ^ (n₀ - n₁) (∑_a d(a)) ^ n₂`.
* `IsInvariantValue.stateSum_eq_one_of_faces_eq_empty`, `stateSum_simplexBoundary_zero`,
  `stateSum_simplexBoundary_two`: the empty triangulation, two points and the boundary of a
  tetrahedron have the sums `1`, `D ^ 2` and `D ^ (-2) (∑_a d(a)) ^ 4`.
* `IsInvariantValue.finprod_symbol_const`, `IsInvariantValue.stateSum_const`: with one label
  whose object has a square of dimension `1`, the basis vectors cancel against the dual
  vectors over an oriented triangulation, whichever bases are used, and the sum is
  `(d₁²) ^ (n₀ - n₁) d₁ ^ n₂ d₃ ^ n₄`.

* `IsInvariantValue.stateSum_simplexBoundary_pointed`,
  `IsInvariantValue.stateSum_simplexBoundary_pointed_eq_stateSum`: the 4-sphere, as the
  boundary of the 5-simplex, has the sum `|G| = D` for the pointed category of a bicharacter
  on a finite abelian group `G`, whose braiding need not be symmetric: the crossings of the
  six networks cancel. This is the value of the state sum `CraneYetter.IsStateSum.stateSum`
  with labels on the tetrahedra.

## Independence of the bases and of the simple objects

* `IsInvariantValue.sum_dualVector_eq_of_bases`: in a ribbon fusion category whose simple
  objects have the scalars as endomorphisms, the contraction `∑ᵢ β (bᵢ, bᵢ*)` of a bilinear
  form along a basis of a space of morphisms and its dual vectors is the same for all bases.
* `IsInvariantValue.stateSum_eq_of_bases`: over an oriented triangulation in which no
  tetrahedron lies on more than two 4-simplices the sum over the states is the same for all
  bases of the fusion spaces, in every such category and for any objects on the labels: a
  tetrahedron meets its basis vector in one network and the dual vector in the other.
* `IsInvariantValue.stateSum_eq_of_representatives`: the sum is also the same for any two
  choices of the simple objects in the isomorphism classes.

## The relation

* `IsInvariantValue.finrank_eq`, `IsInvariantValue.compactSpace_and_exists_isFundamentalCycle`,
  `IsInvariantValue.isPremodular`, `IsInvariantValue.premodularDim_ne_zero`,
  `IsInvariantValue.finrank_end_eq_one`: a value exists only for a compact manifold of
  dimension four whose signed 4-simplices form a cycle, and only for a ribbon fusion
  category with `D ≠ 0` whose simple objects have the scalars as endomorphisms.
* `isInvariantValue_of_triangulation`, `exists_isInvariantValue_of_triangulation`: the sum
  over the states of an oriented triangulation is a value, and values exist.
* `isInvariantValue_neg_iff`: the reversed orientation reverses all the signs.
* `isInvariantValue_iff_of_isAlgClosed`: over an algebraically closed field the condition on
  the endomorphisms is automatic, which gives the source's setting back.
* `isInvariantValue_iff_eq_one_of_isEmpty`, `IsInvariantValue.eq_one_of_subsingleton`,
  `IsInvariantValue.eq_of_subsingleton`: the empty manifold has the value `1` only, and with
  one class of simple objects every value of every triangulation is `1`, so that the
  independence of the triangulation holds there.
* `isInvariantValue_iff_isStateSum_of_subsingleton`: with one class of simple objects the
  relation is the relation `CraneYetter.IsStateSum` of the state sum with labels on the
  tetrahedra.
* `IsInvariantValue.eq_of_natCard_le_two`: a triangulation of a Hausdorff manifold without
  boundary in which no tetrahedron lies on more than two 4-simplices has at most one value,
  for every category: the signs of the 4-simplices are determined by the orientation, and
  the simple objects and the bases do not matter.
* `IsInvariantValue.unique`: every triangulation of a Hausdorff manifold without boundary has
  at most one value, for every category: no tetrahedron of it lies on more than two
  4-simplices, because the signed sum of its 4-simplices is a fundamental cycle.
* `IsInvariantValue.natCard_cofaces_le_two`: the bound of the source: in a triangulation of a
  manifold without boundary that has a value, a tetrahedron lies on at most two 4-simplices.
* `existsUnique_isInvariantValue_sphere`: the 4-sphere, as the boundary of the 5-simplex, has
  exactly one value for every ribbon fusion category with `D ≠ 0`.

## Examples and non-examples

* `isInvariantValue_fgModuleCat_iff`, `isInvariantValue_sphere_fgModuleCat_iff`: vector
  spaces have the value `1` only, on every oriented triangulation and on the 4-sphere as the
  boundary of the 5-simplex.
* `isInvariantValue_vecG_charAut_iff_of_isEmpty`,
  `exists_isInvariantValue_sphere_vecG_charAut_iff`: graded vector spaces of a finite abelian
  group, with dimensions `±1`, have values exactly when the order of the group is not zero
  in the field.
* `IsInvariantValue.stateSum_vecG_eq_stateSum`: for graded vector spaces whose braiding is a
  bicharacter, the sum over the states of every oriented triangulation is the state sum
  `CraneYetter.IsStateSum.stateSum` with labels on the tetrahedra.
* `exists_isInvariantValue_projectivePlane_iff`: for the cyclic group of order three with the
  twists `1`, `ω`, `ω`, the complex projective plane has the value `3 (1 + 2 ω)`, and with the
  reversed orientation `3 (1 + 2 ω ^ 2)`.
* `not_isInvariantValue_euclideanSpace`, `not_isInvariantValue_of_finrank_eq_three`,
  `not_isInvariantValue_fgModuleCat_of_finrank_eq_three`,
  `not_isInvariantValue_of_premodularDim_eq_zero`, `not_isInvariantValue_vecG_zmod_two`: no
  value for a non-compact manifold, for a 3-manifold, or for a category with `D = 0`.
-/

namespace CraneYetter

universe w v u w'

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex

namespace IsInvariantValue

section DualVector

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

open Classical in
/-- Property (the dual vector is determined). If exactly one morphism `g₀` pairs with the
`i`-th vector of a basis to `1` and with the others to `0`, it is the dual vector. -/
theorem dualVector_eq_of_forall_iff (θ : 𝟭 C ≅ 𝟭 C) {X Y : C} {ι : Type*}
    (b : Module.Basis ι k (X ⟶ Y)) (i : ι) {g₀ : Y ⟶ X}
    (h : ∀ g : Y ⟶ X,
      (∀ j, endScalar k (ribbonTrace θ (b j ≫ g)) = if j = i then 1 else 0) ↔ g = g₀) :
    dualVector k θ b i = g₀ :=
  dite_existsUnique_choose_eq h

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Value. On an object `X` whose endomorphisms are the scalars and whose dimension `d` is
not zero, the dual vector of a basis vector `x • 𝟙` of the endomorphisms is `(x d)⁻¹ • 𝟙`:
the trace of the composite of the two is `1`. -/
theorem dualVector_of_unique (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (θ : 𝟭 C ≅ 𝟭 C) {X : C} (hX : Function.Bijective (algebraMap k (End X))) {ι : Type*}
    [Unique ι] (b : Module.Basis ι k (X ⟶ X)) (hd : ribbonScalarDim k θ X ≠ 0) (i : ι) :
    dualVector k θ b i = (endScalar k (b default) * ribbonScalarDim k θ X)⁻¹ • 𝟙 X :=
  dualVector_eq_of_forall_iff θ b i fun g =>
    forall_trace_comp_eq_iff_of_unique hunit θ hX b hd i
      (dec := fun _ => Classical.propDecidable _) g

/-- Default. On an object whose endomorphisms are the scalars and whose dimension is zero
the trace pairing vanishes, no morphism is dual to a basis vector, and the dual vector is
`0`. -/
theorem dualVector_eq_zero_of_dim_eq_zero (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (θ : 𝟭 C ≅ 𝟭 C) {X : C} (hX : Function.Bijective (algebraMap k (End X))) {ι : Type*}
    (b : Module.Basis ι k (X ⟶ X)) (hd : ribbonScalarDim k θ X = 0) (i : ι) :
    dualVector k θ b i = 0 := by
  classical
  refine dite_existsUnique_choose_eq_zero fun g hg => ?_
  have h1 := hg i
  rw [if_pos rfl] at h1
  exact endScalar_ribbonTrace_comp_ne_one_of_dim_eq_zero hunit θ hX hd (b i) g h1

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
open Classical in
/-- Property (the default is not reached; the dual vector is characterised). In a ribbon
fusion category whose simple objects have the scalars as endomorphisms, the trace pairing of
the morphisms `X ⟶ Y` with the morphisms `Y ⟶ X` is perfect, for all objects `X` and `Y`:
a morphism is the dual vector of the `i`-th vector of a basis exactly when it pairs with
that vector to `1` and with the other basis vectors to `0`. In particular the dual vector
satisfies these equations and is not the default. -/
theorem eq_dualVector_iff_of_isPremodular {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsPremodular k θ)
    (hend : ∀ (X : C) [Simple X], Module.finrank k (X ⟶ X) = 1) {X Y : C} {ι : Type*}
    (b : Module.Basis ι k (X ⟶ Y)) (i : ι) (g : Y ⟶ X) :
    g = dualVector k θ b i ↔
      ∀ j, endScalar k (ribbonTrace θ (b j ≫ g)) = if j = i then 1 else 0 := by
  have h := existsUnique_trace_comp_eq hθ hend b i
  unfold dualVector
  rw [dif_pos h]
  exact ⟨fun hg => hg ▸ h.choose_spec.1, fun hg => h.unique hg h.choose_spec.1⟩

end DualVector

section Symbol

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V}
  {I : Type*}

open Classical in
/-- Value (one object on all labels). Let every label carry an object `U` such that the
endomorphisms of `U ⊗ U` are the scalars, and let `d₂ ≠ 0` and `d₃` be the dimensions of
`U ⊗ U` and `U ⊗ U ⊗ U`. Every fusion space has dimension one; write `x τ` for the scalar of
the basis vector of a tetrahedron `τ`. The symbol of a positive 4-simplex `ξ` is

`x(ξ̂₄) x(ξ̂₂) x(ξ̂₀) (x(ξ̂₃) d₂)⁻¹ (x(ξ̂₁) d₂)⁻¹ d₃`:

the three tetrahedra on which `ξ` induces the orientation of the vertex order contribute
their basis vectors, the other two the dual vectors `(x d₂)⁻¹`, and the closed network of
identities is the dimension `d₃`. For a negative 4-simplex, and a ribbon structure, the
roles are exchanged: the symbol is `x(ξ̂₁) x(ξ̂₃) (x(ξ̂₀) d₂)⁻¹ (x(ξ̂₂) d₂)⁻¹ (x(ξ̂₄) d₂)⁻¹ d₃`. -/
theorem symbol_const (hunit : Function.Bijective (algebraMap k (End (𝟙_ C)))) {θ : 𝟭 C ≅ 𝟭 C}
    (U : C) (hU : Function.Bijective (algebraMap k (End (U ⊗ U))))
    (hd : ribbonScalarDim k θ (U ⊗ U) ≠ 0)
    {ι : (K.OrdTriangle → I) → K.OrdTetrahedron → Type*} [∀ l τ, Unique (ι l τ)]
    (B : ∀ l τ, Module.Basis (ι l τ) k (FusionSpace (fun _ : I => U) l τ))
    (l : K.OrdTriangle → I) (b : ∀ τ, ι l τ) (ξ : K.OrdFourSimplex) (positive : Prop)
    (hθ : positive ∨ IsRibbon θ) :
    symbol k θ (fun _ : I => U) B l b ξ positive =
      if positive then
        endScalar k (B l ξ.face4 default) * endScalar k (B l ξ.face2 default) *
          endScalar k (B l ξ.face0 default) *
          (endScalar k (B l ξ.face3 default) * ribbonScalarDim k θ (U ⊗ U))⁻¹ *
          (endScalar k (B l ξ.face1 default) * ribbonScalarDim k θ (U ⊗ U))⁻¹ *
          ribbonScalarDim k θ (U ⊗ U ⊗ U)
      else
        endScalar k (B l ξ.face1 default) * endScalar k (B l ξ.face3 default) *
          (endScalar k (B l ξ.face0 default) * ribbonScalarDim k θ (U ⊗ U))⁻¹ *
          (endScalar k (B l ξ.face2 default) * ribbonScalarDim k θ (U ⊗ U))⁻¹ *
          (endScalar k (B l ξ.face4 default) * ribbonScalarDim k θ (U ⊗ U))⁻¹ *
          ribbonScalarDim k θ (U ⊗ U ⊗ U) := by
  have hb : ∀ τ, b τ = default := fun τ => Subsingleton.elim _ _
  have hx : ∀ τ, (B l τ default : U ⊗ U ⟶ U ⊗ U) =
      endScalar k (B l τ default : U ⊗ U ⟶ U ⊗ U) • 𝟙 (U ⊗ U) := fun τ =>
    (endScalar_smul_id_eq hU _).symm
  have hdual : ∀ τ, (ᘁ((dualVector k θ (B l τ) default)ᘁ) : U ⊗ U ⟶ U ⊗ U) =
      (endScalar k (B l τ default : U ⊗ U ⟶ U ⊗ U) * ribbonScalarDim k θ (U ⊗ U))⁻¹ •
        𝟙 (U ⊗ U) := fun τ => by
    rw [leftAdjointMate_rightAdjointMate]
    exact dualVector_of_unique hunit θ hU (B l τ) hd default
  unfold symbol
  simp only [hb]
  split_ifs with h
  · have key := network_smul_id_of_obj θ U (h₃ := hdual ξ.face3) (h₁ := hdual ξ.face1)
      (a₄ := endScalar k (B l ξ.face4 default : U ⊗ U ⟶ U ⊗ U))
      (a₂ := endScalar k (B l ξ.face2 default : U ⊗ U ⟶ U ⊗ U))
      (a₀ := endScalar k (B l ξ.face0 default : U ⊗ U ⟶ U ⊗ U))
    rw [← hx, ← hx, ← hx] at key
    refine (congrArg (endScalar k) key).trans ?_
    rw [endScalar_smul hunit]
    rfl
  · have hθ' : IsRibbon θ := hθ.resolve_left h
    have key := networkMirror_smul_id_of_obj hθ' U (h₀ := hdual ξ.face0)
      (h₂ := hdual ξ.face2) (h₄ := hdual ξ.face4)
      (a₁ := endScalar k (B l ξ.face1 default : U ⊗ U ⟶ U ⊗ U))
      (a₃ := endScalar k (B l ξ.face3 default : U ⊗ U ⟶ U ⊗ U))
    rw [← hx, ← hx] at key
    refine (congrArg (endScalar k) key).trans ?_
    rw [endScalar_smul hunit]
    rfl

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Property (the coupons carry the dual vectors themselves). The symbol of a positive
4-simplex `0 < 1 < 2 < 3 < 4` is the scalar of the trace of the endomorphism of
`X₀₁₂ ⊗ X₀₂₃ ⊗ X₀₃₄` that applies the basis vectors of `ξ̂₄`, `ξ̂₂`, `ξ̂₀`, between which
the strand `X₁₂₃` crosses the strands `X₀₃₄` and `X₁₃₄` by a braiding and an inverse
braiding, arriving at `X₀₁₄ ⊗ X₁₂₄ ⊗ X₂₃₄`, and returns by the dual vectors of the basis
vectors of `ξ̂₃` and `ξ̂₁`, morphisms in the direction opposite to the fusion spaces. Here
`Xₐᵦᵧ` is the object of the label of the triangle with the vertices `a < b < c` of `ξ`. -/
theorem symbol_of_positive (θ : 𝟭 C ≅ 𝟭 C) (S : I → C)
    {ι : (K.OrdTriangle → I) → K.OrdTetrahedron → Type*}
    (B : ∀ l τ, Module.Basis (ι l τ) k (FusionSpace S l τ)) (l : K.OrdTriangle → I)
    (b : ∀ τ, ι l τ) (ξ : K.OrdFourSimplex) {positive : Prop} (h : positive) :
    symbol k θ S B l b ξ positive =
      endScalar k (ribbonTrace θ
        ((α_ (S (l ξ.face4.face3)) (S (l ξ.face4.face1)) (S (l ξ.face2.face1))).inv ≫
          B l ξ.face4 (b ξ.face4) ▷ S (l ξ.face2.face1) ≫
          (α_ (S (l ξ.face4.face2)) (S (l ξ.face4.face0)) (S (l ξ.face2.face1))).hom ≫
          S (l ξ.face4.face2) ◁ (β_ (S (l ξ.face4.face0)) (S (l ξ.face2.face1))).hom ≫
          (α_ (S (l ξ.face4.face2)) (S (l ξ.face2.face1)) (S (l ξ.face4.face0))).inv ≫
          B l ξ.face2 (b ξ.face2) ▷ S (l ξ.face4.face0) ≫
          (α_ (S (l ξ.face2.face2)) (S (l ξ.face2.face0)) (S (l ξ.face4.face0))).hom ≫
          S (l ξ.face2.face2) ◁ (β_ (S (l ξ.face4.face0)) (S (l ξ.face2.face0))).inv ≫
          S (l ξ.face2.face2) ◁ B l ξ.face0 (b ξ.face0) ≫
          (α_ (S (l ξ.face2.face2)) (S (l ξ.face0.face2)) (S (l ξ.face0.face0))).inv ≫
          dualVector k θ (B l ξ.face3) (b ξ.face3) ▷ S (l ξ.face0.face0) ≫
          (α_ (S (l ξ.face4.face3)) (S (l ξ.face3.face1)) (S (l ξ.face0.face0))).hom ≫
          S (l ξ.face4.face3) ◁ dualVector k θ (B l ξ.face1) (b ξ.face1))) := by
  classical
  unfold symbol fifteenJ.network
  rw [if_pos h, leftAdjointMate_rightAdjointMate, leftAdjointMate_rightAdjointMate]
  rfl

end Symbol

section Values

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  {X : Type w'} [TopologicalSpace X] {T : TriangulationB X}

/-- Value. A triangulation without triangles has the sum `D ^ (n₀ - n₁)`, where `D` adds up
the squared dimensions of the objects of the labels and `n₀`, `n₁` count the vertices and
the edges: it has one state, the empty one, and no triangle or 4-simplex contributes. -/
theorem stateSum_of_isEmpty_ordTriangle (θ : 𝟭 C ≅ 𝟭 C) {I : Type*} (S : I → C)
    {ι : (T.complex.toPreAbstractSimplicialComplex.OrdTriangle → I) →
      T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron → Type*}
    (B : ∀ l τ, Module.Basis (ι l τ) k (FusionSpace S l τ)) (oT : T.Orientation 4)
    [IsEmpty T.complex.toPreAbstractSimplicialComplex.OrdTriangle] :
    stateSum k θ S B oT = (∑ᶠ a : I, ribbonScalarDim k θ (S a) ^ 2) ^
      ((T.numVertices : ℤ) -
        (Nat.card T.complex.toPreAbstractSimplicialComplex.OrdEdge : ℤ)) := by
  have := StateSum.isEmpty_ordTetrahedron_of_isEmpty_ordTriangle
    (K := T.complex.toPreAbstractSimplicialComplex)
  have := isEmpty_ordFourSimplex_of_isEmpty_ordTriangle
    (K := T.complex.toPreAbstractSimplicialComplex)
  let _ : Unique (Σ l : T.complex.toPreAbstractSimplicialComplex.OrdTriangle → I,
      ∀ τ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron, ι l τ) :=
    (Equiv.sigmaUnique _ _).unique
  have h1 : (∑ᶠ s : (Σ l : T.complex.toPreAbstractSimplicialComplex.OrdTriangle → I,
      ∀ τ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron, ι l τ),
      (∏ᶠ f : T.complex.toPreAbstractSimplicialComplex.OrdTriangle,
        ribbonScalarDim k θ (S (s.1 f))) *
      ∏ᶠ σ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex,
        symbol k θ S B s.1 s.2 σ
          (∃ t : T.Simplex 4, (∀ i, t.vertex i = σ.toFun i) ∧ oT.sign t = 1)) = 1 := by
    rw [finsum_unique, finprod_of_isEmpty, finprod_of_isEmpty, mul_one]
  rw [stateSum, h1, mul_one]

/-- Value. A triangulation without tetrahedra has the sum `D ^ (n₀ - n₁) (∑_a d(a)) ^ n₂`,
for finitely many labels: a state is a labelling of the `n₂` triangles, its weight is the
product of the dimensions of its labels, and no 4-simplex contributes. -/
theorem stateSum_of_isEmpty_ordTetrahedron (θ : 𝟭 C ≅ 𝟭 C) {I : Type*} [Finite I] (S : I → C)
    {ι : (T.complex.toPreAbstractSimplicialComplex.OrdTriangle → I) →
      T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron → Type*}
    (B : ∀ l τ, Module.Basis (ι l τ) k (FusionSpace S l τ)) (oT : T.Orientation 4)
    [IsEmpty T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron] :
    stateSum k θ S B oT =
      (∑ᶠ a : I, ribbonScalarDim k θ (S a) ^ 2) ^
          ((T.numVertices : ℤ) -
            (Nat.card T.complex.toPreAbstractSimplicialComplex.OrdEdge : ℤ)) *
        (∑ᶠ a : I, ribbonScalarDim k θ (S a)) ^
          Nat.card T.complex.toPreAbstractSimplicialComplex.OrdTriangle := by
  have := isEmpty_ordFourSimplex_of_isEmpty_ordTetrahedron
    (K := T.complex.toPreAbstractSimplicialComplex)
  have := finite_ordTriangle_of_finite T.complex.toPreAbstractSimplicialComplex
  unfold stateSum
  congr 1
  simp only [finprod_of_isEmpty, mul_one]
  rw [← finsum_finprod_comp_eq_pow]
  exact finsum_comp_equiv (Equiv.sigmaUnique _ _)
    (f := fun l : T.complex.toPreAbstractSimplicialComplex.OrdTriangle → I =>
      ∏ᶠ f, ribbonScalarDim k θ (S (l f)))

/-- Value. A triangulation without faces has the sum `1`: it has one state, the empty one,
whose weight is an empty product, and `D ^ 0 = 1`. -/
theorem stateSum_eq_one_of_faces_eq_empty (θ : 𝟭 C ≅ 𝟭 C) {I : Type*} (S : I → C)
    {ι : (T.complex.toPreAbstractSimplicialComplex.OrdTriangle → I) →
      T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron → Type*}
    (B : ∀ l τ, Module.Basis (ι l τ) k (FusionSpace S l τ)) (oT : T.Orientation 4)
    (hT : T.complex.faces = ∅) : stateSum k θ S B oT = 1 := by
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

/-- Value. The two end points of a segment, the boundary of the 1-simplex, have the sum
`D ^ 2`: the vertices contribute the positive powers of `D`. -/
theorem stateSum_simplexBoundary_zero (θ : 𝟭 C ≅ 𝟭 C) {I : Type*} (S : I → C)
    {ι : ((TriangulationB.simplexBoundaryB 0).complex.toPreAbstractSimplicialComplex.OrdTriangle →
        I) →
      (TriangulationB.simplexBoundaryB 0).complex.toPreAbstractSimplicialComplex.OrdTetrahedron →
        Type*}
    (B : ∀ l τ, Module.Basis (ι l τ) k (FusionSpace S l τ))
    (oT : (TriangulationB.simplexBoundaryB 0).Orientation 4) :
    stateSum k θ S B oT = (∑ᶠ a : I, ribbonScalarDim k θ (S a) ^ 2) ^ 2 := by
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

/-- Value. The boundary of a tetrahedron, a 2-sphere with four vertices, six edges and four
triangles, has the sum `D ^ (4 - 6) (∑_a d(a)) ^ 4`, for finitely many labels: every triangle
contributes the dimension of its label. -/
theorem stateSum_simplexBoundary_two (θ : 𝟭 C ≅ 𝟭 C) {I : Type*} [Finite I] (S : I → C)
    {ι : ((TriangulationB.simplexBoundaryB 2).complex.toPreAbstractSimplicialComplex.OrdTriangle →
        I) →
      (TriangulationB.simplexBoundaryB 2).complex.toPreAbstractSimplicialComplex.OrdTetrahedron →
        Type*}
    (B : ∀ l τ, Module.Basis (ι l τ) k (FusionSpace S l τ))
    (oT : (TriangulationB.simplexBoundaryB 2).Orientation 4) :
    stateSum k θ S B oT =
      (∑ᶠ a : I, ribbonScalarDim k θ (S a) ^ 2) ^ (-2 : ℤ) *
        (∑ᶠ a : I, ribbonScalarDim k θ (S a)) ^ 4 := by
  have hne : ∀ s : Finset (Fin 4), s.card ≤ 3 → s ≠ Finset.univ := fun s hs h => by
    rw [h, Finset.card_univ, Fintype.card_fin] at hs
    omega
  have : IsEmpty
      (TriangulationB.simplexBoundaryB 2).complex.toPreAbstractSimplicialComplex.OrdTetrahedron :=
    ⟨fun τ => by
      obtain ⟨⟨a, b, c, d⟩, hab, hbc, hcd, -, hne'⟩ := τ
      have hcard : ({a, b, c, d} : Finset _).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hcd.ne]
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hbc.ne, (hbc.trans hcd).ne⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hab.ne, (hab.trans hbc).ne, (hab.trans (hbc.trans hcd)).ne⟩
      exact hne' (Finset.eq_univ_of_card _ (hcard.trans (Fintype.card_fin _).symm))⟩
  have hn : (TriangulationB.simplexBoundaryB 2).numVertices = 4 := rfl
  have he : Nat.card
      (TriangulationB.simplexBoundaryB 2).complex.toPreAbstractSimplicialComplex.OrdEdge = 6 := by
    have e : (TriangulationB.simplexBoundaryB 2).complex.toPreAbstractSimplicialComplex.OrdEdge ≃
        {p : Fin 4 × Fin 4 // p.1 < p.2} :=
      { toFun := fun e => ⟨e.1, e.2.1⟩
        invFun := fun p => ⟨p.1, p.2, Finset.insert_nonempty _ _,
          hne _ (Finset.card_le_two.trans (by norm_num))⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card]
    decide
  have ht : Nat.card
      (TriangulationB.simplexBoundaryB 2).complex.toPreAbstractSimplicialComplex.OrdTriangle =
      4 := by
    have e :
        (TriangulationB.simplexBoundaryB 2).complex.toPreAbstractSimplicialComplex.OrdTriangle ≃
          {p : Fin 4 × Fin 4 × Fin 4 // p.1 < p.2.1 ∧ p.2.1 < p.2.2} :=
      { toFun := fun t => ⟨t.1, t.2.1, t.2.2.1⟩
        invFun := fun p => ⟨p.1, p.2.1, p.2.2, Finset.insert_nonempty _ _,
          hne _ Finset.card_le_three⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card]
    decide
  rw [stateSum_of_isEmpty_ordTetrahedron, he, ht, hn]
  norm_num

end Values

section Const

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {X : Type w'} [TopologicalSpace X] {T : TriangulationB X}

open Classical in
/-- Value (cancellation). Let `θ` be a ribbon structure and let every label carry an object
`U` such that the endomorphisms of `U ⊗ U` are the scalars and `U ⊗ U` has dimension `1`.
Over an oriented triangulation of dimension four, with `P` the set of the 4-simplices of
sign `1`, the product of the symbols of a state, taken as positive on `P`, is the dimension
of `U ⊗ U ⊗ U` to the power of the number of 4-simplices, whichever bases are used: the
basis vector of a tetrahedron in one of the 4-simplices that contain it and its dual vector
in another are inverse scalars, and these cancel because the signed sum of the 4-simplices
is a cycle. -/
theorem finprod_symbol_const (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))
    {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) (U : C)
    (hU : Function.Bijective (algebraMap k (End (U ⊗ U))))
    (hd : ribbonScalarDim k θ (U ⊗ U) = 1) {I : Type*}
    {ι : (T.complex.toPreAbstractSimplicialComplex.OrdTriangle → I) →
      T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron → Type*}
    [∀ l τ, Unique (ι l τ)]
    (B : ∀ l τ, Module.Basis (ι l τ) k (FusionSpace (fun _ : I => U) l τ))
    (oT : T.Orientation 4) (P : Set T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex)
    (hP : ∀ ξ, ξ ∈ P ↔ ∃ s : T.Simplex 4, (∀ i, s.vertex i = ξ.toFun i) ∧ oT.sign s = 1)
    (l : T.complex.toPreAbstractSimplicialComplex.OrdTriangle → I) (b : ∀ τ, ι l τ) :
    ∏ᶠ σ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex,
        symbol k θ (fun _ : I => U) B l b σ (σ ∈ P) =
      ribbonScalarDim k θ (U ⊗ U ⊗ U) ^
        Nat.card T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex := by
  have : Finite T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex :=
    Finite.of_equiv _ ordFourSimplexEquiv
  have hx0 : ∀ τ, endScalar k (B l τ default : U ⊗ U ⟶ U ⊗ U) ≠ 0 := fun τ h0 =>
    (B l τ).ne_zero default ((endScalar_eq_zero_iff hU _).1 h0)
  let r : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron → kˣ := fun τ =>
    Units.mk0 _ (hx0 τ)
  have hsym : ∀ σ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex,
      symbol k θ (fun _ : I => U) B l b σ (σ ∈ P) =
        ((if σ ∈ P then r σ.face4 * r σ.face2 * r σ.face0 * (r σ.face3)⁻¹ * (r σ.face1)⁻¹
          else (r σ.face4 * r σ.face2 * r σ.face0 * (r σ.face3)⁻¹ * (r σ.face1)⁻¹)⁻¹ : kˣ) :
            k) * ribbonScalarDim k θ (U ⊗ U ⊗ U) := by
    intro σ
    rw [symbol_const hunit U hU (by rw [hd]; exact one_ne_zero) B l b σ _ (Or.inr hθ), hd]
    split_ifs with h
    · simp only [mul_one, Units.val_mul, Units.val_inv_eq_inv_val, r, Units.val_mk0]
    · simp only [mul_one, Units.val_mul, Units.val_inv_eq_inv_val, r, Units.val_mk0, mul_inv,
        inv_inv]
      ring
  have h := congrArg (Units.coeHom k) (finprod_dumbbell_eq_one oT P hP r)
  rw [MonoidHom.map_finprod _ (Set.toFinite _), map_one] at h
  simp_rw [hsym]
  rw [finprod_mul_distrib (Set.toFinite _) (Set.toFinite _), finprod_const_eq_pow_card]
  change (∏ᶠ σ, Units.coeHom k _) * _ = _
  rw [h, one_mul]

/-- Value (one object on all labels). Let `θ` be a ribbon structure, let there be one label,
carrying an object `U` such that the endomorphisms of `U ⊗ U` are the scalars and `U ⊗ U`
has dimension `1`, and let `d₁` and `d₃` be the dimensions of `U` and of `U ⊗ U ⊗ U`. For
every oriented triangulation of dimension four with `n₀` vertices, `n₁` edges, `n₂`
triangles and `n₄` 4-simplices the sum over the states is `(d₁²) ^ (n₀ - n₁) d₁ ^ n₂ d₃ ^ n₄`,
whichever bases are used: there is one state, a triangle contributes `d₁` and a 4-simplex
contributes `d₃`. -/
theorem stateSum_const (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))
    {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) (U : C)
    (hU : Function.Bijective (algebraMap k (End (U ⊗ U))))
    (hd : ribbonScalarDim k θ (U ⊗ U) = 1) {I : Type*} [Unique I]
    {ι : (T.complex.toPreAbstractSimplicialComplex.OrdTriangle → I) →
      T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron → Type*}
    [∀ l τ, Unique (ι l τ)]
    (B : ∀ l τ, Module.Basis (ι l τ) k (FusionSpace (fun _ : I => U) l τ))
    (oT : T.Orientation 4) :
    stateSum k θ (fun _ : I => U) B oT =
      (ribbonScalarDim k θ U ^ 2) ^
          ((T.numVertices : ℤ) -
            (Nat.card T.complex.toPreAbstractSimplicialComplex.OrdEdge : ℤ)) *
        ribbonScalarDim k θ U ^ Nat.card T.complex.toPreAbstractSimplicialComplex.OrdTriangle *
        ribbonScalarDim k θ (U ⊗ U ⊗ U) ^
          Nat.card T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex := by
  let _ : Unique (Σ l : T.complex.toPreAbstractSimplicialComplex.OrdTriangle → I,
      ∀ τ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron, ι l τ) :=
    (Equiv.sigmaUnique _ _).unique
  have := finite_ordTriangle_of_finite T.complex.toPreAbstractSimplicialComplex
  have hD : (∑ᶠ _ : I, ribbonScalarDim k θ U ^ 2) = ribbonScalarDim k θ U ^ 2 :=
    finsum_unique _
  have hprod := fun l b => finprod_symbol_const hunit hθ U hU hd B oT
    {σ | ∃ t : T.Simplex 4, (∀ i, t.vertex i = σ.toFun i) ∧ oT.sign t = 1} (fun _ => Iff.rfl) l b
  unfold stateSum
  rw [hD, mul_assoc]
  congr 1
  rw [finsum_unique]
  exact congrArg₂ (· * ·) (finprod_const_eq_pow_card _) (hprod _ _)

end Const

section Crossings

variable {G : Type u} {k : Type w} [AddCommGroup G] [Field k] {b : Bicharacter G k}
  {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V}
  {ι : (K.OrdTriangle → G) → K.OrdTetrahedron → Type*}
  (B : ∀ l τ, Module.Basis (ι l τ) k
    (FusionSpace (TensorCat.Pointed.mk : G → TensorCat.Pointed b) l τ))

/-- Value (the symbol sees the crossings of the network). In the pointed category of a
bicharacter `b`, with a ribbon structure for which every object has the dimension `1`, take
a state `(l, s)` whose basis vectors have the scalar `1`. The symbol of a 4-simplex
`0 < 1 < 2 < 3 < 4` taken as positive is `b(l₁₂₃, l₀₃₄) b(l₁₂₃, l₁₃₄)⁻¹`: the strand of the
triangle `123` passes over the strand of `034` and, in the opposite sense, over that of
`134`. For a bicharacter that is not symmetric the value changes when a crossing is
inverted. -/
theorem symbol_pointed_of_positive
    {θ : 𝟭 (TensorCat.Pointed b) ≅ 𝟭 (TensorCat.Pointed b)} (hθ : IsRibbon θ)
    (hd : ∀ x : TensorCat.Pointed b, ribbonScalarDim k θ x = 1) (l : K.OrdTriangle → G)
    (s : ∀ τ, ι l τ) (hs : ∀ τ, TensorCat.Pointed.scalar (B l τ (s τ)) = 1)
    (ξ : K.OrdFourSimplex) :
    symbol k θ TensorCat.Pointed.mk B l s ξ True =
      ((b.toFun (l ξ.face0.face3) (l ξ.face2.face1) *
        (b.toFun (l ξ.face0.face3) (l ξ.face0.face1))⁻¹ : kˣ) : k) := by
  have hp : ∀ τ, pointedScalar B l s τ = 1 := fun τ => Units.ext (hs τ)
  rw [symbol_pointed B l s hθ hd ξ True, if_pos trivial, if_pos trivial]
  simp only [hp, labelCrossing, one_mul, mul_one, inv_one, Units.val_one]

/-- Value (a negative 4-simplex). In the same state the symbol of the 4-simplex taken as
negative is the inverse `b(l₁₂₃, l₀₃₄)⁻¹ b(l₁₂₃, l₁₃₄)`: the mirror image of the network
inverts the two crossings. -/
theorem symbol_pointed_of_not_positive
    {θ : 𝟭 (TensorCat.Pointed b) ≅ 𝟭 (TensorCat.Pointed b)} (hθ : IsRibbon θ)
    (hd : ∀ x : TensorCat.Pointed b, ribbonScalarDim k θ x = 1) (l : K.OrdTriangle → G)
    (s : ∀ τ, ι l τ) (hs : ∀ τ, TensorCat.Pointed.scalar (B l τ (s τ)) = 1)
    (ξ : K.OrdFourSimplex) :
    symbol k θ TensorCat.Pointed.mk B l s ξ False =
      (((b.toFun (l ξ.face0.face3) (l ξ.face2.face1))⁻¹ *
        b.toFun (l ξ.face0.face3) (l ξ.face0.face1) : kˣ) : k) := by
  have hp : ∀ τ, pointedScalar B l s τ = 1 := fun τ => Units.ext (hs τ)
  rw [symbol_pointed B l s hθ hd ξ False, if_neg not_false, if_neg not_false]
  simp only [hp, labelCrossing, mul_inv, inv_inv, one_mul, mul_one, inv_one, Units.val_one]

attribute [local instance] TensorCat.Pointed.fact_prime_seven

/-- The bases of the fusion spaces of the pointed category of the bicharacter
`b(x, y) = 2 ^ (x y)` on `ℤ/3` over `ℤ/7`, with the object of degree `g` on the label `g`:
on a tetrahedron `a < b < c < d` with `l(abc) + l(acd) = l(abd) + l(bcd)` the space is a line
and the basis is its vector of scalar `1`; on the other tetrahedra the space is zero and the
basis has no vector. -/
noncomputable def unitBases {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V}
    (l : K.OrdTriangle → ZMod 3) (τ : K.OrdTetrahedron) :
    Module.Basis (PLift (l τ.face3 + l τ.face1 = l τ.face2 + l τ.face0)) (ZMod 7)
      (FusionSpace (TensorCat.Pointed.mk : ZMod 3 → TensorCat.Pointed Pointed.bicharThree) l τ) :=
  TensorCat.Pointed.homBasis _ _

/-- The function on the pairs of the vertices `0, …, 4` with the value `1` at `(1, 2)` and at
`(0, 3)` and the value `0` elsewhere. -/
def edgeMark (a b : Fin 5) : ZMod 3 :=
  if (a = 1 ∧ b = 2) ∨ (a = 0 ∧ b = 3) then 1 else 0

/-- The labelling `l(abc) = m(b, c) - m(a, c) + m(a, b)` of the triangles `a < b < c` of the
full complex on five vertices by `ℤ/3`, for the function `m = edgeMark`. Its labels on the
triangles `123`, `034` and `134` are `1`, `1` and `0`. -/
def coboundaryLabel (t : (⊤ : PreAbstractSimplicialComplex (Fin 5)).OrdTriangle) : ZMod 3 :=
  edgeMark t.1.2.1 t.1.2.2 - edgeMark t.1.1 t.1.2.2 + edgeMark t.1.1 t.1.2.1

/-- The state of the labelling `coboundaryLabel`: it satisfies
`l(abc) + l(acd) = l(abd) + l(bcd)` on every tetrahedron, whose space has the one basis
vector of `unitBases`. -/
def coboundaryState (τ : (⊤ : PreAbstractSimplicialComplex (Fin 5)).OrdTetrahedron) :
    PLift (coboundaryLabel τ.face3 + coboundaryLabel τ.face1 =
      coboundaryLabel τ.face2 + coboundaryLabel τ.face0) :=
  ⟨by
    change edgeMark τ.1.2.1 τ.1.2.2.1 - edgeMark τ.1.1 τ.1.2.2.1 + edgeMark τ.1.1 τ.1.2.1 +
        (edgeMark τ.1.2.2.1 τ.1.2.2.2 - edgeMark τ.1.1 τ.1.2.2.2 + edgeMark τ.1.1 τ.1.2.2.1) =
      edgeMark τ.1.2.1 τ.1.2.2.2 - edgeMark τ.1.1 τ.1.2.2.2 + edgeMark τ.1.1 τ.1.2.1 +
        (edgeMark τ.1.2.2.1 τ.1.2.2.2 - edgeMark τ.1.2.1 τ.1.2.2.2 +
          edgeMark τ.1.2.1 τ.1.2.2.1)
    abel⟩

/-- The 4-simplex `0 < 1 < 2 < 3 < 4` of the full complex on five vertices. -/
def fullFourSimplex : (⊤ : PreAbstractSimplicialComplex (Fin 5)).OrdFourSimplex :=
  ⟨(0, 1, 2, 3, 4), by decide, by decide, by decide, by decide, ⟨0, by simp⟩⟩

/-- Value (a state whose crossings are not symmetric). For the bicharacter
`b(x, y) = 2 ^ (x y)` on `ℤ/3` over `ℤ/7`, the ribbon structure `θ_g = b(g, g)` and the basis
vectors of scalar `1`, the 4-simplex `0 < 1 < 2 < 3 < 4` in the state `coboundaryState` has
the symbol `b(1, 1) b(1, 0)⁻¹ = 2` when it is positive and the inverse `4` when it is
negative: the strand of the triangle `123`, of label `1`, crosses the strand of `034`, of
label `1`, and that of `134`, of label `0`. With the first crossing inverted the positive
value would be `b(1, 1)⁻¹ = 4`. -/
theorem symbol_bicharThree_coboundaryState :
    symbol (ZMod 7) (TensorCat.Pointed.quadraticTwist Pointed.bicharThree) TensorCat.Pointed.mk
        unitBases coboundaryLabel coboundaryState fullFourSimplex True = 2 ∧
      symbol (ZMod 7) (TensorCat.Pointed.quadraticTwist Pointed.bicharThree)
        TensorCat.Pointed.mk unitBases coboundaryLabel coboundaryState fullFourSimplex False =
          4 := by
  have hθ := TensorCat.Pointed.isRibbon_quadraticTwist Pointed.bicharThree
  have hd := TensorCat.Pointed.ribbonScalarDim_quadraticTwist Pointed.bicharThree
  have hs : ∀ τ, TensorCat.Pointed.scalar
      (unitBases coboundaryLabel τ (coboundaryState τ)) = 1 :=
    fun τ => TensorCat.Pointed.scalar_homBasis _ _ _
  refine ⟨?_, ?_⟩
  · rw [symbol_pointed_of_positive unitBases hθ hd coboundaryLabel coboundaryState hs]
    decide
  · rw [symbol_pointed_of_not_positive unitBases hθ hd coboundaryLabel coboundaryState hs]
    decide

end Crossings

section Sphere

open TriangulationB.simplexBoundaryB

variable {G : Type u} {k : Type w} [AddCommGroup G] [Field k] (b : Bicharacter G k)
  {ι : (simplexBoundaryB.complex.OrdTriangle → G) →
    simplexBoundaryB.complex.OrdTetrahedron → Type*}
  (B : ∀ l τ, Module.Basis (ι l τ) k
    (FusionSpace (TensorCat.Pointed.mk : G → TensorCat.Pointed b) l τ))

/-- Value (the 4-sphere, with a braiding that is not symmetric). The boundary of the
5-simplex triangulates a 4-sphere; oriented by the signs `(-1) ^ a` of its six 4-simplices,
its sum over the states for the pointed category of a bicharacter `b` on a finite abelian
group `G`, with the object of degree `g` on the label `g`, the ribbon structure
`θ_g = b(g, g)` and any bases of the fusion spaces, is `|G|`, which is `D`. There are
`|G| ^ 10` states, the labellings `l` of the 20 triangles with
`l(abc) + l(acd) = l(abd) + l(bcd)` on every tetrahedron, each of weight `D ^ (6 - 15)`: in
the product of the six symbols every basis vector cancels against its dual vector, and the
crossings `b(l₁₂₃, l₀₃₄) b(l₁₂₃, l₁₃₄)⁻¹` of the six networks cancel by the relations of two
tetrahedra. The value is stated for the sum itself: the category `Pointed b`, whose objects
are all the graded families, is not a fusion category (`TensorCat.Pointed.not_isFusion`), so
no scalar is in the relation `CraneYetter.IsInvariantValue` for it. -/
theorem stateSum_simplexBoundary_pointed [Finite G] :
    stateSum k (TensorCat.Pointed.quadraticTwist b) TensorCat.Pointed.mk B (orientation 4) =
      (Nat.card G : k) := by
  have hfin : Finite (Σ l : simplexBoundaryB.complex.OrdTriangle → G, ∀ τ, ι l τ) :=
    Nat.finite_of_card_ne_zero (by
      rw [natCard_state_simplexBoundary_pointed B]
      exact pow_ne_zero _ Nat.card_pos.ne')
  have hN : ∑ᶠ a : G, (1 : k) ^ 2 = (Nat.card G : k) := by
    rw [one_pow, finsum_const_eq_card_nsmul, nsmul_eq_mul, mul_one]
  have hn : (((TriangulationB.simplexBoundaryB 4).numVertices : ℕ) : ℤ) = 6 := rfl
  change (∑ᶠ a : G,
      ribbonScalarDim k (TensorCat.Pointed.quadraticTwist b) (TensorCat.Pointed.mk a) ^ 2) ^
      ((((TriangulationB.simplexBoundaryB 4).numVertices : ℕ) : ℤ) -
        (Nat.card simplexBoundaryB.complex.OrdEdge : ℤ)) *
    ∑ᶠ s : (Σ l : simplexBoundaryB.complex.OrdTriangle → G, ∀ τ, ι l τ),
      (∏ᶠ f : simplexBoundaryB.complex.OrdTriangle,
        ribbonScalarDim k (TensorCat.Pointed.quadraticTwist b) (TensorCat.Pointed.mk (s.1 f))) *
      ∏ᶠ σ : simplexBoundaryB.complex.OrdFourSimplex,
        symbol k (TensorCat.Pointed.quadraticTwist b) TensorCat.Pointed.mk B s.1 s.2 σ
          (∃ t : (TriangulationB.simplexBoundaryB 4).Simplex 4,
            (∀ i, t.vertex i = σ.toFun i) ∧ (orientation 4).sign t = 1) = _
  simp_rw [TensorCat.Pointed.ribbonScalarDim_quadraticTwist,
    finprod_symbol_simplexBoundary_pointed B]
  rw [hN, hn, simplexBoundaryB.natCard_ordEdge, finprod_one, mul_one,
    finsum_const_eq_card_nsmul, natCard_state_simplexBoundary_pointed B, nsmul_eq_mul, mul_one,
    Nat.cast_pow]
  by_cases h0 : (Nat.card G : k) = 0
  · simp [h0]
  · rw [← zpow_natCast, ← zpow_add₀ h0]
    norm_num

/-- Link with the state sum with a label on every tetrahedron (the 4-sphere, a braiding that
is not symmetric). For the pointed category of a bicharacter on a finite abelian group with
the ribbon structure of its quadratic form, the sum over the states of the boundary of the
5-simplex is the state sum `CraneYetter.IsStateSum.stateSum` of Crane, Kauffman and Yetter
with labels on the triangles and on the tetrahedra, whichever bases the two are formed
with. -/
theorem stateSum_simplexBoundary_pointed_eq_stateSum [Finite G] {ι' : G → G → G → Type*}
    (B' : ∀ x y z : G, Module.Basis (ι' x y z) k
      ((TensorCat.Pointed.mk x : TensorCat.Pointed b) ⊗ TensorCat.Pointed.mk y ⟶
        TensorCat.Pointed.mk z)) :
    stateSum k (TensorCat.Pointed.quadraticTwist b) TensorCat.Pointed.mk B (orientation 4) =
      IsStateSum.stateSum k (TensorCat.Pointed.quadraticTwist b) TensorCat.Pointed.mk B'
        (orientation 4) := by
  rw [stateSum_simplexBoundary_pointed, CraneYetter.stateSum_simplexBoundary_pointed]

end Sphere

section Independence

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {X : Type w'} [TopologicalSpace X] {T : TriangulationB X}

/-- Property (a basis meets its dual vectors). In a ribbon fusion category whose simple
objects have the scalars as endomorphisms, let `β` be a bilinear form on the morphisms
`X ⟶ Y` and the morphisms `Y ⟶ X`. The contraction `∑ᵢ β (bᵢ, bᵢ*)` along a basis `b` of the
morphisms `X ⟶ Y` and its dual vectors `bᵢ*` is the same for all bases: a change of basis
by a matrix changes the dual vectors by the inverse transpose. -/
theorem sum_dualVector_eq_of_bases (hθ : IsPremodular k θ)
    (hend : ∀ (X : C) [Simple X], Module.finrank k (X ⟶ X) = 1) {X Y : C} {ι ι' : Type*}
    [Fintype ι] [Fintype ι'] (β : (X ⟶ Y) →ₗ[k] (Y ⟶ X) →ₗ[k] k)
    (b : Module.Basis ι k (X ⟶ Y)) (b' : Module.Basis ι' k (X ⟶ Y)) :
    ∑ i, β (b i) (dualVector k θ b i) = ∑ j, β (b' j) (dualVector k θ b' j) := by
  classical
  have hF : IsFusion k C := hθ.1
  have := hF.monoidalPreadditiveB
  have := hF.monoidalLinear
  exact LinearMap.sum_basis_dual_eq (tracePairing hF.unit_end θ X Y) β
    (fun w hw => eq_zero_of_forall_trace_comp_eq_zero_of_isPremodular hθ hend w hw)
    b (dualVector k θ b) (fun i j => trace_comp_dualVector_of_isPremodular hθ hend b i j)
    b' (dualVector k θ b') (fun i j => trace_comp_dualVector_of_isPremodular hθ hend b' i j)

/-- Property (independence of the bases). In a ribbon fusion category whose simple objects
have the scalars as endomorphisms, the sum over the states of an oriented triangulation in
which no tetrahedron lies on more than two 4-simplices is the same for all bases of the
fusion spaces, whatever objects stand on the labels. A tetrahedron on two 4-simplices
carries its basis vector in the network of one and the dual vector in the network of the
other, because the signed sum of the 4-simplices is a cycle, and the networks are linear in
each coupon: the sum over the basis vectors of one tetrahedron is a contraction along a
basis and its dual vectors. A tetrahedron on no 4-simplex contributes the number of its
basis vectors. -/
theorem stateSum_eq_of_bases (hθ : IsPremodular k θ)
    (hend : ∀ (X : C) [Simple X], Module.finrank k (X ⟶ X) = 1) {I : Type*} [Finite I]
    (S : I → C)
    {ι : (T.complex.toPreAbstractSimplicialComplex.OrdTriangle → I) →
      T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron → Type*}
    (B B' : ∀ l τ, Module.Basis (ι l τ) k (FusionSpace S l τ)) (oT : T.Orientation 4)
    (h2 : ∀ t : T.Simplex 3, Nat.card {s : T.Simplex 4 // t.1 ⊆ s.1} ≤ 2) :
    stateSum k θ S B oT = stateSum k θ S B' oT := by
  classical
  have hF : IsFusion k C := hθ.1
  have hfin : ∀ l τ, Finite (ι l τ) := fun l τ => by
    have : Module.Finite k (FusionSpace S l τ) := hF.finite_hom _ _
    exact Module.Finite.finite_basis (B l τ)
  have := Fintype.ofFinite (T.complex.toPreAbstractSimplicialComplex.OrdTriangle → I)
  have := Fintype.ofFinite T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron
  have : ∀ l τ, Fintype (ι l τ) := fun l τ => Fintype.ofFinite _
  unfold stateSum
  congr 1
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Fintype.sum_sigma, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun l _ => ?_
  dsimp only
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  simp only [symbol_eq_symbolHom]
  exact Fintype.sum_pi_apply_eq_of_forall_sum_update
    (fun u g => ∏ᶠ ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex,
      symbolHom k θ S l ξ (∃ t : T.Simplex 4, (∀ i, t.vertex i = ξ.toFun i) ∧ oT.sign t = 1)
        u g)
    (fun τ i => B l τ i) (fun τ i => B' l τ i) (fun τ i => dualVector k θ (B l τ) i)
    (fun τ i => dualVector k θ (B' l τ) i)
    (fun τ₀ u g => sum_finprod_symbolHom_update_eq hθ hend S l oT h2 τ₀ (B l τ₀) (B' l τ₀) u g)

/-- Property (independence of the simple objects and of the bases). In a ribbon fusion
category, the sum over the states of an oriented triangulation in which no tetrahedron lies
on more than two 4-simplices is the same for any two choices of simple objects, one in each
isomorphism class, with the scalars as endomorphisms, and any bases of the fusion spaces:
isomorphisms between the objects carry one family of bases to bases for the other objects,
with the same symbols, and the bases do not matter. -/
theorem stateSum_eq_of_representatives (hθ : IsPremodular k θ) (S S' : SimpleClass C → C)
    (hS : ∀ a, ∃ _ : Simple (S a), SimpleClass.mk (S a) = a)
    (hS' : ∀ a, ∃ _ : Simple (S' a), SimpleClass.mk (S' a) = a)
    (hend : ∀ a, Module.finrank k (S a ⟶ S a) = 1)
    {ι ι' : (T.complex.toPreAbstractSimplicialComplex.OrdTriangle → SimpleClass C) →
      T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron → Type*}
    (B : ∀ l τ, Module.Basis (ι l τ) k (FusionSpace S l τ))
    (B' : ∀ l τ, Module.Basis (ι' l τ) k (FusionSpace S' l τ)) (oT : T.Orientation 4)
    (h2 : ∀ t : T.Simplex 3, Nat.card {s : T.Simplex 4 // t.1 ⊆ s.1} ≤ 2) :
    stateSum k θ S B oT = stateSum k θ S' B' oT := by
  have hF : IsFusion k C := hθ.1
  have hfinI : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have hendX : ∀ (X : C) [Simple X], Module.finrank k (X ⟶ X) = 1 := fun X _ => by
    obtain ⟨hs, ha⟩ := hS (SimpleClass.mk X)
    obtain ⟨e⟩ := (SimpleClass.mk_eq_mk_iff (S (SimpleClass.mk X)) X).1 ha
    rw [← (Linear.homCongr k e e).finrank_eq]
    exact hend _
  have hφ : ∀ a, Nonempty (S a ≅ S' a) := fun a => by
    obtain ⟨hs, ha⟩ := hS a
    obtain ⟨hs', ha'⟩ := hS' a
    exact (SimpleClass.mk_eq_mk_iff (S a) (S' a)).1 (ha.trans ha'.symm)
  let φ : ∀ a, S a ≅ S' a := fun a => (hφ a).some
  -- the bases `B`, carried to the fusion spaces of `S'`
  let B'' : ∀ l τ, Module.Basis (ι l τ) k (FusionSpace S' l τ) := fun l τ =>
    (B l τ).map (Linear.homCongr k (φ (l τ.face3) ⊗ᵢ φ (l τ.face1))
      (φ (l τ.face2) ⊗ᵢ φ (l τ.face0)))
  have h1 : stateSum k θ S' B'' oT = stateSum k θ S B oT :=
    stateSum_eq_of_iso hθ.2 S S' φ B B'' (fun _ _ => Equiv.refl _)
      (fun l τ i => by
        rw [Equiv.refl_apply, Module.Basis.map_apply, Linear.homCongr_apply, Category.assoc])
      oT
  have hfin : ∀ l τ, Finite (ι l τ) := fun l τ => by
    have : Module.Finite k (FusionSpace S l τ) := hF.finite_hom _ _
    exact Module.Finite.finite_basis (B l τ)
  have hfin' : ∀ l τ, Finite (ι' l τ) := fun l τ => by
    have : Module.Finite k (FusionSpace S' l τ) := hF.finite_hom _ _
    exact Module.Finite.finite_basis (B' l τ)
  -- the two families of bases of the fusion spaces of `S'`, on the same index types
  let e : ∀ l τ, ι l τ ≃ ι' l τ := fun l τ => (B'' l τ).indexEquiv (B' l τ)
  have h2' : stateSum k θ S' (fun l τ => (B'' l τ).reindex (e l τ)) oT =
      stateSum k θ S' B'' oT :=
    stateSum_eq_of_iso hθ.2 S' S' (fun a => Iso.refl _) B''
      (fun l τ => (B'' l τ).reindex (e l τ)) e
      (fun l τ i => by
        rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply]
        simp)
      oT
  rw [← h1, ← h2']
  exact stateSum_eq_of_bases hθ hendX S' _ B' oT h2

end Independence

end IsInvariantValue

open scoped Manifold

section Relation

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type w'} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {T : TriangulationB M} {z : k}

/-- Property. A manifold with a triangulation that has a value of the invariant has dimension
four. -/
theorem IsInvariantValue.finrank_eq (h : IsInvariantValue k θ M o T z) :
    Module.finrank ℝ E = 4 := by
  obtain ⟨S, B, oT, -, -, -, -, hfc, -⟩ := h
  exact hfc.finrank_eq

/-- Property (closed manifolds). A manifold with a triangulation that has a value of the
invariant is compact, and it has a fundamental cycle whose boundary vanishes: the signed sum
of the 4-simplices of an oriented triangulation is a cycle. -/
theorem IsInvariantValue.compactSpace_and_exists_isFundamentalCycle
    (h : IsInvariantValue k θ M o T z) :
    CompactSpace M ∧ ∃ c : AlgebraicTopology.singularChain M 4,
      Manifold.IsFundamentalCycle o c ∧ AlgebraicTopology.singularChainBoundary M 4 c = 0 := by
  obtain ⟨S, B, oT, -, -, -, -, hfc, -⟩ := h
  exact ⟨compactSpace_of_triangulation T, _, hfc, oT.singularChainBoundary_singularChain⟩

/-- Property. Only ribbon fusion categories have values of the invariant. -/
theorem IsInvariantValue.isPremodular (h : IsInvariantValue k θ M o T z) :
    IsPremodular k θ := by
  obtain ⟨S, B, oT, hθ, -⟩ := h
  exact hθ

/-- Property. Only categories whose global dimension `D`, which adds up the squared
dimensions of the simple objects, is not zero have values of the invariant. -/
theorem IsInvariantValue.premodularDim_ne_zero (h : IsInvariantValue k θ M o T z) :
    premodularDim k θ ≠ 0 := by
  obtain ⟨S, B, oT, hθ, hS, -, hN, -⟩ := h
  rw [hθ.premodularDim_eq, premodularDimAux]
  have hcongr : ∀ a : SimpleClass C,
      ribbonScalarDim k θ a.out ^ 2 = ribbonScalarDim k θ (S a) ^ 2 := fun a => by
    obtain ⟨hs, ha⟩ := hS a
    obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso (S a)
    rw [ha] at e
    rw [ribbonScalarDim_eq_of_iso k θ e]
  rwa [finsum_congr hcongr]

/-- Property. When a value of the invariant exists, the endomorphisms of every simple object
are the scalars. -/
theorem IsInvariantValue.finrank_end_eq_one (h : IsInvariantValue k θ M o T z)
    (X : C) [Simple X] : Module.finrank k (X ⟶ X) = 1 := by
  obtain ⟨S, B, oT, -, hS, hend, -⟩ := h
  obtain ⟨hs, ha⟩ := hS (SimpleClass.mk X)
  obtain ⟨e⟩ := (SimpleClass.mk_eq_mk_iff (S (SimpleClass.mk X)) X).1 ha
  rw [← (Linear.homCongr k e e).finrank_eq]
  exact hend _

open Classical in
/-- Property (the defaults of the dual vectors are not reached). When a value of the
invariant exists, the dual vector of every vector of every basis of a space of morphisms
pairs with that vector to `1` and with the other basis vectors to `0`: the dual vectors form
the dual basis for the trace pairing. -/
theorem IsInvariantValue.trace_comp_dualVector (h : IsInvariantValue k θ M o T z) {X Y : C}
    {ι : Type*} (b : Module.Basis ι k (X ⟶ Y)) (i j : ι) :
    endScalar k (ribbonTrace θ (b j ≫ IsInvariantValue.dualVector k θ b i)) =
      if j = i then 1 else 0 :=
  (IsInvariantValue.eq_dualVector_iff_of_isPremodular h.isPremodular
    (fun X _ => h.finrank_end_eq_one X) b i _).1 rfl j

/-- Property. The sum over the states of an oriented triangulation of `M` whose chain is a
fundamental cycle of `(M, o)` is a value of the invariant for that triangulation, whichever
representatives `S` of the simple objects and whichever bases `B` of the fusion spaces it is
computed with. -/
theorem isInvariantValue_of_triangulation (hθ : IsPremodular k θ)
    (S : SimpleClass C → C)
    (B : ∀ (l : T.complex.toPreAbstractSimplicialComplex.OrdTriangle → SimpleClass C)
      (τ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron),
      Module.Basis (Fin (Module.finrank k (IsInvariantValue.FusionSpace S l τ))) k
        (IsInvariantValue.FusionSpace S l τ))
    (hS : ∀ a, ∃ _ : Simple (S a), SimpleClass.mk (S a) = a)
    (hend : ∀ a, Module.finrank k (S a ⟶ S a) = 1)
    (hN : (∑ᶠ a, ribbonScalarDim k θ (S a) ^ 2) ≠ 0)
    (oT : T.Orientation 4) (hfc : Manifold.IsFundamentalCycle o oT.singularChain) :
    IsInvariantValue k θ M o T (IsInvariantValue.stateSum k θ S B oT) :=
  ⟨S, B, oT, hθ, hS, hend, hN, hfc, rfl⟩

/-- Property. An oriented triangulation of `M` whose chain is a fundamental cycle of
`(M, o)` has a value of the invariant, for every ribbon fusion category with simple objects
as the definition asks: the fusion spaces have finite dimension, so they have bases. -/
theorem exists_isInvariantValue_of_triangulation (hθ : IsPremodular k θ)
    (S : SimpleClass C → C) (hS : ∀ a, ∃ _ : Simple (S a), SimpleClass.mk (S a) = a)
    (hend : ∀ a, Module.finrank k (S a ⟶ S a) = 1)
    (hN : (∑ᶠ a, ribbonScalarDim k θ (S a) ^ 2) ≠ 0)
    (oT : T.Orientation 4) (hfc : Manifold.IsFundamentalCycle o oT.singularChain) :
    ∃ z, IsInvariantValue k θ M o T z := by
  have hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y) := hθ.1.finite_hom
  exact ⟨_, isInvariantValue_of_triangulation hθ S (fun _ _ => Module.finBasis k _) hS hend hN
    oT hfc⟩

/-- Orientation reversal: the values of the invariant for a triangulation of the manifold with
the reversed orientation are its values for the manifold itself computed with all the signs
reversed, so that every network is replaced by its mirror image and the coupons exchange
basis vectors and dual vectors. -/
theorem isInvariantValue_neg_iff :
    IsInvariantValue k θ M (-o) T z ↔
      ∃ (S : SimpleClass C → C)
          (B : ∀ (l : T.complex.toPreAbstractSimplicialComplex.OrdTriangle → SimpleClass C)
            (τ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron),
            Module.Basis (Fin (Module.finrank k (IsInvariantValue.FusionSpace S l τ))) k
              (IsInvariantValue.FusionSpace S l τ))
          (oT : T.Orientation 4),
        IsPremodular k θ ∧
          (∀ a, ∃ _ : Simple (S a), SimpleClass.mk (S a) = a) ∧
          (∀ a, Module.finrank k (S a ⟶ S a) = 1) ∧
          (∑ᶠ a, ribbonScalarDim k θ (S a) ^ 2) ≠ 0 ∧
          Manifold.IsFundamentalCycle o oT.singularChain ∧
          z = IsInvariantValue.stateSum k θ S B oT.negSigns := by
  constructor
  · rintro ⟨S, B, oT, h1, h2, h4, h6, h7, h8⟩
    refine ⟨S, B, oT.negSigns, h1, h2, h4, h6, ?_, ?_⟩
    · rw [TriangulationB.Orientation.singularChain_negSigns]
      exact Manifold.isFundamentalCycle_neg_iff.1 h7
    · rwa [TriangulationB.Orientation.negSigns_negSigns]
  · rintro ⟨S, B, oT, h1, h2, h4, h6, h7, h8⟩
    refine ⟨S, B, oT.negSigns, h1, h2, h4, h6, ?_, h8⟩
    rw [TriangulationB.Orientation.singularChain_negSigns, Manifold.isFundamentalCycle_neg_iff,
      neg_neg]
    exact h7

/-- Non-example. Euclidean 4-space, which is not compact, has no finite triangulation, so
nothing is a value of the invariant for a triangulation of it. -/
theorem not_isInvariantValue_euclideanSpace
    (o : Manifold.Orientation (𝓡 4) (EuclideanSpace ℝ (Fin 4)))
    (T : TriangulationB (EuclideanSpace ℝ (Fin 4))) :
    ¬ IsInvariantValue k θ (EuclideanSpace ℝ (Fin 4)) o T z := fun _ =>
  not_compactSpace_iff.2 inferInstance (compactSpace_of_triangulation T)

/-- Non-example. A triangulation of a 3-manifold has no value of the invariant: a manifold
modelled on Euclidean 3-space has dimension three. -/
theorem not_isInvariantValue_of_finrank_eq_three {M : Type w'} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    (o : Manifold.Orientation (𝓡 3) M) (T : TriangulationB M) :
    ¬ IsInvariantValue k θ M o T z := fun h => by
  have h4 := h.finrank_eq
  rw [finrank_euclideanSpace_fin] at h4
  omega

/-- Non-example. A category whose global dimension `D` is zero has no value of the invariant,
for any triangulation of any manifold. -/
theorem not_isInvariantValue_of_premodularDim_eq_zero (h0 : premodularDim k θ = 0) :
    ¬ IsInvariantValue k θ M o T z :=
  fun h => h.premodularDim_ne_zero h0

/-- Value. A triangulation of the empty manifold of dimension four has the value `1`, the
empty product, and no other, for every ribbon fusion category that has representatives `S`
of its simple objects with scalar endomorphisms and `D ≠ 0`: the triangulation is empty,
with one state of weight `1`. -/
theorem isInvariantValue_iff_eq_one_of_isEmpty [IsEmpty M] (hE : Module.finrank ℝ E = 4)
    (hθ : IsPremodular k θ) (S : SimpleClass C → C)
    (hS : ∀ a, ∃ _ : Simple (S a), SimpleClass.mk (S a) = a)
    (hend : ∀ a, Module.finrank k (S a ⟶ S a) = 1)
    (hN : (∑ᶠ a, ribbonScalarDim k θ (S a) ^ 2) ≠ 0) :
    IsInvariantValue k θ M o T z ↔ z = 1 := by
  have hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y) := hθ.1.finite_hom
  constructor
  · rintro ⟨S', B', oT, -, -, -, -, -, rfl⟩
    exact IsInvariantValue.stateSum_eq_one_of_faces_eq_empty k θ S' B' oT
      (StateSum.faces_eq_empty_of_isEmpty T)
  · rintro rfl
    have hfaces : T.faces = ∅ := StateSum.faces_eq_empty_of_isEmpty T
    have hmem : ∀ s : Finset (Fin T.numVertices), s ∉ T.complex.faces := fun s hs =>
      Set.notMem_empty s (hfaces ▸ hs)
    let oT : T.Orientation 4 :=
      { sign := fun s => absurd s.2.1 (hmem _)
        boundary_eq_zero := fun _ ht => absurd ht (hmem _) }
    refine ⟨S, fun _ _ => Module.finBasis k _, oT, hθ, hS, hend, hN, ?_, ?_⟩
    · have h0 : oT.singularChain = 0 :=
        Finset.sum_eq_zero fun s _ => absurd s.2.1 (hmem _)
      rw [h0]
      exact ⟨hE, by simp, fun x => isEmptyElim x⟩
    · exact (IsInvariantValue.stateSum_eq_one_of_faces_eq_empty k θ S _ _ hfaces).symm

/-- The source's setting. Over an algebraically closed field the endomorphisms of the simple
objects of a ribbon fusion category are the scalars, by Schur's lemma, so the relation is
the one with no condition on the endomorphisms: `z` is the sum over the states for some
simple objects, one in each class, some bases and some signs whose chain is a fundamental
cycle, for a ribbon fusion category with `D ≠ 0`. -/
theorem isInvariantValue_iff_of_isAlgClosed [IsAlgClosed k] :
    IsInvariantValue k θ M o T z ↔
      ∃ (S : SimpleClass C → C)
          (B : ∀ (l : T.complex.toPreAbstractSimplicialComplex.OrdTriangle → SimpleClass C)
            (τ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron),
            Module.Basis (Fin (Module.finrank k (IsInvariantValue.FusionSpace S l τ))) k
              (IsInvariantValue.FusionSpace S l τ))
          (oT : T.Orientation 4),
        IsPremodular k θ ∧
          (∀ a, ∃ _ : Simple (S a), SimpleClass.mk (S a) = a) ∧
          (∑ᶠ a, ribbonScalarDim k θ (S a) ^ 2) ≠ 0 ∧
          Manifold.IsFundamentalCycle o oT.singularChain ∧
          z = IsInvariantValue.stateSum k θ S B oT := by
  constructor
  · rintro ⟨S, B, oT, h1, h2, -, h6, h7, h8⟩
    exact ⟨S, B, oT, h1, h2, h6, h7, h8⟩
  · rintro ⟨S, B, oT, h1, h2, h6, h7, h8⟩
    have := h1.1
    refine ⟨S, B, oT, h1, h2, fun a => ?_, h6, h7, h8⟩
    obtain ⟨hs, -⟩ := h2 a
    exact (bijective_algebraMap_end_iff_finrank _).1
      (IsLocallyFinite.bijective_algebraMap_end k (S a))

end Relation

section OneClass

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type w'} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {T : TriangulationB M} {θ : 𝟭 C ≅ 𝟭 C}
  {z : k}

/-- Value. For a ribbon fusion category in which all simple objects are isomorphic, such as
the finite-dimensional vector spaces, every value of the invariant of every oriented
manifold is `1`: there is one state, with an object isomorphic to the unit object on every
triangle, the basis vector of a tetrahedron and its dual vector are inverse scalars, and
these cancel because the signed sum of the 4-simplices is a cycle. -/
theorem IsInvariantValue.eq_one_of_subsingleton [Subsingleton (SimpleClass C)]
    (h : IsInvariantValue k θ M o T z) : z = 1 := by
  obtain ⟨S, B, oT, hC, hS, -, -, -, rfl⟩ := h
  have hF : IsFusion k C := hC.1
  have := hF.monoidalPreadditiveB
  have := hF.monoidalLinear
  have hunit := hF.unit_end
  have hs1 : Simple (𝟙_ C) := simple_unit_of_isSemisimple k
  have hsub : ∀ a : SimpleClass C, a = SimpleClass.mk (𝟙_ C) := fun a => Subsingleton.elim _ _
  obtain ⟨U, rfl⟩ : ∃ U, S = fun _ => U :=
    ⟨S (SimpleClass.mk (𝟙_ C)), funext fun a => by rw [hsub a]⟩
  obtain ⟨hsU, haU⟩ := hS (SimpleClass.mk (𝟙_ C))
  obtain ⟨e⟩ := (SimpleClass.mk_eq_mk_iff U (𝟙_ C)).1 haU
  have e2 : U ⊗ U ≅ 𝟙_ C := (e ⊗ᵢ e) ≪≫ λ_ (𝟙_ C)
  have e3 : U ⊗ U ⊗ U ≅ 𝟙_ C := (e ⊗ᵢ e2) ≪≫ λ_ (𝟙_ C)
  have hU : Function.Bijective (algebraMap k (End (U ⊗ U))) :=
    bijective_algebraMap_end_of_iso hunit e2.symm
  have hd1 : ribbonScalarDim k θ (𝟙_ C) = 1 :=
    hC.2.1.ribbonScalarDim_unit k (id_ne_zero_of_bijective_algebraMap hunit)
  have hdU : ribbonScalarDim k θ U = 1 := by rw [ribbonScalarDim_eq_of_iso k θ e, hd1]
  have hd2 : ribbonScalarDim k θ (U ⊗ U) = 1 := by rw [ribbonScalarDim_eq_of_iso k θ e2, hd1]
  have hd3 : ribbonScalarDim k θ (U ⊗ U ⊗ U) = 1 := by
    rw [ribbonScalarDim_eq_of_iso k θ e3, hd1]
  have hfin : Module.finrank k (U ⊗ U ⟶ U ⊗ U) = 1 :=
    (bijective_algebraMap_end_iff_finrank _).1 hU
  have hι : ∀ (l : T.complex.toPreAbstractSimplicialComplex.OrdTriangle → SimpleClass C)
      (τ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron),
      Unique (Fin (Module.finrank k
        (IsInvariantValue.FusionSpace (fun _ : SimpleClass C => U) l τ))) := fun l τ => by
    change Unique (Fin (Module.finrank k (U ⊗ U ⟶ U ⊗ U)))
    rw [hfin]
    infer_instance
  have : Unique (SimpleClass C) := uniqueOfSubsingleton (SimpleClass.mk (𝟙_ C))
  rw [IsInvariantValue.stateSum_const hunit hC.2 U hU hd2 B oT, hdU, hd3]
  simp

/-- Property (the independence of the choices, for one class of simple objects). For a
ribbon fusion category in which all simple objects are isomorphic, the values of the
invariant for any two triangulations of an oriented manifold, formed with any simple objects
and bases, are equal: here the independence of the triangulation is proved. -/
theorem IsInvariantValue.eq_of_subsingleton [Subsingleton (SimpleClass C)]
    {T' : TriangulationB M} {z' : k} (h : IsInvariantValue k θ M o T z)
    (h' : IsInvariantValue k θ M o T' z') : z = z' := by
  rw [h.eq_one_of_subsingleton, h'.eq_one_of_subsingleton]

/-- Link with the state sum with a label on every tetrahedron. For a ribbon fusion category
in which all simple objects are isomorphic, a scalar is a value of the invariant for a
triangulation of an oriented manifold exactly when it is a state sum
(`CraneYetter.IsStateSum`) of that triangulation: both relations hold for the scalar `1` and
for no other, when the signed 4-simplices form a fundamental cycle. -/
theorem isInvariantValue_iff_isStateSum_of_subsingleton [Subsingleton (SimpleClass C)] :
    IsInvariantValue k θ M o T z ↔ IsStateSum k θ M o T z := by
  constructor
  · intro h
    obtain ⟨-, -, oT, hC, -, -, -, hfc, -⟩ := id h
    have hF : IsFusion k C := hC.1
    have hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y) := hF.finite_hom
    have hunit := hF.unit_end
    have hs1 : Simple (𝟙_ C) := simple_unit_of_isSemisimple k
    have : Unique (SimpleClass C) := uniqueOfSubsingleton (SimpleClass.mk (𝟙_ C))
    have hd1 : ribbonScalarDim k θ (𝟙_ C) = 1 :=
      hC.2.1.ribbonScalarDim_unit k (id_ne_zero_of_bijective_algebraMap hunit)
    have h' := isStateSum_of_triangulation hC (fun _ : SimpleClass C => 𝟙_ C)
      (fun _ _ _ => Module.finBasis k _) (fun a => ⟨hs1, Subsingleton.elim _ _⟩)
      ⟨default, rfl⟩ (fun _ => (bijective_algebraMap_end_iff_finrank _).1 hunit)
      (fun _ => by rw [hd1]; exact one_ne_zero)
      (by rw [finsum_unique, hd1]; simp) T oT hfc
    rwa [h.eq_one_of_subsingleton, ← h'.eq_one_of_subsingleton]
  · intro h
    obtain ⟨S, -, oT, hC, hS, -, hend, -, hN, hfc, -⟩ := id h
    obtain ⟨z', h'⟩ := exists_isInvariantValue_of_triangulation hC S hS hend hN oT hfc
    rwa [h.eq_one_of_subsingleton, ← h'.eq_one_of_subsingleton]

end OneClass

section OneValue

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- Property (one value; the choices do not matter). Let `T` be a triangulation of a
Hausdorff manifold `M` without boundary in which no tetrahedron lies on more than two
4-simplices. Then the triangulation has at most one value of the invariant: the signs of the
4-simplices are determined by the orientation of `M`, since their signed sum is a fundamental
cycle, and the sum over the states depends neither on the simple objects chosen in the
isomorphism classes nor on the bases of the fusion spaces. -/
theorem IsInvariantValue.eq_of_natCard_le_two {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]
    [BoundarylessManifold I M] {o : Manifold.Orientation I M} {T : TriangulationB M} {z z' : k}
    (h2 : ∀ t : T.Simplex 3, Nat.card {s : T.Simplex 4 // t.1 ⊆ s.1} ≤ 2)
    (hz : IsInvariantValue k θ M o T z) (hz' : IsInvariantValue k θ M o T z') : z = z' := by
  obtain ⟨S, B, oT, hθ, hS, hend, -, hfc, rfl⟩ := hz
  obtain ⟨S', B', oT', -, hS', -, -, hfc', rfl⟩ := hz'
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by rw [hfc.1]; norm_num)
  obtain rfl : oT = oT' := TriangulationB.Orientation.eq_of_isFundamentalCycle oT oT' hfc hfc'
  exact IsInvariantValue.stateSum_eq_of_representatives hθ S S' hS hS' hend B B' oT h2

/-- Property (one value, for every triangulation; the choices do not matter). Every
triangulation `T` of a Hausdorff manifold `M` without boundary has at most one value of the
invariant: the value depends neither on the simple objects chosen in the isomorphism classes,
nor on the bases of the fusion spaces, nor on the signs of the 4-simplices. No hypothesis on
`T` is needed: the signed sum of the 4-simplices of `T` is a fundamental cycle of `M`, and in
a triangulation of a manifold without boundary with such a cycle no tetrahedron lies on more
than two 4-simplices (`TriangulationB.Orientation.natCard_cofaces_le_two`). -/
theorem IsInvariantValue.unique {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]
    [BoundarylessManifold I M] {o : Manifold.Orientation I M} {T : TriangulationB M} {z z' : k}
    (hz : IsInvariantValue k θ M o T z) (hz' : IsInvariantValue k θ M o T z') : z = z' := by
  obtain ⟨-, -, oT, -, -, -, -, hfc, -⟩ := id hz
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by rw [hfc.1]; norm_num)
  exact IsInvariantValue.eq_of_natCard_le_two (fun t => oT.natCard_cofaces_le_two hfc t) hz hz'

/-- Property (the bound of the source: a tetrahedron lies on at most two 4-simplices). If a
triangulation `T` of a manifold `M` without boundary has a value of the invariant, then every
tetrahedron of `T` is contained in at most two 4-simplices of `T`: the signed sum of the
4-simplices is a fundamental cycle of `M`, and a point inside a tetrahedron on three
4-simplices would have no neighbourhood on which such a cycle represents the orientation. -/
theorem IsInvariantValue.natCard_cofaces_le_two {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [BoundarylessManifold I M]
    {o : Manifold.Orientation I M} {T : TriangulationB M} {z : k}
    (hz : IsInvariantValue k θ M o T z) (t : T.Simplex 3) :
    Nat.card {s : T.Simplex 4 // t.1 ⊆ s.1} ≤ 2 := by
  obtain ⟨-, -, oT, -, -, -, -, hfc, -⟩ := id hz
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by rw [hfc.1]; norm_num)
  have : T2Space M := T.toHomeomorph.t2Space
  exact oT.natCard_cofaces_le_two hfc t

/-- Example (the 4-sphere has exactly one value). For every ribbon fusion category with
simple objects as the definition asks and `D ≠ 0`, the triangulation of the 4-sphere with
its standard orientation by the boundary of the 5-simplex has exactly one value of the
invariant: each of its fifteen tetrahedra lies on two of the six 4-simplices. -/
theorem existsUnique_isInvariantValue_sphere (hθ : IsPremodular k θ) (S : SimpleClass C → C)
    (hS : ∀ a, ∃ _ : Simple (S a), SimpleClass.mk (S a) = a)
    (hend : ∀ a, Module.finrank k (S a ⟶ S a) = 1)
    (hN : (∑ᶠ a, ribbonScalarDim k θ (S a) ^ 2) ≠ 0) :
    ∃! z, IsInvariantValue k θ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
      (Manifold.sphereOrientation 4) (Manifold.sphereTriangulation 4) z := by
  obtain ⟨z, hz⟩ := exists_isInvariantValue_of_triangulation hθ S hS hend hN
    (Manifold.sphereTriangulationOrientation 4)
    (Manifold.isFundamentalCycle_sphereTriangulation 4)
  exact ⟨z, hz, fun z' hz' => IsInvariantValue.unique hz' hz⟩

end OneValue

section Examples

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type w'} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {T : TriangulationB M}

/-- Example (every triangulated manifold). For finite-dimensional vector spaces over a field
with the trivial twist, a ribbon fusion category with one class of simple objects and
`D = 1`, every triangulation of an oriented manifold `M` that has signs on its 4-simplices
whose chain is a fundamental cycle has the value `1` of the invariant and no other. -/
theorem isInvariantValue_fgModuleCat_iff (K : Type u) [Field K] (T : TriangulationB M)
    (oT : T.Orientation 4) (hfc : Manifold.IsFundamentalCycle o oT.singularChain) (z : K) :
    IsInvariantValue K (Iso.refl (𝟭 (FGModuleCat.{u} K))) M o T z ↔ z = 1 := by
  have hsub : Subsingleton (SimpleClass (FGModuleCat.{u} K)) :=
    (fgModuleCatSimpleClassUnique K).instSubsingleton
  obtain ⟨S, -, hS, -, hend, -, hN⟩ := fgModuleCat_exists_representatives K
  obtain ⟨z', h⟩ := exists_isInvariantValue_of_triangulation
    (isPremodular_refl_of_symmetric K fgModuleCat_isFusion) S hS hend hN oT hfc
  refine ⟨fun hz => hz.eq_one_of_subsingleton, ?_⟩
  rintro rfl
  rwa [← h.eq_one_of_subsingleton]

/-- Example (the 4-sphere, vector spaces). The unit sphere of `ℝ⁵` with its standard
orientation is triangulated by the radial projection of the boundary of a 5-simplex around
the origin. For finite-dimensional vector spaces over a field with the trivial twist this
triangulation of the 4-sphere has the value `1` of the invariant and no other. -/
theorem isInvariantValue_sphere_fgModuleCat_iff (K : Type u) [Field K] (z : K) :
    IsInvariantValue K (Iso.refl (𝟭 (FGModuleCat.{u} K)))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) (Manifold.sphereOrientation 4)
      (Manifold.sphereTriangulation 4) z ↔
      z = 1 :=
  isInvariantValue_fgModuleCat_iff K (Manifold.sphereTriangulation 4)
    (Manifold.sphereTriangulationOrientation 4) (Manifold.isFundamentalCycle_sphereTriangulation 4)
    z

/-- Non-example. Finite-dimensional vector spaces have no value of the invariant for a
triangulation of a manifold of dimension three, such as the empty 3-manifold. -/
theorem not_isInvariantValue_fgModuleCat_of_finrank_eq_three (K : Type u) [Field K]
    {M : Type w'} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) 1 M] (o : Manifold.Orientation (𝓡 3) M) (T : TriangulationB M) (z : K) :
    ¬ IsInvariantValue K (Iso.refl (𝟭 (FGModuleCat.{u} K))) M o T z :=
  not_isInvariantValue_of_finrank_eq_three o T

open groupCohomology in
/-- Example with dimensions other than `1`. Graded vector spaces of a finite abelian group `G`
with the braiding of an abelian 3-cocycle `(ω, c)` and the twist `θ_g = c g g * χ g` of a
character `χ` with values of square `1` form a ribbon fusion category whose simple objects
`δ_g` have the dimensions `χ g`, so that `D` is the order of `G`: a triangulation of the
empty 4-manifold has a value of the invariant exactly when the order of `G` is not zero in
the field, and then it is `1`. -/
theorem isInvariantValue_vecG_charAut_iff_of_isEmpty {K : Type u} [Field K] {G : Type v}
    [CommGroup G] [Finite G] (ζ : mulAbelianCocycles₃ G Kˣ) (χ : G →* Kˣ)
    (hχ : ∀ g, χ g ^ 2 = 1) [IsEmpty M] (hE : Module.finrank ℝ E = 4) (z : K) :
    IsInvariantValue K (VecG.twist ζ ≪≫ VecG.charAut _ χ) M o T z ↔
      (Nat.card G : K) ≠ 0 ∧ z = 1 := by
  have hθ : IsPremodular K (VecG.twist ζ ≪≫ VecG.charAut _ χ) :=
    ⟨inferInstance, VecG.isRibbon_twist_trans_charAut ζ χ hχ⟩
  constructor
  · intro h
    obtain ⟨S, B, oT, -, hS, -, hN, -, -⟩ := id h
    rw [VecG.finsum_ribbonScalarDim_sq_twist_trans_charAut ζ χ hχ S hS] at hN
    obtain ⟨S', -, hS', -, hend, -, hN'⟩ :=
      VecG.exists_representatives_twist_trans_charAut ζ χ hχ hN
    exact ⟨hN, (isInvariantValue_iff_eq_one_of_isEmpty hE hθ S' hS' hend hN').1 h⟩
  · rintro ⟨hG, rfl⟩
    obtain ⟨S, -, hS, -, hend, -, hN⟩ :=
      VecG.exists_representatives_twist_trans_charAut ζ χ hχ hG
    exact (isInvariantValue_iff_eq_one_of_isEmpty hE hθ S hS hend hN).2 rfl

open groupCohomology in
/-- Example (the 4-sphere, dimensions other than `1`). For the graded vector spaces of a finite
abelian group `G` with the braiding of an abelian 3-cocycle `(ω, c)` and the twist
`θ_g = c g g * χ g` of a character `χ` with values of square `1`, the triangulation of the
4-sphere by the boundary of the 5-simplex has a value of the invariant exactly when the
order of `G` is not zero in the field. -/
theorem exists_isInvariantValue_sphere_vecG_charAut_iff {K : Type u} [Field K]
    {G : Type v} [CommGroup G] [Finite G] (ζ : mulAbelianCocycles₃ G Kˣ) (χ : G →* Kˣ)
    (hχ : ∀ g, χ g ^ 2 = 1) :
    (∃ z, IsInvariantValue K (VecG.twist ζ ≪≫ VecG.charAut _ χ)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) (Manifold.sphereOrientation 4)
      (Manifold.sphereTriangulation 4) z) ↔
      (Nat.card G : K) ≠ 0 := by
  constructor
  · rintro ⟨z, S, B, oT, -, hS, -, hN, -, -⟩
    rwa [VecG.finsum_ribbonScalarDim_sq_twist_trans_charAut ζ χ hχ S hS] at hN
  · intro hG
    obtain ⟨S, -, hS, -, hend, -, hN⟩ :=
      VecG.exists_representatives_twist_trans_charAut ζ χ hχ hG
    exact exists_isInvariantValue_of_triangulation
      ⟨inferInstance, VecG.isRibbon_twist_trans_charAut ζ χ hχ⟩ S hS hend hN
      (Manifold.sphereTriangulationOrientation 4)
      (Manifold.isFundamentalCycle_sphereTriangulation 4)

open groupCohomology in
/-- Non-example. Graded vector spaces of the group of order two over the field with two
elements, with the trivial braiding and twist, form a ribbon fusion category of global
dimension `D = 2 = 0`; it has no value of the invariant, not even for the empty
triangulation. -/
theorem not_isInvariantValue_vecG_zmod_two (z : ZMod 2) :
    ¬ IsInvariantValue (ZMod 2)
      (VecG.twist (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) (ZMod 2)ˣ)) M o T z := by
  refine not_isInvariantValue_of_premodularDim_eq_zero ?_
  rw [VecG.premodularDim_twist, Nat.card_eq_fintype_card]
  decide

end Examples

section Lines

open groupCohomology groupCohomology.mulAbelianCocycles₃ FurtherTheory

/-- Link with the state sum with a label on every tetrahedron (every oriented triangulation). For
the graded vector spaces of a finite abelian group whose braiding is a bicharacter, the sum over
the states is the state sum `CraneYetter.IsStateSum.stateSum`, whichever representatives of the
simple objects and bases the two are formed with. -/
theorem IsInvariantValue.stateSum_vecG_eq_stateSum {K : Type u} [Field K] {G : Type v} [CommGroup G]
    [Finite G] {ζ : mulAbelianCocycles₃ G Kˣ} (hζ : ∀ a b c, ζ.1.1 a b c = 1)
    {X : Type*} [TopologicalSpace X] {T : TriangulationB X}
    {S S' : SimpleClass (VecG K (toCocycle ζ)) → VecG K (toCocycle ζ)}
    (hS : ∀ a, ∃ _ : Simple (S a), SimpleClass.mk (S a) = a)
    (hS' : ∀ a, ∃ _ : Simple (S' a), SimpleClass.mk (S' a) = a)
    {ι : (T.complex.toPreAbstractSimplicialComplex.OrdTriangle →
        SimpleClass (VecG K (toCocycle ζ))) →
      T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron → Type*}
    (B : ∀ l τ, Module.Basis (ι l τ) K (FusionSpace S l τ))
    (B' : ∀ a b c, Module.Basis (Fin (Module.finrank K (S' a ⊗ S' b ⟶ S' c))) K
      (S' a ⊗ S' b ⟶ S' c)) (oT : T.Orientation 4) :
    stateSum K (VecG.twist ζ) S B oT = IsStateSum.stateSum K (VecG.twist ζ) S' B' oT := by
  rw [LineStateSum.stateSum_line hζ S' B' hS' oT, natCard_simplex_zero,
    ← Nat.card_congr T.ordEdgeEquiv, ← finsum_symbol_line hζ hS B oT,
    ← LineStateSum.finsum_ribbonScalarDim_sq_line hS]
  rfl

open Kirby in
/-- Value (the complex projective plane, where the orientation matters). Take the graded vector
spaces of the cyclic group of order three with the twists `1`, `ω`, `ω` for `ω = exp (2 π i / 3)`.
Some triangulation of the complex projective plane has the value `3 (1 + 2 ω)` and no other, and
with the reversed orientation of the plane the value `3 (1 + 2 ω ^ 2)` and no other. -/
theorem exists_isInvariantValue_projectivePlane_iff :
    ∃ T : TriangulationB ProjectivePlane, ∀ z : ℂ,
      (IsInvariantValue ℂ (VecG.twist VecG.cyclicThreeComplex) ProjectivePlane
          ProjectivePlane.orientation T z ↔ z = 3 * (1 + 2 * VecG.cubeRootUnit)) ∧
        (IsInvariantValue ℂ (VecG.twist VecG.cyclicThreeComplex) ProjectivePlane
          (-ProjectivePlane.orientation) T z ↔ z = 3 * (1 + 2 * VecG.cubeRootUnit ^ 2)) := by
  have hθ := VecG.isPremodular_twist VecG.cyclicThreeComplex
  have := hθ.1
  obtain ⟨T, hT⟩ := SmoothTriangulation.exists_isOfClass_one (𝓡 4) ProjectivePlane
  obtain ⟨S, B, hS, h1, hend, hdim⟩ :=
    exists_representatives_of_isFusion ℂ (VecG.twist VecG.cyclicThreeComplex)
  have h3 : (Nat.card (Multiplicative (ZMod 3)) : ℂ) = 3 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    norm_num
  have hN : (∑ᶠ a, ribbonScalarDim ℂ (VecG.twist VecG.cyclicThreeComplex) (S a) ^ 2) ≠ 0 := by
    rw [LineStateSum.finsum_ribbonScalarDim_sq_line hS, h3]
    norm_num
  have key : ∀ (o : Manifold.Orientation (𝓡 4) ProjectivePlane) (g : ℂ),
      (∀ s, IsStateSum ℂ (VecG.twist VecG.cyclicThreeComplex) ProjectivePlane o T s → s = 3 * g) →
      ∀ z, IsInvariantValue ℂ (VecG.twist VecG.cyclicThreeComplex) ProjectivePlane o T z ↔
        z = 3 * g := fun o g hg => by
    have hto : ∀ z, IsInvariantValue ℂ (VecG.twist VecG.cyclicThreeComplex) ProjectivePlane o T z →
        z = 3 * g := by
      rintro _ ⟨S₁, B₁, oT, -, hS₁, -, -, hfc, rfl⟩
      rw [IsInvariantValue.stateSum_vecG_eq_stateSum LineStateSum.cyclicThreeComplex_fst hS₁ hS B₁
        B oT]
      exact hg _ ⟨S, B, oT, hθ, hS, h1, hend, hdim, hN, hfc, rfl⟩
    refine fun z => ⟨hto z, ?_⟩
    rintro rfl
    obtain ⟨oT, hoT⟩ := hT.exists_orientation_isFundamental o finrank_euclideanSpace_fin
    obtain ⟨z, hz⟩ := exists_isInvariantValue_of_triangulation hθ S hS hend hN oT
      (oT.isFundamentalCycle_singularChain_iff.2 hoT)
    rwa [← hto z hz]
  refine ⟨T, fun z => ⟨key _ _ (fun s hs => ?_) z, key _ _ (fun s hs => ?_) z⟩⟩
  · rw [LineStateSum.eq_premodularDim_mul_gaussSum LineStateSum.cyclicThreeComplex_fst hs,
      VecG.premodularDim_twist, h3, LineStateSum.gaussSum_cyclicThree.1]
  · rw [LineStateSum.eq_premodularDim_mul_gaussSum_neg LineStateSum.cyclicThreeComplex_fst hs,
      VecG.premodularDim_twist, h3, LineStateSum.gaussSum_cyclicThree.2]

end Lines

end CraneYetter
