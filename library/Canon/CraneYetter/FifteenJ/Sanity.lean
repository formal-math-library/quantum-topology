/-
Tests for the generalised 15j symbol of Crane, Kauffman and Yetter.
-/
import Canon.CraneYetter.FifteenJ
import Canon.CraneYetter.FifteenJ.Witnesses.EndCrossing
import Canon.Lemmas.CraneYetter.Balance
import Canon.Lemmas.CraneYetter.Network
import Canon.Lemmas.CraneYetter.Pointed
import Canon.Lemmas.CraneYetter.Splitting
import Canon.Lemmas.CraneYetter.Unit
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.ReshetikhinTuraev.CutTrace
import Canon.Lemmas.TensorCat.HomSystemSymmetric
import Canon.Lemmas.TensorCat.PointedExamples
import Canon.Lemmas.TensorCat.PointedPivotal
import Canon.Lemmas.TensorCat.PointedSemisimple
import Canon.Lemmas.TensorCat.RibbonDual
import Canon.Lemmas.TensorCat.RibbonSpherical
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.Lemmas.TensorCat.VecFusion
import Canon.Lemmas.TensorCat.VecRibbon
import Canon.Lemmas.Triangulation.SimplexBoundaryOrientation
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.StdBasis

/-!
# Tests for the generalised 15j symbol

The symbol `CraneYetter.fifteenJ` and the constructions it is built from are tested as follows.
The scalar `CraneYetter.fifteenJ.symbol` of the network of a 4-simplex taken as positive, or
of the mirror image for one taken as negative, is tested on any coloured complex.

* The splitting of a basis vector. When the object `X` is a direct sum of copies of `S` whose
  projections are the vectors of the basis, the splittings are the inclusions: so for the two
  coordinate projections of `ℚ²`, which form a basis of its linear forms, the splittings are
  the coordinate inclusions. The splitting of an isomorphism is its inverse, and the splitting
  is `0` when no morphism, or more than one, satisfies the equations of a dual vector: so it is
  when some endomorphism of `S` is not a multiple of the identity, as for an object of a
  semisimple category that is not simple. The splittings are the dual basis for the pairing by
  composition: followed by any morphism `X ⟶ S` the `i`-th one is the `i`-th coordinate of that
  morphism times the identity of `S`, and its composite with the `i`-th vector has the trace
  `dim S`, where a dual basis for the pairing by the trace would have `1`.
  In the setting of the source the default is not reached: for a simple object `S` of a
  semisimple category whose endomorphisms are the scalars and an object `X` with
  finite-dimensional endomorphisms, the splittings of the vectors of every basis of the
  morphisms `X ⟶ S` are the dual vectors.
* The outward dumbbell of a tetrahedron is the dual of one morphism from the lower legs of
  the inward dumbbell to its upper legs: the inverse of the braiding of the lower legs, the
  basis vector `c⁺`, the splitting of `c⁻` and the inverse of the braiding of the upper legs;
  this composite is its left mate, the morphism that enters the closed network. When the
  basis vectors are isomorphisms the inward dumbbell and the left mate of the outward one are
  inverse to each other; for bases with any number of vectors, the inward dumbbell followed
  by the left mate of the outward one is the vector `c⁻` followed by its splitting, between
  the braiding of the upper legs and its inverse. In the pointed category of a bicharacter
  `b` the inward dumbbell of a tetrahedron `a < b < c < d` is the scalar of the vector `c⁻`
  divided by that of `c⁺`, times the crossings `b(g{a,b,c}, g{a,c,d})` and
  `b(g{b,c,d}, g{a,b,d})` of its upper and of its lower legs, and the left mate of the
  outward dumbbell is the inverse scalar.
* The duals in the closed network. With the duals of morphisms `e₃`, `e₁` as its two morphisms
  of dual objects, the closed network is the trace of the composite in which `e₃`, `e₁`
  themselves return from `X₀₁₄ ⊗ X₁₂₄ ⊗ X₂₃₄`: a morphism of dual objects whose strands turn
  back is the morphism whose dual it is.
* The duals of the mirror image. The mirror image is the trace, on the dual of
  `X₀₁₂ ⊗ X₀₂₃ ⊗ X₀₃₄`, of the composite of the duals of all its morphisms in the opposite
  order: it has a dual on every object and on every morphism. For a ribbon structure an
  endomorphism and its dual have the same trace, and the mirror image is the trace of the
  composite, from `X₀₁₂ ⊗ X₀₂₃ ⊗ X₀₃₄` to itself, of the morphisms themselves.
* One crossing. When the inward morphisms begin with the braidings of their upper legs and
  the outward ones are duals of morphisms that end with the inverses of the braidings of
  their lower legs, as for the dumbbells of a colouring, the closed network is the trace of
  an endomorphism of `X₀₃₄ ⊗ X₀₂₃ ⊗ X₀₁₂` made of what remains of the five morphisms with one
  crossing, the braiding of `X₀₁₂` with `X₂₃₄`, and for a ribbon structure the mirror image is
  the same with the inverse of that braiding.
* The crossings of the closed network. With an object `X` on the triangles `034`, `014`,
  `024`, an object `Y` on the other seven, the braidings of their upper legs as the inward
  morphisms and the duals of the inverse braidings as the outward ones, the network is an
  unknotted circle `X` beside a circle `Y` with one positive kink: for a twist `θ` its value
  is `dim X` times the trace of `θ_Y`; for a ribbon structure the mirror image has the
  negative kink, the trace of the inverse of `θ_Y`. With the double braiding of `X` with
  itself as the three inward morphisms and the dual of its inverse as the two outward ones,
  the network is a circle `X` beside two circles `X` linked once, the trace of the double
  braiding; for a ribbon structure the mirror image has the inverse linking.
* The closed network and, for a ribbon structure, its mirror image in the pointed category:
  the product of the scalars of the five morphisms, of the dimension of the object
  `X₀₁₂ ⊗ X₀₂₃ ⊗ X₀₃₄` and of the crossings `b(g₁₂₃, g₀₃₄) b(g₁₂₃, g₁₃₄)⁻¹` of the strand of the
  triangle `123` with the right legs of the dumbbell of `0134`, which are inverted in the
  mirror image. So the symbol of a positive 4-simplex, for the twist of the quadratic form,
  is the product of these crossings, of the scalars of the dumbbells of `0123`, `0134`,
  `1234` and of the inverse scalars of those of `0124`, `0234`, and the symbol of a negative
  4-simplex is its inverse. It is also the product of the single crossing `b(g₀₁₂, g₂₃₄)`, of
  the scalars of the basis vectors and of the crossings of the lower legs of the five
  dumbbells.
* The symbol of a constant colouring, one label `g` on the triangles and one basis vector, an
  isomorphism, at both ends of every tetrahedron: for a positive 4-simplex it is the
  dimension of `S g` times the entry `s_{g,g}` of the S-matrix, for a negative one and a
  ribbon structure the dimension times the trace of the inverse double braiding. For the
  bicharacter `2 ^ (x y)` on `ℤ/3` with values in `ℤ/7` and the label `1` these are `4` and
  `2`, whichever bases are used.
* With the unit object on every label the symbols of a 4-simplex taken as positive and as
  negative multiply, for a ribbon structure, to the square of the dimension of the unit
  object; in the pointed category they multiply to the square of the dimension of the object
  `X₀₁₂ ⊗ X₀₂₃ ⊗ X₀₃₄`.
* The product over an oriented triangulation. In the pointed category every tetrahedron is
  an inward dumbbell of one 4-simplex and an outward dumbbell of another, and the dumbbells
  cancel, with the braidings at their ends: the product of the symbols of the 4-simplices is
  the product of the crossings `b(g₁₂₃, g₀₃₄) b(g₁₂₃, g₁₃₄)⁻¹`, inverted on the 4-simplices of
  sign `-1`, and equally the product of the crossings `b(g₀₁₂, g₂₃₄)`.
* The crossings at the ends of the dumbbells. The two legs at an end of a dumbbell meet
  their basis vector through the braiding of the legs; the other crossing of the same two
  strands is the inverse of the braiding in the opposite order. For simple objects with the
  scalars as endomorphisms on the labels, the product of the symbols of the 4-simplices of an
  oriented triangulation is the same with either crossing, at the upper ends and at the lower
  ends: a dumbbell changes by a unit made of twists, the outward dumbbell of the same
  tetrahedron by the inverse unit. A single symbol does change: for the bicharacter
  `2 ^ (x y)` the value `4` of a positive 4-simplex becomes `2` with the other crossing at
  both ends, and `1` with the other crossing at one end only.
* The defaults. The symbol is `0` when `θ` is not a ribbon structure, as for the automorphism
  with one scalar `u ≠ 1` on every object of the pointed category of a bicharacter, which is
  not a twist; the pointed category is semisimple, each of its objects being simple. The
  symbol is `0` when the category is not semisimple, as for the linear category of the
  ordered group of the integers with the trivial twist, a ribbon structure: there no object
  is simple, while the scalars of the network of unit labels and of its mirror image
  multiply to `1`.
* The orientation. For a ribbon structure of a semisimple category the symbol of a 4-simplex
  of an oriented triangulation is the scalar of the network when the sign of the 4-simplex
  is `1` and the scalar of the mirror image when it is `-1`; two orientations with opposite
  signs give the two. On the boundary of the 5-simplex, a triangulation of the 4-sphere in
  which the 4-simplex omitting the vertex `a` has the sign `(-1) ^ a`, the symbols for the
  bicharacter `2 ^ (x y)` are `4`, `2`, `4`, `2`, `4`, `2`.
* Vector spaces. In the fusion category of the finite-dimensional vector spaces over `k` with
  the trivial twist and the space `k` on every label, the product of the symbols of the
  4-simplices of an oriented triangulation is `1`.
-/

namespace CraneYetter

universe w v u

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex fifteenJ

section Splitting

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  {X S : C} {ι : Type*} (b : Module.Basis ι k (X ⟶ S))

open Classical in
/-- Property. When some morphism, and only one, satisfies the equations of the `i`-th dual
vector, the splitting satisfies them: followed by the `i`-th basis vector it is the identity,
and followed by any other basis vector it is zero. -/
theorem splitting_comp (i : ι)
    (h : ∃! s : S ⟶ X, ∀ j, s ≫ b j = if j = i then 𝟙 S else 0) (j : ι) :
    splitting k b i ≫ b j = if j = i then 𝟙 S else 0 := by
  unfold splitting
  rw [dif_pos h]
  exact h.choose_spec.1 j

open Classical in
/-- Value. Let `X` be a direct sum of copies of `S`: the basis vectors `b i : X ⟶ S` are the
projections and `q i : S ⟶ X` the inclusions, so that `q i ≫ b i = 𝟙`, `q i ≫ b j = 0` for
`j ≠ i` and `∑ i, b i ≫ q i = 𝟙`. Then the splitting of the `i`-th basis vector is the `i`-th
inclusion. -/
theorem splitting_eq_of_sum_comp_eq_id [Fintype ι] (q : ι → (S ⟶ X))
    (hq : ∀ i j, q i ≫ b j = if j = i then 𝟙 S else 0) (hsum : ∑ i, b i ≫ q i = 𝟙 X)
    (i : ι) : splitting k b i = q i := by
  have huniq : ∀ s : S ⟶ X, (∀ j, s ≫ b j = if j = i then 𝟙 S else 0) → s = q i := by
    intro s hs
    calc s = s ≫ ∑ j, b j ≫ q j := by rw [hsum, Category.comp_id]
      _ = ∑ j, (s ≫ b j) ≫ q j := by
        rw [Preadditive.comp_sum]
        exact Finset.sum_congr rfl fun j _ => (Category.assoc _ _ _).symm
      _ = ∑ j, (if j = i then 𝟙 S else 0) ≫ q j := by simp_rw [hs]
      _ = q i := by
        rw [Finset.sum_eq_single i]
        · rw [if_pos rfl, Category.id_comp]
        · intro j _ hj
          rw [if_neg hj, Limits.zero_comp]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
  have h : ∃! s : S ⟶ X, ∀ j, s ≫ b j = if j = i then 𝟙 S else 0 :=
    ⟨q i, hq i, huniq⟩
  exact huniq _ (splitting_comp k b i h)

open Classical in
/-- Property (the setting of the source: the default is not reached). In a semisimple
category with kernels, let `S` be a simple object whose endomorphisms are the scalars and
`X` an object whose endomorphisms form a space of finite dimension. For every basis of the
space of morphisms `X ⟶ S` the splittings are the dual vectors: the splitting of the `i`-th
vector followed by the `i`-th vector is the identity of `S`, and followed by any other basis
vector it is zero. -/
theorem splitting_comp_of_simple [Limits.HasKernels C] [IsSemisimple C]
    [Module.Finite k (X ⟶ X)] [Simple S] (hS : Module.finrank k (S ⟶ S) = 1) (i j : ι) :
    splitting k b i ≫ b j = if j = i then 𝟙 S else 0 := by
  obtain ⟨n, T, c, hT, ⟨hc⟩, ⟨e⟩⟩ := (IsSemisimple.isSemisimpleObject X).exists_bicone
  exact splitting_comp k b i (existsUnique_comp_basis k hS c hT hc e b i) j

open Classical in
/-- Property (the dual basis for composition). When the splitting of the `i`-th vector exists,
composing it with a morphism `f : X ⟶ S` reads off the `i`-th coordinate of `f` in the basis, as
a multiple of the identity of `S`. -/
theorem splitting_comp_eq_repr_smul (i : ι)
    (h : ∃! s : S ⟶ X, ∀ j, s ≫ b j = if j = i then 𝟙 S else 0) (f : X ⟶ S) :
    splitting k b i ≫ f = b.repr f i • 𝟙 S := by
  conv_lhs => rw [← b.linearCombination_repr f, Finsupp.linearCombination_apply, Finsupp.sum,
    Preadditive.comp_sum]
  rw [Finset.sum_eq_single i]
  · rw [Linear.comp_smul, splitting_comp k b i h, if_pos rfl]
  · intro j _ hj
    rw [Linear.comp_smul, splitting_comp k b i h, if_neg hj, smul_zero]
  · intro hi
    rw [Finsupp.notMem_support_iff.mp hi, zero_smul, Limits.comp_zero]

open Classical in
/-- Value (the normalisation). The trace of the splitting of the `i`-th vector followed by that
vector is the dimension of `S`, for every `θ`: the splittings are normalised by composition, so
a dual basis for the pairing by the trace is theirs divided by `dim S`. -/
theorem ribbonTrace_splitting_comp [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C) (i : ι)
    (h : ∃! s : S ⟶ X, ∀ j, s ≫ b j = if j = i then 𝟙 S else 0) :
    ribbonTrace θ (splitting k b i ≫ b i) = ribbonDim θ S := by
  rw [splitting_comp k b i h, if_pos rfl]
  rfl

/-- Value. The splitting of a basis vector that is an isomorphism, in a basis with one member,
is its inverse. -/
theorem splitting_eq_inv_of_isIso [Subsingleton ι] (i : ι) [IsIso (b i)] :
    splitting k b i = inv (b i) :=
  splitting_eq_inv k b i

open Classical in
/-- Default value. When no morphism satisfies the equations of the `i`-th dual vector the
splitting is `0`. -/
theorem splitting_eq_zero_of_forall_not (i : ι)
    (h : ∀ s : S ⟶ X, ¬ ∀ j, s ≫ b j = if j = i then 𝟙 S else 0) : splitting k b i = 0 := by
  unfold splitting
  rw [dif_neg]
  rintro ⟨s, hs, -⟩
  exact h s hs

/-- Default value. When composition with the basis vectors does not separate the morphisms
`S ⟶ X`, that is when some non-zero `t : S ⟶ X` is killed by every basis vector, no dual
vector is unique and the splitting is `0`. -/
theorem splitting_eq_zero_of_comp_eq_zero (i : ι) {t : S ⟶ X} (ht : t ≠ 0)
    (h : ∀ j, t ≫ b j = 0) : splitting k b i = 0 := by
  classical
  unfold splitting
  rw [dif_neg]
  rintro ⟨s, hs, huniq⟩
  have h1 : s + t = s := huniq (s + t) fun j => by
    rw [Preadditive.add_comp, h j, add_zero, hs j]
  exact ht (by simpa using h1)

/-- Default value. When some endomorphism `e` of `S` is not a scalar multiple of the
identity, as for an object of a semisimple category that is not simple, no morphism satisfies
the equations of a dual vector and the splitting is `0`: such a morphism `s` would give
`e = s ≫ b i ≫ e`, a multiple of `s ≫ b i = 𝟙 S`. -/
theorem splitting_eq_zero_of_forall_ne_smul_id (i : ι) (e : S ⟶ S)
    (he : ∀ a : k, e ≠ a • 𝟙 S) : splitting k b i = 0 := by
  classical
  unfold splitting
  rw [dif_neg]
  rintro ⟨s, hs, -⟩
  refine he (b.repr (b i ≫ e) i) ?_
  calc e = s ≫ b i ≫ e := by rw [← Category.assoc, hs i, if_pos rfl, Category.id_comp]
    _ = s ≫ (b.repr (b i ≫ e)).sum fun j a => a • b j := by
      rw [← Finsupp.linearCombination_apply, b.linearCombination_repr]
    _ = (b.repr (b i ≫ e)).sum fun j a => a • (s ≫ b j) := by
      rw [Finsupp.sum, Finsupp.sum, Preadditive.comp_sum]
      exact Finset.sum_congr rfl fun j _ => Linear.comp_smul _ _ _ _ _ _
    _ = b.repr (b i ≫ e) i • 𝟙 S := by
      simp_rw [hs]
      rw [Finsupp.sum, Finset.sum_eq_single i]
      · rw [if_pos rfl]
      · intro j _ hj
        rw [if_neg hj, smul_zero]
      · intro hi
        rw [Finsupp.notMem_support_iff.mp hi, zero_smul]

/-- Example. In the category of vector spaces over `ℚ` the two coordinate projections of `ℚ²`
are the vectors of a basis of the space of morphisms `ℚ² ⟶ ℚ`, and for every such basis the
splittings are the two coordinate inclusions `ℚ ⟶ ℚ²`. -/
theorem splitting_proj :
    (∃ b : Module.Basis (Fin 2) ℚ (ModuleCat.of ℚ (Fin 2 → ℚ) ⟶ ModuleCat.of ℚ ℚ),
        ∀ i, b i = ModuleCat.ofHom (LinearMap.proj i)) ∧
      ∀ b : Module.Basis (Fin 2) ℚ (ModuleCat.of ℚ (Fin 2 → ℚ) ⟶ ModuleCat.of ℚ ℚ),
        (∀ i, b i = ModuleCat.ofHom (LinearMap.proj i)) →
        ∀ i, splitting ℚ b i = ModuleCat.ofHom (LinearMap.single ℚ (fun _ : Fin 2 => ℚ) i) := by
  refine ⟨⟨(Pi.basisFun ℚ (Fin 2)).dualBasis.map
    (ModuleCat.homLinearEquiv (S := ℚ) (M := ModuleCat.of ℚ (Fin 2 → ℚ))
      (N := ModuleCat.of ℚ ℚ)).symm, fun i => ?_⟩, fun b hb i => ?_⟩
  · rw [Module.Basis.map_apply]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    change (Pi.basisFun ℚ (Fin 2)).dualBasis i v = v i
    simp
  · refine splitting_eq_of_sum_comp_eq_id ℚ b
      (fun i => ModuleCat.ofHom (LinearMap.single ℚ (fun _ : Fin 2 => ℚ) i)) ?_ ?_ i
    · intro i j
      rw [hb]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro v
      by_cases h : j = i
      · subst h
        simp
      · simp [h]
    · simp_rw [hb]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro v
      funext j
      simp [Fin.sum_univ_two, Pi.single_apply]
      fin_cases j <;> simp

end Splitting

section Dumbbell

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  {I : Type*} (S : I → C) {ι : I → I → I → Type*}
  (B : ∀ a b c : I, Module.Basis (ι a b c) k (S a ⊗ S b ⟶ S c))
  {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V} (c : Colouring K I ι)

/-- Property (the duals of the outward dumbbell). The outward dumbbell of a tetrahedron
`a < b < c < d` is the dual of one morphism from the lower legs of the inward dumbbell, the
objects of the faces `{a, b, d}` and `{b, c, d}`, to its upper legs, those of the faces
`{a, b, c}` and `{a, c, d}`: the inverse of the braiding of the lower legs, followed by the
basis vector `c⁺`, by the splitting of the basis vector `c⁻` and by the inverse of the
braiding of the upper legs. That morphism is its left mate, which enters the closed
network. -/
theorem outward_eq_rightAdjointMate (τ : K.OrdTetrahedron) :
    outward k S B c τ =
        ((β_ (S (c.face τ.face0)) (S (c.face τ.face2))).inv ≫ B _ _ _ (c.plus τ) ≫
          splitting k (B _ _ _) (c.minus τ) ≫
          (β_ (S (c.face τ.face3)) (S (c.face τ.face1))).inv)ᘁ ∧
      (ᘁ(outward k S B c τ) :
          S (c.face τ.face2) ⊗ S (c.face τ.face0) ⟶ S (c.face τ.face3) ⊗ S (c.face τ.face1)) =
        (β_ (S (c.face τ.face0)) (S (c.face τ.face2))).inv ≫ B _ _ _ (c.plus τ) ≫
          splitting k (B _ _ _) (c.minus τ) ≫
          (β_ (S (c.face τ.face3)) (S (c.face τ.face1))).inv := by
  refine ⟨?_, (leftAdjointMate_outward k S B c τ).trans (by simp only [Category.assoc])⟩
  unfold outward
  rw [← comp_rightAdjointMate, ← comp_rightAdjointMate, ← comp_rightAdjointMate]
  simp only [Category.assoc]

/-- Property. When every basis has at most one member and the basis vectors are isomorphisms,
the inward dumbbell of a tetrahedron and the left mate of the outward one are inverse to each
other. -/
theorem inward_comp_outward_eq_id [∀ a b c, Subsingleton (ι a b c)]
    (hB : ∀ (a b c : I) (i : ι a b c), IsIso (B a b c i)) (τ : K.OrdTetrahedron) :
    inward k S B c τ ≫ (ᘁ(outward k S B c τ)) = 𝟙 _ ∧
      (ᘁ(outward k S B c τ)) ≫ inward k S B c τ = 𝟙 _ :=
  ⟨inward_comp_outward k S B c hB τ, outward_comp_inward k S B c hB τ⟩

open Classical in
/-- Property (gluing along a tetrahedron, any number of basis vectors). Let the splitting of
the basis vector `c⁺` of a tetrahedron exist, as the only morphism that satisfies the
equations of its dual vector. Then the inward dumbbell followed by the left mate of the
outward one is the basis vector `c⁻` followed by its splitting, between the braiding of the
two upper legs and its inverse: the two ends that face each other cancel, and what remains
is, when the splitting of `c⁻` exists as well, the projection of the upper legs onto the
summand of the colouring. -/
theorem inward_comp_outward_of_existsUnique (τ : K.OrdTetrahedron)
    (h : ∃! s : S (c.tet τ) ⟶ S (c.face τ.face0) ⊗ S (c.face τ.face2),
      ∀ j, s ≫ B _ _ _ j = if j = c.plus τ then 𝟙 _ else 0) :
    inward k S B c τ ≫ (ᘁ(outward k S B c τ)) =
      (β_ (S (c.face τ.face3)) (S (c.face τ.face1))).hom ≫ B _ _ _ (c.minus τ) ≫
        splitting k (B _ _ _) (c.minus τ) ≫
        (β_ (S (c.face τ.face3)) (S (c.face τ.face1))).inv := by
  have h1 := splitting_comp k (B _ _ _) (c.plus τ) h (c.plus τ)
  rw [if_pos rfl] at h1
  rw [leftAdjointMate_outward]
  unfold inward
  simp only [Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% h1]

end Dumbbell

section Network

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

section Mates

variable (θ) {X₀₃₄ X₀₂₃ X₀₁₂ X₀₁₃ X₁₂₃ X₀₁₄ X₁₃₄ X₁₂₄ X₂₃₄ X₀₂₄ : C}

/-- Property (the duals in the network). With the duals of two morphisms `e₃`, `e₁` as the
morphisms of dual objects, the closed network is the trace of the endomorphism of
`X₀₁₂ ⊗ X₀₂₃ ⊗ X₀₃₄` that applies `u₄`, `u₂`, `u₀`, the strand `X₁₂₃` passing over `X₀₃₄`
and `X₁₃₄`, and returns by `e₃` and `e₁` themselves: a dual whose strands turn back through a
coevaluation and an evaluation is the morphism itself. -/
theorem network_rightAdjointMate (u₄ : X₀₁₂ ⊗ X₀₂₃ ⟶ X₀₁₃ ⊗ X₁₂₃)
    (u₂ : X₀₁₃ ⊗ X₀₃₄ ⟶ X₀₁₄ ⊗ X₁₃₄) (u₀ : X₁₂₃ ⊗ X₁₃₄ ⟶ X₁₂₄ ⊗ X₂₃₄)
    (e₃ : X₀₁₄ ⊗ X₁₂₄ ⟶ X₀₁₂ ⊗ X₀₂₄) (e₁ : X₀₂₄ ⊗ X₂₃₄ ⟶ X₀₂₃ ⊗ X₀₃₄) :
    network θ u₄ u₂ u₀ (e₃ᘁ) (e₁ᘁ) =
      ribbonTrace θ
        ((α_ X₀₁₂ X₀₂₃ X₀₃₄).inv ≫ u₄ ▷ X₀₃₄ ≫ (α_ X₀₁₃ X₁₂₃ X₀₃₄).hom ≫
          X₀₁₃ ◁ (β_ X₁₂₃ X₀₃₄).hom ≫ (α_ X₀₁₃ X₀₃₄ X₁₂₃).inv ≫ u₂ ▷ X₁₂₃ ≫
          (α_ X₀₁₄ X₁₃₄ X₁₂₃).hom ≫ X₀₁₄ ◁ (β_ X₁₂₃ X₁₃₄).inv ≫ X₀₁₄ ◁ u₀ ≫
          (α_ X₀₁₄ X₁₂₄ X₂₃₄).inv ≫ e₃ ▷ X₂₃₄ ≫ (α_ X₀₁₂ X₀₂₄ X₂₃₄).hom ≫ X₀₁₂ ◁ e₁) := by
  unfold network
  rw [leftAdjointMate_rightAdjointMate, leftAdjointMate_rightAdjointMate]

/-- Property (the mirror image without duals). With the duals of three morphisms `e₀`, `e₂`,
`e₄` as the morphisms of dual objects, the mirror image of the closed network is, for a
ribbon structure, the trace of the endomorphism of `X₀₁₂ ⊗ X₀₂₃ ⊗ X₀₃₄` that applies `u₁`
and `u₃` and returns by `e₀`, `e₂`, `e₄` themselves, the strand `X₁₂₃` passing over `X₁₃₄`
and `X₀₃₄` by the inverses of the two crossings of the network: an endomorphism and its dual
have the same trace. -/
theorem networkMirror_rightAdjointMate (hθ : IsRibbon θ) (u₁ : X₀₂₃ ⊗ X₀₃₄ ⟶ X₀₂₄ ⊗ X₂₃₄)
    (u₃ : X₀₁₂ ⊗ X₀₂₄ ⟶ X₀₁₄ ⊗ X₁₂₄) (e₀ : X₁₂₄ ⊗ X₂₃₄ ⟶ X₁₂₃ ⊗ X₁₃₄)
    (e₂ : X₀₁₄ ⊗ X₁₃₄ ⟶ X₀₁₃ ⊗ X₀₃₄) (e₄ : X₀₁₃ ⊗ X₁₂₃ ⟶ X₀₁₂ ⊗ X₀₂₃) :
    networkMirror θ u₁ u₃ (e₀ᘁ) (e₂ᘁ) (e₄ᘁ) =
      ribbonTrace θ
        (X₀₁₂ ◁ u₁ ≫ (α_ X₀₁₂ X₀₂₄ X₂₃₄).inv ≫ u₃ ▷ X₂₃₄ ≫ (α_ X₀₁₄ X₁₂₄ X₂₃₄).hom ≫
          X₀₁₄ ◁ e₀ ≫ X₀₁₄ ◁ (β_ X₁₂₃ X₁₃₄).hom ≫ (α_ X₀₁₄ X₁₃₄ X₁₂₃).inv ≫
          e₂ ▷ X₁₂₃ ≫ (α_ X₀₁₃ X₀₃₄ X₁₂₃).hom ≫ X₀₁₃ ◁ (β_ X₁₂₃ X₀₃₄).inv ≫
          (α_ X₀₁₃ X₁₂₃ X₀₃₄).inv ≫ e₄ ▷ X₀₃₄ ≫ (α_ X₀₁₂ X₀₂₃ X₀₃₄).hom) := by
  rw [networkMirror_eq θ hθ, leftAdjointMate_rightAdjointMate,
    leftAdjointMate_rightAdjointMate, leftAdjointMate_rightAdjointMate]

/-- Property (one crossing). Let each of the three inward morphisms begin with the braiding
of its upper legs, and let each of the two outward ones be the dual of a morphism that ends
with the inverse of the braiding of its lower legs, as for the dumbbells of a colouring. The
closed network is then the trace of the endomorphism of `X₀₃₄ ⊗ X₀₂₃ ⊗ X₀₁₂` made of what
remains of the five morphisms, `a₄`, `a₂`, `a₀`, `e₃`, `e₁`, with one crossing, the braiding
of `X₀₁₂` with `X₂₃₄`: the half twist of the strands `X₀₁₂`, `X₀₂₃`, `X₀₃₄` carries one
drawing to the other. -/
theorem network_braiding_comp (a₄ : X₀₂₃ ⊗ X₀₁₂ ⟶ X₀₁₃ ⊗ X₁₂₃)
    (a₂ : X₀₃₄ ⊗ X₀₁₃ ⟶ X₀₁₄ ⊗ X₁₃₄) (a₀ : X₁₃₄ ⊗ X₁₂₃ ⟶ X₁₂₄ ⊗ X₂₃₄)
    (e₃ : X₀₁₄ ⊗ X₁₂₄ ⟶ X₀₂₄ ⊗ X₀₁₂) (e₁ : X₀₂₄ ⊗ X₂₃₄ ⟶ X₀₃₄ ⊗ X₀₂₃) :
    network θ ((β_ X₀₁₂ X₀₂₃).hom ≫ a₄) ((β_ X₀₁₃ X₀₃₄).hom ≫ a₂)
        ((β_ X₁₂₃ X₁₃₄).hom ≫ a₀) ((e₃ ≫ (β_ X₀₁₂ X₀₂₄).inv)ᘁ)
        ((e₁ ≫ (β_ X₀₂₃ X₀₃₄).inv)ᘁ) =
      ribbonTrace θ
        (X₀₃₄ ◁ a₄ ≫ (α_ X₀₃₄ X₀₁₃ X₁₂₃).inv ≫ a₂ ▷ X₁₂₃ ≫ (α_ X₀₁₄ X₁₃₄ X₁₂₃).hom ≫
          X₀₁₄ ◁ a₀ ≫ (α_ X₀₁₄ X₁₂₄ X₂₃₄).inv ≫ e₃ ▷ X₂₃₄ ≫ (α_ X₀₂₄ X₀₁₂ X₂₃₄).hom ≫
          X₀₂₄ ◁ (β_ X₀₁₂ X₂₃₄).hom ≫ (α_ X₀₂₄ X₂₃₄ X₀₁₂).inv ≫ e₁ ▷ X₀₁₂ ≫
          (α_ X₀₃₄ X₀₂₃ X₀₁₂).hom) :=
  network_eq_ribbonTrace θ _ _ _ _ _ a₄ a₂ a₀ e₃ e₁ rfl rfl rfl
    (leftAdjointMate_rightAdjointMate _) (leftAdjointMate_rightAdjointMate _)

/-- Property (one crossing, mirror image). For two inward morphisms that begin with the
braidings of their upper legs and three outward ones that are the duals of morphisms ending
with the inverses of the braidings of their lower legs, the mirror image of the closed
network is, for a ribbon structure, the trace of the endomorphism of `X₀₃₄ ⊗ X₀₂₃ ⊗ X₀₁₂`
made of what remains of the five morphisms with one crossing, the inverse of the braiding of
`X₀₁₂` with `X₂₃₄`. -/
theorem networkMirror_braiding_comp (hθ : IsRibbon θ) (a₁ : X₀₃₄ ⊗ X₀₂₃ ⟶ X₀₂₄ ⊗ X₂₃₄)
    (a₃ : X₀₂₄ ⊗ X₀₁₂ ⟶ X₀₁₄ ⊗ X₁₂₄) (e₀ : X₁₂₄ ⊗ X₂₃₄ ⟶ X₁₃₄ ⊗ X₁₂₃)
    (e₂ : X₀₁₄ ⊗ X₁₃₄ ⟶ X₀₃₄ ⊗ X₀₁₃) (e₄ : X₀₁₃ ⊗ X₁₂₃ ⟶ X₀₂₃ ⊗ X₀₁₂) :
    networkMirror θ ((β_ X₀₂₃ X₀₃₄).hom ≫ a₁) ((β_ X₀₁₂ X₀₂₄).hom ≫ a₃)
        ((e₀ ≫ (β_ X₁₂₃ X₁₃₄).inv)ᘁ) ((e₂ ≫ (β_ X₀₁₃ X₀₃₄).inv)ᘁ)
        ((e₄ ≫ (β_ X₀₁₂ X₀₂₃).inv)ᘁ) =
      ribbonTrace θ
        ((α_ X₀₃₄ X₀₂₃ X₀₁₂).inv ≫ a₁ ▷ X₀₁₂ ≫ (α_ X₀₂₄ X₂₃₄ X₀₁₂).hom ≫
          X₀₂₄ ◁ (β_ X₀₁₂ X₂₃₄).inv ≫ (α_ X₀₂₄ X₀₁₂ X₂₃₄).inv ≫ a₃ ▷ X₂₃₄ ≫
          (α_ X₀₁₄ X₁₂₄ X₂₃₄).hom ≫ X₀₁₄ ◁ e₀ ≫ (α_ X₀₁₄ X₁₃₄ X₁₂₃).inv ≫ e₂ ▷ X₁₂₃ ≫
          (α_ X₀₃₄ X₀₁₃ X₁₂₃).hom ≫ X₀₃₄ ◁ e₄) :=
  networkMirror_eq_ribbonTrace θ hθ _ _ _ _ _ a₁ a₃ e₀ e₂ e₄ rfl rfl
    (leftAdjointMate_rightAdjointMate _) (leftAdjointMate_rightAdjointMate _)
    (leftAdjointMate_rightAdjointMate _)

/-- Property (the duals of the mirror image). Let the three morphisms of dual objects be the
duals of morphisms `e₀`, `e₂`, `e₄`. The mirror image of the closed network is the trace of
an endomorphism of the dual of `X₀₁₂ ⊗ X₀₂₃ ⊗ X₀₃₄`: the composite, in the opposite order, of
the duals of all the morphisms of which it is made, the associators, `u₁`, `u₃`, `e₀`, the
two crossings, `e₂` and `e₄`. So the mirror image has a dual on every object and on every
morphism: the duals of `e₄`, `e₂`, `e₀`, `u₃`, `u₁` come in the order of the five morphisms
of the network. -/
theorem networkMirror_eq_ribbonTrace_mates (u₁ : X₀₂₃ ⊗ X₀₃₄ ⟶ X₀₂₄ ⊗ X₂₃₄)
    (u₃ : X₀₁₂ ⊗ X₀₂₄ ⟶ X₀₁₄ ⊗ X₁₂₄)
    (e₀ : X₁₂₄ ⊗ X₂₃₄ ⟶ X₁₂₃ ⊗ X₁₃₄) (e₂ : X₀₁₄ ⊗ X₁₃₄ ⟶ X₀₁₃ ⊗ X₀₃₄)
    (e₄ : X₀₁₃ ⊗ X₁₂₃ ⟶ X₀₁₂ ⊗ X₀₂₃) :
    networkMirror θ u₁ u₃ (e₀ᘁ) (e₂ᘁ) (e₄ᘁ) =
      ribbonTrace θ
        (((α_ X₀₁₂ X₀₂₃ X₀₃₄).hom)ᘁ ≫ (e₄ ▷ X₀₃₄)ᘁ ≫ ((α_ X₀₁₃ X₁₂₃ X₀₃₄).inv)ᘁ ≫
          (X₀₁₃ ◁ (β_ X₁₂₃ X₀₃₄).inv)ᘁ ≫ ((α_ X₀₁₃ X₀₃₄ X₁₂₃).hom)ᘁ ≫ (e₂ ▷ X₁₂₃)ᘁ ≫
          ((α_ X₀₁₄ X₁₃₄ X₁₂₃).inv)ᘁ ≫ (X₀₁₄ ◁ (β_ X₁₂₃ X₁₃₄).hom)ᘁ ≫ (X₀₁₄ ◁ e₀)ᘁ ≫
          ((α_ X₀₁₄ X₁₂₄ X₂₃₄).hom)ᘁ ≫ (u₃ ▷ X₂₃₄)ᘁ ≫ ((α_ X₀₁₂ X₀₂₄ X₂₃₄).inv)ᘁ ≫
          (X₀₁₂ ◁ u₁)ᘁ) := by
  unfold networkMirror
  rw [leftAdjointMate_rightAdjointMate, leftAdjointMate_rightAdjointMate,
    leftAdjointMate_rightAdjointMate]
  simp only [comp_rightAdjointMate, Category.assoc]

end Mates

/-- Value (the crossings make a positive kink). Put an object `X` on the triangles `034`,
`014`, `024`, an object `Y` on the other seven, and let every dumbbell be the braiding of its
upper legs: the braidings as the three inward morphisms and the duals of their inverses as
the two outward ones. The closed network is then the trace of the braiding of `Y` with itself
beside a strand `X`: for a twist `θ` it is the dimension of `X` times the trace of the twist
`θ_Y`. -/
theorem network_id (hθ : IsTwist θ) (X Y : C) :
    network θ (β_ Y Y).hom (β_ Y X).hom (β_ Y Y).hom ((β_ Y X).invᘁ) ((β_ Y X).invᘁ) =
      ribbonDim θ X ≫ ribbonTrace θ (θ.hom.app Y) := by
  have h : network θ (β_ Y Y).hom (β_ Y X).hom (β_ Y Y).hom ((β_ Y X).invᘁ)
        ((β_ Y X).invᘁ) =
      ribbonTrace θ (𝟙 X ⊗ₘ (β_ Y Y).hom) := by
    rw [network_eq_ribbonTrace θ _ _ _ _ _ (𝟙 (Y ⊗ Y)) (𝟙 (X ⊗ Y)) (𝟙 (Y ⊗ Y)) (𝟙 (X ⊗ Y))
      (𝟙 (X ⊗ Y)) (Category.comp_id _).symm (Category.comp_id _).symm
      (Category.comp_id _).symm
      ((leftAdjointMate_rightAdjointMate _).trans (Category.id_comp _).symm)
      ((leftAdjointMate_rightAdjointMate _).trans (Category.id_comp _).symm)]
    congr 1
    simp [id_tensorHom]
  rw [h, ribbonTrace_tensorHom hθ, ReshetikhinTuraev.ribbonTrace_braiding_self (θ := θ) hθ]
  rfl

/-- Value (the crossings of the mirror image make a negative kink). With the same objects
and every dumbbell the braiding of its upper legs, the mirror image of the network is, for a
ribbon structure `θ`, the dimension of `X` times the trace of the inverse of the twist
`θ_Y`. -/
theorem networkMirror_id (hθ : IsRibbon θ) (X Y : C) :
    networkMirror θ (β_ Y X).hom (β_ Y X).hom ((β_ Y Y).invᘁ) ((β_ Y X).invᘁ)
        ((β_ Y Y).invᘁ) =
      ribbonDim θ X ≫ ribbonTrace θ (θ.inv.app Y) := by
  have h : networkMirror θ (β_ Y X).hom (β_ Y X).hom ((β_ Y Y).invᘁ) ((β_ Y X).invᘁ)
        ((β_ Y Y).invᘁ) =
      ribbonTrace θ (𝟙 X ⊗ₘ (β_ Y Y).inv) := by
    rw [networkMirror_eq_ribbonTrace θ hθ _ _ _ _ _ (𝟙 (X ⊗ Y)) (𝟙 (X ⊗ Y)) (𝟙 (Y ⊗ Y))
      (𝟙 (X ⊗ Y)) (𝟙 (Y ⊗ Y)) (Category.comp_id _).symm (Category.comp_id _).symm
      ((leftAdjointMate_rightAdjointMate _).trans (Category.id_comp _).symm)
      ((leftAdjointMate_rightAdjointMate _).trans (Category.id_comp _).symm)
      ((leftAdjointMate_rightAdjointMate _).trans (Category.id_comp _).symm)]
    congr 1
    simp [id_tensorHom]
  rw [h, ribbonTrace_tensorHom hθ.1, hθ.ribbonTrace_braiding_inv_self]
  rfl

variable (θ) in
/-- Value (two circles linked once). With one object `X` on all ten triangles, the double
braiding of `X` with itself as the three inward morphisms and the dual of its inverse as the
two outward ones, the closed network is the trace of the double braiding of `X` with itself
beside a strand `X`: the crossings of the dumbbells and those of the network combine, by the
braid relation, to a strand and two strands linked once. -/
theorem network_braiding (X : C) :
    network θ ((β_ X X).hom ≫ (β_ X X).hom) ((β_ X X).hom ≫ (β_ X X).hom)
        ((β_ X X).hom ≫ (β_ X X).hom) (((β_ X X).inv ≫ (β_ X X).inv)ᘁ)
        (((β_ X X).inv ≫ (β_ X X).inv)ᘁ) =
      ribbonTrace θ (X ◁ ((β_ X X).hom ≫ (β_ X X).hom)) := by
  let e₁ : X ⊗ X ⊗ X ≅ X ⊗ X ⊗ X :=
    (α_ X X X).symm ≪≫ whiskerRightIso (β_ X X) X ≪≫ α_ X X X
  let e₂ : X ⊗ X ⊗ X ≅ X ⊗ X ⊗ X := whiskerLeftIso X (β_ X X)
  have hyb : e₁.hom ≫ e₂.hom ≫ e₁.hom = e₂.hom ≫ e₁.hom ≫ e₂.hom := by
    simpa [e₁, e₂] using BraidedCategory.yang_baxter X X X
  have h : network θ ((β_ X X).hom ≫ (β_ X X).hom) ((β_ X X).hom ≫ (β_ X X).hom)
        ((β_ X X).hom ≫ (β_ X X).hom) (((β_ X X).inv ≫ (β_ X X).inv)ᘁ)
        (((β_ X X).inv ≫ (β_ X X).inv)ᘁ) =
      ribbonTrace θ (e₁.symm.inv ≫ (e₂.hom ≫ e₂.hom) ≫ e₁.symm.hom) := by
    rw [network_braiding_comp]
    congr 1
    calc _ = e₂.hom ≫ e₁.hom ≫ e₂.hom ≫ e₁.inv ≫ e₂.hom ≫ e₁.inv := by simp [e₁, e₂]
      _ = (e₁.hom ≫ e₂.hom ≫ e₁.hom) ≫ e₁.inv ≫ e₂.hom ≫ e₁.inv := by rw [hyb]; simp
      _ = _ := by simp
  rw [h, ribbonTrace_conj]
  simp [e₂]

/-- Value (the mirror image of two circles linked once). With one object `X` on all ten
triangles, the double braiding of `X` with itself as the two inward morphisms and the dual
of its inverse as the three outward ones, the mirror image of the network is, for a ribbon
structure, the trace of the inverse of the double braiding of `X` with itself beside a
strand `X`. -/
theorem networkMirror_braiding (hθ : IsRibbon θ) (X : C) :
    networkMirror θ ((β_ X X).hom ≫ (β_ X X).hom) ((β_ X X).hom ≫ (β_ X X).hom)
        (((β_ X X).inv ≫ (β_ X X).inv)ᘁ) (((β_ X X).inv ≫ (β_ X X).inv)ᘁ)
        (((β_ X X).inv ≫ (β_ X X).inv)ᘁ) =
      ribbonTrace θ (X ◁ ((β_ X X).inv ≫ (β_ X X).inv)) := by
  let e₁ : X ⊗ X ⊗ X ≅ X ⊗ X ⊗ X :=
    (α_ X X X).symm ≪≫ whiskerRightIso (β_ X X) X ≪≫ α_ X X X
  let e₂ : X ⊗ X ⊗ X ≅ X ⊗ X ⊗ X := whiskerLeftIso X (β_ X X)
  have hyb : e₁.hom ≫ e₂.hom ≫ e₁.hom = e₂.hom ≫ e₁.hom ≫ e₂.hom := by
    simpa [e₁, e₂] using BraidedCategory.yang_baxter X X X
  have hyb' : e₂.inv ≫ e₁.inv ≫ e₂.inv = e₁.inv ≫ e₂.inv ≫ e₁.inv := by
    have h1 : (e₁ ≪≫ e₂ ≪≫ e₁) = (e₂ ≪≫ e₁ ≪≫ e₂) := Iso.ext hyb
    have h2 := congrArg Iso.inv h1
    simpa using h2.symm
  have h : networkMirror θ ((β_ X X).hom ≫ (β_ X X).hom) ((β_ X X).hom ≫ (β_ X X).hom)
        (((β_ X X).inv ≫ (β_ X X).inv)ᘁ) (((β_ X X).inv ≫ (β_ X X).inv)ᘁ)
        (((β_ X X).inv ≫ (β_ X X).inv)ᘁ) =
      ribbonTrace θ (e₁.symm.inv ≫ (e₂.inv ≫ e₂.inv) ≫ e₁.symm.hom) := by
    rw [networkMirror_braiding_comp θ hθ]
    congr 1
    calc _ = e₁.hom ≫ e₂.inv ≫ e₁.hom ≫ e₂.inv ≫ e₁.inv ≫ e₂.inv := by simp [e₁, e₂]
      _ = e₁.hom ≫ e₂.inv ≫ e₁.hom ≫ e₁.inv ≫ e₂.inv ≫ e₁.inv := by rw [hyb']
      _ = _ := by simp
  rw [h, ribbonTrace_conj]
  simp [e₂]

end Network

section Constant

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  {I : Type*} (S : I → C) {ι : I → I → I → Type*}
  (B : ∀ a b c : I, Module.Basis (ι a b c) k (S a ⊗ S b ⟶ S c))
  {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V}

/-- Value (a constant colouring, positive). Colour every triangle by the label `g`, every
tetrahedron by the label `t`, and both ends of every tetrahedron by the one vector `i` of the
basis from `S g ⊗ S g` to `S t`, an isomorphism. For a twist `θ` the 15j symbol of a positive
4-simplex is then the dimension of `S g` times the entry `s_{g,g}` of the S-matrix, the trace
of the double braiding of `S g` with itself. -/
theorem fifteenJ_const_true (θ : 𝟭 C ≅ 𝟭 C) (hθ : IsTwist θ) (g t : I) (i : ι g g t)
    [Subsingleton (ι g g t)] [IsIso (B g g t i)] (ξ : K.OrdFourSimplex) :
    fifteenJ.symbol k θ S B (⟨fun _ => g, fun _ => t, fun _ => i, fun _ => i⟩ : Colouring K I ι) ξ
        True =
      endScalar k (ribbonDim θ (S g) ≫ sPairing θ (S g) (S g)) := by
  have hin : ∀ τ : K.OrdTetrahedron,
      inward k S B (⟨fun _ => g, fun _ => t, fun _ => i, fun _ => i⟩ : Colouring K I ι) τ =
        (β_ (S g) (S g)).hom ≫ (β_ (S g) (S g)).hom := fun τ => by
    change (β_ (S g) (S g)).hom ≫ B g g t i ≫ splitting k (B g g t) i ≫
      (β_ (S g) (S g)).hom = _
    rw [splitting_eq_inv, IsIso.hom_inv_id_assoc]
  have hout : ∀ τ : K.OrdTetrahedron,
      outward k S B (⟨fun _ => g, fun _ => t, fun _ => i, fun _ => i⟩ : Colouring K I ι) τ =
        ((β_ (S g) (S g)).inv ≫ (β_ (S g) (S g)).inv)ᘁ := fun τ => by
    change (β_ (S g) (S g)).invᘁ ≫ (splitting k (B g g t) i)ᘁ ≫ (B g g t i)ᘁ ≫
      (β_ (S g) (S g)).invᘁ = _
    rw [← comp_rightAdjointMate, ← comp_rightAdjointMate, ← comp_rightAdjointMate,
      splitting_eq_inv]
    simp only [Category.assoc, IsIso.hom_inv_id_assoc]
  unfold fifteenJ.symbol
  rw [if_pos trivial, hin, hin, hin, hout, hout]
  refine (congrArg (endScalar k) (network_braiding θ (S g))).trans ?_
  rw [← id_tensorHom, ribbonTrace_tensorHom hθ]
  rfl

/-- Value (a constant colouring, negative). For the same colouring and a ribbon structure `θ`
the 15j symbol of a 4-simplex that is not positive is the dimension of `S g` times the trace
of the inverse of the double braiding of `S g` with itself. -/
theorem fifteenJ_const_false (θ : 𝟭 C ≅ 𝟭 C) (hθ : IsRibbon θ) (g t : I) (i : ι g g t)
    [Subsingleton (ι g g t)] [IsIso (B g g t i)] (ξ : K.OrdFourSimplex) :
    fifteenJ.symbol k θ S B (⟨fun _ => g, fun _ => t, fun _ => i, fun _ => i⟩ : Colouring K I ι) ξ
        False =
      endScalar k (ribbonDim θ (S g) ≫
        ribbonTrace θ ((β_ (S g) (S g)).inv ≫ (β_ (S g) (S g)).inv)) := by
  have hin : ∀ τ : K.OrdTetrahedron,
      inward k S B (⟨fun _ => g, fun _ => t, fun _ => i, fun _ => i⟩ : Colouring K I ι) τ =
        (β_ (S g) (S g)).hom ≫ (β_ (S g) (S g)).hom := fun τ => by
    change (β_ (S g) (S g)).hom ≫ B g g t i ≫ splitting k (B g g t) i ≫
      (β_ (S g) (S g)).hom = _
    rw [splitting_eq_inv, IsIso.hom_inv_id_assoc]
  have hout : ∀ τ : K.OrdTetrahedron,
      outward k S B (⟨fun _ => g, fun _ => t, fun _ => i, fun _ => i⟩ : Colouring K I ι) τ =
        ((β_ (S g) (S g)).inv ≫ (β_ (S g) (S g)).inv)ᘁ := fun τ => by
    change (β_ (S g) (S g)).invᘁ ≫ (splitting k (B g g t) i)ᘁ ≫ (B g g t i)ᘁ ≫
      (β_ (S g) (S g)).invᘁ = _
    rw [← comp_rightAdjointMate, ← comp_rightAdjointMate, ← comp_rightAdjointMate,
      splitting_eq_inv]
    simp only [Category.assoc, IsIso.hom_inv_id_assoc]
  unfold fifteenJ.symbol
  rw [if_neg not_false, hin, hin, hout, hout, hout]
  refine (congrArg (endScalar k) (networkMirror_braiding hθ (S g))).trans ?_
  rw [← id_tensorHom, ribbonTrace_tensorHom hθ.1]
  rfl

end Constant

section Unit

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {I : Type*} {ι : I → I → I → Type*} [∀ a b c, Subsingleton (ι a b c)]
  {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V}

/-- Property (unit labels). Let every label carry the unit object, whose endomorphisms are
the scalars, and let every basis have at most one member. Whatever the bases and the
colouring, the 15j symbols of a 4-simplex taken as positive and as negative multiply, for a
ribbon structure, to the square of the dimension of the unit object. -/
theorem fifteenJ_unit_mul (B : ∀ a b c : I, Module.Basis (ι a b c) k (𝟙_ C ⊗ 𝟙_ C ⟶ 𝟙_ C))
    (c : Colouring K I ι) (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))
    {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) (ξ : K.OrdFourSimplex) :
    fifteenJ.symbol k θ (fun _ : I => 𝟙_ C) B c ξ True *
        fifteenJ.symbol k θ (fun _ : I => 𝟙_ C) B c ξ False =
      ribbonScalarDim k θ (𝟙_ C) ^ 2 := by
  rw [fifteenJ_unit k B c hunit hθ ξ True, fifteenJ_unit k B c hunit hθ ξ False, if_pos trivial,
    if_neg not_false, mul_mul_mul_comm, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul,
    sq]

end Unit

section Pointed

variable {G : Type u} {k : Type v} [AddCommGroup G] [Field k] {b : Bicharacter G k}

section PointedNetwork

variable (θ : 𝟭 (Pointed b) ≅ 𝟭 (Pointed b))
  {X₀₃₄ X₀₂₃ X₀₁₂ X₀₁₃ X₁₂₃ X₀₁₄ X₁₃₄ X₁₂₄ X₂₃₄ X₀₂₄ : Pointed b}

/-- Value (the crossings). In the pointed category of a bicharacter `b` the closed network of
a 4-simplex is the product of the scalars of its three morphisms and of the left mates of
its two morphisms of dual objects, of the crossings `b(X₁₂₃, X₀₃₄)` and `b(X₁₂₃, X₁₃₄)⁻¹` of
the strand of the triangle `123` with the right legs of the dumbbell of `0134`, and of the
dimension of the object traced. -/
theorem endScalar_network_pointed (u₄ : X₀₁₂ ⊗ X₀₂₃ ⟶ X₀₁₃ ⊗ X₁₂₃)
    (u₂ : X₀₁₃ ⊗ X₀₃₄ ⟶ X₀₁₄ ⊗ X₁₃₄) (u₀ : X₁₂₃ ⊗ X₁₃₄ ⟶ X₁₂₄ ⊗ X₂₃₄)
    (d₃ : (X₀₁₂ ⊗ X₀₂₄)ᘁ ⟶ (X₀₁₄ ⊗ X₁₂₄)ᘁ) (d₁ : (X₀₂₃ ⊗ X₀₃₄)ᘁ ⟶ (X₀₂₄ ⊗ X₂₃₄)ᘁ) :
    endScalar k (network θ u₄ u₂ u₀ d₃ d₁) =
      Pointed.scalar u₄ * Pointed.scalar u₂ * Pointed.scalar u₀ *
        Pointed.scalar (ᘁd₃ : X₀₁₄ ⊗ X₁₂₄ ⟶ X₀₁₂ ⊗ X₀₂₄) *
        Pointed.scalar (ᘁd₁ : X₀₂₄ ⊗ X₂₃₄ ⟶ X₀₂₃ ⊗ X₀₃₄) *
        ((b.toFun X₁₂₃.deg X₀₃₄.deg : k) * (b.toFun X₁₂₃.deg X₁₃₄.deg : k)⁻¹) *
        ribbonScalarDim k θ (X₀₁₂ ⊗ X₀₂₃ ⊗ X₀₃₄) := by
  rw [scalar_network, Units.val_mul, Units.val_inv_eq_inv_val]

/-- Value (the crossings of the mirror image). In the pointed category of a bicharacter `b`
the mirror image of the closed network is, for a ribbon structure, the product of the
scalars of its two morphisms and of the left mates of its three morphisms of dual objects,
of the inverses `b(X₁₂₃, X₀₃₄)⁻¹` and `b(X₁₂₃, X₁₃₄)` of the crossings of the network, and of
the dimension of the object `X₀₁₂ ⊗ X₀₂₃ ⊗ X₀₃₄`. -/
theorem endScalar_networkMirror_pointed (hθ : IsRibbon θ) (u₁ : X₀₂₃ ⊗ X₀₃₄ ⟶ X₀₂₄ ⊗ X₂₃₄)
    (u₃ : X₀₁₂ ⊗ X₀₂₄ ⟶ X₀₁₄ ⊗ X₁₂₄) (d₀ : (X₁₂₃ ⊗ X₁₃₄)ᘁ ⟶ (X₁₂₄ ⊗ X₂₃₄)ᘁ)
    (d₂ : (X₀₁₃ ⊗ X₀₃₄)ᘁ ⟶ (X₀₁₄ ⊗ X₁₃₄)ᘁ) (d₄ : (X₀₁₂ ⊗ X₀₂₃)ᘁ ⟶ (X₀₁₃ ⊗ X₁₂₃)ᘁ) :
    endScalar k (networkMirror θ u₁ u₃ d₀ d₂ d₄) =
      Pointed.scalar u₁ * Pointed.scalar u₃ *
        Pointed.scalar (ᘁd₀ : X₁₂₄ ⊗ X₂₃₄ ⟶ X₁₂₃ ⊗ X₁₃₄) *
        Pointed.scalar (ᘁd₂ : X₀₁₄ ⊗ X₁₃₄ ⟶ X₀₁₃ ⊗ X₀₃₄) *
        Pointed.scalar (ᘁd₄ : X₀₁₃ ⊗ X₁₂₃ ⟶ X₀₁₂ ⊗ X₀₂₃) *
        ((b.toFun X₁₂₃.deg X₀₃₄.deg : k)⁻¹ * (b.toFun X₁₂₃.deg X₁₃₄.deg : k)) *
        ribbonScalarDim k θ (X₀₁₂ ⊗ X₀₂₃ ⊗ X₀₃₄) := by
  rw [scalar_networkMirror θ hθ, Units.val_inv_eq_inv_val, Units.val_mul,
    Units.val_inv_eq_inv_val, mul_inv, inv_inv]

end PointedNetwork

section PointedSymbol

variable {ι : G → G → G → Type*}
  (B : ∀ x y z : G, Module.Basis (ι x y z) k
    ((Pointed.mk x : Pointed b) ⊗ Pointed.mk y ⟶ Pointed.mk z))
  {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V} (c : Colouring K G ι)

/-- Value (the inward dumbbell). In the pointed category the inward dumbbell of a tetrahedron
`a < b < c < d` is the scalar of the basis vector `c⁻` divided by the scalar of `c⁺`, times
the crossing `b(g{a,b,c}, g{a,c,d})` of its two upper legs and the crossing
`b(g{b,c,d}, g{a,b,d})` at its two lower legs. -/
theorem scalar_inward_pointed (τ : K.OrdTetrahedron) :
    Pointed.scalar (inward k Pointed.mk B c τ) =
      Pointed.scalar (B _ _ _ (c.minus τ)) * (Pointed.scalar (B _ _ _ (c.plus τ)))⁻¹ *
        ((b.toFun (c.face τ.face3) (c.face τ.face1) : k) *
          (b.toFun (c.face τ.face0) (c.face τ.face2) : k)) := by
  have := fun x y z => subsingleton_index_pointed (B x y z)
  have hiso : IsIso (B _ _ _ (c.plus τ)) := isIso_of_ne_zero_pointed ((B _ _ _).ne_zero _)
  have hinv : Pointed.scalar (inv (B _ _ _ (c.plus τ))) =
      (Pointed.scalar (B _ _ _ (c.plus τ)))⁻¹ := by
    have h1 : Pointed.scalar (B _ _ _ (c.plus τ)) * Pointed.scalar (inv (B _ _ _ (c.plus τ))) =
        1 := by
      rw [← Pointed.scalar_comp, IsIso.hom_inv_id, Pointed.scalar_id]
    exact eq_inv_of_mul_eq_one_right h1
  unfold inward
  rw [splitting_eq_inv, Pointed.scalar_comp, Pointed.scalar_comp, Pointed.scalar_comp, hinv,
    Pointed.scalar_braiding_hom, Pointed.scalar_braiding_hom]
  ring

/-- Value (the outward dumbbell). In the pointed category the left mate of the outward
dumbbell of a tetrahedron is the inverse of the scalar of the inward one. -/
theorem scalar_outward_pointed (τ : K.OrdTetrahedron) :
    Pointed.scalar (ᘁ(outward k Pointed.mk B c τ) :
        (Pointed.mk (c.face τ.face2) : Pointed b) ⊗ Pointed.mk (c.face τ.face0) ⟶
          Pointed.mk (c.face τ.face3) ⊗ Pointed.mk (c.face τ.face1)) =
      (Pointed.scalar (inward k Pointed.mk B c τ))⁻¹ :=
  eq_inv_of_mul_eq_one_right (scalar_inward_mul_scalar_outward B c τ)

/-- Value (the symbol of a positive 4-simplex). In the pointed category with the twist of
the quadratic form `b(x, x)`, for which every object has dimension `1`, the 15j symbol of a
positive 4-simplex `0 < 1 < 2 < 3 < 4` is the product of the scalars of the inward dumbbells
of the tetrahedra `0123`, `0134`, `1234`, of the inverse scalars of those of `0124`, `0234`,
and of the crossings `b(g₁₂₃, g₀₃₄)` and `b(g₁₂₃, g₁₃₄)⁻¹`. -/
theorem fifteenJ_pointed_of_positive (ξ : K.OrdFourSimplex) (s : K.OrdTetrahedron → k)
    (hs : ∀ τ, Pointed.scalar (inward k Pointed.mk B c τ) = s τ) :
    fifteenJ.symbol k (Pointed.quadraticTwist b) Pointed.mk B c ξ True =
      s ξ.face4 * s ξ.face2 * s ξ.face0 * (s ξ.face3)⁻¹ * (s ξ.face1)⁻¹ *
        ((b.toFun (c.face ξ.face0.face3) (c.face ξ.face2.face1) : k) *
          (b.toFun (c.face ξ.face0.face3) (c.face ξ.face0.face1) : k)⁻¹) := by
  rw [fifteenJ_pointed B c (Pointed.isRibbon_quadraticTwist b) ξ True, if_pos trivial,
    if_pos trivial,
    Pointed.ribbonScalarDim_quadraticTwist, mul_one]
  simp only [strandCrossing, Units.val_mul, Units.val_inv_eq_inv_val, scalar_inward, ← hs]

/-- Value (the symbol of a negative 4-simplex). In the pointed category with the twist of
the quadratic form the 15j symbol of a 4-simplex that is not positive is the inverse of that
of a positive one: the product of the inverse scalars of the inward dumbbells of the
tetrahedra `0123`, `0134`, `1234`, of the scalars of those of `0124`, `0234`, and of the
inverse crossings `b(g₁₂₃, g₀₃₄)⁻¹` and `b(g₁₂₃, g₁₃₄)`. -/
theorem fifteenJ_pointed_of_not_positive (ξ : K.OrdFourSimplex) (s : K.OrdTetrahedron → k)
    (hs : ∀ τ, Pointed.scalar (inward k Pointed.mk B c τ) = s τ) :
    fifteenJ.symbol k (Pointed.quadraticTwist b) Pointed.mk B c ξ False =
      (s ξ.face4)⁻¹ * (s ξ.face2)⁻¹ * (s ξ.face0)⁻¹ * s ξ.face3 * s ξ.face1 *
        ((b.toFun (c.face ξ.face0.face3) (c.face ξ.face2.face1) : k)⁻¹ *
          (b.toFun (c.face ξ.face0.face3) (c.face ξ.face0.face1) : k)) := by
  rw [fifteenJ_pointed B c (Pointed.isRibbon_quadraticTwist b) ξ False, if_neg not_false,
    if_neg not_false,
    Pointed.ribbonScalarDim_quadraticTwist, mul_one]
  simp only [strandCrossing, Units.val_mul, Units.val_inv_eq_inv_val, scalar_inward, mul_inv,
    inv_inv, ← hs]

/-- Property (mirror image). In the pointed category, for every ribbon structure `θ`, the 15j
symbols of a 4-simplex taken as positive and as negative multiply to the square of the
dimension of the object `X₀₁₂ ⊗ X₀₂₃ ⊗ X₀₃₄`: the dumbbells and the crossings of the mirror
image are the inverses. -/
theorem fifteenJ_pointed_mul {θ : 𝟭 (Pointed b) ≅ 𝟭 (Pointed b)} (hθ : IsRibbon θ)
    (ξ : K.OrdFourSimplex) :
    fifteenJ.symbol k θ Pointed.mk B c ξ True * fifteenJ.symbol k θ Pointed.mk B c ξ False =
      ribbonScalarDim k θ ((Pointed.mk (c.face ξ.face4.face3) : Pointed b) ⊗
        Pointed.mk (c.face ξ.face4.face1) ⊗ Pointed.mk (c.face ξ.face2.face1)) ^ 2 := by
  rw [fifteenJ_pointed B c hθ ξ True, fifteenJ_pointed B c hθ ξ False, if_pos trivial,
    if_pos trivial, if_neg not_false, if_neg not_false, mul_mul_mul_comm, ← Units.val_mul,
    mul_inv_cancel, Units.val_one, one_mul, mul_mul_mul_comm, ← Units.val_mul, mul_inv_cancel,
    Units.val_one, one_mul, sq]

/-- Value (one crossing). In the pointed category with the twist of the quadratic form, the
15j symbol of a positive 4-simplex `0 < 1 < 2 < 3 < 4` is also the value of the drawing with
the single crossing `b(g₀₁₂, g₂₃₄)`: it is the product of that crossing, of the scalars `ρ` of
the basis vector `c⁻` divided by `c⁺` for the tetrahedra `0123`, `0134`, `1234`, of the
inverse scalars for `0124`, `0234`, and of the crossings `ν = b(g{b,c,d}, g{a,b,d})` at the
lower legs of the five dumbbells, inverted for `0124`, `0234`. The crossings of the upper
legs have combined with those of the strand of `123`. -/
theorem fifteenJ_pointed_eq_one_crossing (ξ : K.OrdFourSimplex) (ρ ν : K.OrdTetrahedron → k)
    (hρ : ∀ τ, Pointed.scalar (B _ _ _ (c.minus τ)) *
      (Pointed.scalar (B _ _ _ (c.plus τ)))⁻¹ = ρ τ)
    (hν : ∀ τ, (b.toFun (c.face τ.face0) (c.face τ.face2) : k) = ν τ) :
    fifteenJ.symbol k (Pointed.quadraticTwist b) Pointed.mk B c ξ True =
      ρ ξ.face4 * ρ ξ.face2 * ρ ξ.face0 * (ρ ξ.face3)⁻¹ * (ρ ξ.face1)⁻¹ *
        (ν ξ.face4 * ν ξ.face2 * ν ξ.face0 * (ν ξ.face3)⁻¹ * (ν ξ.face1)⁻¹) *
        (b.toFun (c.face ξ.face4.face3) (c.face ξ.face0.face0) : k) := by
  rw [fifteenJ_pointed_of_positive B c ξ
    (fun τ => ρ τ * ((b.toFun (c.face τ.face3) (c.face τ.face1) : k) * ν τ))
    (fun τ => by rw [scalar_inward_pointed, hρ, hν])]
  have h := congrArg Units.val (crossing_eq_pointed B c ξ)
  simp only [upperCrossing, strandCrossing, Units.val_mul, Units.val_inv_eq_inv_val] at h
  rw [h]
  simp only [mul_inv]
  ring

end PointedSymbol

section PointedProduct

variable {ι : G → G → G → Type*}
  (B : ∀ x y z : G, Module.Basis (ι x y z) k
    ((Pointed.mk x : Pointed b) ⊗ Pointed.mk y ⟶ Pointed.mk z))
  {X : Type*} [TopologicalSpace X] {T : TriangulationB X}

open Classical in
/-- Property (the dumbbells cancel). Over an oriented triangulation of dimension four, in
the pointed category with the twist of the quadratic form, the product of the 15j symbols of
the 4-simplices is the product of the crossings `b(g₁₂₃, g₀₃₄) b(g₁₂₃, g₁₃₄)⁻¹` of the
4-simplices of sign `1` and of the inverse crossings of the others: every tetrahedron is an
inward dumbbell of one 4-simplex and an outward dumbbell of another, and the scalars of the
dumbbells, with the braidings at their ends, cancel. -/
theorem finprod_fifteenJ_pointed (oT : T.Orientation 4)
    (c : Colouring T.complex.toPreAbstractSimplicialComplex G ι) :
    ∏ᶠ ξ, fifteenJ k (Pointed.quadraticTwist b) Pointed.mk B oT c ξ =
      ∏ᶠ ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex,
        ((if ∃ s : T.Simplex 4, (∀ i, s.vertex i = ξ.toFun i) ∧ oT.sign s = 1 then
            b.toFun (c.face ξ.face0.face3) (c.face ξ.face2.face1) *
              (b.toFun (c.face ξ.face0.face3) (c.face ξ.face0.face1))⁻¹
          else (b.toFun (c.face ξ.face0.face3) (c.face ξ.face2.face1) *
              (b.toFun (c.face ξ.face0.face3) (c.face ξ.face0.face1))⁻¹)⁻¹ : kˣ) : k) := by
  have h := finprod_symbol_pointed B oT
    {ξ | ∃ s : T.Simplex 4, (∀ i, s.vertex i = ξ.toFun i) ∧ oT.sign s = 1} (fun ξ => Iff.rfl) c
    (Pointed.isRibbon_quadraticTwist b)
  simp only [Pointed.ribbonScalarDim_quadraticTwist, mul_one] at h
  rw [finprod_congr fun ξ =>
    fifteenJ_eq_symbol Pointed.mk B (Pointed.isRibbon_quadraticTwist b) oT c ξ]
  exact h

open Classical in
/-- Property (one crossing). Over an oriented triangulation of dimension four, in the
pointed category with the twist of the quadratic form, the product of the 15j symbols of the
4-simplices is also the product of the crossings `b(g₀₁₂, g₂₃₄)` of the 4-simplices of sign
`1` and of their inverses for the others: the drawing with the single crossing of the
strands of the triangles `012` and `234` gives the same product. -/
theorem finprod_fifteenJ_pointed_eq_crossing (oT : T.Orientation 4)
    (c : Colouring T.complex.toPreAbstractSimplicialComplex G ι) :
    ∏ᶠ ξ, fifteenJ k (Pointed.quadraticTwist b) Pointed.mk B oT c ξ =
      ∏ᶠ ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex,
        ((if ∃ s : T.Simplex 4, (∀ i, s.vertex i = ξ.toFun i) ∧ oT.sign s = 1 then
            b.toFun (c.face ξ.face4.face3) (c.face ξ.face0.face0)
          else (b.toFun (c.face ξ.face4.face3) (c.face ξ.face0.face0))⁻¹ : kˣ) : k) := by
  have : Finite T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex :=
    Finite.of_equiv _ ordFourSimplexEquiv
  rw [finprod_fifteenJ_pointed B oT c]
  have h := congrArg (Units.coeHom k) (finprod_crossing_pointed B oT
    {ξ | ∃ s : T.Simplex 4, (∀ i, s.vertex i = ξ.toFun i) ∧ oT.sign s = 1} (fun ξ => Iff.rfl) c)
  rw [MonoidHom.map_finprod _ (Set.toFinite _), MonoidHom.map_finprod _ (Set.toFinite _)] at h
  simp only [Units.coeHom_apply, Set.mem_ofPred_eq] at h
  exact h.symm

end PointedProduct

section Three

attribute [local instance] Pointed.fact_prime_seven

variable {ι : ZMod 3 → ZMod 3 → ZMod 3 → Type*}
  (B : ∀ x y z : ZMod 3, Module.Basis (ι x y z) (ZMod 7)
    ((Pointed.mk x : Pointed Pointed.bicharThree) ⊗ Pointed.mk y ⟶ Pointed.mk z))
  {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V}

/-- Example (the symbol sees the orientation). In the pointed category of the bicharacter
`2 ^ (x y)` on `ℤ/3` with values in `ℤ/7`, with the twist of its quadratic form, colour every
triangle by `1` and every tetrahedron by `2 = 1 + 1`. Whichever bases are used, the 15j symbol
of a positive 4-simplex is `4 = b(1, 1)²` and that of a negative one is `2`, its inverse. -/
theorem fifteenJ_bicharThree (i : ι 1 1 2) (ξ : K.OrdFourSimplex) :
    fifteenJ.symbol (ZMod 7) Pointed.twistThree Pointed.mk B
        (⟨fun _ => 1, fun _ => 2, fun _ => i, fun _ => i⟩ : Colouring K (ZMod 3) ι) ξ True = 4 ∧
      fifteenJ.symbol (ZMod 7) Pointed.twistThree Pointed.mk B
        (⟨fun _ => 1, fun _ => 2, fun _ => i, fun _ => i⟩ : Colouring K (ZMod 3) ι) ξ False =
          2 := by
  have := subsingleton_index_pointed (B 1 1 2)
  have : IsIso (B 1 1 2 i) := isIso_of_ne_zero_pointed ((B 1 1 2).ne_zero i)
  have hθ : IsRibbon Pointed.twistThree := Pointed.isRibbon_quadraticTwist Pointed.bicharThree
  constructor
  · rw [fifteenJ_const_true (ZMod 7) Pointed.mk B Pointed.twistThree hθ.1 1 2 i ξ,
      Pointed.endScalar_eq_scalar, Pointed.scalar_comp, Pointed.scalar_ribbonDim,
      Pointed.scalar_sPairing]
    simp only [Pointed.twistThree, Pointed.scalar_autOfUnits_hom_app, Pointed.deg_tensorObj]
    decide
  · rw [fifteenJ_const_false (ZMod 7) Pointed.mk B Pointed.twistThree hθ 1 2 i ξ,
      Pointed.endScalar_eq_scalar, Pointed.scalar_comp, Pointed.scalar_ribbonDim,
      Pointed.scalar_ribbonTrace]
    simp only [Pointed.twistThree, Pointed.scalar_autOfUnits_hom_app, Pointed.deg_tensorObj,
      Pointed.scalar_comp, Pointed.scalar_braiding_inv]
    decide

end Three

end Pointed

section Oriented

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C)
  {I : Type*} (S : I → C) {ι : I → I → I → Type*}
  (B : ∀ a b c : I, Module.Basis (ι a b c) k (S a ⊗ S b ⟶ S c))
  {X : Type*} [TopologicalSpace X] {T : TriangulationB X}
  (c : Colouring T.complex.toPreAbstractSimplicialComplex I ι)
  (ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex)

/-- Default value. When the category is not semisimple the 15j symbol is `0`. -/
theorem fifteenJ_eq_zero_of_not_isSemisimple (hC : ¬ IsSemisimple C) (o : T.Orientation 4) :
    fifteenJ k θ S B o c ξ = 0 := by
  unfold fifteenJ
  rw [if_neg fun h => hC h.1]

/-- Default value. When `θ` is not a ribbon structure the 15j symbol is `0`. -/
theorem fifteenJ_eq_zero_of_not_isRibbon (hθ : ¬ IsRibbon θ) (o : T.Orientation 4) :
    fifteenJ k θ S B o c ξ = 0 := by
  unfold fifteenJ
  rw [if_neg fun h => hθ h.2]

/-- Example (the default value is reached). In the pointed category of a bicharacter the
automorphism with one scalar `u ≠ 1` on every object is not a twist, as `u ≠ u * u`, so it
is not a ribbon structure: every 15j symbol for it is `0`. -/
theorem fifteenJ_autOfUnits_const {G : Type*} {F : Type*} [AddCommGroup G] [Field F]
    {b : Bicharacter G F} (u : Fˣ) (hu : u ≠ 1) {J : Type*} {κ : J → J → J → Type*}
    (R : J → Pointed b) (D : ∀ a b c : J, Module.Basis (κ a b c) F (R a ⊗ R b ⟶ R c))
    (o : T.Orientation 4) (c' : Colouring T.complex.toPreAbstractSimplicialComplex J κ)
    (ξ' : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex) :
    ¬ IsRibbon (Pointed.autOfUnits (b := b) fun _ => u) ∧
      fifteenJ F (Pointed.autOfUnits (b := b) fun _ => u) R D o c' ξ' = 0 := by
  have hθ : ¬ IsRibbon (Pointed.autOfUnits (b := b) fun _ => u) := by
    intro h
    have h1 := (Pointed.isTwist_autOfUnits_iff _).1 h.1 0 0
    rw [Pointed.Bicharacter.zero_left, one_mul, one_mul] at h1
    exact hu (mul_left_cancel (a := u) (by rw [mul_one]; exact h1)).symm
  exact ⟨hθ, fifteenJ_eq_zero_of_not_isRibbon F _ R D c' ξ' hθ o⟩

/-- Sign convention. Let `θ` be a ribbon structure of a semisimple category and `s` the
4-simplex of the triangulation whose vertices, in increasing order, are those of the ordered
4-simplex `ξ`. If the sign of `s` in the orientation is `1`, the 15j symbol of `ξ` is the
scalar of the network of a positive 4-simplex; if the sign is `-1`, it is the scalar of the
mirror image. -/
theorem fifteenJ_eq_symbol_of_sign [IsSemisimple C] (hθ : IsRibbon θ) (o : T.Orientation 4)
    (s : T.Simplex 4) (hs : ∀ i, s.vertex i = ξ.toFun i) :
    (o.sign s = 1 → fifteenJ k θ S B o c ξ = fifteenJ.symbol k θ S B c ξ True) ∧
      (o.sign s = -1 → fifteenJ k θ S B o c ξ = fifteenJ.symbol k θ S B c ξ False) := by
  have key : (∃ s' : T.Simplex 4, (∀ i, s'.vertex i = ξ.toFun i) ∧ o.sign s' = 1) ↔
      o.sign s = 1 := by
    constructor
    · rintro ⟨s', hs', h1⟩
      rwa [simplex_eq_of_vertex_eq fun i => (hs i).trans (hs' i).symm]
    · exact fun h1 => ⟨s, hs, h1⟩
  constructor
  · intro h
    rw [fifteenJ_eq_symbol S B hθ, propext key, eq_true h]
  · intro h
    rw [fifteenJ_eq_symbol S B hθ, propext key,
      eq_false (show ¬ o.sign s = 1 by rw [h]; decide)]

/-- Property (reversing the orientation). For a ribbon structure of a semisimple category
and two orientations of a triangulation with opposite signs, the 15j symbol of a 4-simplex is
the scalar of the network for one of them and the scalar of the mirror image for the
other. -/
theorem fifteenJ_of_sign_eq_neg [IsSemisimple C] (hθ : IsRibbon θ) {o o' : T.Orientation 4}
    (h : ∀ s, o'.sign s = -o.sign s) :
    (fifteenJ k θ S B o c ξ = fifteenJ.symbol k θ S B c ξ True ∧
        fifteenJ k θ S B o' c ξ = fifteenJ.symbol k θ S B c ξ False) ∨
      (fifteenJ k θ S B o c ξ = fifteenJ.symbol k θ S B c ξ False ∧
        fifteenJ k θ S B o' c ξ = fifteenJ.symbol k θ S B c ξ True) := by
  have hs : ∀ i, (ordFourSimplexEquiv.symm ξ).vertex i = ξ.toFun i := fun i => by
    rw [← toFun_ordFourSimplexEquiv, Equiv.apply_symm_apply]
  have h1 := fifteenJ_eq_symbol_of_sign k θ S B c ξ hθ o _ hs
  have h2 := fifteenJ_eq_symbol_of_sign k θ S B c ξ hθ o' _ hs
  rcases Int.units_eq_one_or (o.sign (ordFourSimplexEquiv.symm ξ)) with h0 | h0
  · exact Or.inl ⟨h1.1 h0, h2.2 (by rw [h, h0])⟩
  · exact Or.inr ⟨h1.2 h0, h2.1 (by rw [h, h0, neg_neg])⟩

attribute [local instance] Pointed.fact_prime_seven

/-- Value. In the pointed category of the bicharacter `2 ^ (x y)` on `ℤ/3` with values in
`ℤ/7`, with the twist of its quadratic form, colour every triangle of an oriented
triangulation by `1` and every tetrahedron by `2`. Whichever bases are used, the 15j symbol
of a 4-simplex is `4` when its sign is `1` and `2` when its sign is `-1`. -/
theorem fifteenJ_bicharThree_of_sign {ι : ZMod 3 → ZMod 3 → ZMod 3 → Type*}
    (B : ∀ x y z : ZMod 3, Module.Basis (ι x y z) (ZMod 7)
      ((Pointed.mk x : Pointed Pointed.bicharThree) ⊗ Pointed.mk y ⟶ Pointed.mk z))
    (i : ι 1 1 2) (o : T.Orientation 4)
    (ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex) (s : T.Simplex 4)
    (hs : ∀ j, s.vertex j = ξ.toFun j) :
    fifteenJ (ZMod 7) Pointed.twistThree Pointed.mk B o
        ⟨fun _ => 1, fun _ => 2, fun _ => i, fun _ => i⟩ ξ =
      if o.sign s = 1 then 4 else 2 := by
  have h1 := fifteenJ_eq_symbol_of_sign (ZMod 7) Pointed.twistThree Pointed.mk B
    ⟨fun _ => 1, fun _ => 2, fun _ => i, fun _ => i⟩ ξ
    (Pointed.isRibbon_quadraticTwist Pointed.bicharThree) o s hs
  rcases Int.units_eq_one_or (o.sign s) with h0 | h0
  · rw [h1.1 h0, if_pos h0]
    exact (fifteenJ_bicharThree B i ξ).1
  · rw [h1.2 h0, if_neg (by rw [h0]; decide)]
    exact (fifteenJ_bicharThree B i ξ).2

/-- Example (a triangulated 4-sphere). On the boundary of the 5-simplex with the vertices
`0, …, 5`, oriented so that the 4-simplex omitting the vertex `a` has the sign `(-1) ^ a`,
with the colouring and the category of the last test: the 15j symbol of the 4-simplex that
omits the vertex `a` is `4` for `a = 0, 2, 4` and `2` for `a = 1, 3, 5`. -/
theorem fifteenJ_simplexBoundary_bicharThree {ι : ZMod 3 → ZMod 3 → ZMod 3 → Type*}
    (B : ∀ x y z : ZMod 3, Module.Basis (ι x y z) (ZMod 7)
      ((Pointed.mk x : Pointed Pointed.bicharThree) ⊗ Pointed.mk y ⟶ Pointed.mk z))
    (i : ι 1 1 2)
    (ξ : (TriangulationB.simplexBoundaryB 4).complex.toPreAbstractSimplicialComplex.OrdFourSimplex)
    (a : Fin 6) (ha : ∀ j, ξ.toFun j ≠ a) :
    fifteenJ (ZMod 7) Pointed.twistThree Pointed.mk B (TriangulationB.simplexBoundaryB.orientation 4)
        ⟨fun _ => 1, fun _ => 2, fun _ => i, fun _ => i⟩ ξ =
      if Even (a : ℕ) then 4 else 2 := by
  have hs : ∀ j, (ordFourSimplexEquiv.symm ξ).vertex j = ξ.toFun j := fun j => by
    rw [← toFun_ordFourSimplexEquiv, Equiv.apply_symm_apply]
  have hfacet : ordFourSimplexEquiv.symm ξ = TriangulationB.simplexBoundaryB.facet a := by
    refine Subtype.ext (Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_)
    · rw [← image_vertex] at hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_erase.2 ⟨by rw [hs]; exact ha j, Finset.mem_univ _⟩
    · rw [(TriangulationB.simplexBoundaryB.facet a).2.2, (ordFourSimplexEquiv.symm ξ).2.2]
  rw [fifteenJ_bicharThree_of_sign B i _ ξ _ hs, hfacet,
    TriangulationB.simplexBoundaryB.orientation_sign_facet]
  exact if_congr (neg_one_pow_eq_one_iff_even (by decide)) rfl rfl

end Oriented

section Vec

variable (k : Type u) [Field k] {I : Type*} {ι : I → I → I → Type*}
  [∀ a b c, Subsingleton (ι a b c)]
  (B : ∀ a b c : I, Module.Basis (ι a b c) k
    (𝟙_ (FGModuleCat.{u} k) ⊗ 𝟙_ (FGModuleCat.{u} k) ⟶ 𝟙_ (FGModuleCat.{u} k)))
  {X : Type*} [TopologicalSpace X] {T : TriangulationB X}

/-- Example (vector spaces). The finite-dimensional vector spaces over `k` form a fusion
category, semisimple and abelian, and the trivial twist is a ribbon structure on it. With the
one-dimensional space `k` on every label, whichever bases and colouring are used, the
product of the 15j symbols of the 4-simplices of an oriented triangulation of dimension four
is `1`: the dumbbells cancel and the dimension of `k` is `1`. -/
theorem finprod_fifteenJ_fgModuleCat (oT : T.Orientation 4)
    (c : Colouring T.complex.toPreAbstractSimplicialComplex I ι) :
    ∏ᶠ ξ, fifteenJ k (Iso.refl (𝟭 (FGModuleCat.{u} k))) (fun _ : I => 𝟙_ (FGModuleCat.{u} k))
        B oT c ξ = 1 := by
  have hC : IsFusion k (FGModuleCat.{u} k) := fgModuleCat_isFusion
  have hunit := hC.unit_end
  rw [finprod_fifteenJ_unit k B hunit oT c isRibbon_refl_of_symmetric,
    isTwist_refl_of_symmetric.ribbonScalarDim_unit k (id_ne_zero_of_bijective_algebraMap hunit),
    one_pow]

end Vec

section NotSemisimple

variable (k : Type u) [Field k] {I : Type*} {ι : I → I → I → Type*}
  [∀ a b c, Subsingleton (ι a b c)]
  (B : ∀ a b c : I, Module.Basis (ι a b c) k
    (𝟙_ (HomSystem.ofLE k k ℤ).Cat ⊗ 𝟙_ (HomSystem.ofLE k k ℤ).Cat ⟶
      𝟙_ (HomSystem.ofLE k k ℤ).Cat))
  {X : Type*} [TopologicalSpace X] {T : TriangulationB X}

/-- Example (a ribbon category that is not semisimple). The linear category of the ordered
group of the integers over `k` has an object for each integer, the scalars as morphisms from
`a` to `b` when `a ≤ b` and only zero otherwise, and the sum as tensor product. It is
symmetric with duals, the trivial twist is a ribbon structure on it and the endomorphisms of
its unit object are the scalars, but none of its objects is simple. With the unit object on
every label the scalars of the network of a 4-simplex and of its mirror image multiply to
`1`, so neither is `0`; the 15j symbol is `0`, because the category is not semisimple. -/
theorem fifteenJ_ofLE_int (o : T.Orientation 4)
    (c : Colouring T.complex.toPreAbstractSimplicialComplex I ι)
    (ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex) :
    IsRibbon (Iso.refl (𝟭 (HomSystem.ofLE k k ℤ).Cat)) ∧
      ¬ IsSemisimple (HomSystem.ofLE k k ℤ).Cat ∧
      fifteenJ.symbol k (Iso.refl (𝟭 (HomSystem.ofLE k k ℤ).Cat))
          (fun _ : I => 𝟙_ (HomSystem.ofLE k k ℤ).Cat) B c ξ True *
        fifteenJ.symbol k (Iso.refl (𝟭 (HomSystem.ofLE k k ℤ).Cat))
          (fun _ : I => 𝟙_ (HomSystem.ofLE k k ℤ).Cat) B c ξ False = 1 ∧
      fifteenJ k (Iso.refl (𝟭 (HomSystem.ofLE k k ℤ).Cat))
        (fun _ : I => 𝟙_ (HomSystem.ofLE k k ℤ).Cat) B o c ξ = 0 := by
  have hunit := HomSystem.bijective_algebraMap_end_ofLE (𝟙_ (HomSystem.ofLE k k ℤ).Cat)
  refine ⟨isRibbon_refl_of_symmetric, HomSystem.not_isSemisimple_ofLE_int, ?_,
    fifteenJ_eq_zero_of_not_isSemisimple k _ _ B c ξ HomSystem.not_isSemisimple_ofLE_int o⟩
  rw [fifteenJ_unit_mul B c hunit isRibbon_refl_of_symmetric,
    isTwist_refl_of_symmetric.ribbonScalarDim_unit k (id_ne_zero_of_bijective_algebraMap hunit),
    one_pow]

end NotSemisimple

section EndCrossing

section Choice

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  {I : Type*} (S : I → C) {ι : I → I → I → Type*}
  (B : ∀ a b c : I, Module.Basis (ι a b c) k (S a ⊗ S b ⟶ S c))

omit [RightRigidCategory C] in
/-- The other crossings. The inward dumbbell `CraneYetter.inwardOf` with both crossings
reversed joins its upper legs to the basis vector `c⁻` by the inverse of the braiding of the
objects of `{a, c, d}` and `{a, b, c}`, and the splitting of `c⁺` to its lower legs by the
inverse of the braiding of the objects of `{a, b, d}` and `{b, c, d}`; with neither reversed
it is the inward dumbbell of the 15j symbol. -/
theorem inwardOf_true_true {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V}
    (c : Colouring K I ι) (τ : K.OrdTetrahedron) :
    inwardOf k S B c true true τ =
        (β_ (S (c.face τ.face1)) (S (c.face τ.face3))).inv ≫ B _ _ _ (c.minus τ) ≫
          splitting k (B _ _ _) (c.plus τ) ≫
          (β_ (S (c.face τ.face2)) (S (c.face τ.face0))).inv ∧
      inwardOf k S B c false false τ = inward k S B c τ :=
  ⟨rfl, inwardOf_false_false k S B c τ⟩

/-- The other crossings, outward. The left mate of the outward dumbbell
`CraneYetter.outwardOf` with both crossings reversed is the braiding of the objects of
`{a, b, d}` and `{b, c, d}`, the basis vector `c⁺`, the splitting of `c⁻` and the braiding
of the objects of `{a, c, d}` and `{a, b, c}`: the morphism that undoes the inward dumbbell
with both crossings reversed. With neither reversed the outward dumbbell is that of the 15j
symbol. -/
theorem leftAdjointMate_outwardOf_true_true {V : Type*} [LinearOrder V]
    {K : PreAbstractSimplicialComplex V} (c : Colouring K I ι) (τ : K.OrdTetrahedron) :
    (ᘁ(outwardOf k S B c true true τ) :
          S (c.face τ.face2) ⊗ S (c.face τ.face0) ⟶
            S (c.face τ.face3) ⊗ S (c.face τ.face1)) =
        ((β_ (S (c.face τ.face2)) (S (c.face τ.face0))).hom ≫ B _ _ _ (c.plus τ)) ≫
          splitting k (B _ _ _) (c.minus τ) ≫
          (β_ (S (c.face τ.face1)) (S (c.face τ.face3))).hom ∧
      outwardOf k S B c false false τ = outward k S B c τ :=
  ⟨leftAdjointMate_outwardOf k S B c true true τ, outwardOf_false_false k S B c τ⟩

/-- The symbol with chosen crossings gives the 15j symbol back. With the braidings at both
ends of every dumbbell, `CraneYetter.symbolOf` is the symbol of a 4-simplex taken as positive
or as negative, `CraneYetter.fifteenJ.symbol`. -/
theorem symbolOf_false_false (θ : 𝟭 C ≅ 𝟭 C) {V : Type*} [LinearOrder V]
    {K : PreAbstractSimplicialComplex V} (c : Colouring K I ι) (ξ : K.OrdFourSimplex)
    (positive : Prop) :
    symbolOf k θ S B c false false ξ positive = fifteenJ.symbol k θ S B c ξ positive :=
  rfl

/-- Property (the crossings at the ends of the dumbbells are a harmless choice). Let `θ` be
a ribbon structure of a semisimple category, the objects of the labels simple with the
scalars as endomorphisms. Over an oriented triangulation of dimension four, the product of
the 15j symbols of the 4-simplices is the product of the symbols `CraneYetter.symbolOf` in
which every dumbbell has, at its upper end (`up`), at its lower end (`lo`) or at both, the
inverse of the braiding of its two legs in the opposite order in place of their braiding.
So the weight of a colouring in the state sum does not depend on which of the two crossings
joins the legs of a dumbbell to its basis vectors. -/
theorem finprod_fifteenJ_eq_finprod_symbolOf_of_simple [IsSemisimple C] [MonoidalPreadditive C]
    [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) (hS : ∀ a, Simple (S a))
    (hend : ∀ a, Module.finrank k (S a ⟶ S a) = 1) {X : Type*} [TopologicalSpace X]
    {T : TriangulationB X} (oT : T.Orientation 4)
    (c : Colouring T.complex.toPreAbstractSimplicialComplex I ι) (up lo : Bool) :
    ∏ᶠ ξ, fifteenJ k θ S B oT c ξ =
      ∏ᶠ ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex,
        symbolOf k θ S B c up lo ξ
          (∃ s : T.Simplex 4, (∀ i, s.vertex i = ξ.toFun i) ∧ oT.sign s = 1) := by
  obtain ⟨t, ht⟩ := exists_units_smul_id_of_simple S θ hS hend
  exact finprod_fifteenJ_eq_finprod_symbolOf S B oT c hθ t ht up lo

end Choice

section ChoiceThree

attribute [local instance] Pointed.fact_prime_seven

variable {ι : ZMod 3 → ZMod 3 → ZMod 3 → Type*}
  (B : ∀ x y z : ZMod 3, Module.Basis (ι x y z) (ZMod 7)
    ((Pointed.mk x : Pointed Pointed.bicharThree) ⊗ Pointed.mk y ⟶ Pointed.mk z))
  {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V}

/-- Example (a single symbol sees the crossings at the ends). In the pointed category of the
bicharacter `2 ^ (x y)` on `ℤ/3` with values in `ℤ/7`, which is not symmetric, with the twist
of its quadratic form, every triangle coloured by `1` and every tetrahedron by `2`: the
symbol of a positive 4-simplex is `4` with the braidings at the ends of the dumbbells, the
value of `CraneYetter.fifteenJ.symbol`; it is `2` with the other crossing at both ends of
every dumbbell, and `1` with the other crossing at the upper ends only or at the lower ends
only. The products of these symbols over an oriented triangulation are nevertheless
equal. -/
theorem symbolOf_bicharThree (i : ι 1 1 2) (ξ : K.OrdFourSimplex) :
    fifteenJ.symbol (ZMod 7) Pointed.twistThree Pointed.mk B
        (⟨fun _ => 1, fun _ => 2, fun _ => i, fun _ => i⟩ : Colouring K (ZMod 3) ι) ξ True = 4 ∧
      symbolOf (ZMod 7) Pointed.twistThree Pointed.mk B
        (⟨fun _ => 1, fun _ => 2, fun _ => i, fun _ => i⟩ : Colouring K (ZMod 3) ι)
        true true ξ True = 2 ∧
      symbolOf (ZMod 7) Pointed.twistThree Pointed.mk B
        (⟨fun _ => 1, fun _ => 2, fun _ => i, fun _ => i⟩ : Colouring K (ZMod 3) ι)
        true false ξ True = 1 ∧
      symbolOf (ZMod 7) Pointed.twistThree Pointed.mk B
        (⟨fun _ => 1, fun _ => 2, fun _ => i, fun _ => i⟩ : Colouring K (ZMod 3) ι)
        false true ξ True = 1 := by
  have hθ : IsRibbon Pointed.twistThree := Pointed.isRibbon_quadraticTwist Pointed.bicharThree
  have ht : ∀ a : ZMod 3, Pointed.twistThree.hom.app (Pointed.mk a : Pointed Pointed.bicharThree) =
      ((Pointed.bicharThree.toFun a a : (ZMod 7)ˣ) : ZMod 7) • 𝟙 (Pointed.mk a) :=
    fun a => Pointed.eq_scalar_smul_id _
  have h4 := (fifteenJ_bicharThree B i ξ).1
  have key : ∀ up lo : Bool, symbolOf (ZMod 7) Pointed.twistThree Pointed.mk B
      (⟨fun _ => 1, fun _ => 2, fun _ => i, fun _ => i⟩ : Colouring K (ZMod 3) ι)
      up lo ξ True =
        (((crossingUnit up (Pointed.bicharThree.toFun 1 1) (Pointed.bicharThree.toFun 1 1)
            (Pointed.bicharThree.toFun 2 2))⁻¹ *
          (crossingUnit lo (Pointed.bicharThree.toFun 1 1) (Pointed.bicharThree.toFun 1 1)
            (Pointed.bicharThree.toFun 2 2))⁻¹ : (ZMod 7)ˣ) : ZMod 7) * 4 := by
    intro up lo
    have h := symbolOf_eq Pointed.mk B
      (⟨fun _ => 1, fun _ => 2, fun _ => i, fun _ => i⟩ : Colouring K (ZMod 3) ι) hθ
      (fun a => Pointed.bicharThree.toFun a a) ht up lo ξ True
    rw [h4, if_pos trivial] at h
    rw [h]
    simp only [dumbbellUnit]
    rw [mul_inv_cancel_right, mul_inv_cancel_right]
  refine ⟨h4, (key true true).trans ?_, (key true false).trans ?_, (key false true).trans ?_⟩
  all_goals
    simp only [crossingUnit]
    decide

end ChoiceThree

end EndCrossing

end CraneYetter
