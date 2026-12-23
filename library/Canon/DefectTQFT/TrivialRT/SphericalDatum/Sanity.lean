import Canon.DefectTQFT.TrivialRT.SphericalDatum
import Canon.Lemmas.FurtherTheory.DefectTQFT.LineVectors
import Canon.Lemmas.FurtherTheory.DefectTQFT.TYThreeBlocks
import Canon.Lemmas.FurtherNotions.PointPentagon

/-!
# Tests of the labels of a spherical category

* The algebra of functions on `N` points is commutative with counit `N` at one, and the insertion
  of its surface label multiplies the function of the `i`-th point by `ψ i`.  The regions beside a
  surface and around a line have the insertion `φ`.
* On the line label the sheet of the edge `02` is positive and acts through the colour `b`, the
  other two are negative and act through `a` and `c`.
* The weights of the two points are the entries of the partition functions of the two tetrahedra in
  Barrett and Westbury's model, whatever the category.
* The vectors of the line label are the sums of morphisms `S a ⊗ S c ⟶ S b`.  On them the weights of
  the two points are, whatever the bases, the maps `α` and `ᾱ`: they bracket a tree anew and divide
  by the dimension of its new inner edge.  Up to dimensions they are inverse, and each of them
  satisfies the pentagon identity.
* In a Tambara–Yamagami category, where the associator and its inverse differ, they have the values
  `exp(2πi/3) / √3` and `exp(-2πi/3) / √3`; for the unit object alone they are one.
* They are zero unless the four faces agree on the six edges.
-/

noncomputable section

namespace DefectTQFT.SphericalDatumSanity

universe u v₁ u₁

open CategoryTheory MonoidalCategory StateSum TensorNetwork
open scoped TensorProduct

variable {k : Type u} [Field k]

/-- The counit adds the values: it is `N` at one. -/
theorem counit_one (N : ℕ) : (functionAlgebra k N).frobenius.counit (fun _ => (1 : k)) = N := by
  change (∑ i : Fin N, (LinearMap.proj i : (Fin N → k) →ₗ[k] k)) (fun _ => (1 : k)) = N
  simp [LinearMap.sum_apply]

/-- The counit of the product of the indicators of two points is their Kronecker symbol. -/
theorem counit_single (N : ℕ) (i j : Fin N) :
    (functionAlgebra k N).frobenius.counit (Pi.single i (1 : k) * Pi.single j (1 : k)) =
      if i = j then 1 else 0 := by
  classical
  change (∑ l : Fin N, (LinearMap.proj l : (Fin N → k) →ₗ[k] k))
    (Pi.single i (1 : k) * Pi.single j (1 : k)) = _
  simp [LinearMap.sum_apply, Pi.single_apply, eq_comm]

/-- The insertion multiplies the `i`-th value by `ψ i`. -/
theorem euler_apply {N : ℕ} (ψ : Fin N → kˣ) (φ : kˣ) (i : Fin N) :
    ((((sphericalSurface ψ φ).euler :
        Subalgebra.center k (sphericalSurface ψ φ).carrier) : (sphericalSurface ψ φ).carrier) :
          Fin N → k) i = ψ i :=
  rfl

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] {N : ℕ} (S : Fin N → C) (ψ : Fin N → kˣ) (φ : kˣ)

omit [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] in
/-- The insertion of the regions beside a surface and around a line is `φ`. -/
theorem source_eq_target_eq_bulk_eq :
    (sphericalSurface ψ φ).source = φ ∧ (sphericalSurface ψ φ).target = φ ∧
      (sphericalLine S ψ φ).bulk = φ :=
  ⟨rfl, rfl, rfl⟩

omit [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] in
/-- The signs of the three sheets. -/
theorem sheet_sign :
    ((sphericalLine S ψ φ).sheet (0 : Fin 3)).sign = -1 ∧
      ((sphericalLine S ψ φ).sheet (1 : Fin 3)).sign = 1 ∧
      ((sphericalLine S ψ φ).sheet (2 : Fin 3)).sign = 1 :=
  ⟨rfl, rfl, rfl⟩

omit [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] in
/-- Only the `b`-th summand of the algebra acts non-trivially at the negative sheet and only those
of `c` and `a` at the positive ones. -/
theorem act_apply (f : Fin N → k) (x : TriangleColour k S → k) (t : TriangleColour k S) :
    (sphericalLine S ψ φ).act (0 : Fin 3) f x t = f t.1.2.1 * x t ∧
      (sphericalLine S ψ φ).act (1 : Fin 3) f x t = f t.1.2.2 * x t ∧
      (sphericalLine S ψ φ).act (2 : Fin 3) f x t = f t.1.1 * x t :=
  ⟨rfl, rfl, rfl⟩

section Model

open FurtherTheory.AssociatorBlocks

/-- **The partition functions of a tetrahedron.**  In the bases of the spaces of triangles the
weight of a positive point is the entry of the map that Barrett and Westbury's model gives to a
negative tetrahedron, and that of a negative point the entry for a positive one. -/
theorem weight_eq_repr (hS : ∀ i, IsSimpleObject k (S i)) (a b c d e f : Fin N)
    (p : Fin (Module.finrank k (S f ⟶ S d ⊗ S b))) (q : Fin (Module.finrank k (S b ⟶ S c ⊗ S a)))
    (r : Fin (Module.finrank k (S e ⟶ S d ⊗ S c))) (t : Fin (Module.finrank k (S f ⟶ S e ⊗ S a))) :
    let M := categoryModel k C
    let o := fun i => (⟨S i, hS i⟩ : {X : C // IsSimpleObject k X})
    let β := fun a b c => Module.finBasis k (M.H (o a) (o b) (o c))
    let s := ![⟨(d, e, c), r⟩, ⟨(d, f, b), p⟩, ⟨(e, f, a), t⟩, ⟨(c, b, a), q⟩]
    sphericalPointWeight S hS 1 s = ((β d f b).tensorProduct (β c b a)).repr
        (M.neg (o a) (o b) (o c) (o d) (o e) (o f) (β d e c r ⊗ₜ[k] β e f a t)) (p, q) ∧
      sphericalPointWeight S hS (-1) s = ((β d e c).tensorProduct (β e f a)).repr
        (M.pos (o a) (o b) (o c) (o d) (o e) (o f) (β d f b p ⊗ₜ[k] β c b a q)) (r, t) := by
  intro M o β s
  rw [sphericalPointWeight, sphericalPointWeight]
  exact ⟨(sum_ite_faces (T := fun x => Fin (Module.finrank k (M.H (o x.1) (o x.2.1) (o x.2.2)))) _
      a b c d e f p q r t).trans ((if_pos rfl).trans
        ((repr_inverseOrZero_eq _ _ _ _ _).trans (negForm_tmul _ _ _ _ _ _ _ _ _ _ _)).symm),
    (sum_ite_faces (T := fun x => Fin (Module.finrank k (M.H (o x.1) (o x.2.1) (o x.2.2)))) _
      a b c d e f p q r t).trans ((if_neg (by decide)).trans
        ((repr_inverseOrZero_eq _ _ _ _ _).trans (posForm_tmul _ _ _ _ _ _ _ _ _ _ _)).symm)⟩

end Model

section Maps

open FurtherTheory.PointWeights

variable {S} {hS : ∀ i, IsSimpleObject k (S i)} (hC : IsNonDegenerate C)

include hC

/-- **The space of the line label** is the sum of the spaces `Hom(S a ⊗ S c, S b)`: its vectors are
the sums of morphisms in one and only one way. -/
theorem existsUnique_eq_sum_homVec (v : (sphericalLine S ψ φ).carrier) :
    ∃! u : ∀ a b c : Fin N, S a ⊗ S c ⟶ S b, v = ∑ a, ∑ b, ∑ c, homVec (u a b c) :=
  existsUnique_homVec hC v

variable (hne : ∀ i j, Nonempty (S i ≅ S j) → i = j)

include hne

/-- **The map `α`.**  If the tree of two morphisms `l` and `m` is the sum of the trees of `m' i` and
`l' i` with the inner edges `e i`, the matrix of the weights of a positive point takes the vector of
`l ⊗ m` to the sum of those of `m' i ⊗ l' i`, divided by the dimensions of the edges `e i`.  So it
depends on the bases in which the weights are given only as the vectors do. -/
theorem sum_weight_one_eq {a b c d f : Fin N} (l : S d ⊗ S b ⟶ S f) (m : S c ⊗ S a ⟶ S b)
    {ι : Type*} [Fintype ι] (e : ι → Fin N) (m' : ∀ i, S d ⊗ S c ⟶ S (e i))
    (l' : ∀ i, S (e i) ⊗ S a ⟶ S f)
    (hF : (α_ (S d) (S c) (S a)).hom ≫ S d ◁ m ≫ l = ∑ i, m' i ▷ S a ≫ l' i)
    (t t' : TriangleColour k S) :
    ∑ s, ∑ s', sphericalPointWeight S hS 1 ![t, s, t', s'] * (homVec l s * homVec m s') =
      ∑ i, (PivotalCategoryB.scalarDim k (S (e i)))⁻¹ * (homVec (m' i) t * homVec (l' i) t') :=
  sum_weight_one_coord hC hne l m e m' l' hF t t'

/-- **The map `ᾱ`.**  The matrix of the weights of a negative point does the same with the inverse
associator. -/
theorem sum_weight_neg_one_eq {a c d e f : Fin N} (l : S e ⊗ S a ⟶ S f) (m : S d ⊗ S c ⟶ S e)
    {ι : Type*} [Fintype ι] (b : ι → Fin N) (m' : ∀ i, S c ⊗ S a ⟶ S (b i))
    (l' : ∀ i, S d ⊗ S (b i) ⟶ S f)
    (hF : (α_ (S d) (S c) (S a)).inv ≫ m ▷ S a ≫ l = ∑ i, S d ◁ m' i ≫ l' i)
    (t t' : TriangleColour k S) :
    ∑ s, ∑ s', sphericalPointWeight S hS (-1) ![s, t, s', t'] * (homVec m s * homVec l s') =
      ∑ i, (PivotalCategoryB.scalarDim k (S (b i)))⁻¹ * (homVec (l' i) t * homVec (m' i) t') :=
  sum_weight_neg_one_coord hC hne l m b m' l' hF t t'

omit hC in
/-- **Up to dimensions the maps `α` and `ᾱ` are inverse**, if all simple objects occur: `ᾱ` after
`α`, with the division by the dimension of the new edge undone, divides a pair of vertices by the
dimension of the edge between them. -/
theorem sum_weight_mul_weight_eq (hC : IsSemisimpleSpherical k C)
    (hall : ∀ X : C, IsSimpleObject k X → ∃ i, Nonempty (X ≅ S i)) (s s' t t' : TriangleColour k S)
    (h : s.1.2.2 = s'.1.2.1) :
    ∑ u, ∑ u', PivotalCategoryB.scalarDim k (S u.1.2.1) *
        (sphericalPointWeight S hS 1 ![u, s, u', s'] *
          sphericalPointWeight S hS (-1) ![u, t, u', t']) =
      if s = t ∧ s' = t' then (PivotalCategoryB.scalarDim k (S s'.1.2.1))⁻¹ else 0 :=
  sum_weight_mul_weight hC hne hall s s' t t' h

omit hC in
/-- **The pentagon identity**, if all simple objects occur.  Of the five tetrahedra on the vertices
`0`, `1`, `2`, `3`, `4` the two that share the face `024` weigh as much as the three that share the
edge `13`, when the colour of that edge is weighted by its dimension: this is the identity between
two and three entries of the F-matrix, as the weight of a point is such an entry over a dimension.
-/
theorem sum_weight_mul_weight_eq_sum (hC : IsSemisimpleSpherical k C)
    (hall : ∀ X : C, IsSimpleObject k X → ∃ i, Nonempty (X ≅ S i)) (ε : ℤˣ)
    (s012 s014 s023 s034 s124 s234 : TriangleColour k S) :
    ∑ s024, sphericalPointWeight S hS ε ![s234, s034, s024, s023] *
        sphericalPointWeight S hS ε ![s124, s024, s014, s012] =
      ∑ s123, ∑ s013, ∑ s134, PivotalCategoryB.scalarDim k (S s123.1.2.1) *
        (sphericalPointWeight S hS ε ![s123, s023, s013, s012] *
          sphericalPointWeight S hS ε ![s134, s034, s014, s013] *
          sphericalPointWeight S hS ε ![s234, s134, s124, s123]) :=
  FurtherNotions.PointPentagon.sum_weight_mul_weight hC hne hall s012 s014 s023 s034 s124 s234

end Maps

section Value

open FurtherTheory FurtherTheory.AssociatorBlocks TYThree

/-- **A value.**  In the Tambara–Yamagami category of the group with three elements the tetrahedron
with two opposite edges `g` and the others `m` has the entry `exp(2πi/3)` of the F-matrix, and the
inverse number in the inverse matrix, to be divided by the dimension `√3` of `m`. -/
theorem exists_weight_eq_exp :
    (∀ i, PivotalCategoryB.scalarDim ℂ (simple i) = ![1, 1, 1, ((√3 : ℝ) : ℂ)] i) ∧
      ∃ s : Fin 4 → TriangleColour ℂ simple,
        (fun i => (s i).1) = ![(1, 3, 3), (1, 3, 3), (3, 3, 1), (3, 3, 1)] ∧
        sphericalPointWeight simple isSimpleObject_simple 1 s =
          Complex.exp (2 * Real.pi * Complex.I / 3) / (√3 : ℝ) ∧
        sphericalPointWeight simple isSimpleObject_simple (-1) s =
          Complex.exp (-(2 * Real.pi * Complex.I / 3)) / (√3 : ℝ) := by
  obtain ⟨p⟩ := nonempty_index channels (s := label 1) (t := label 3) (u := label 3) (by decide)
  obtain ⟨q⟩ := nonempty_index channels (s := label 3) (t := label 1) (u := label 3) (by decide)
  have h := weight_eq_repr simple isSimpleObject_simple 1 3 3 1 3 3 p q p q
  exact ⟨scalarDim_simple, ![⟨(1, 3, 3), p⟩, ⟨(1, 3, 3), p⟩, ⟨(3, 3, 1), q⟩, ⟨(3, 3, 1), q⟩],
    funext fun i => by fin_cases i <;> rfl, h.1.trans (repr_neg_eq_exp p q),
    h.2.trans (repr_pos_eq_exp p q)⟩

/-- **A value.**  With the unit object alone both point labels have the weight one: they are the
identifications of `Hom(1, 1 ⊗ 1)` with itself. -/
theorem sphericalPointWeight_unit (ε : ℤˣ)
    (s : Fin 4 → TriangleColour k fun _ : Fin 1 => 𝟙_ C) :
    sphericalPointWeight (fun _ : Fin 1 => 𝟙_ C) (fun _ => isSimpleObject_unit k) ε s = 1 :=
  FurtherTheory.PointWeights.weight_unit ε s

end Value

/-- **A vanishing.**  The weight is zero unless the colours of the four faces agree on the six
edges. -/
theorem exists_edges (hS : ∀ i, IsSimpleObject k (S i)) (ε : ℤˣ) (s : Fin 4 → TriangleColour k S)
    (h : sphericalPointWeight S hS ε s ≠ 0) :
    ∃ a b c d e f, (s 0).1 = (d, e, c) ∧ (s 1).1 = (d, f, b) ∧ (s 2).1 = (e, f, a) ∧
      (s 3).1 = (c, b, a) := by
  by_contra hs
  refine h ?_
  rw [sphericalPointWeight]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ =>
    Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun f _ =>
    Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun r _ =>
    Finset.sum_eq_zero fun t _ => if_neg fun hc => hs ⟨a, b, c, d, e, f, ?_⟩
  rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]
  exact ⟨rfl, rfl, rfl, rfl⟩

end DefectTQFT.SphericalDatumSanity

end
