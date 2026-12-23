import Canon.DefectTQFT.TrivialRT.Labels
import Canon.StateSum.Spherical
import Mathlib.Algebra.Algebra.Pi

/-!
# The labels of the orbifold datum of a spherical fusion category

For a family `S` of representatives of the simple objects of a spherical category the orbifold
datum for the trivial Reshetikhin–Turaev theory has as algebra the functions on the index set,
as line label the sum of the spaces of triangles of Barrett and Westbury's model, and as Euler
insertions square roots of the dimensions and of the inverse of the dimension of the category.

## Main definitions

* `DefectTQFT.functionAlgebra k N`: the algebra of functions on `N` points.
* `DefectTQFT.sphericalSurface`: the surface label, with the square roots `ψ` and `φ`.
* `DefectTQFT.sphericalLine`: the line label, the sum of the spaces of triangles.
* `DefectTQFT.sphericalPointWeight`: the coordinates of the two point labels.
-/

universe u v₁ u₁

open CategoryTheory MonoidalCategory
open scoped TensorProduct

noncomputable section

namespace DefectTQFT

variable (k : Type u) [Field k]

/-- The algebra of functions on `N` points, the direct sum of `N` copies of the trivial
Frobenius algebra `k`: the counit adds the values and the copairing is `∑ eᵢ ⊗ eᵢ`. -/
def functionAlgebra (N : ℕ) : SurfaceAlgebra k where
  carrier := Fin N → k
  frobenius :=
    { counit := ∑ i, LinearMap.proj i
      copairing := ∑ i, Pi.single i (1 : k) ⊗ₜ[k] Pi.single i (1 : k)
      isBimoduleCentral := fun w => by
        have h : ∀ i : Fin N, w * Pi.single i (1 : k) = w i • Pi.single i (1 : k) := fun i => by
          ext j; by_cases hj : j = i <;> simp [hj]
        have h' : ∀ i : Fin N, Pi.single i (1 : k) * w = w i • Pi.single i (1 : k) := fun i => by
          rw [mul_comm, h]
        simp only [Finset.mul_sum, Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
          mul_one, h, h', TensorProduct.smul_tmul]
      lid_rTensor_copairing := by
        simp only [map_sum, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, LinearMap.sum_apply,
          LinearMap.proj_apply, Finset.sum_pi_single', Finset.mem_univ, if_true, one_smul]
        exact Finset.univ_sum_single (1 : Fin N → k)
      rid_lTensor_copairing := by
        simp only [map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, LinearMap.sum_apply,
          LinearMap.proj_apply, Finset.sum_pi_single', Finset.mem_univ, if_true, one_smul]
        exact Finset.univ_sum_single (1 : Fin N → k)
      counit_mul_comm := fun x y => by rw [mul_comm] }
  mul_copairing := by
    simp only [map_sum, LinearMap.mul'_apply, ← Pi.single_mul, mul_one]
    exact Finset.univ_sum_single (1 : Fin N → k)

variable {k}

/-- The surface label of the orbifold datum of a family of `N` simple objects: the algebra of
functions on them with the insertion `ψ`, between two regions with the insertion `φ`.  The square
roots `ψ i` of the dimensions and `φ` of the inverse of the dimension of the category are
parameters, asked to be such roots in `IsSphericalOrbifoldDatum`. -/
def sphericalSurface {N : ℕ} (ψ : Fin N → kˣ) (φ : kˣ) : SurfaceLabel k where
  toSurfaceAlgebra := functionAlgebra k N
  euler :=
    { val := ⟨fun i => (ψ i : k),
        Subalgebra.mem_center_iff.2 fun x => funext fun j => mul_comm (x j) _⟩
      inv := ⟨fun i => ((ψ i)⁻¹ : kˣ),
        Subalgebra.mem_center_iff.2 fun x => funext fun j => mul_comm (x j) _⟩
      val_inv := Subtype.ext <| funext fun i => Units.mul_inv (ψ i)
      inv_val := Subtype.ext <| funext fun i => Units.inv_mul (ψ i) }
  source := φ
  target := φ

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] {N : ℕ} (S : Fin N → C) (hS : ∀ i, IsSimpleObject k (S i))

variable (k) in
/-- A basis index of the line label: the colours `(a, b, c)` of the edges `12`, `02`, `01` of a
triangle `012` and the index of a basis vector of `Hom(S b, S a ⊗ S c)`. -/
abbrev TriangleColour : Type :=
  Σ p : Fin N × Fin N × Fin N, Fin (Module.finrank k (S p.2.1 ⟶ S p.1 ⊗ S p.2.2))

/-- The colour of the edge of a triangle that belongs to the sheet `i` of the line label: the
edges in the cyclic order around the dual line are `02`, `01`, `12`. -/
def TriangleColour.edge (t : TriangleColour k S) : Fin 3 → Fin N :=
  ![t.1.2.1, t.1.2.2, t.1.1]

/-- The line label of the orbifold datum: three sheets with the function algebra, a negative one
for the edge `02` of the dual triangle and two positive ones for its edges `01` and `12`, acting
on the sum over all colourings `(a, b, c)` of the spaces `Hom(S a ⊗ S c, S b)` through the
colour of their edge.  `Hom(S a ⊗ S c, S b)` is written in the basis dual, for the trace pairing, to
a basis of Barrett and Westbury's space `Hom(S b, S a ⊗ S c)`, so as a space of functions on the
indices of the latter. -/
def sphericalLine (ψ : Fin N → kˣ) (φ : kˣ) : LineMultimodule k where
  size := 3
  sheet i := ⟨sphericalSurface ψ φ, if i = 0 then -1 else 1⟩
  bulk := φ
  bulk_eq i _ := by simp [Sheet.before, sphericalSurface]
  after_eq i := by simp [Sheet.before, Sheet.after, sphericalSurface]
  carrier := TriangleColour k S → k
  act i :=
    { toFun := fun f =>
        { toFun := fun x t => f (t.edge S i) * x t
          map_add' := fun x y => funext fun t => mul_add _ _ _
          map_smul' := fun c x => funext fun t => mul_left_comm _ _ _ }
      map_add' := fun f g => LinearMap.ext fun x => funext fun t => add_mul _ _ _
      map_smul' := fun c f => LinearMap.ext fun x => funext fun t => mul_assoc _ _ _ }
  act_one i := LinearMap.ext fun x => funext fun t => one_mul _
  act_mul i a b := by
    split_ifs
    · exact LinearMap.ext fun x => funext fun t =>
        (congrArg (· * x t) (mul_comm _ _)).trans (mul_assoc _ _ _)
    · exact LinearMap.ext fun x => funext fun t => mul_assoc _ _ _
  act_comm i j _ a b := LinearMap.ext fun x => funext fun t => mul_left_comm _ _ _
  rotate _ _ := LinearEquiv.refl k _
  rotate_eq_refl _ _ _ := rfl
  rotate_add _ _ _ _ _ := rfl
  rotate_act r hr i a b hab x := by
    have h0 : (finRotate 3 ^ r) 0 = 0 := by
      have h : (if (finRotate 3 ^ r) 0 = 0 then (-1 : ℤˣ) else 1) =
          if (0 : Fin 3) = 0 then -1 else 1 :=
        congrArg Prod.snd (hr 0)
      by_contra hne
      simp [hne] at h
    have hfix : ∀ i : Fin 3, (finRotate 3 ^ r) i = i := fun i => by
      have hrot : ∀ n : ℕ, ∀ j : Fin 3, (finRotate 3 ^ n) j = (finRotate 3 ^ n) 0 + j := fun n => by
        induction n with
        | zero => simp
        | succ n ih =>
          intro j
          rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, finRotate_apply,
            finRotate_apply]
          abel
      rw [hrot, h0, zero_add]
    have hab' : (a : Fin N → k) = (b : Fin N → k) := eq_of_heq hab
    funext t
    change (a : Fin N → k) (t.edge S i) * x t =
      (b : Fin N → k) (t.edge S ((finRotate 3 ^ r) i)) * x t
    rw [hfix i, hab']

variable (ε : ℤˣ)

/-- **The maps `α` (`ε = 1`) and `ᾱ` (`ε = -1`)** of the orbifold datum of a spherical fusion
category, in coordinates: the entry of the label `A₀⁺` or `A₀⁻` of a point dual to a tetrahedron
`0123` at basis indices `s i` of the four lines dual to the faces opposite to the vertices `i`.

It is `0` unless the faces agree on the colours of the six edges: `a` at `01`, `b` at `02`, `c` at
`12`, `d` at `23`, `e` at `13` and `f` at `03`.  Then it is the closed diagram of the four basis
vectors and the associator, that is the entry of the F-matrix divided by the dimension of `e`, or
that of the inverse associator, the entry of the inverse F-matrix divided by the dimension of `b`.

See more: crs-orbifolds-reshetikhin-turaev p.69
See more: crs-orbifolds-reshetikhin-turaev p.61
Convention: `α` and `ᾱ` have the entries `d_d⁻¹ F` and `d_c⁻¹ F⁻¹` (p.69); `F` and `F⁻¹` are closed diagrams times `d_d` and `d_c` (p.61), so the dimensions cancel and the diagrams remain; `w` is dual to the basis `v` for the trace pairing, zero where that is degenerate (in no fusion category); `A₀⁺` sits at a tetrahedron that the vertex order orients as the manifold and has the weight of a negative one of Barrett and Westbury's, as in Turaev–Virelizier. -/
def sphericalPointWeight (s : Fin 4 → TriangleColour k S) : k :=
  let tr := StateSum.sphericalTrace k (C := C)
  let v : ∀ a b c, Module.Basis _ k (S b ⟶ S a ⊗ S c) := fun a b c =>
    Module.finBasis k ((StateSum.categoryModel k C).H ⟨S a, hS a⟩ ⟨S b, hS b⟩ ⟨S c, hS c⟩)
  let w := fun a b c i =>
    StateSum.inverseOrZero (StateSum.tracePairing tr (S a ⊗ S c) (S b)) ((v a b c).coord i)
  ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, ∑ p, ∑ q, ∑ r, ∑ t,
    if s 1 = ⟨(d, f, b), p⟩ ∧ s 3 = ⟨(c, b, a), q⟩ ∧ s 0 = ⟨(d, e, c), r⟩ ∧
        s 2 = ⟨(e, f, a), t⟩ then
      if ε = 1 then
        tr (S f) (v e f a t ≫ v d e c r ▷ S a ≫ (α_ _ _ _).hom ≫ S d ◁ w c b a q ≫ w d f b p)
      else
        tr (S f) (v d f b p ≫ S d ◁ v c b a q ≫ (α_ _ _ _).inv ≫ w d e c r ▷ S a ≫ w e f a t)
    else 0

end DefectTQFT
