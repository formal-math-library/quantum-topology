import Mathlib.Algebra.Star.SelfAdjoint
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.RingTheory.TensorProduct.Basic

open Module TensorProduct

/-- The *invertible symmetric elements* `B_sym^× = B_sym ∩ B^×` of a ring with involution
`(B, *)`: the `x ∈ B` with `x* = x` that are units of `B`. (`B_sym` itself is Mathlib's
`selfAdjoint B`.) In the zero ring `B_sym^× = {0}`.

See more: Kottwitz, Points on some Shimura varieties over finite fields (JAMS 1992), §1, unnumbered
(restated as 'Definition', p. 380).
Catalogue: nt-def-symmetric-element-of-an-algebra-with-involution. -/
def invertibleSelfAdjoint (B : Type*) [Ring B] [StarRing B] : Set B :=
  {x | IsSelfAdjoint x ∧ IsUnit x}

section Isometry

variable (F B R : Type*) [Field F] [Ring B] [Algebra F B] [StarRing B] [CommRing R] [Algebra F R]

/-- The base change `x ↦ x*` of an `F`-linear involution `*` of `B` (`hσ`: `*` fixes the
scalars) to `B ⊗_F R`, `b ⊗ r ↦ b* ⊗ r`, as a ring homomorphism to the opposite ring (it is
anti-multiplicative because `R` is commutative). No star structure on `R` is used: `R` is an
abstract `F`-algebra, on which the involution acts trivially (so `R = ℂ` is not conjugated).

See more: Kottwitz, Points on some Shimura varieties over finite fields (JAMS 1992), §1, unnumbered.
Catalogue: nt-def-isometry-group-of-an-algebra-with-involution. -/
noncomputable def involutionBaseChange
    (hσ : ∀ c : F, star (algebraMap F B c) = algebraMap F B c) :
    B ⊗[F] R →+* (B ⊗[F] R)ᵐᵒᵖ where
  toFun x := MulOpposite.op (TensorProduct.map
    { toFun := star
      map_add' := star_add
      map_smul' := fun c b => by
        rw [Algebra.smul_def, star_mul, hσ, ← Algebra.commutes, ← Algebra.smul_def]; rfl }
    LinearMap.id x)
  map_one' := by simp [Algebra.TensorProduct.one_def]
  map_zero' := by simp
  map_add' x y := by simp
  map_mul' x y := by
    apply MulOpposite.unop_injective
    induction x with
    | zero => simp
    | tmul b r =>
      induction y with
      | zero => simp
      | tmul b' r' => simp [Algebra.TensorProduct.tmul_mul_tmul, mul_comm r]
      | add y y' hy hy' =>
        simp only [MulOpposite.unop_op, MulOpposite.unop_mul] at hy hy' ⊢
        simp only [mul_add, add_mul, map_add, hy, hy']
    | add x x' hx hx' =>
      simp only [MulOpposite.unop_op, MulOpposite.unop_mul] at hx hx' ⊢
      simp only [mul_add, add_mul, map_add, hx, hx']

/-- The *isometry group* `G` of a (finite-dimensional semisimple) `F`-algebra with `F`-linear
involution `(B, *)`, through its group of `R`-points for an `F`-algebra `R`:
`G(R) = {x ∈ (B ⊗_F R)^× | x* = x⁻¹}`, i.e. `x x* = 1 = x* x`. In a finite-dimensional `B` the
one-sided condition `x x* = 1` of the source already forces invertibility and `x* x = 1`. The
algebraic group is the functor `R ↦ G(R)` on commutative `F`-algebras (functoriality through
`id ⊗ f`); only its values are declared. The zero algebra gives the trivial group.

See more: Kottwitz, Points on some Shimura varieties over finite fields (JAMS 1992), §1, unnumbered.
Catalogue: nt-def-isometry-group-of-an-algebra-with-involution. -/
def isometryGroup (hσ : ∀ c : F, star (algebraMap F B c) = algebraMap F B c) :
    Subgroup (B ⊗[F] R)ˣ where
  carrier := {u | MulOpposite.unop (involutionBaseChange F B R hσ u) = ↑u⁻¹}
  one_mem' := by simp
  mul_mem' {u v} hu hv := by
    simp only [Set.mem_ofPred_eq, Units.val_mul, map_mul, MulOpposite.unop_mul, mul_inv_rev] at *
    rw [hu, hv]
  inv_mem' {u} hu := by
    have h : MulOpposite.unop (involutionBaseChange F B R hσ u) *
        MulOpposite.unop (involutionBaseChange F B R hσ ↑u⁻¹) = 1 := by
      rw [← MulOpposite.unop_mul, ← map_mul, Units.inv_mul, map_one, MulOpposite.unop_one]
    rw [Set.mem_ofPred_eq] at hu
    rw [hu] at h
    show MulOpposite.unop (involutionBaseChange F B R hσ ↑u⁻¹) = ↑u⁻¹⁻¹
    rw [inv_inv]
    calc _ = ↑u * (↑u⁻¹ * MulOpposite.unop (involutionBaseChange F B R hσ ↑u⁻¹)) := by
          rw [← mul_assoc, Units.mul_inv, one_mul]
      _ = ↑u := by rw [h, mul_one]

end Isometry

/-- A *(nondegenerate) skew-Hermitian module* over a `k`-algebra with involution `(B, *)`: a
finitely generated left `B`-module `V` with a nondegenerate alternating `k`-bilinear form
`(·,·)` such that `(b v, w) = (v, b* w)` for all `b`, `v`, `w`. Kottwitz has `k = ℚ`, `B` simple
with a positive involution preserving a `ℤ_(p)`-order; those are hypotheses of the statements
that use the notion, not built in. The zero module carries exactly one (the zero form).

See more: Kottwitz, Points on some Shimura varieties over finite fields (JAMS 1992), p. 374, prose.
Catalogue: nt-def-skew-hermitian-module. -/
structure SkewHermitianModule (k B V : Type*) [CommRing k] [Ring B] [Algebra k B] [StarRing B]
    [AddCommGroup V] [Module k V] [Module B V] [IsScalarTower k B V] where
  /-- The `k`-valued form `(·,·)`. -/
  form : LinearMap.BilinForm k V
  /-- `V` is finitely generated over `B`. -/
  finite : Module.Finite B V
  /-- The form is nondegenerate. -/
  nondegenerate : form.Nondegenerate
  /-- The form is alternating: `(v, v) = 0`. -/
  isAlt : form.IsAlt
  /-- Compatibility with the involution: `(b v, w) = (v, b* w)`. -/
  smul_left : ∀ (b : B) (v w : V), form (b • v) w = form v (star b • w)

/-- Kottwitz's three cases A, C, D of the algebra with involution `End_B(V)` of a skew-Hermitian
module, named by the Dynkin type `A_{n-1}`, `C_n`, `D_n` of the isometry group.

See more: Kottwitz, Points on some Shimura varieties over finite fields (JAMS 1992), p. 375, prose.
Catalogue: nt-def-cases-a-c-d-for-end-b-v-with-involution. -/
inductive PELCase
  /-- Case A: `M_n × M_nᵒᵖ` with `(x, y)* = (y, x)` over `F̄`. -/
  | A
  /-- Case C: `M_{2n}` with the adjoint of an alternating form over `F̄`. -/
  | C
  /-- Case D: `M_{2n}` with the adjoint of a symmetric form over `F̄`. -/
  | D
  deriving DecidableEq

namespace SkewHermitianModule

/-- `End_B(V)`: the `k`-subalgebra of `End_k(V)` consisting of the endomorphisms of `V`
commuting with the action of `B` (the centralizer of the image of `B`).

See more: Kottwitz, Points on some Shimura varieties over finite fields (JAMS 1992), p. 375, prose.
Catalogue: nt-def-cases-a-c-d-for-end-b-v-with-involution. -/
def endB (k B V : Type*) [CommRing k] [Ring B] [Algebra k B] [AddCommGroup V] [Module k V]
    [Module B V] [IsScalarTower k B V] : Subalgebra k (Module.End k V) :=
  Subalgebra.centralizer k (Set.range fun b : B => DistribSMul.toLinearMap k V b)

variable {k B V : Type*} [Field k] [Ring B] [Algebra k B] [StarRing B] [AddCommGroup V]
  [Module k V] [Module B V] [IsScalarTower k B V]

/-- The *case* A, C or D of `(End_B(V), †)`, `†` the adjoint involution of the form `ψ`
(`ψ(α v, w) = ψ(v, α† w)`), for Kottwitz's simple `B` over a field `k` of characteristic `0`.
Write `Z` for the centre of `End_B(V)`, `Sym`/`Skew` for its `ψ`-self-adjoint/skew-adjoint
elements. Case A: `†` is nontrivial on `Z` (second kind; over `F̄` the model `M_n × M_nᵒᵖ`).
Case C: `†` trivial on `Z` and `dim_k Sym < dim_k Skew` (symplectic: `m(m-1)/2` versus
`m(m+1)/2` per factor `M_m`). Case D: `†` trivial on `Z`, `dim_k Sym > dim_k Skew`, and
`m = (dim_k Sym - dim_k Skew) / dim_k Z` even (orthogonal of even degree; odd degree is type B,
not a case). This is the source's classification over `F̄` read off from invariants over `k`. The
zero module is of no case. Note: Kottwitz's C is Albert/Milne's type (C) of `B`, but `†` on
`End_B(V)` is then symplectic, i.e. `IsOfAlbertType _ _ .BD` on `End_B(V)`; D likewise swaps.

See more: Kottwitz, Points on some Shimura varieties over finite fields (JAMS 1992), p. 375, prose.
Catalogue: nt-def-cases-a-c-d-for-end-b-v-with-involution. -/
def IsOfCase (ψ : SkewHermitianModule k B V) : PELCase → Prop
  | .A => ∃ z ∈ endB k B V ⊓ Subalgebra.centralizer k (endB k B V : Set (Module.End k V)),
      z ∉ LinearMap.selfAdjointSubmodule ψ.form
  | .C => (∀ z ∈ endB k B V ⊓ Subalgebra.centralizer k (endB k B V : Set (Module.End k V)),
      z ∈ LinearMap.selfAdjointSubmodule ψ.form) ∧
      finrank k ↥(Subalgebra.toSubmodule (endB k B V) ⊓ LinearMap.selfAdjointSubmodule ψ.form) <
        finrank k ↥(Subalgebra.toSubmodule (endB k B V) ⊓ LinearMap.skewAdjointSubmodule ψ.form)
  | .D => (∀ z ∈ endB k B V ⊓ Subalgebra.centralizer k (endB k B V : Set (Module.End k V)),
      z ∈ LinearMap.selfAdjointSubmodule ψ.form) ∧
      finrank k ↥(Subalgebra.toSubmodule (endB k B V) ⊓ LinearMap.skewAdjointSubmodule ψ.form) <
        finrank k ↥(Subalgebra.toSubmodule (endB k B V) ⊓ LinearMap.selfAdjointSubmodule ψ.form) ∧
      Even ((finrank k ↥(Subalgebra.toSubmodule (endB k B V) ⊓
          LinearMap.selfAdjointSubmodule ψ.form) -
        finrank k ↥(Subalgebra.toSubmodule (endB k B V) ⊓
          LinearMap.skewAdjointSubmodule ψ.form)) /
        finrank k ↥(endB k B V ⊓ Subalgebra.centralizer k (endB k B V : Set (Module.End k V))))

end SkewHermitianModule
