import Canon.Khovanov.Frobenius
import Canon.Lemmas.Khovanov.Frobenius
import Canon.Frobenius.Basic
import Canon.Topology.Knot.Khovanov.Basic
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Tests for Khovanov's Frobenius algebra

Values of the comultiplication and of the trace on the basis `1, ε` (for every ring, and as
integer coefficients over `ℤ`), the coalgebra laws, the Frobenius law (through the class
`FrobeniusAlgebra` of `Canon.Frobenius.Basic`), the handle operator `m ∘ Δ = 2ε`, non-degeneracy
of the trace form, and non-examples: the comultiplication and the trace are not unital.  The
trace is the only counit of the comultiplication, and the closed surface of genus `g` has the
value `2` for the torus and `0` otherwise.  The coproduct and the counit with which
`Canon.Topology.Knot.Khovanov.Basic` builds the cube of a diagram are the same two maps.
-/

namespace KhovanovB

namespace FrobeniusSanity

open scoped TensorProduct DualNumber

variable (R : Type*) [CommRing R]

/-- Value. `Δ 1 = 1 ⊗ ε + ε ⊗ 1` (Bar-Natan's `Δ v₊ = v₊ ⊗ v₋ + v₋ ⊗ v₊`). -/
theorem comul_one_eq : comul R 1 = (1 : R[ε]) ⊗ₜ[R] ε + ε ⊗ₜ[R] 1 :=
  comul_one

/-- Value. `Δ ε = ε ⊗ ε` (Bar-Natan's `Δ v₋ = v₋ ⊗ v₋`). -/
theorem comul_eps_eq : comul R ε = (ε : R[ε]) ⊗ₜ[R] ε :=
  comul_eps

/-- Value. Over `ℤ`, the coefficients of `Δ 1` on `1 ⊗ 1`, `1 ⊗ ε`, `ε ⊗ 1`, `ε ⊗ ε` are
`0, 1, 1, 0`. -/
theorem comul_one_coefficients :
    TensorProduct.lid ℤ ℤ (TensorProduct.map (TrivSqZeroExt.fstHom ℤ ℤ ℤ).toLinearMap
        (TrivSqZeroExt.fstHom ℤ ℤ ℤ).toLinearMap (comul ℤ 1)) = 0 ∧
      TensorProduct.lid ℤ ℤ (TensorProduct.map (TrivSqZeroExt.fstHom ℤ ℤ ℤ).toLinearMap
        (TrivSqZeroExt.sndHom ℤ ℤ) (comul ℤ 1)) = 1 ∧
      TensorProduct.lid ℤ ℤ (TensorProduct.map (TrivSqZeroExt.sndHom ℤ ℤ)
        (TrivSqZeroExt.fstHom ℤ ℤ ℤ).toLinearMap (comul ℤ 1)) = 1 ∧
      TensorProduct.lid ℤ ℤ (TensorProduct.map (TrivSqZeroExt.sndHom ℤ ℤ)
        (TrivSqZeroExt.sndHom ℤ ℤ) (comul ℤ 1)) = 0 := by
  simp

/-- Value. Over `ℤ`, the coefficients of `Δ ε` on `1 ⊗ 1`, `1 ⊗ ε`, `ε ⊗ 1`, `ε ⊗ ε` are
`0, 0, 0, 1`. -/
theorem comul_eps_coefficients :
    TensorProduct.lid ℤ ℤ (TensorProduct.map (TrivSqZeroExt.fstHom ℤ ℤ ℤ).toLinearMap
        (TrivSqZeroExt.fstHom ℤ ℤ ℤ).toLinearMap (comul ℤ ε)) = 0 ∧
      TensorProduct.lid ℤ ℤ (TensorProduct.map (TrivSqZeroExt.fstHom ℤ ℤ ℤ).toLinearMap
        (TrivSqZeroExt.sndHom ℤ ℤ) (comul ℤ ε)) = 0 ∧
      TensorProduct.lid ℤ ℤ (TensorProduct.map (TrivSqZeroExt.sndHom ℤ ℤ)
        (TrivSqZeroExt.fstHom ℤ ℤ ℤ).toLinearMap (comul ℤ ε)) = 0 ∧
      TensorProduct.lid ℤ ℤ (TensorProduct.map (TrivSqZeroExt.sndHom ℤ ℤ)
        (TrivSqZeroExt.sndHom ℤ ℤ) (comul ℤ ε)) = 1 := by
  simp

/-- Value. The trace vanishes on the unit. -/
theorem counit_one_eq : counit R 1 = 0 :=
  counit_one

/-- Value. The trace of the generator is `1`. -/
theorem counit_eps_eq : counit R ε = 1 :=
  counit_eps

/-- Value. Over `ℤ`: the trace of `1` is `0`, of `ε` is `1`, and of `1 + ε + ε` is `2`. -/
theorem counit_int_values :
    counit ℤ 1 = 0 ∧ counit ℤ ε = 1 ∧ counit ℤ (1 + ε + ε) = 2 := by
  simp

/-- Value. The products of Bar-Natan's table: `v₊ v₋ = v₋ v₊ = v₋`, `v₊ v₊ = v₊`, `v₋ v₋ = 0`. -/
theorem mul_table :
    (1 : R[ε]) * ε = ε ∧ (ε : R[ε]) * 1 = ε ∧ (1 : R[ε]) * 1 = 1 ∧ (ε : R[ε]) * ε = 0 :=
  ⟨one_mul _, mul_one _, one_mul _, DualNumber.eps_mul_eps⟩

/-- Property. The comultiplication is coassociative. -/
theorem comul_coassociative (a : R[ε]) :
    TensorProduct.assoc R R[ε] R[ε] R[ε] ((comul R).rTensor R[ε] (comul R a)) =
      (comul R).lTensor R[ε] (comul R a) :=
  LinearMap.congr_fun (comul_coassoc R) a

/-- Property. The comultiplication is cocommutative. -/
theorem comul_cocommutative (a : R[ε]) :
    TensorProduct.comm R R[ε] R[ε] (comul R a) = comul R a :=
  LinearMap.congr_fun (comm_comp_comul R) a

/-- Property. The trace is a counit on both sides: `(ε ⊗ 1) (Δ a) = 1 ⊗ a` and
`(1 ⊗ ε) (Δ a) = a ⊗ 1`. -/
theorem counit_comul (a : R[ε]) :
    (counit R).rTensor R[ε] (comul R a) = (1 : R) ⊗ₜ[R] a ∧
      (counit R).lTensor R[ε] (comul R a) = a ⊗ₜ[R] (1 : R) :=
  ⟨LinearMap.congr_fun (counit_rTensor_comul R) a, LinearMap.congr_fun (counit_lTensor_comul R) a⟩

/-- Property. With the product of the dual numbers, the coalgebra of `KhovanovB.comul` and
`KhovanovB.counit` satisfies the Frobenius law
`Δ ∘ m = (m ⊗ 1) ∘ (1 ⊗ Δ) = (1 ⊗ m) ∘ (Δ ⊗ 1)`: it is a Frobenius algebra in the sense of
`FrobeniusAlgebra`. -/
theorem frobeniusAlgebra : @FrobeniusAlgebra R R[ε] _ _ _ (coalgebra R) := by
  let _ := coalgebra R
  have hc : (Coalgebra.comul : R[ε] →ₗ[R] R[ε] ⊗[R] R[ε]) = comul R := rfl
  constructor
  · rw [hc]
    apply dualNumber_tensor_linearMap_ext <;> simp [TensorProduct.tmul_add, add_comm]
  · rw [hc]
    apply dualNumber_tensor_linearMap_ext <;> simp [TensorProduct.add_tmul, add_comm]

/-- Property. The trace of a product does not depend on the order of the factors, so the
Frobenius algebra is symmetric. -/
theorem isSymmetric : @FrobeniusAlgebra.IsSymmetric R R[ε] _ _ _ (coalgebra R) :=
  @FrobeniusAlgebra.IsSymmetric.mk R R[ε] _ _ _ (coalgebra R) (frobeniusAlgebra R)
    (fun a b => by rw [mul_comm])

/-- Value. The handle operator `m ∘ Δ` is multiplication by `2ε`. -/
theorem mul_comul (a : R[ε]) : LinearMap.mul' R R[ε] (comul R a) = 2 * ε * a := by
  have h : LinearMap.mul' R R[ε] ∘ₗ comul R = LinearMap.mulLeft R (2 * ε : R[ε]) := by
    apply dualNumber_linearMap_ext
    · simp [two_mul]
    · simp
  exact LinearMap.congr_fun h a

/-- Value. The trace form `(a, b) ↦ ε (a b)` has matrix `(0 1; 1 0)` in the basis `1, ε`. -/
theorem trace_form_table :
    counit R ((1 : R[ε]) * 1) = 0 ∧ counit R ((1 : R[ε]) * ε) = 1 ∧
      counit R ((ε : R[ε]) * 1) = 1 ∧ counit R ((ε : R[ε]) * ε) = 0 := by
  simp

/-- Property. The trace form is non-degenerate: an element whose products all have trace zero
is zero. -/
theorem trace_form_nondegenerate (a : R[ε]) (h : ∀ b : R[ε], counit R (a * b) = 0) : a = 0 := by
  have h1 := h 1
  have h2 := h ε
  simp only [counit_apply, mul_one, TrivSqZeroExt.snd_mul, DualNumber.fst_eps, DualNumber.snd_eps,
    smul_eq_mul, mul_one, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, mul_zero,
    add_zero] at h1 h2
  ext
  · simpa using h2
  · simpa using h1

/-- Property. The comultiplication is injective. -/
theorem comul_injective : Function.Injective (comul R) := by
  intro a b hab
  have h := congrArg ((counit R).rTensor R[ε]) hab
  rw [(counit_comul R a).1, (counit_comul R b).1] at h
  simpa using congrArg (TensorProduct.lid R R[ε]) h

/-- Non-example. Over a nontrivial ring the trace is not unital: it sends `1` to `0`, not to
`1`, so it is not the augmentation `a + b ε ↦ a`. -/
theorem counit_one_ne_one [Nontrivial R] : counit R 1 ≠ 1 := by
  simp

/-- Non-example. Over a nontrivial ring the comultiplication is not unital: `Δ 1 ≠ 1 ⊗ 1`,
so it is not a homomorphism of algebras. -/
theorem comul_one_ne_one_tmul_one [Nontrivial R] :
    comul R 1 ≠ (1 : R[ε]) ⊗ₜ[R] (1 : R[ε]) := by
  intro h
  have h2 := congrArg ((counit R).rTensor R[ε]) h
  rw [(counit_comul R 1).1] at h2
  have h3 := congrArg (TensorProduct.lid R R[ε]) h2
  simp at h3

/-- Value. The trace of a general element: `a + b ε ↦ b`. -/
theorem counit_inl_add_smul_eps (a b : R) :
    counit R (TrivSqZeroExt.inl a + b • (ε : R[ε])) = b := by
  simp [counit_apply]

/-- Property. The trace is determined by the comultiplication: a linear functional `f` with
`(f ⊗ 1) (Δ a) = 1 ⊗ a` for every `a` is the trace. -/
theorem counit_unique (f : R[ε] →ₗ[R] R)
    (hf : ∀ a : R[ε], f.rTensor R[ε] (comul R a) = (1 : R) ⊗ₜ[R] a) : f = counit R := by
  have h1 := congrArg (TensorProduct.lid R R[ε]) (hf 1)
  simp only [comul_one, map_add, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, one_smul] at h1
  have hfst := congrArg TrivSqZeroExt.fst h1
  have hsnd := congrArg TrivSqZeroExt.snd h1
  simp at hfst hsnd
  apply dualNumber_linearMap_ext
  · rw [counit_one, hsnd]
  · rw [counit_eps, hfst]

/-- Value. The closed surfaces: composing the handle operator `m ∘ Δ` `g` times between the unit
and the trace gives the value of the closed surface of genus `g`, which is `0` for the sphere,
`2` for the torus and `0` in every higher genus. -/
theorem counit_closed_surface (g : ℕ) :
    counit R (((LinearMap.mul' R R[ε] ∘ₗ comul R) ^ g) 1) = if g = 1 then 2 else 0 := by
  have key : ∀ n : ℕ, ((LinearMap.mul' R R[ε] ∘ₗ comul R) ^ n) 1 = (2 * ε : R[ε]) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih, LinearMap.comp_apply, mul_comul, pow_succ']
  rw [key]
  rcases g with _ | _ | g
  · simp
  · rw [zero_add, pow_one, two_mul, map_add, counit_eps, if_pos rfl, one_add_one_eq_two]
  · have h0 : (2 * ε : R[ε]) ^ (g + 1 + 1) = 0 := by
      rw [pow_succ, pow_succ, mul_assoc, mul_mul_mul_comm, DualNumber.eps_mul_eps, mul_zero,
        mul_zero]
    rw [h0, map_zero]
    simp

/-- The coproduct of `A` in the cube of modules of a diagram is this comultiplication: the two
maps agree on all elements. -/
theorem comul_eq_cube_comul : comul R = Khovanov.comul R := rfl

/-- The counit of `A` in the cube of modules of a diagram is this trace. -/
theorem counit_eq_cube_counit : counit R = Khovanov.counit R := rfl

end FrobeniusSanity

end KhovanovB
