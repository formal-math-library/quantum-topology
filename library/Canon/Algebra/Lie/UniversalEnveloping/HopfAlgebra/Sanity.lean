import Canon.Algebra.Lie.UniversalEnveloping.HopfAlgebra
import Canon.RingTheory.HopfAlgebra.Drinfeld.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.Coalgebra.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
# Tests for the universal enveloping Hopf algebra

* the structure maps on generators and on products of two generators;
* the comultiplication is the only algebra map with `Δ x = x ⊗ 1 + 1 ⊗ x`, and it is
  cocommutative;
* in `U(ℚ)` (abelian) the square of a generator is not primitive;
* in `U(gl₂(ℚ))` the antipode does not preserve products;
* the structure agrees with the one built in `Canon.RingTheory.HopfAlgebra.Drinfeld.Basic`.
-/

namespace UniversalEnvelopingAlgebra.HopfAlgebraSanity

open TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

section Maps

variable {R A : Type*} [CommSemiring R] [Semiring A]

/-- The comultiplication of the Hopf algebra structure `H`, with `H` written out. -/
abbrev comulOf (H : HopfAlgebra R A) : A →ₗ[R] A ⊗[R] A :=
  H.comul

/-- The counit of the Hopf algebra structure `H`, with `H` written out. -/
abbrev counitOf (H : HopfAlgebra R A) : A →ₗ[R] R :=
  H.counit

/-- The antipode of the Hopf algebra structure `H`, with `H` written out. -/
abbrev antipodeOf (H : HopfAlgebra R A) : A →ₗ[R] A :=
  H.antipode

end Maps

section General

variable (R : Type*) [CommRing R] (L : Type*) [LieRing L] [LieAlgebra R L]

/-- Generators are primitive: `Δ x = x ⊗ 1 + 1 ⊗ x`. -/
theorem comul_ι (x : L) :
    comulOf (hopfAlgebra R L) (ι R x) = ι R x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] ι R x :=
  hopfAlgebra.comul_ι R L x

/-- The counit vanishes on generators. -/
theorem counit_ι (x : L) : counitOf (hopfAlgebra R L) (ι R x) = 0 :=
  hopfAlgebra.counit_ι R L x

/-- The antipode is `-1` on generators. -/
theorem antipode_ι (x : L) : antipodeOf (hopfAlgebra R L) (ι R x) = -ι R x :=
  hopfAlgebra.antipode_ι R L x

/-- The comultiplication is fixed by its values on `L`: an algebra map `Δ'` with
`Δ' x = x ⊗ 1 + 1 ⊗ x` for all `x` in `L` is the comultiplication. -/
theorem comul_unique
    (Δ' : UniversalEnvelopingAlgebra R L →ₐ[R]
      UniversalEnvelopingAlgebra R L ⊗[R] UniversalEnvelopingAlgebra R L)
    (h : ∀ x : L, Δ' (ι R x) = ι R x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] ι R x)
    (a : UniversalEnvelopingAlgebra R L) : Δ' a = comulOf (hopfAlgebra R L) a := by
  have h' : Δ' = hopfAlgebra.comul R L :=
    hopfAlgebra.algHom_ext R L fun x => (h x).trans (hopfAlgebra.comul_ι R L x).symm
  rw [h']
  rfl

/-- The comultiplication of a product of two generators. -/
theorem comul_ι_mul_ι (x y : L) :
    hopfAlgebra.comul R L (ι R x * ι R y) =
      (ι R x * ι R y) ⊗ₜ[R] 1 + ι R x ⊗ₜ[R] ι R y + ι R y ⊗ₜ[R] ι R x +
        1 ⊗ₜ[R] (ι R x * ι R y) := by
  rw [map_mul, hopfAlgebra.comul_ι, hopfAlgebra.comul_ι]
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  abel

/-- The counit of a product of two generators vanishes. -/
theorem counit_ι_mul_ι (x y : L) : hopfAlgebra.counit R L (ι R x * ι R y) = 0 := by
  rw [map_mul, hopfAlgebra.counit_ι, zero_mul]

/-- The antipode reverses a product of two generators: `S (x y) = y x`. -/
theorem antipode_ι_mul_ι (x y : L) :
    hopfAlgebra.antipode R L (ι R x * ι R y) = ι R y * ι R x := by
  rw [hopfAlgebra.antipode_mul, hopfAlgebra.antipode_ι, hopfAlgebra.antipode_ι, neg_mul_neg]

/-- Cocommutativity: the comultiplication followed by the flip of the two factors is the
comultiplication. -/
theorem comm_comul (a : UniversalEnvelopingAlgebra R L) :
    Algebra.TensorProduct.comm R (UniversalEnvelopingAlgebra R L) (UniversalEnvelopingAlgebra R L)
        (hopfAlgebra.comul R L a) = hopfAlgebra.comul R L a := by
  have h : (Algebra.TensorProduct.comm R (UniversalEnvelopingAlgebra R L)
      (UniversalEnvelopingAlgebra R L)).toAlgHom.comp (hopfAlgebra.comul R L) =
        hopfAlgebra.comul R L :=
    hopfAlgebra.algHom_ext R L fun x => by
      rw [AlgHom.comp_apply, hopfAlgebra.comul_ι]
      change Algebra.TensorProduct.comm R _ _ (ι R x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] ι R x) = _
      rw [map_add, Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.comm_tmul, add_comm]
  exact congrArg (fun f => f a) h

/-- The universal enveloping Hopf algebra is cocommutative in Mathlib's sense. -/
theorem isCocomm_hopfAlgebra :
    @Coalgebra.IsCocomm R (UniversalEnvelopingAlgebra R L) _ _ _ (hopfAlgebra R L).toCoalgebra :=
  @Coalgebra.IsCocomm.mk R (UniversalEnvelopingAlgebra R L) _ _ _ (hopfAlgebra R L).toCoalgebra
    (LinearMap.ext fun a => comm_comul R L a)

/-- The Hopf algebra structure is the one that `Canon.RingTheory.HopfAlgebra.Drinfeld.Basic`
puts on the enveloping algebra. -/
theorem hopfAlgebra_eq_instHopfAlgebra :
    hopfAlgebra R L = UniversalEnvelopingAlgebra.instHopfAlgebra R L :=
  rfl

end General

section Abelian

/-- In `U(ℚ)`, for the abelian Lie algebra `ℚ` and its generator `x = ι 1`, the element `x²` is
not primitive: `Δ (x²)` has the cross term `2 x ⊗ x`. -/
theorem comul_sq_ne :
    hopfAlgebra.comul ℚ ℚ (ι ℚ (1 : ℚ) * ι ℚ (1 : ℚ)) ≠
      (ι ℚ (1 : ℚ) * ι ℚ (1 : ℚ)) ⊗ₜ[ℚ] 1 + 1 ⊗ₜ[ℚ] (ι ℚ (1 : ℚ) * ι ℚ (1 : ℚ)) := by
  intro h
  rw [comul_ι_mul_ι] at h
  have h1 : lift ℚ (LieHom.id : ℚ →ₗ⁅ℚ⁆ ℚ) (ι ℚ (1 : ℚ)) = 1 := lift_ι_apply ℚ _ 1
  have h2 := congrArg (Algebra.TensorProduct.lift (lift ℚ (LieHom.id : ℚ →ₗ⁅ℚ⁆ ℚ))
    (lift ℚ (LieHom.id : ℚ →ₗ⁅ℚ⁆ ℚ)) fun _ _ => Commute.all _ _) h
  simp only [map_add, Algebra.TensorProduct.lift_tmul, map_mul, map_one, h1, mul_one] at h2
  norm_num at h2

end Abelian

section GeneralLinear

/-- In `U(gl₂(ℚ))` the antipode does not preserve products: for the matrix units `e = e₁₂` and
`f = e₂₁` one has `S (e f) = f e`, which differs from `S e * S f = e f`. -/
theorem antipode_mul_ne :
    hopfAlgebra.antipode ℚ (Matrix (Fin 2) (Fin 2) ℚ)
        (ι ℚ !![(0 : ℚ), 1; 0, 0] * ι ℚ !![(0 : ℚ), 0; 1, 0]) ≠
      hopfAlgebra.antipode ℚ (Matrix (Fin 2) (Fin 2) ℚ) (ι ℚ !![(0 : ℚ), 1; 0, 0]) *
        hopfAlgebra.antipode ℚ (Matrix (Fin 2) (Fin 2) ℚ) (ι ℚ !![(0 : ℚ), 0; 1, 0]) := by
  rw [antipode_ι_mul_ι, hopfAlgebra.antipode_ι, hopfAlgebra.antipode_ι, neg_mul_neg]
  intro h
  have h2 := congrArg (lift ℚ (LieHom.id : Matrix (Fin 2) (Fin 2) ℚ →ₗ⁅ℚ⁆ _)) h
  rw [map_mul, map_mul, lift_ι_apply, lift_ι_apply] at h2
  have h3 := congrFun (congrFun h2 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h3

end GeneralLinear

end UniversalEnvelopingAlgebra.HopfAlgebraSanity
