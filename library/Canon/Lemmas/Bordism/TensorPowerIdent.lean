/-
The space of `n` circles as the `n`-fold tensor power of the space of the circle.
-/
import Canon.Bordism.LoopSurface
import Canon.Lemmas.Bordism.PureTensor
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.LinearAlgebra.TensorPower.Basic

/-!
# The space of `n` circles as a tensor power

Let `T` be a unitary topological quantum field theory in two dimensions and `H = T.H circle` the
space of the standard circle.  The isomorphisms `tensor` and `unit` of the theory identify the
space of the disjoint union `(S¹)^{⊗n}` of `n` standard circles with the `n`-fold tensor power
`H^{⊗n}`.

## Main definitions

* `TensorPower.succEquiv R M n`: the identification `M^{⊗(n + 1)} ≃ M ⊗ M^{⊗n}` that carries
  `x₀ ⊗ x₁ ⊗ ⋯ ⊗ xₙ` to `x₀ ⊗ (x₁ ⊗ ⋯ ⊗ xₙ)`.
* `BordismB.UnitarySurfaceTheory.tensorPowerEquiv T n`: the identification of `H^{⊗n}` with the
  space of `n` standard circles; it carries `x₁ ⊗ ⋯ ⊗ xₙ` to the pure tensor
  `T.pureTensor x` (`tensorPowerEquiv_tprod`).
-/

open scoped TensorProduct

noncomputable section

namespace TensorPower

variable (R : Type*) (M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- The multilinear map `(x₁, …, xₙ) ↦ h ⊗ (x₁ ⊗ ⋯ ⊗ xₙ)`, linear in `h`. -/
def tmulTprod (n : ℕ) : M →ₗ[R] MultilinearMap R (fun _ : Fin n => M) (M ⊗[R] (⨂[R]^n M)) where
  toFun h := (TensorProduct.mk R M (⨂[R]^n M) h).compMultilinearMap (PiTensorProduct.tprod R)
  map_add' h h' := by
    ext x
    simp
  map_smul' r h := by
    ext x
    simp

/-- The `(n + 1)`-fold tensor power of `M` is the tensor product of `M` with its `n`-fold tensor
power: `x₀ ⊗ x₁ ⊗ ⋯ ⊗ xₙ` goes to `x₀ ⊗ (x₁ ⊗ ⋯ ⊗ xₙ)`. -/
def succEquiv (n : ℕ) : (⨂[R]^(n + 1) M) ≃ₗ[R] M ⊗[R] (⨂[R]^n M) :=
  LinearEquiv.ofLinearMap
    (PiTensorProduct.lift (LinearMap.uncurryLeft (tmulTprod R M n)))
    (TensorProduct.lift ((PiTensorProduct.lift
        (R := R) (s := fun _ : Fin n => M) (E := ⨂[R]^(n + 1) M)).toLinearMap ∘ₗ
      (PiTensorProduct.tprod R (s := fun _ : Fin (n + 1) => M)).curryLeft))
    (by
      refine TensorProduct.ext (LinearMap.ext fun h => PiTensorProduct.ext
        (MultilinearMap.ext fun y => ?_))
      simp [tmulTprod])
    (by
      refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
      simp [tmulTprod])

variable {R M}

/-- The identification of the `(n + 1)`-fold tensor power with `M ⊗ M^{⊗n}` on pure tensors. -/
theorem succEquiv_tprod {n : ℕ} (x : Fin (n + 1) → M) :
    succEquiv R M n (PiTensorProduct.tprod R x) =
      x 0 ⊗ₜ[R] PiTensorProduct.tprod R (Fin.tail x) := by
  simp [succEquiv, tmulTprod]

end TensorPower

namespace BordismB

open ClosedOrientedManifold

namespace UnitarySurfaceTheory

variable (T : UnitarySurfaceTheory)

/-- The space of `n` standard circles is the `n`-fold tensor power of the space `H` of the
circle: the identification `H^{⊗n} ≃ T.H ((S¹)^{⊗n})` that carries `x₁ ⊗ ⋯ ⊗ xₙ` to the pure
tensor `T.pureTensor x`, built from the isomorphisms `tensor` and `unit` of the theory. -/
def tensorPowerEquiv : (n : ℕ) → (⨂[ℂ]^n (T.H circle)) ≃ₗ[ℂ] T.H (BraidRep.tensorPow circle n)
  | 0 => (PiTensorProduct.isEmptyEquiv (Fin 0)).trans T.unit.symm.toLinearEquiv
  | n + 1 => (TensorPower.succEquiv ℂ (T.H circle) n).trans
      ((TensorProduct.congr (LinearEquiv.refl ℂ (T.H circle)) (tensorPowerEquiv n)).trans
        (T.tensor circle (BraidRep.tensorPow circle n)))

/-- The identification of the tensor power with the space of `n` circles carries
`x₁ ⊗ ⋯ ⊗ xₙ` to the pure tensor of `x₁, …, xₙ`. -/
theorem tensorPowerEquiv_tprod : ∀ {n : ℕ} (x : Fin n → T.H circle),
    T.tensorPowerEquiv n (PiTensorProduct.tprod ℂ x) = T.pureTensor x
  | 0, x => by
    change T.unit.symm (PiTensorProduct.isEmptyEquiv (Fin 0) (PiTensorProduct.tprod ℂ x)) =
      T.unit.symm 1
    rw [PiTensorProduct.isEmptyEquiv_apply_tprod]
  | n + 1, x => by
    change T.tensor circle (BraidRep.tensorPow circle n)
      (TensorProduct.congr (LinearEquiv.refl ℂ (T.H circle)) (T.tensorPowerEquiv n)
        (TensorPower.succEquiv ℂ (T.H circle) n (PiTensorProduct.tprod ℂ x))) =
      T.tensor circle (BraidRep.tensorPow circle n) (x 0 ⊗ₜ[ℂ] T.pureTensor (Fin.tail x))
    rw [TensorPower.succEquiv_tprod, TensorProduct.congr_tmul,
      tensorPowerEquiv_tprod (Fin.tail x), LinearEquiv.refl_apply]

end UnitarySurfaceTheory

end BordismB
