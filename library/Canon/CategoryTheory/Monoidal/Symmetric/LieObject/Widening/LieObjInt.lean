import Canon.CategoryTheory.Monoidal.Symmetric.LieObject
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Matrix.Notation

open CategoryTheory MonoidalCategory

namespace LieObjWidening

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The integer matrices `gl₂(ℤ)` with the commutator `XY - YX` as a Lie algebra object of
`ModuleCat ℤ`: the skew law and the Jacobi law of `LieObj`, with the cyclic permutation
`tensorCycle`, hold on pure tensors. -/
@[instance_reducible]
def glTwoInt : LieObj (ModuleCat.of ℤ (Matrix (Fin 2) (Fin 2) ℤ)) where
  bracket := ModuleCat.ofHom (TensorProduct.lift
    (LinearMap.mk₂ ℤ (fun x y : Matrix (Fin 2) (Fin 2) ℤ => ⁅x, y⁆) add_lie smul_lie lie_add
      lie_smul))
  skew := by
    rw [Preadditive.add_comp, Category.id_comp]
    refine ModuleCat.MonoidalCategory.tensor_ext fun (x y : Matrix (Fin 2) (Fin 2) ℤ) => ?_
    change ⁅x, y⁆ + ⁅y, x⁆ = 0
    rw [← lie_skew x y, neg_add_cancel]
  jacobi := by
    rw [Preadditive.add_comp, Preadditive.add_comp, Category.id_comp]
    refine ModuleCat.MonoidalCategory.tensor_ext₃' fun (x y z : Matrix (Fin 2) (Fin 2) ℤ) => ?_
    change ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆ = 0
    rw [← lie_skew ⁅x, y⁆ z, ← lie_skew ⁅y, z⁆ x, ← lie_skew ⁅z, x⁆ y]
    calc _ = -(⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆) := by abel
      _ = 0 := by rw [lie_jacobi, neg_zero]

/-- The bracket of `glTwoInt` is the commutator of integer matrices. -/
theorem glTwoInt_bracket (X Y : Matrix (Fin 2) (Fin 2) ℤ) :
    glTwoInt.bracket.hom (X ⊗ₜ[ℤ] Y) = X * Y - Y * X :=
  Ring.lie_def X Y

/-- The Lie algebra object `glTwoInt` is not abelian: `[E, F] = H ≠ 0`. -/
theorem glTwoInt_bracket_ne_zero :
    glTwoInt.bracket.hom (!![(0 : ℤ), 1; 0, 0] ⊗ₜ[ℤ] !![(0 : ℤ), 0; 1, 0]) ≠ 0 := by
  rw [glTwoInt_bracket]
  intro h
  have := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℤ => A 0 0) h
  change _ = (0 : ℤ) at this
  simp at this

/-- The source's standing assumption fails in abelian groups: in a tensor category over a field
every non-zero endomorphism of the unit object is invertible, while in `ModuleCat ℤ` the
endomorphism `2 · 𝟙` of the unit `ℤ` is non-zero and not an isomorphism. -/
theorem unit_endomorphism_not_invertible :
    ¬ ∀ f : 𝟙_ (ModuleCat.{0} ℤ) ⟶ 𝟙_ (ModuleCat.{0} ℤ), f ≠ 0 → IsIso f := by
  intro h
  have h2 : (2 : ℤ) • 𝟙 (𝟙_ (ModuleCat.{0} ℤ)) ≠ 0 := by
    intro e
    have := congrArg (fun f : 𝟙_ (ModuleCat.{0} ℤ) ⟶ 𝟙_ (ModuleCat.{0} ℤ) =>
      f.hom (1 : ℤ)) e
    simp at this
    change (2 : ℤ) = 0 at this
    omega
  have hi := h _ h2
  obtain ⟨a, ha⟩ := (ModuleCat.epi_iff_surjective ((2 : ℤ) • 𝟙 (𝟙_ (ModuleCat.{0} ℤ)))).1
    inferInstance (1 : ℤ)
  have hb : ∃ b : ℤ, 2 * b = 1 := ⟨a, ha⟩
  obtain ⟨b, hb⟩ := hb
  omega

end LieObjWidening
