/-
Weyl modules of a datum of finite type are finite over the ground ring.
-/
import Canon.Lemmas.Tilting.Ribbon.WeylIntegralForm
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Weyl modules are finite

For a Cartan datum of finite type the lattice of a Weyl module with dominant highest weight is
finitely generated over the integral Laurent polynomials, so each of its base changes is finitely
generated (`Export.finite_weylModule`).
-/

noncomputable section

open QuantumGroup Tilting

namespace Export

variable {I : Type*} {C : CartanDatum I}

/-- The Weyl module of a highest weight with nonnegative coordinates is a finite module over
every commutative ring, at every unit. -/
theorem finite_weylModule [Fintype I] (hC : C.IsFiniteType) (B : Type*) [CommRing B] (ζ : Bˣ)
    {x : I → ℤ} (hx : ∀ i, 0 ≤ x i) : Module.Finite B (Tilting.WeylModule C B ζ x) := by
  obtain ⟨n, rfl⟩ : ∃ n : I → ℕ, (fun i => (n i : ℤ)) = x :=
    ⟨fun i => (x i).toNat, funext fun i => Int.toNat_of_nonneg (hx i)⟩
  have := Tilting.WeylModule.IntegralForm.finite C n hC
  let _ := specializationAlgebra B ζ
  exact inferInstanceAs (Module.Finite B
    (TensorProduct (laurentSubalgebra ℤ ℚ) B
      (Tilting.WeylModule.IntegralForm C fun i => (n i : ℤ))))

end Export
