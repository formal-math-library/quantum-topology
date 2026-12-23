import Canon.DerivedGeometry.CoordinateSystem
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Change
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.RingTheory.Etale.Kaehler

/-!
# Coordinates along formally etale maps

Coordinates pass along formally etale maps, and a basis of commuting operators in the span of a
differential frame is a frame again.

## Main definitions

* `DerivedGeometry.CoordinateSystem.ofFormallyEtale`: coordinates along a formally etale map.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry

namespace DerivedGeometry.CoordinateSystem

variable {k A ι : Type*} [CommRing k] [CommRing A] [Algebra k A] (c : CoordinateSystem k A ι)

/-- Coordinates of an algebra give coordinates of each formally etale algebra over it. -/
def ofFormallyEtale (B : Type*) [CommRing B] [Algebra A B] [Algebra k B] [IsScalarTower k A B]
    [Algebra.FormallyEtale A B] : CoordinateSystem k B ι where
  coord i := algebraMap A B (c.coord i)
  basis := (c.basis.baseChange B).map (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k A B)
  basis_apply i := by
    simp [c.basis_apply]

end DerivedGeometry.CoordinateSystem

namespace ClassicalLanglands

/-- Elements with unique combinations as a basis. -/
theorem exists_basis_of_bijective {A V : Type*} [CommRing A] [AddCommGroup V] [Module A V] {n : ℕ}
    (Q : Fin n → V) (hQ : Function.Bijective fun a : Fin n → A => ∑ i, a i • Q i) :
    ∃ b : Module.Basis (Fin n) A V, ∀ i, b i = Q i := by
  refine ⟨.ofEquivFun (LinearEquiv.ofBijective (Fintype.linearCombination A Q) hQ).symm,
    fun i => ?_⟩
  rw [Module.Basis.coe_ofEquivFun, LinearEquiv.symm_symm]
  exact (Fintype.linearCombination_apply_single (R := A) Q i 1).trans (one_smul _ _)

/-- A basis of commuting operators in the span of a differential frame is a frame. -/
theorem exists_frame_of_basis {A D V : Type*} [CommRing A] [Ring D] [AddCommGroup V] [Module A V]
    {n : ℕ} (Φ : DifferentialFrame A D n) (ι : V →+ D) (hι : ∀ r v, ι (r • v) = Φ.coeff r * ι v)
    (e b : Module.Basis (Fin n) A V) (he : ∀ j, ι (e j) = Φ.op j)
    (hb : ∀ i j, Commute (ι (b i)) (ι (b j))) :
    ∃ Ψ : DifferentialFrame A D n, Ψ.coeff = Φ.coeff ∧ ∀ i, Ψ.op i = ι (b i) := by
  have hop i : Φ.changeOp (e.toMatrix b).transpose i = ι (b i) := by
    rw [← e.sum_repr (b i), map_sum]
    exact Finset.sum_congr rfl fun j _ => (congrArg _ (he j).symm).trans (hι _ _).symm
  exact ⟨Φ.change _ (fun i j => by rw [hop, hop]; exact hb i j) ((Matrix.isUnit_transpose _).2
    (IsUnit.of_mul_eq_one _ (e.toMatrix_mul_toMatrix_flip b))), rfl, hop⟩

end ClassicalLanglands

end
