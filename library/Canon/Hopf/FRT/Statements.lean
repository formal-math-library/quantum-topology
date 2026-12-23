/-
Statements on the FRT bialgebra of an endomorphism of V ⊗ V.
-/
import Canon.Hopf.FRT.Algebra
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The FRT bialgebra of an arbitrary endomorphism: statement

For a finite-dimensional space with a basis and any endomorphism of its tensor square, the FRT
algebra of the matrix in the product basis has a unique comultiplication and counit with the
comatrix values on the generators, and they make it a bialgebra.
-/

open scoped TensorProduct

universe u

namespace FRTBialgebra

variable {k : Type u} [Field k] {n : ℕ} {V : Type u} [AddCommGroup V] [Module k V]

/-- Let `R` be any endomorphism of `V ⊗ V`, with matrix `M` in the product of a basis of `V` with
itself. There are unique algebra homomorphisms `Δ` and `ε` on `FRTBialgebra M` with
`Δ (t i j) = ∑ l, t i l ⊗ t l j` and `ε (t i j) = δ i j`, and they form a coalgebra
structure, so that with the product they make the algebra a bialgebra.

First proved or stated (we believe): Faddeev, Reshetikhin, Takhtajan (1989), Quantization of Lie groups and Lie algebras.
See more: douglas-quantum-traces-sl p.48
Catalogue: qt-thm-w-frt-bialgebra-of-an-arbitrary-r-matrix -/
theorem existsUnique_comul_counit (b : Module.Basis (Fin n) k V)
    (R : Module.End k (V ⊗[k] V)) :
    let M : Matrix (Fin n × Fin n) (Fin n × Fin n) k :=
      LinearMap.toMatrix (b.tensorProduct b) (b.tensorProduct b) R
    let HasComulValues := fun Δ : FRTBialgebra M →ₐ[k] FRTBialgebra M ⊗[k] FRTBialgebra M =>
      ∀ i j, Δ (gen M i j) = ∑ l, gen M i l ⊗ₜ[k] gen M l j
    let HasCounitValues := fun ε : FRTBialgebra M →ₐ[k] k =>
      ∀ i j, ε (gen M i j) = if i = j then 1 else 0
    (∃! Δ, HasComulValues Δ) ∧ (∃! ε, HasCounitValues ε) ∧
      ∀ Δ ε, HasComulValues Δ → HasCounitValues ε →
        ∃ C : Coalgebra k (FRTBialgebra M),
          C.comul = Δ.toLinearMap ∧ C.counit = ε.toLinearMap := by
  sorry

end FRTBialgebra
