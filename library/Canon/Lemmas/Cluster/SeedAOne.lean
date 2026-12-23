import Canon.Lemmas.Cluster.SquareSeed
import Mathlib.Tactic.FinCases

/-!
# The standard quantum seed of type `A₁`

Over a commutative domain `k` with a unit `v`, the exchange matrix of type `A₁` with one frozen
index and the standard symplectic matrix form a compatible pair, and so a quantum seed in the
skew field of fractions of the quantum torus of that matrix (`Cluster.TorusModel.seed`).

## Main definitions and results

* `Cluster.TorusModel.seedA₁ v`: the standard quantum seed of type `A₁` with one frozen index.
* `Cluster.TorusModel.monomial_single_mul_A₁`: the product of its two variables.
* `Cluster.TorusModel.smul_monomial_injective`: a monomial has no torsion over `k`.
-/

namespace Cluster

namespace TorusModel

open Matrix Skein

variable {k : Type*} [CommRing k] [IsDomain k]

/-- The standard quantum seed of type `A₁` with one frozen index: the indices are `0`
(exchangeable) and `1` (frozen), the exchange matrix is the column `(0, 1)` and the
compatibility matrix is the standard symplectic matrix. -/
noncomputable def seedA₁ (v : kˣ) :
    QuantumSeed v (QuantumTorus.FractionField k v (form !![0, 1; -1, 0])) ({0} : Finset (Fin 2)) :=
  seed v (Matrix.of fun i _ => ![0, 1] i) !![0, 1; -1, 0] (by decide)
    (fun i j => by fin_cases i <;> fin_cases j <;> rfl)
    ⟨fun _ => 1, fun _ => Int.one_pos, by decide⟩

/-- The exchange matrix of the standard seed of type `A₁`. -/
theorem seedA₁_B (v : kˣ) : (seedA₁ v).B = Matrix.of fun i _ => ![0, 1] i :=
  rfl

/-- The compatibility matrix of the standard seed of type `A₁`. -/
theorem seedA₁_Λ (v : kˣ) : (seedA₁ v).Λ = !![0, 1; -1, 0] :=
  rfl

/-- The toric frame of the standard seed of type `A₁`. -/
theorem seedA₁_M (v : kˣ) : (seedA₁ v).M = monomial v !![0, 1; -1, 0] :=
  rfl

/-- In the standard seed of type `A₁` the product of the two variables is `v` times the
monomial of the sum of the two basis vectors. -/
theorem monomial_single_mul_A₁ (v : kˣ) :
    monomial v !![0, 1; -1, 0] (Pi.single 0 1) * monomial v !![0, 1; -1, 0] (Pi.single 1 1) =
      v • monomial v !![0, 1; -1, 0] (Pi.single 0 1 + Pi.single 1 1) := by
  rw [monomial_mul]
  simp

/-- A monomial is a torsion-free vector: two scalars with the same multiple of a monomial are
equal. -/
theorem smul_monomial_injective {ι : Type*} [Fintype ι] (v : kˣ) (Λ : Matrix ι ι ℤ)
    (α : ι → ℤ) : Function.Injective fun c : k => c • monomial v Λ α :=
  (linearIndependent_monomial v Λ).smul_left_injective α

end TorusModel

end Cluster
