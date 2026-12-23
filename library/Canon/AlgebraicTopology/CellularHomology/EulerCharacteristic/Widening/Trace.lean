import Canon.AlgebraicTopology.CellularHomology.EulerCharacteristic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic

namespace EulerCharacteristic.Widening.Trace

/-- An abelian group of rank `ℵ₀` has every endomorphism of trace `0`: `A / Torsion(A)` has the
same rank, so it has no finite basis, and `LinearMap.trace` is `0` there.
See more: Friedl, Algebraic Topology I–VI, §65.1, definition before Lemma 65.5.

Catalogue: ht-def-trace-of-an-endomorphism. -/
theorem trace_eq_zero_of_rank_eq_aleph0 {A : Type*} [AddCommGroup A]
    (hA : Module.rank ℤ A = Cardinal.aleph0) (φ : A →+ A) : φ.trace = 0 := by
  have hle : (AddCommGroup.torsion A).toIntSubmodule ≤ Submodule.torsion ℤ A := fun x hx ↦ by
    rw [← Submodule.mem_toAddSubgroup, Submodule.torsion_int]
    exact hx
  have hq : Module.rank ℤ (A ⧸ (AddCommGroup.torsion A).toIntSubmodule) = Cardinal.aleph0 := by
    rw [rank_quotient_eq_of_le_torsion hle, hA]
  unfold AddMonoidHom.trace
  rw [LinearMap.trace, dif_neg]
  · rfl
  · rintro ⟨s, ⟨b⟩⟩
    have := Module.Finite.of_basis b
    exact (Module.rank_lt_aleph0 ℤ _).ne hq

/-- `rank ℤ^(ℕ) = ℵ₀`.
See more: Friedl, Algebraic Topology I–VI, §65.1, definition before Lemma 65.5.

Catalogue: ht-def-trace-of-an-endomorphism. -/
theorem rank_finsupp_nat : Module.rank ℤ (ℕ →₀ ℤ) = Cardinal.aleph0 := by
  rw [rank_finsupp_self', Cardinal.mk_nat]

/-- The usual hypothesis fails at `ℤ^(ℕ)`: it is not a finitely generated abelian group.
See more: Friedl, Algebraic Topology I–VI, §65.1, definition before Lemma 65.5.
Catalogue: ht-def-trace-of-an-endomorphism. -/
theorem not_finite_finsupp_nat : ¬ Module.Finite ℤ (ℕ →₀ ℤ) := fun _ ↦
  (Module.rank_lt_aleph0 ℤ _).ne rank_finsupp_nat

/-- The declaration at the excluded instance: the identity of `ℤ^(ℕ)` has trace `0`. The value is
a junk value: the usual `Σ aᵢᵢ` over the basis would be a sum of infinitely many `1`s. The rank
of `ℤ^(ℕ)` is `ℵ₀` (`rank_finsupp_nat`), so `0` is not the rank either.
See more: Friedl, Algebraic Topology I–VI, §65.1, definition before Lemma 65.5.
Catalogue: ht-def-trace-of-an-endomorphism. -/
theorem trace_id_finsupp_nat : (AddMonoidHom.id (ℕ →₀ ℤ)).trace = 0 :=
  trace_eq_zero_of_rank_eq_aleph0 rank_finsupp_nat _

/-- The declaration takes the value `0` at the identity of `ℤ^(ℕ)`, and
the usual hypothesis (`A` finitely generated) fails there.
See more: Friedl, Algebraic Topology I–VI, §65.1, definition before Lemma 65.5.
Catalogue: ht-def-trace-of-an-endomorphism. -/
theorem widening_finsupp_nat :
    (AddMonoidHom.id (ℕ →₀ ℤ)).trace = 0 ∧ ¬ Module.Finite ℤ (ℕ →₀ ℤ) :=
  ⟨trace_id_finsupp_nat, not_finite_finsupp_nat⟩

end EulerCharacteristic.Widening.Trace
