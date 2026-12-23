/-
Quantum integers in the variable of the bracket.
-/
import Canon.Other.Proofs.Lemmas.KnotPolynomial.AdequateColoredJones
import Canon.Other.Proofs.Lemmas.QuantumGroup.QBinomial
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket.Value

/-!
# Quantum integers in the variable of the bracket

* `QuantumInvariant.evalAt_bracketQInt`: their values at a unit are quantum integers at its square.
-/

open scoped LaurentPolynomial
open Canon.Skein.SpaceBracket

namespace QuantumInvariant

/-- The quantum integer in the bracket variable at `A = s`. -/
theorem evalAt_bracketQInt {k : Type*} [CommRing k] (s : kˣ) (i : ℕ) :
    evalAt s (Canon.bracketQInt (i : ℤ)) = Canon.qNat (s ^ 2) i := by
  rw [Canon.bracketQInt, Canon.qInt_natCast, Canon.qNat, Canon.qNat, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : Units.map (evalAt s : ℤ[T;T⁻¹] →* k) (LaurentPolynomial.isUnit_T (R := ℤ) 2).unit =
      s ^ 2 := Units.ext (by
      rw [Units.coe_map, MonoidHom.coe_coe, IsUnit.unit_spec, evalAt, LaurentPolynomial.eval₂_T]
      rfl)
  rw [← h, ← map_zpow]
  rfl

end QuantumInvariant
