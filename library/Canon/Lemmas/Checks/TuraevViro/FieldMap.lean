/-
The Turaev–Viro state sums under homomorphisms of fields.
-/
import Canon.TuraevViro.StateSum
import Canon.Lemmas.QuantumGroup.QNumber

/-!
# State sums and homomorphisms of fields

The coefficients and the state sums are given by one formula over every field.  So a homomorphism of
fields carries the state sum of a triangulation at `A` to the one at the image of `A`; in particular
conjugate roots of unity have conjugate state sums.

## Main results

* `Checks.TuraevViroMoves.map_turaevViro`
-/

namespace Checks.TuraevViroMoves

open QuantumGroup _root_.TuraevViro

variable {K L : Type*} [Field K] [Field L] (f : K →+* L) {M : Type*} [TopologicalSpace M]
  (T : GluedTetrahedra M)

/-- Homomorphisms of fields carry trihedral coefficients to trihedral coefficients. -/
theorem map_theta (A : Kˣ) (i j k : ℕ) :
    f (theta A i j k) = theta (Units.map (f : K →* L) A) i j k := by
  simp only [theta, map_div₀, map_mul, map_pow, map_neg, map_one, map_qFactorial]

/-- Homomorphisms of fields carry tetrahedral coefficients to tetrahedral coefficients. -/
theorem map_tet (A : Kˣ) (i j k l m n : ℕ) :
    f (tet A i j k l m n) = tet (Units.map (f : K →* L) A) i j k l m n := by
  simp only [tet, map_div₀, map_mul, map_pow, map_neg, map_one, map_sum, map_prod, map_qFactorial]

/-- Homomorphisms of fields carry the state sum at `A` to the one at the image of `A`. -/
theorem map_turaevViro (r : ℕ) (A : Kˣ) :
    f (T.turaevViro r A) = T.turaevViro r (Units.map (f : K →* L) A) := by
  have h : f (((A ^ 2 : Kˣ) : K) - ((A ^ 2)⁻¹ : Kˣ)) = ((Units.map (f : K →* L) A ^ 2 : Lˣ) : L) -
      ((Units.map (f : K →* L) A ^ 2)⁻¹ : Lˣ) := by
    rw [← map_pow, map_sub]
    rfl
  simp only [GluedTetrahedra.turaevViro, GluedTetrahedra.kauffmanLinsWeight, map_div₀, map_mul,
    map_pow, h, map_neg, map_one, map_sum, map_prod, map_qInt, map_theta, map_tet, map_natCast,
    map_ofNat]

end Checks.TuraevViroMoves
