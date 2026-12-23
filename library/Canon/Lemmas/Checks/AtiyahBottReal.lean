/-
The sum in the Atiyah–Bott pairing is a real number.
-/
import Canon.QuantumRep.SUn.Moduli

/-!
# The Atiyah–Bott pairing of cocycles is real

`QuantumRep.SUn.atiyahBottPairing` takes the real part of a sum of traces of products of
skew-Hermitian matrices.  Such traces are real, so the real part loses nothing: the pairing is the
value of the cup product itself.
-/

namespace Checks.AtiyahBottReal

open QuantumRep.SUn FlatConnection
open scoped Real

/-- The trace of a product of two skew-Hermitian matrices is real. -/
theorem ofReal_re_trace_mul {n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℂ} (hX : star X = -X)
    (hY : star Y = -Y) : ((X * Y).trace.re : ℂ) = (X * Y).trace := by
  refine Complex.conj_eq_iff_re.1 ?_
  calc (starRingEnd ℂ) (X * Y).trace = (star (X * Y)).trace := (Matrix.trace_conjTranspose _).symm
    _ = (X * Y).trace := by rw [star_mul, hX, hY, neg_mul_neg, Matrix.trace_mul_comm]

/-- The pairing is the value of the cup product of the two cocycles on the fundamental class, with
no part discarded. -/
theorem ofReal_atiyahBottPairing {g n : ℕ} {d : ZMod n} {ρ : IrreducibleRep g n d}
    (c c' : ρ.tangentCocycles) :
    (atiyahBottPairing c c' : ℂ) = 1 / (16 * π ^ 2) *
      ∑ l ∈ Finset.range (surfaceWord g).length,
        Matrix.trace (c.1 (FreeGroup.mk ((surfaceWord g).take l)) *
            c'.1 (FreeGroup.mk ((surfaceWord g).take (l + 1))) -
          c'.1 (FreeGroup.mk ((surfaceWord g).take l)) *
            c.1 (FreeGroup.mk ((surfaceWord g).take (l + 1)))) := by
  rw [atiyahBottPairing, Complex.re_sum]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.trace_sub, Complex.sub_re, Complex.ofReal_sub,
    ofReal_re_trace_mul (c.2.1 _).1 (c'.2.1 _).1, ofReal_re_trace_mul (c'.2.1 _).1 (c.2.1 _).1]

end Checks.AtiyahBottReal
