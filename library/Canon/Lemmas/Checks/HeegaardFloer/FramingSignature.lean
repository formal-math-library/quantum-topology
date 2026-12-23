/-
Framed unknots whose framing is not the signature of the trace.
-/
import Canon.Lemmas.FurtherTheory.TwoHandle.FramedUnknot

/-!
# The framing of an unknot is not the signature

The trace of the surgery on an unknot with the framing `m` has the intersection form `(m)`.  Its
signature is the sign of `m`, so it is the framing itself only for `m = -1`, `0` and `1`.

## Main result

* `Checks.FramingSignature.not_isTripleSignature`
-/

open FloerAnalysis FloerAnalysis.FramedUnknot

namespace Checks.FramingSignature

/-- **The determinant of the form is not the signature**: an unknot with a framing `m` other than
`-1`, `0` and `1` has a trace the signature of which is not `m`. -/
theorem not_isTripleSignature {m : ℤ} (hm : 1 < |m|) :
    ¬ IsTripleSignature curveA curveB (curveC m) point m := fun h => by
  have h0 : m ≠ 0 := fun h0 => by simp [h0] at hm
  rw [(isTripleSignature_iff m m).1 h, Int.abs_sign_of_ne_zero h0] at hm
  exact hm.false

end Checks.FramingSignature
