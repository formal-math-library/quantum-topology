/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Bordism.Reverse
import Canon.Lemmas.Bordism.TwoDim

/-!
# The disc and the pair of pants with their ends exchanged

`BordismB.cap` and `BordismB.copants` are the reverses of the chosen disc and of the chosen pair of
pants.  Every other disc and every other pair of pants gives equivalent bordisms.

## Main results

* `BordismB.IsStandardDisc.reverse_equiv_cap`, `BordismB.IsStandardPants.reverse_equiv_copants`.
-/

namespace BordismB

/-- **`BordismB.cap` does not depend on the disc**: the reverse of every bordism with the standard
disc model is equivalent to it. -/
theorem IsStandardDisc.reverse_equiv_cap {W : BordismB (ClosedOrientedManifold.empty 1) circle}
    {ι : W.carrier → ℂ} (h : IsStandardDisc W ι) : W.reverse.Equiv cap :=
  h.equiv_disc.reverse

/-- **`BordismB.copants` does not depend on the pair of pants**: the reverse of every bordism with
the standard pair of pants model is equivalent to it. -/
theorem IsStandardPants.reverse_equiv_copants {W : BordismB (circle.sum circle) circle}
    {ι : W.carrier → ℂ} (h : IsStandardPants W ι) : W.reverse.Equiv copants :=
  h.equiv_pants.reverse

end BordismB
