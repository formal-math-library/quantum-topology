/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ConformalNet.Dual.CircleIndex
import Canon.Lemmas.VonNeumann.StandardForm.Existence

/-!
# The μ-index on the vacuum sector of a circle

Every conformal net has a vacuum sector on the circle. Cut the circle into four arcs anywhere: the
minimal index of the algebra of two opposite arcs in the commutant of the algebra of the other two
is the μ-index.

## Main results

* `ConformalNet.Net.IsConformal.minimalIndex_eq_muIndex`
-/

open VonNeumannAlgebra

namespace ConformalNet.Net

variable {A : Net}

/-- **The μ-index is the index of four arcs on the vacuum sector.** A conformal net has a vacuum
sector on the circle, and every vacuum sector and any four arcs give the μ-index. -/
theorem IsConformal.minimalIndex_eq_muIndex (hA : A.IsConformal) :
    (∃ C : CircleRep A, C.IsVacuum) ∧ ∀ C : CircleRep A, C.IsVacuum →
      ∀ {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d) (hda : d < a + 4),
        minimalIndex
          (C.twoArcs ⟨a, b, hab⟩ ⟨c, d, hcd⟩ (by linarith) (by linarith))
          (C.twoArcs ⟨b, c, hbc⟩ ⟨d, a + 4, hda⟩ (by linarith) (by linarith)).commutant =
        A.muIndex := by
  have := hA.separable upperHalf
  obtain ⟨S⟩ := nonempty_standardForm (A.alg upperHalf).alg
  exact ⟨hA.exists_vacuum S, fun C hC a b c d hab hbc hcd hda =>
    hC.minimalIndex_fourArcs hA hab hbc hcd hda _ _ _ _⟩

end ConformalNet.Net
