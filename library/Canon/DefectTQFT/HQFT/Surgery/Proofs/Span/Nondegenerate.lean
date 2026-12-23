/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Span.Contraction

/-!
# Every elbow pairs without degeneracy

The pairing of an elbow of one fixed weight already separates vectors, so it vanishes only if the
space of the surface does.

## Main results

* `ShortProofs.SurgeryHQFT.eq_zero_of_capPair`: one weight separates.
* `ShortProofs.SurgeryHQFT.capPair_ne_zero`: the pairing of a nonzero space is not zero.
-/

open HQFT DefectTQFT

universe v w

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {E : ExtendedHQFT X x k}
  {N : ExtendedXSurface X x} {n : ℤ}

/-- A vector that the elbow of one weight pairs to zero with all vectors is zero. -/
theorem eq_zero_of_capPair {a : E.space N} (h : ∀ z, capPair E N n z a = 0) : a = 0 :=
  eq_zero_of_capPairing_weight N E n a fun z =>
    (E.unitIso (capW N n).base₁ (isEmpty_capW₁ N n)).map_eq_zero_iff.1 (h z)

/-- **The elbow pairing of a nonzero space is not zero**, whatever the weight. -/
theorem capPair_ne_zero (E : ExtendedHQFT X x k) (N : ExtendedXSurface X x) (n : ℤ)
    [Nontrivial (E.space N)] : capPair E N n ≠ 0 := fun h => by
  obtain ⟨a, ha⟩ := exists_ne (0 : E.space N)
  exact ha (eq_zero_of_capPair fun z => by rw [h]; rfl)

end ShortProofs.SurgeryHQFT

end
