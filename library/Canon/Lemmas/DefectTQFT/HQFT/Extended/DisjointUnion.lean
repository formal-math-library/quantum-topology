/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ComplementaryLemmas.HQFT.DisjointSum
import Canon.Lemmas.DefectTQFT.HQFT.Extended.Surfaces

/-!
# Disjoint unions of extended X-surfaces

## Main results

* `DefectTQFT.ExtendedXSurface.exists_disjointUnion`: two extended X-surfaces have one disjoint
  union, up to isomorphisms that keep the two pieces.
-/

open ComplementaryLemmas ShortProofs.SurgeryHQFT

universe v

namespace DefectTQFT.ExtendedXSurface

variable {X : Type v} [TopologicalSpace X] {x : X}

/-- **The disjoint union of two extended X-surfaces** exists, and it is unique up to an isomorphism
that keeps the two pieces. -/
theorem exists_disjointUnion (M N : ExtendedXSurface X x) :
    ∃ (L : ExtendedXSurface X x) (D : M.DisjointUnion N L),
      ∀ (L' : ExtendedXSurface X x) (D' : M.DisjointUnion N L'), ∃ h : L.Iso L',
        (∀ m, h.toXHomeomorph.toDiffeomorph (D.toDisjointUnion.i m) = D'.toDisjointUnion.i m) ∧
        ∀ m, h.toXHomeomorph.toDiffeomorph (D.toDisjointUnion.j m) = D'.toDisjointUnion.j m :=
  ⟨_, unionData M N (DisjointSum.union M.toXManifold N.toXManifold), fun _ D' =>
    exists_iso_of_unions _ D' (isoRefl M) (isoRefl N)⟩

end DefectTQFT.ExtendedXSurface
