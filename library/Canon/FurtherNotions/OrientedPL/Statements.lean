/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherNotions.OrientedPL

/-!
# Stellar moves and piecewise linear homeomorphisms

Alexander's theorem for oriented singular 3-manifolds: the combinatorial relation between two of
them is the existence of an orientation-preserving piecewise linear homeomorphism.
-/

universe u v

namespace ComparisonTheorems.OrientedPL

/-- **Alexander's theorem with orientations.**  Let `K` and `L` be finite singular 3-manifolds with
the orientations `P` and `Q`.  A finite chain of stellar subdivisions, their inverses and renamings
of the vertices, which carries the orientations along, leads from `(K, P)` to `(L, Q)` exactly when
some piecewise linear homeomorphism from `|K|` to `|L|` preserves the orientations.

Catalogue: qt-thm-w-std-bridge-1-44-is-plinvariant-invariant
First proved or stated (we believe): Alexander (1930), The combinatorial theory of complexes. -/
theorem isOrientedStellarEquivalent_iff_exists_isPLHomeomorphism {V : Type u} {W : Type v}
    [DecidableEq V] [DecidableEq W]
    {K : PreAbstractSimplicialComplex V} {P : Set (Fin 4 → V)}
    {L : PreAbstractSimplicialComplex W} {Q : Set (Fin 4 → W)}
    (hK : K.IsSingularManifold) (hP : K.IsOrientation P)
    (hL : L.IsSingularManifold) (hQ : L.IsOrientation Q) :
    IsOrientedStellarEquivalent K P L Q ↔
      ∃ h : K.realization.space → L.realization.space,
        IsPLHomeomorphism h ∧ PreservesOrientation h P Q :=
  sorry

end ComparisonTheorems.OrientedPL
