/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Published3.Cluster.MutationClass

/-!
# Finite mutation type up to isomorphism

A mutation class can be counted with the names of the vertices or up to isomorphism of quivers.  For
finitely many vertices it is finite in one sense exactly when it is finite in the other.
-/

namespace Cluster

open Published3

variable {V : Type*} [DecidableEq V] [Finite V]

/-- A quiver with finitely many vertices is **mutation-finite** exactly when the quivers of its
mutation class are finitely many up to isomorphism. -/
theorem isMutationFinite_iff_finite_mutationQuivers (B : Matrix V V ℤ) :
    IsMutationFinite B ↔ (mutationQuivers B).Finite := by
  have key (q : Quotient (quiverIso V)) : {C | Quotient.mk (quiverIso V) C = q}.Finite := by
    obtain ⟨C, rfl⟩ := q.exists_rep
    exact (Set.finite_range fun e : Equiv.Perm V => Matrix.reindex e e C).subset
      fun D hD => Quotient.exact (Eq.symm hD)
  exact ⟨fun h => h.image _, fun h => (h.biUnion fun q _ => key q).subset fun C hC =>
    Set.mem_biUnion ⟨C, hC, rfl⟩ rfl⟩

end Cluster
