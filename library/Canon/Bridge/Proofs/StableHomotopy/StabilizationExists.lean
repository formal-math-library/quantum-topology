/-
Freed–Hopkins, Theorem 2.19: symmetry types in dimension at least three stabilize.
-/
import Canon.Bridge.Proofs.StableHomotopy.TurnLift
import Canon.AlgebraicTopology.TQFT.SymmetryType.ReflectionLift.Witnesses.OrthogonalRep
import Canon.Lemmas.SymmetryType.SpinCover.Existence

/-!
# Stabilizations of symmetry types

Every symmetry type in dimension `n ≥ 3` has a stabilization (Freed–Hopkins, Theorem 2.19).

Route: the plane rotations are lifted to one-parameter groups with generators orthogonal to the
Lie algebra of the kernel, for a faithful orthogonal representation.  With the matrix pin groups
they give a common double cover, and the group in each higher dimension is a quotient of a pin
group times the elements over `1` and over a reflection, realised in an orthogonal group times
invertible matrices.  The Lorentzian real form of the symmetry type is not used: the invariant
complement of the kernel replaces the structure result that the source takes from it.
-/

open Matrix

namespace SymmetryType

/-- Freed–Hopkins, Theorem 2.19: a symmetry type in dimension `n ≥ 3` has a stabilization. -/
theorem nonempty_stabilization {n : ℕ} {H : Type} [Group H] [TopologicalSpace H]
    (S : SymmetryType n H) (hn : 3 ≤ n) : Nonempty S.Stabilization := by
  have := S.isTopologicalGroup
  have := S.compactSpace
  have := t2Space S
  obtain ⟨N, f, hf, hinj⟩ := S.exists_faithful
  obtain ⟨M, φ, hφ, hφi⟩ := MonoidHom.exists_faithful_orthogonalGroup f hf hinj
  obtain ⟨T, hTπ, hT⟩ := TurnSystem.exists_of_compact hφ S.continuous_ρ hφi fun A hA => by
    obtain ⟨g, hg⟩ := S.specialOrthogonal_le A (mem_specialOrthogonalGroup_iff.2 ⟨A.2, hA⟩)
    exact ⟨g, Subtype.ext hg⟩
  exact nonempty_stabilization_of_turnSystem S hn T hTπ hT φ hφ hφi

end SymmetryType
