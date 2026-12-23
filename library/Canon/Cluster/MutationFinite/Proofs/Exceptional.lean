import Canon.Cluster.MutationFinite.Statements
import Canon.Lemmas.Cluster.MutationClass.Exceptional

/-!
# The exceptional quivers are mutation-finite

The proof of `Cluster.IsExceptionalQuiver.isMutationFinite`.
-/

namespace Cluster

/-- **The exceptional quivers have finite mutation class.**

Route: the source finds the mutation classes of the elliptic types by a computer search
(Proposition 12.7); here the enumerations of `E₆^(1,1)`, `E₇^(1,1)`, `E₈^(1,1)` and `X₇` are
certificates checked by the kernel (`MutationClass.certified_of_checkTrie`,
`MutationClass.isMutationFinite_of_mem_orbitSet`).

Departure: Theorem 12.1 of the source, by Buan and Reiten, which covers the Dynkin and affine types,
and the work of Derksen and Owen on `X₆` and `X₇` are not used.  The Dynkin, affine and `X₆` quivers
are principal subquivers of members of the enumerated classes
(`MutationClass.isMutationFinite_exceptional`, `IsMutationFinite.submatrix`). -/
theorem IsExceptionalQuiver.isMutationFinite_proved {V : Type*} [DecidableEq V]
    {t : ExceptionalType} {B : Matrix V V ℤ} (hB : IsExceptionalQuiver t B) :
    IsMutationFinite B := by
  obtain ⟨e, h1, h2⟩ := hB
  have key : IsMutationFinite (Matrix.reindex e e B) := by
    refine MutationClass.isMutationFinite_exceptional t (fun i j => ?_) fun i j k => h2 _ _ _
    simpa using h1 (e.symm i) (e.symm j)
  refine (key.image (Matrix.reindex e.symm e.symm)).subset fun C hC =>
    ⟨_, Quiv.Reach.reindex e hC, ?_⟩
  ext i j
  simp

end Cluster
