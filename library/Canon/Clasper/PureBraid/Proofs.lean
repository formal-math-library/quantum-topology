/-
Proof of Habiro's characterisation of `C_k`-equivalence by pure braid commutators.
-/
import Canon.Bridge.Proofs.Clasper.PureBraid.FromPictures
import Canon.Bridge.Proofs.Clasper.RootedSlab.BranchExists
import Canon.Bridge.Proofs.Clasper.RootedSlab.NodeStep
import Canon.Clasper.PureBraid.Statements

/-!
# `C_k`-equivalence and pure braid commutators

`Clasper.Link.cEquivalent_iff_pEquivalent_proved` proves
`Clasper.Link.cEquivalent_iff_pEquivalent`.
-/

open scoped Manifold ContDiff

namespace Clasper.Link

/-- Habiro's Theorem 5.12: two links are `C_k`-equivalent if and only if they are
`P'_k`-equivalent.

Route: for Proposition 5.10, `Canon.ProperLink.IsPkPrimeEquivalent.isCkEquivalent`, which
folds braids instead of using groups of string links, so that insertion of a pure braid
commutator is a chain of moves along tree words, and
`Clasper.Link.cEquivalent_of_isPkPrimeEquivalent`, which realises each as surgery on a tree
clasper.  For Lemma 3.20, `Clasper.Link.IsCMove.isCkEquivalent_toProperLink_of_branchPictures`
and `Canon.ProperLink.IsCkEquivalent.isPkPrimeEquivalent`: a strict tree clasper is squeezed,
branch by branch, into the column over a disk-leaf
(`Clasper.TreeSurgery.PlaceSystem.hasBranchPicture_of_join`); at a node the surgery carries the
lines to a zigzag with the two branches plugged in one above the other
(`Clasper.RootedSlab.exists_node`), and tangles of degrees `a` and `b` commute up to degree
`a + b` (`Canon.SlabTangle.isCongruent_stackOn_comm`).  This replaces the zip construction and
the re-rooting of trees of the published proof by an induction in a slab. -/
theorem cEquivalent_iff_pEquivalent_proved {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [Nonempty M] [ConnectedSpace M]
    (T : Manifold3.Oriented I M) {a c : ℕ} {P : Fin a × Bool → M} (γ γ' : Link I M P c) {k : ℕ}
    (hk : 1 ≤ k) :
    γ.CEquivalent T.orientation k γ' ↔ γ.PEquivalentUpToIsotopy k γ' :=
  cEquivalent_iff_pEquivalent_of_branchPictures T γ γ' hk
    fun _J _ _ _o _ι _V _ _S _L _F hC hF hfree hL _p hp =>
      TreeSurgery.PlaceSystem.hasBranchPicture_of_join hC hF hfree hL
        (fun hA hB _ _ tw _σ h1 h2 h3 => RootedSlab.exists_node hA hB tw h1 h2 h3) hp

end Clasper.Link
