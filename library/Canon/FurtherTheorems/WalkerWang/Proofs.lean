/-
Bulk confinement in Walker–Wang models: proof.
-/
import Canon.Lemmas.LatticeConjectures.BranchingExistence
import Canon.Lemmas.FurtherTheorems.WalkerWang.Confinement
import Canon.Lemmas.FurtherTheorems.WalkerWang.EnergyCost
import Canon.Lemmas.FurtherTheorems.WalkerWang.Excitations
import Canon.Lemmas.FurtherTheorems.WalkerWang.OneString
import Canon.Lemmas.FurtherTheorems.WalkerWang.PathEnergy
import Canon.FurtherTheorems.WalkerWang.Statements

/-!
# Walker–Wang models: proofs

## Main results

* `FurtherTheorems.WalkerWang.isBulkConfined_iff_isNondegenerate_proved`: a Walker–Wang model is
  confined in the bulk if and only if its category is modular.
-/

open LatticeConjectures FurtherNotions.BoundaryStrings

namespace FurtherTheorems.WalkerWang

attribute [local instance 2000] ChainCompletePartialOrder.toPartialOrder HeytingAlgebra.toOrderBot
  InnerProductSpace.toInner in
/-- **Bulk confinement in Walker–Wang models.** If the category is modular, then strings violate the
two-cells that they thread. A string with a transparent label commutes with the Hamiltonian except
at its ends, and such labels exist if the category is not modular.

Route: the published proof. The ground state absorbs the operator of a two-cell, so there are two
loops of it, one before the string and one after it. One is slid over the other and closes round the
string: `StringPath.sum_qdim_loop_mul_op_mul_loop`. In a modular category such a loop is zero unless
the string is the vacuum: `LatticeConjectures.sum_qdim_mul_hopfChar`, used in
`sum_qdim_mul_loopValue`. So the string violates the two-cell: `BulkPath.plaquetteOp_op_eq_zero`.
A string with a transparent label commutes with the operators of the two-cells:
`BulkPath.commute_op_plaquetteOp`. Departures: a category that is not modular has a transparent
label by the definition `FusionTheory.Braiding.IsNondegenerate`, not by a theorem on its S-matrix.
The excitations at the ends of the string, `StringPath.createsExcitations_op`, and a lattice with a
ground state and a string that threads a two-cell, `not_isBulkConfined`, are taken for granted in
the source. -/
theorem isBulkConfined_iff_isNondegenerate_proved {M : Type} [Fintype M] [DecidableEq M]
    (T : FusionTheory M) (B : T.Braiding) :
    (∀ {D V E F P Q X : Type} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E]
      [DecidableEq E] [Fintype P] [TopologicalSpace X] {Γ : CombinatorialMapB D V E F}
      {L : PlaquetteCurves Γ P} {K : PlaquetteCurves Γ Q} {i : P → Q} (S : LatticeIn L X),
      (∃ dir : E → D, Γ.IsBranching dir) ∧
      ∀ (C : BulkPath L K i) (b : {dir : E → D // Γ.IsBranching dir}) (s : M), s ≠ T.one →
        (B.IsNondegenerate → ∀ Ω ∈ L.groundSpace T B b,
          (∀ p ∈ C.threaded, L.plaquetteOp T B b p (C.op T B b s Ω) = 0) ∧
          (C.threaded.ncard - (Fintype.card V + Fintype.card P) : ℝ) * ‖C.op T B b s Ω‖ ^ 2 ≤
            (inner ℂ (C.op T B b s Ω) (L.hamiltonian T B b (C.op T B b s Ω))).re) ∧
        (IsTransparent B s → CommutesExceptAt L T B b (C.op T B b s) C.source C.target ∧
          ∀ Ω ∈ L.groundSpace T B b,
            (inner ℂ (C.op T B b s Ω) (L.hamiltonian T B b (C.op T B b s Ω))).re ≤
              ((2 + (C.sourceCells ∪ C.targetCells).ncard : ℝ) -
                (Fintype.card V + Fintype.card P)) * ‖C.op T B b s Ω‖ ^ 2) ∧
        (C.IsOpenPath → CreatesExcitations L T B b (C.op T B b s) C.source C.target ∧
          (B.IsNondegenerate → C.threaded.Nonempty →
            ¬ CreatesDeconfinedExcitations L T B b (C.op T B b s) C.source C.target S) ∧
          (IsTransparent B s →
            CreatesDeconfinedExcitations L T B b (C.op T B b s) C.source C.target S))) ∧
    (¬ B.IsNondegenerate → ∃ s, s ≠ T.one ∧ IsTransparent B s) ∧
    (IsBulkConfined T B ↔ B.IsNondegenerate) := by
  have htrans : ¬ B.IsNondegenerate → ∃ s, s ≠ T.one ∧ IsTransparent B s := fun h => by
    simpa only [FusionTheory.Braiding.IsNondegenerate, IsTransparent, not_forall, not_exists,
      not_not, exists_prop] using h
  refine ⟨fun {D V E F P Q X} _ _ _ _ _ _ _ _ {Γ L K i} S => ⟨exists_isBranching Γ L.trivalent,
    fun C b s hs => ⟨fun hB Ω hΩ => ?_, fun hs' => ?_, fun hC => ?_⟩⟩, htrans, fun h => ?_,
    isBulkConfined_of_isNondegenerate⟩
  · have h := fun p hp => C.plaquetteOp_op_eq_zero S.once hB hs hΩ (p := p) hp
    exact ⟨h, by linarith [le_energyCost h]⟩
  · have h := C.commutesExceptAt_op S.once (b := b) hs'
    have hc : C.sourceCells ∪ C.targetCells =
        {p | C.source ∈ L.plaquetteVertices p ∨ C.target ∈ L.plaquetteVertices p} :=
      Set.ext fun p => or_congr (C.mem_sourceCells p) (C.mem_targetCells p)
    exact ⟨h, fun Ω hΩ => hc ▸ inner_hamiltonian_le L B b h.vertexProj (fun p hp =>
      h.plaquetteOp p (fun h => hp (Or.inl h)) fun h => hp (Or.inr h)) hΩ⟩
  · have h := C.createsExcitations_op C.isSubsystem S.hasPassage S.once (B := B) (b := b) hC hs
    refine ⟨h, fun hB hp h' => ?_, C.createsDeconfinedExcitations_op S hC hs⟩
    obtain ⟨a, c, hac⟩ := hB s hs
    exact hac ((C.createsDeconfinedExcitations_op_iff S hC hs hp).1 h' a c)
  · by_contra hB
    obtain ⟨s, hs, hs'⟩ := htrans hB
    exact not_isBulkConfined hs hs' h

end FurtherTheorems.WalkerWang
