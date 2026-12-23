/-
Bulk confinement in Walker–Wang models: statement.
-/
import Canon.FusionTheory.Nondegenerate
import Canon.LatticeConjectures.WalkerWang.Hamiltonian
import Canon.FurtherTheorems.WalkerWang
import Canon.FurtherNotions.BoundaryStrings.Excitations
import Mathlib.Data.Set.Card

/-!
# Bulk confinement in Walker–Wang models: statement

* `FurtherTheorems.WalkerWang.isBulkConfined_iff_isNondegenerate`: a Walker–Wang model is confined in
  the bulk if and only if its category is modular.
-/

open LatticeConjectures FurtherNotions.BoundaryStrings

namespace FurtherTheorems.WalkerWang

/-- **Bulk confinement in Walker–Wang models.** Let `T` be a fusion theory with a braiding `B`, a
unitary premodular category in coordinates. For every lattice in a three-manifold vertex bases
exist. For each choice of them, let a string with a label `s` other than the unit be laid along a
path in the bulk.

* If the category is modular, then the string violates every two-cell that the path threads: in the
  state that it makes of a ground state the operator of the two-cell has the value `0`. So the
  energy of this state exceeds that of the ground states at least by the number of these two-cells:
  it grows linearly with the length of the string.
* If `s` is transparent, then the string commutes with the Hamiltonian except at its ends. So the
  energy of the state exceeds that of the ground states at most by the number of the terms at the
  ends, however long the string is.
* If the path is open, then the string makes point excitations at its ends. They are not deconfined
  if the category is modular and the path threads a two-cell. They are deconfined if `s` is
  transparent.

If the category is not modular, then there is a transparent label other than the unit. Hence the
model is confined in the bulk if and only if the category is modular.

Catalogue: qt-thm-w-part-walker-wang-models-1
See more: kbs-three-dimensional-topological p.3 ; kbs-three-dimensional-topological p.32 ; kbs-three-dimensional-topological p.33
Convention: the two-cells that pass an end of the string, whose operators include the vertex terms violated there, do not count as threaded; a lattice is given by its resolved framed trivalent one-skeleton and the loops of its two-cells; the ground energy is -(|V| + |P|); b gives the vertex bases. -/
theorem isBulkConfined_iff_isNondegenerate {M : Type} [Fintype M] [DecidableEq M]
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
    (IsBulkConfined T B ↔ B.IsNondegenerate) :=
  sorry

end FurtherTheorems.WalkerWang
