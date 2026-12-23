/-
The bidegrees of the cables of a knot as Khovanov homology of cables of a code.
-/
import Canon.Lasagna.KhovanovTheory.Proofs.Separation.CableRecord
import Canon.Lasagna.KhovanovTheory.Proofs.Separation.Rows
import Canon.Lemmas.BarNatan.CodeHomology
import Canon.Lemmas.Khovanov.ChainHomology
import Canon.Lemmas.Khovanov.FieldRank
import Canon.Lemmas.Lasagna.ShellLaw

/-!
# The rows of cables as homology of codes

In a lasagna algebra of `KhR₂` over a field of characteristic zero the bidegree `(0, j)` of the
cable of a framed knot with `p` copies and `q` reversed ones has the dimension of the rational
Khovanov homology, in degree `(0, w (p - q)² - j)`, of the cable of a code of the mirror image of
writhe `w`, minus the framing, with the orientation of `p` copies and `q` reversed ones.

## Main results

* `Lasagna.Theory.IsKhRTwo.exists_finrank_cableRow_eq`: the dimensions.
-/

open scoped Manifold ContDiff DirectSum TensorProduct
open Metric Module

noncomputable section

namespace Lasagna

variable {F : Type} [Field F] [CharZero F] {A : Theory.{0} F 2}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Knot.Tube L)

/-- A row of a cable is one of its bidegrees. -/
def Theory.cableRowEquiv (A : Theory.{0} F 2) (k : (Fin 1 → ℕ) × (Fin 1 → ℕ)) (j : ℤ) :
    A.space (cable T k) (0, j) ≃ₗ[F] A.cableRow T k j :=
  LinearEquiv.ofInjective _ (DirectSum.of_injective (β := fun d => A.space (cable T k) d) (0, j))

open _root_.Diagram (PD) in
/-- **The dimensions of the rows of cables.** -/
theorem Theory.IsKhRTwo.exists_finrank_cableRow_eq (hA : A.IsKhRTwo) {P : PD} {o : P.Orientation}
    (hP : P.IsDiagramOfSphere o L.sphereMirror)
    (hw : P.writhe o = -(T.corePair 0).sphereLinkingNumber 0 1)
    (k : (Fin 1 → ℕ) × (Fin 1 → ℕ)) {n : ℕ} (hn : n = k.1 0 + k.2 0) :
    ∃ od : (P.cable fun _ => n).Orientation,
      ((Finset.univ.filter fun c => (P.cable fun _ => n).sign od c = -1).card : ℤ) =
          (n : ℤ) ^ 2 * (Finset.univ.filter fun c => P.sign o c = -1).card +
            2 * P.writhe o * (k.1 0) * (k.2 0) ∧
      ∀ j : ℤ, FiniteDimensional F (A.cableRow T k j) ∧
        finrank F (A.cableRow T k j) = finrank ℚ (KhovanovB.homology ℚ (P.cable fun _ => n) od 0
          (-j + P.writhe o * ((k.1 0 : ℤ) - k.2 0) ^ 2)) := by
  classical
  obtain ⟨X, Ξ, K', od, hor, hmap, hmir, hwr, hneg, hchain⟩ :=
    exists_planarChain_record_cable T hP hw k hn
  refine ⟨od, hneg, fun j => ?_⟩
  let so : StateOrders := fun Z => LinearOrder.lift' (Fintype.equivFin _) (Equiv.injective _)
  obtain ⟨e, -⟩ := hA.shellLaw so
  let E : A.cableRow T k j ≃ₗ[F] (khRTwoPart so X.diagram (0, j)).baseChange F :=
    (A.cableRowEquiv T k j).symm ≪≫ₗ A.transport Ξ hor _ K' hmap (0, j) ≪≫ₗ
      e X.diagram X.frame X.shows' K' hmir (0, j)
  obtain ⟨e₁⟩ := X.diagram.nonempty_khovanovHomologyPart_linearEquiv (so X.diagram) 0
    (-j - ((X.diagram.numNegative : ℤ) - X.diagram.numPositive))
  obtain ⟨e₂⟩ := KhovanovB.nonempty_homologyEquiv_of_planarChain ℤ hchain 0
    (-j - ((X.diagram.numNegative : ℤ) - X.diagram.numPositive))
  have := KhovanovB.finite_homology_int X.diagram.toCode.1 X.diagram.toCode.2 0
    (-j - ((X.diagram.numNegative : ℤ) - X.diagram.numPositive))
  have : Module.Finite ℤ (khRTwoPart so X.diagram (0, j)) := Module.Finite.equiv e₁.symm
  obtain ⟨hfin, hrank⟩ :=
    Submodule.finiteDimensional_baseChange_and_finrank_eq F (khRTwoPart so X.diagram (0, j))
  refine ⟨Module.Finite.equiv E.symm, ?_⟩
  rw [E.finrank_eq, hrank, KhovanovB.finrank_homology_rat]
  refine ((e₁.trans e₂).finrank_eq).trans ?_
  rw [hwr, sub_neg_eq_add]
  rfl

end Lasagna
