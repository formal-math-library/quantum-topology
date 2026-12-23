/-
The networks of the prescription are those placed on triangulations.
-/
import Canon.Lemmas.DefectTQFT.FRS.Proofs.Triangulation.ExistsFitting
import Canon.Lemmas.DefectTQFT.FRS.Triangulation.Assembled
import Canon.Lemmas.DefectTQFT.FRS.Triangulation.CellDecomposition
import Canon.Lemmas.DefectTQFT.FRS.Triangulation.Existence

/-!
# The prescription of Fuchs, Runkel and Schweigert

The conditions `DefectTQFT.FRS.Network.IsFRS` on a network say exactly that it is the ribbon graph
which the prescription places on some triangulation of the world sheet.

## Main results

* `DefectTQFT.FRS.Network.isFRS_iff_exists_placement`

## See more

* J. Fjelstad, J. Fuchs, I. Runkel, C. Schweigert, *TFT construction of RCFT correlators V*,
  Appendix A.2.
-/

open CategoryTheory MonoidalCategory

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {N : Network X}
  {D : Double X}

/-- **The prescription.**  A network is made by it exactly when it is the ribbon graph which the
steps (iii)–(ix) place on a triangulation of the world sheet. -/
theorem Network.isFRS_iff_exists_placement :
    N.IsFRS D ↔ ∃ T : DualTriangulation X, Nonempty (T.Placement N D) := by
  refine ⟨fun h => ?_, fun ⟨_, ⟨P⟩⟩ => ⟨P.isAssembled, P.drawn, P.hasCellDecomposition⟩⟩
  obtain ⟨hA, hp, d, π, hd, hs, hf⟩ := id h
  obtain ⟨H, hH⟩ := h.exists_isFitting hd hs
  exact hH.exists_placement hA hp hd hs hf

end DefectTQFT.FRS

end
