/-
Oriented moves between triangulated bordisms with full ends.
-/
import Canon.DefectTQFT.Orbifold.Proofs.Invariance.OrientedChain
import Canon.DefectTQFT.Proofs.PL.NormalNumbering
import Canon.Lemmas.DefectTQFT.Orbifold.ConedMoves

/-!
# Oriented moves between triangulated bordisms with full ends

For full ends the faces inside the vertices of the ends are the faces of the ends, so the moves of
completions that join two triangulations with one numbering of the ends are oriented moves that
keep the faces of the ends.

Everything here serves the proof that the orbifold of a defect theory is a closed theory.

* `DefectTQFT.BordismTriangulation.IsFull.orientedMoves`: the moves.
-/

open Finset Function Pachner
open Canon.Stellar (baseFaces push)

noncomputable section

namespace DefectTQFT

variable {m : ℕ} {X Y : BordismB.ClosedOrientedManifold m} {W : BordismB X Y}
  {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y} {V : Type} [DecidableEq V]
  [Infinite V]

/-- **Oriented moves between full triangulations.** Two triangulated bordisms with full ends over
the same ordered triangulations, named alike on the ends, are joined by oriented moves that keep
the faces of the ends. -/
theorem BordismTriangulation.IsFull.orientedMoves {t t' : BordismTriangulation W τ₁ τ₂}
    (ht : t.IsFull) (ht' : t'.IsFull) (φ : Fin t.toTriangulation.numVertices ↪ V)
    (φ' : Fin t'.toTriangulation.numVertices ↪ V)
    (hin : ∀ a, φ (t.inVertex a) = φ' (t'.inVertex a))
    (hout : ∀ b, φ (t.outVertex b) = φ' (t'.outVertex b)) :
    Relation.ReflTransGen (OrientedMove (rename φ (insert ∅ t.endFaces)) (m + 1))
      (rename φ (baseFaces t.toTriangulation.complex),
        ⇑(push φ (signedTuples t.toTriangulation t.sign)))
      (rename φ' (baseFaces t'.toTriangulation.complex),
        ⇑(push φ' (signedTuples t'.toTriangulation t'.sign))) := by
  have h := ht.signedMoves ht' φ φ' hin hout
  have hB := ht.boundaryPart_eq φ
  obtain ⟨-, -, hch⟩ := IsOrientation.orientedMoves_of_coned
    (hB.symm ▸ t.isOrientation φ)
    ((isFiniteComplex_of_isComplex
      (PreAbstractSimplicialComplex.isComplex_baseFaces _)).rename φ) h
  rwa [Away.baseCycle_coneCycle, hB] at hch

end DefectTQFT

end
