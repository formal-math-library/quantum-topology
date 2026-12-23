/-
Moves of completions of full fillings.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.NormalForm
import Canon.Lemmas.DefectTQFT.PL.Contraction

/-!
# From moves of completions to oriented moves

For a full filling the completion by a cone on the faces inside the boundary vertices is the
capped complex, so signed moves of completions away from the apex are oriented moves.

* `DefectTQFT.capped_boundaryPart`: the completion is the capped complex.
* `DefectTQFT.IsOrientation.orientedMoves_of_coned`: the moves.
-/

open Finset Pachner
open DefectTQFT.Away (SignedMoves coneCycle baseCycle coned)

namespace DefectTQFT

variable {V : Type*} [DecidableEq V] {P : Finset V} {K L : Set (Finset V)} {d : ℕ}
  {ω : (Fin (d + 1) → V) → ℤ}

omit [DecidableEq V] in
/-- The completion on the faces inside `P` is the capped complex. -/
theorem capped_boundaryPart : capped (boundaryPart P K) K = coned (P : Set V) K := by
  ext s
  simp only [mem_capped, Away.mem_coned, boundaryPart, Set.mem_ofPred_eq, coe_subset]
  exact and_congr_right fun h => imp_congr_right fun _ => and_iff_right h

/-- Signed moves of completions from the extension of an orientation of a complex are oriented
moves relative to its faces inside `P`, and end at the extension of an orientation. -/
theorem IsOrientation.orientedMoves_of_coned (h : IsOrientation d (boundaryPart P K) K ω)
    (hK : IsFiniteComplex K) {Ω : (Fin (d + 1) → Option V) → ℤ}
    (hm : SignedMoves none d (coned (P : Set V) K, coneCycle ω) (coned (P : Set V) L, Ω)) :
    Ω = coneCycle (baseCycle Ω) ∧ IsOrientation d (boundaryPart P K) L (baseCycle Ω) ∧
      Relation.ReflTransGen (OrientedMove (boundaryPart P K) d) (K, ω) (L, baseCycle Ω) := by
  rw [← capped_boundaryPart] at hm
  obtain ⟨M, α, e, -, -, hα, hch⟩ := h.orientedMoves_of_signedMoves hK
    (isFiniteComplex_boundaryPart hK P) (fun _ ht => ht.1) hm
  simp only [Prod.mk.injEq] at e
  obtain rfl : L = M := by
    have := congrArg Away.base e.1
    rwa [Away.base_coned, base_capped] at this
  obtain rfl : Ω = coneCycle α := e.2
  rw [Away.baseCycle_coneCycle]
  exact ⟨rfl, hα, hch⟩

end DefectTQFT
