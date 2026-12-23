/-
The series of the framed unknot and the Kontsevich integral.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.ClosedUnknot

/-!
# The series of the framed unknot is a Kontsevich integral

For an associator the series `FiniteTypeFoundations.framedUnknotSeries` is given by chords on one
strand that close up, over the complex numbers, to the framed Kontsevich integral of the unknot with
framing `ε`, counted with one more `ν`.

## Main results

* `FiniteTypeFoundations.exists_framedUnknotSeries_eq_modifiedIntegral`.
-/

open StrandChord

namespace FiniteTypeFoundations

/-- **The series `ν ♯ Z(○ε)` is the Kontsevich integral of the unknot with framing `ε`, with one
more `ν`**, for every framing `ε` and every associator `Φ`: its chords, closed up to a circle and
read over the complex numbers, are `LMO.modifiedIntegral` of this framed unknot. -/
theorem exists_framedUnknotSeries_eq_modifiedIntegral {Φ : CompletedChordAlgebra ℚ (Fin 3)}
    (hΦ : IsAssociator ℚ Φ) (hG : IsGroupLike Φ) (ε : ℤ) :
    ∃ z, framedUnknotSeries Φ ε = completedChordsToJacobi ℚ (fun _ => false) z ∧
      circleChords ℂ (CompletedChordAlgebra.baseChange (algebraMap ℚ ℂ) z) =
        LMO.modifiedIntegral (LMO.omega.unknot ε) := by
  refine ⟨_, rfl, ?_⟩
  rw [← circleChords_framedUnknot (hΦ.baseChange _) (isComulSquare_baseChange hG)]
  simp only [map_mul, baseChange_nu _ hG.component_zero, CompletedChordAlgebra.baseChange_exp,
    CompletedChordAlgebra.baseChange_smul, map_intCast, CompletedChordAlgebra.baseChange_halfChord]

end FiniteTypeFoundations
