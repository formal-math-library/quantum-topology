import Canon.Aarhus.Proofs.ClosingPairsReads
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.ClosedChords
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.ClosedReads

/-!
# The maps `j_n` and `ι_n` on chord diagrams closed to circles

On a chord diagram read as a Jacobi diagram on circles the map `j_n` of Le, Murakami and Ohtsuki
takes the value of `ι_n` on the chord diagram whose strands are turned over and closed.

## Main results

* `FiniteTypeFoundations.jMap_completedChordsToJacobi`.
-/

open StrandChord ChordDiagram Jacobi

noncomputable section

namespace FiniteTypeFoundations

variable {m : ℕ} (closed : Fin m → Bool)

/-- The value of `j_n` on a chord diagram read as a Jacobi diagram. -/
theorem jMap_chordsToJacobi (δ : ℂ) (n : ℕ) (x : ChordAlgebra ℂ (Fin m)) :
    LMO.jMap ℂ (skeletonKinds closed) δ n (skeletonKinds_interval_or_circle closed)
        (chordsToJacobi ℂ closed x) =
      LMO.iota.withLoop ℂ δ n m (ChordAlgebra.closures ℂ id (fun i => [i])
        (ChordAlgebra.glue ℂ (fun a => (a, 0)) (fun _ => true) x)) := by
  refine LinearMap.congr_fun
    (f := (LMO.jMap ℂ (skeletonKinds closed) δ n (skeletonKinds_interval_or_circle closed)).comp
      (chordsToJacobi ℂ closed))
    (g := (LMO.iota.withLoop ℂ δ n m).comp ((ChordAlgebra.closures ℂ id fun i => [i]).comp
      (ChordAlgebra.glue ℂ (fun a => (a, 0)) (fun _ => true))))
    (LinearMap.ext_on (ChordAlgebra.span_range_of ℂ) ?_) x
  rintro _ ⟨D, rfl⟩
  simp only [LinearMap.comp_apply]
  have hs : D.glueSign (fun _ => true) = 1 :=
    (Diagram.glueSign_not (fun _ => false) D).trans (Diagram.glueSign_eq_one fun _ _ => rfl)
  have hE : Aarhus.Reads (D.glue (fun a => (a, 0)) fun _ => true) (chordTangle D) :=
    ⟨inferInstanceAs (IsEmpty (Fin 0)), exists_letter_chordTangle D⟩
  rw [chordsToJacobi_of, ChordAlgebra.glue_of ℂ (fun _ _ h => (Prod.mk.inj h).1), hs, one_smul,
    ← Aarhus.jMap_of_mem_closurePairs δ n hE.mem_closurePairs, LMO.jMap_of, LMO.jMap_of]

/-- The same term by term for series. -/
theorem jMap_completedChordsToJacobi (n : ℕ) (y : CompletedChordAlgebra ℂ (Fin m)) (d : ℕ) :
    LMO.jMap ℂ (skeletonKinds closed) (-2 * (n : ℂ)) n (skeletonKinds_interval_or_circle closed)
        ((completedChordsToJacobi ℂ closed y).1 d) =
      LMO.iota ℂ n m (circleChords ℂ y d : Space ℂ m) := by
  rw [completedChordsToJacobi_apply, jMap_chordsToJacobi, LMO.iota, circleChords_apply,
    CompletedChordAlgebra.component_glue]

end FiniteTypeFoundations

end
