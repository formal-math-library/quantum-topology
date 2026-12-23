import Canon.Bridge.Proofs.Braid.Pure
import Canon.Bridge.Proofs.Export.FiniteType.BlowUpClosure
import Canon.Export.FiniteType.BlowUpExistsFramedClosure.Statements
import Canon.Lemmas.Export.FiniteType.BlackboardClosure

/-!
# Blow-ups as closed braids: proof

Proof of the statement in `Statements`.
-/

open scoped Manifold

namespace Export

open Braid

/-- The letters of a word placed on two more strands spell the twice included braid. -/
theorem mk_map_castLE {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    BraidGroup.mk (n + 2)
        (FreeGroup.mk (w.map fun l => ((Fin.castLE (by omega) l.1 : Fin (n + 2 - 1)), l.2))) =
      strandInclusion (n + 1) (strandInclusion n (BraidGroup.mk n (FreeGroup.mk w))) := by
  have h : (BraidGroup.mk (n + 2)).comp
      (FreeGroup.map fun i : Fin (n - 1) => (Fin.castLE (by omega) i : Fin (n + 2 - 1))) =
      (strandInclusion (n + 1)).comp ((strandInclusion n).comp (BraidGroup.mk n)) := by
    refine FreeGroup.ext_hom _ _ fun i => ?_
    simp only [MonoidHom.comp_apply, FreeGroup.map.of, strandInclusion, BraidGroup.mk_of,
      BraidGroup.inclSucc, BraidGroup.lift_σ]
    rfl
  rw [← FreeGroup.map.mk]
  exact DFunLike.congr_fun h (FreeGroup.mk w)

set_option linter.auxLemma false in
/-- A blow-up of a closed braid is the closure of the braid beside a curl.

Route: `IsUnitCircleAdded.exists_isLabelledClosure` (split union of the closed word
and a curl, with the inertia of a split diagram), carried over by
`Export.exists_isFramedClosure_of_isBlowUp`; the insertion of a split unknot becomes a unit
circle by `Kirby.IsBlowUp.isBlowUp_ofPeriodOne`, closures are compared by
`Braid.IsFramedClosure.exists_isLabelledClosure` and
`Braid.exists_isFramedClosure_of_isLabelledClosure`; a closure framed by writhes is a blackboard
closure by `Export.IsFramedBraidClosure.exists_isFramedClosure` and conversely by
`Export.exists_isFramedBraidClosure_of_isFramedClosure`. -/
theorem exists_isFramedClosure_of_blowUp_proved {n m : ℕ}
    (A : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
    (B : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (m + 1))
    (hB : Kirby.IsStabilization A B) (β : BraidGroup n) (g : Fin n → Fin m)
    (hA : IsFramedBraidClosure β g A.toSphere) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      (∃ (B' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (m + 1))
        (β' : BraidGroup (n + 2)) (g' : Fin (n + 2) → Fin (m + 1)),
        B.IsotopicB B' ∧
          β' = strandInclusion (n + 1) (strandInclusion n β) *
              BraidGroup.σ (n := n + 2) ⟨n, Decidable.byContradiction
                fun h => exists_isFramedClosure_of_blowUp._proof_1 h⟩ ^ ε ∧
          IsFramedBraidClosure β' g' B'.toSphere) ∧
      ((B.toSphere.toLink.linkingMatrix B.framing).map (Int.cast : ℤ → ℝ)).posInertia =
          ((A.toSphere.toLink.linkingMatrix A.framing).map (Int.cast : ℤ → ℝ)).posInertia +
            (if ε = 1 then 1 else 0) ∧
      ((B.toSphere.toLink.linkingMatrix B.framing).map (Int.cast : ℤ → ℝ)).negInertia =
          ((A.toSphere.toLink.linkingMatrix A.framing).map (Int.cast : ℤ → ℝ)).negInertia +
            (if ε = -1 then 1 else 0) := by
  obtain ⟨w, e, rfl, hcA⟩ := hA.exists_isFramedClosure
  have hins : Kirby.IsBlowUp A.toSphere B.toSphere :=
    isBlowUp_of_isStabilization ((hB.imp (Kirby.isBlowUp_toSphere_iff _ _).2
      (Kirby.isBlowUp_toSphere_iff _ _).2)) rfl
  obtain ⟨o, B', e', hiso, hcl, -, hp, hn⟩ := exists_isFramedClosure_of_isBlowUp hcA hins
  obtain ⟨g', hg'⟩ := exists_isFramedBraidClosure_of_isFramedClosure hcl
  refine ⟨cond o 1 (-1), by cases o <;> simp,
    ⟨B', BraidGroup.mk (n + 2) (FreeGroup.mk (Canon.BraidWord.withCurl w o)), g',
      Knot.IntFramedLink.isotopicB_toSphere.1 hiso, ?_, hg'⟩, ?_, ?_⟩
  · have h1 : FreeGroup.mk (Canon.BraidWord.withCurl w o) =
        (FreeGroup.mk (w.map fun l => ((Fin.castLE (by omega) l.1 : Fin (n + 2 - 1)), l.2)) *
          FreeGroup.mk [((⟨n, by omega⟩ : Fin (n + 2 - 1)), o)]) := (FreeGroup.mul_mk).symm
    rw [h1, map_mul, mk_map_castLE]
    congr 1
    cases o
    · rw [show FreeGroup.mk [((⟨n, by omega⟩ : Fin (n + 2 - 1)), false)] =
        (FreeGroup.of (⟨n, by omega⟩ : Fin (n + 2 - 1)))⁻¹ from rfl, map_inv, BraidGroup.mk_of]
      simp
    · rw [show FreeGroup.mk [((⟨n, by omega⟩ : Fin (n + 2 - 1)), true)] =
        FreeGroup.of (⟨n, by omega⟩ : Fin (n + 2 - 1)) from rfl, BraidGroup.mk_of]
      simp
  · exact hp.trans (by cases o <;> simp <;> rfl)
  · exact hn.trans (by cases o <;> simp <;> rfl)

end Export
