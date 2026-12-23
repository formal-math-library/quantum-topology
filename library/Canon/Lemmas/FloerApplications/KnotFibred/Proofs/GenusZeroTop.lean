/-
The top knot Floer group of a knot of genus zero.
-/
import Canon.Grid.Homology.Witnesses.UnknotTwo
import Canon.Lemmas.Grid.TileSurface.Exists
import Canon.Lemmas.KnotFloer.GenusOneTop.SingleState
import Canon.Lemmas.KnotFloer.HatInvariance

/-!
# The top group in genus zero

A knot of genus zero is presented by the two by two diagram of the unknot, whose hat grid
homology is infinite cyclic in bidegree `(0, 0)` and zero elsewhere.  By invariance the group in
Alexander grading zero of every diagram of the knot is infinite cyclic.

## Main results

* `FarFloer.FibredDetection.top_addEquiv_int_of_genus_eq_zero`
-/

open scoped DirectSum Manifold
open Grid Grid.Diagram

namespace FarFloer.FibredDetection

/-- The group of top Alexander grading of a knot of genus zero is infinite cyclic. -/
theorem top_addEquiv_int_of_genus_eq_zero
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (h0 : Knot.genus K = 0) {m : ℕ} (G : Diagram m) (hG : G.Presents K) (S : SignAssignment m)
    (i : Fin m) :
    Nonempty ((⨁ d : ℤ, G.gridHomology ℤ S.sign {i} d fun _ => ((Knot.genus K : ℕ) : ℚ))
      ≃+ ℤ) := by
  classical
  rw [h0, Nat.cast_zero]
  have hU := Knot.presents_unknotTwo_of_genus_eq_zero K h0 hG
  have : Subsingleton G.Component := Fintype.card_le_one_iff_subsingleton.1 hG.card_eq.le
  have : Subsingleton unknotTwo.Component := Fintype.card_le_one_iff_subsingleton.1 hU.card_eq.le
  have hG' : ∀ j k, G.comp j = G.comp k := fun j k => Subsingleton.elim _ _
  have hU' : ∀ j k, unknotTwo.comp j = unknotTwo.comp k := fun j k => Subsingleton.elim _ _
  obtain ⟨T⟩ := nonempty_signAssignment 2
  have hiso : ∀ d : ℤ, Nonempty (G.gridHomology ℤ S.sign {i} d (fun _ => (0 : ℚ)) ≃+
      unknotTwo.gridHomology ℤ T.sign {0} d fun _ => (0 : ℚ)) := fun d => by
    obtain ⟨e'⟩ := nonempty_hatHomology_addEquiv_gridHomology_singleton hG' S i d 0
    obtain ⟨e⟩ := nonempty_hatHomology_addEquiv_gridHomology_singleton hU' T 0 d 0
    obtain ⟨f⟩ := KnotFloer.nonempty_hatHomology_addEquiv_of_presents K G unknotTwo hG hU S T
      ⟨fun _ => i, fun c => Subsingleton.elim _ _⟩ ⟨fun _ => 0, fun c => Subsingleton.elim _ _⟩
      (d : ℚ) 0
    rw [Int.cast_zero] at e e'
    exact ⟨(e'.symm.trans f).trans e⟩
  obtain ⟨eD⟩ := DirectSum.nonempty_addEquiv_of_forall_subsingleton
    (fun d : ℤ => (G.gridHomology ℤ S.sign {i} d fun _ => (0 : ℚ) : Type _)) 0 fun d hne => by
      have h : Subsingleton (unknotTwo.gridHomology ℤ T.sign {0} d fun _ => (0 : ℚ)) := by
        rw [gridHomology_eq _ ℤ T.sign _ (T.isSignFunction ℤ)]
        exact unknotTwo_blockedHomology_hat_subsingleton ℤ T.sign d _
          fun h => hne (Prod.ext_iff.1 h).1
      exact (hiso d).some.toEquiv.subsingleton
  have h2 : Nonempty (unknotTwo.gridHomology ℤ T.sign {0} 0 (fun _ => (0 : ℚ)) ≃ₗ[ℤ] ℤ) := by
    rw [gridHomology_eq _ ℤ T.sign _ (T.isSignFunction ℤ)]
    exact unknotTwo_blockedHomology_hat ℤ T.sign
  obtain ⟨f⟩ := h2
  exact ⟨eD.trans ((hiso 0).some.trans f.toAddEquiv)⟩

end FarFloer.FibredDetection
