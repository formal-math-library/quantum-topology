/-
The designed grid of a braid word as a graded turned grid with blocks.
-/
import Canon.Lemmas.Dowlin.DesignedGrading
import Canon.Lemmas.Dowlin.DesignedMerge
import Canon.Lemmas.Dowlin.RestBlocks
import Canon.Lemmas.Dowlin.TurnedGrading

/-!
# The designed grid before any deletion

With the degrees of the marks of the oriented smoothing the designed grid is graded turned
(`Grid.BraidGrid.isGradedTurned_blockGrid`): the degrees of a choice at the blocks are those of
the marks of its diagram, the grading is `Grid.BraidGrid.familyGrading`, and the constant is the
parity of the gradings of the marks, one for all choices and states.  So the family of the
designed grid is graded (`Grid.BraidGrid.isGraded_family`).
-/

open Finset Function Dowlin

attribute [local instance] MvPolynomial.invertibleTwo

namespace Grid

namespace BraidGrid

variable {m : ℕ} (w : List (Fin (m - 1) × Bool)) (hm : 0 < m)

/-- The degrees of a choice are those of the marks of its diagram. -/
theorem turnDegree_blockGrid (c : Fin w.length → Bool) :
    (blockGrid w ℚ hm).turnDegree (diagram w (oriented w)).markDegree c = choiceDegree w c := by
  funext p
  obtain ⟨a, i⟩ := p
  by_cases hp : (blockGrid w ℚ hm).InBlock (a, i)
  · obtain ⟨t, h1, h2⟩ := hp
    obtain ⟨e, rfl⟩ := (mem_pointCols_blockPoint w).1 h1
    obtain ⟨u, rfl⟩ := (mem_pointRows_blockPoint w).1 h2
    rw [(blockGrid w ℚ hm).turnDegree_of_mem _ h1 h2, choiceDegree_block]
    simp only [BlockGrid.diagonalPair, blockGrid, blockPoint, predCircle_colE, predCircle_rowN]
    simp only [colE, colW, rowN, rowS]
    cases c t <;> cases e <;> cases u <;> simp
  · rw [(blockGrid w ℚ hm).turnDegree_of_notInBlock _ hp]
    obtain ⟨k, rfl⟩ := (colIdx w).surjective a
    have h' : ∀ t, colIdx w k ∈ pointCols (blockPoint w t) → i ∉ pointRows (blockPoint w t) :=
      fun t ht hi => hp ⟨t, ht, hi⟩
    have hX : ∀ r r' : Fin w.length → Bool,
        i = (diagram w r).X (colIdx w k) → i = (diagram w r').X (colIdx w k) :=
      fun r r' => diagram_X_eq_of_notMem w r r' h'
    simp only [choiceDegree, Diagram.markDegree]
    refine congrArg₂ (· + ·) rfl (if_congr ?_ rfl rfl)
    exact ⟨fun h => (hX _ _ h.symm).symm, fun h => (hX _ _ h.symm).symm⟩

include hm in
/-- The parity of the grading of the marks does not depend on the choice or the state. -/
theorem markGrading_choiceDegree_mod_two (c : Fin w.length → Bool)
    (x : Equiv.Perm (Fin (size w))) :
    markGrading (choiceDegree w c) x % 2 = markGrading (choiceDegree w (orientedChoice w)) 1 % 2 := by
  have key : ∀ s : Finset (Fin w.length),
      markGrading (choiceDegree w fun t => decide (t ∈ s)) 1 % 2 =
        markGrading (choiceDegree w fun _ => false) 1 % 2 := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert t s ht ih =>
      have h := (blockGrid w ℚ hm).markGrading_turnDegree_update (diagram w (oriented w)).markDegree
        (isTurned_blockGrid w ℚ hm).interior (fun t' => decide (t' ∈ s)) t 1
      simp only [turnDegree_blockGrid] at h
      rw [show update (fun t' => decide (t' ∈ s)) t false = fun t' => decide (t' ∈ s) by
          rw [update_eq_self_iff]; simp [ht],
        show update (fun t' => decide (t' ∈ s)) t true = fun t' => decide (t' ∈ insert t s) from
          funext fun t' => by rcases eq_or_ne t' t with rfl | hne <;> simp [*]] at h
      omega
  have hc : ∀ d : Fin w.length → Bool, markGrading (choiceDegree w d) 1 % 2 =
      markGrading (choiceDegree w fun _ => false) 1 % 2 := fun d => by
    have h := key (univ.filter fun t => d t = true)
    simpa using h
  rw [markGrading_mod_two w c x 1, hc c, hc (orientedChoice w)]

/-- **The designed grid is graded turned**, the constant being the parity of the gradings. -/
theorem isGradedTurned_blockGrid :
    (blockGrid w ℚ hm).IsGradedTurned (orientedChoice w) (diagram w (oriented w)).markDegree
      (familyGrading w) (-(markGrading (choiceDegree w (orientedChoice w)) 1 % 2)) where
  turned := isTurned_blockGrid w ℚ hm
  orient := by
    rw [turnDegree_blockGrid, choiceDegree]
    congr 2
    funext t
    cases h : sgn w t <;> simp [h]
  homogeneous p hp := by
    show (outsideWeight w ℚ p).IsHomogeneous _
    rw [outsideWeight_of_notMem w ℚ (oriented w) hp]
    exact (isMergedVertex_nil w).isHomogeneous p
  grading c x := by
    have h := markGrading_choiceDegree_mod_two w hm c x
    rw [turnDegree_blockGrid, familyGrading]
    omega

/-- **The family of the designed grid is graded.** -/
theorem isGraded_family (S : SignAssignment (size w)) :
    ((blockGrid w ℚ hm).family S).IsGraded (familyGrading w) :=
  (isGradedTurned_blockGrid w hm).isGraded_family S

end BraidGrid

end Grid
