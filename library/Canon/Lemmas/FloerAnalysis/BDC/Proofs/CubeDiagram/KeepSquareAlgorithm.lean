import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.KeepSquareStack

/-!
# The algorithm keeps given squares

In a class of planar covered square maps closed under fingers and slides that track darts, all
unmarked faces can be made bigons and squares so that given squares between marked faces become
stacks of squares whose inner rungs start at new darts.

## Main results

* `Canon.Floer.Heegaard.SquareMap.exists_half_le_two_isKeptSquare`.
-/

open Function

noncomputable section

namespace Canon.Floer.Heegaard.SquareMap

variable {D ι : Type} {x x' z z' : ι → D}

/-- With a bad face moves lower the complexity and keep the squares. -/
theorem exists_trackedStep_complexity_lt {P : Σ L : SquareMap, D → L.Dart} (hpl : P.1.IsPlanar)
    (hcov : P.1.IsCovered) (hbad : ∃ y, P.1.IsBad y)
    (hk : ∀ i, P.1.IsKeptSquare (Set.range P.2) (P.2 (x i)) (P.2 (x' i)) (P.2 (z i)) (P.2 (z' i))) :
    ∃ Q : Σ L : SquareMap, D → L.Dart,
      Relation.ReflTransGen (TrackedStep (Set.range x ∪ Set.range z)) P Q ∧
      Q.1.complexity < P.1.complexity ∧ ∀ i, Q.1.IsKeptSquare (Set.range Q.2)
        (Q.2 (x i)) (Q.2 (x' i)) (Q.2 (z i)) (Q.2 (z' i)) := by
  obtain ⟨M, lab⟩ := P
  obtain ⟨t, ht⟩ := exists_isPivot hcov hbad
  have hK : ∀ y ∈ Set.range x ∪ Set.range z, ¬ ∃ q, betaEnd t q = lab y := by
    rintro y (⟨i, rfl⟩ | ⟨i, rfl⟩)
    exacts [(ht.notMem_betaEnd hcov (hk i)).1, (ht.notMem_betaEnd hcov (hk i)).2]
  rcases exists_finger_or_slide hpl ht.isBad (M.dist t) with
    ⟨j, N, hj, hjn, hN, hne⟩ | ⟨j, N, hjn, hN, hret⟩
  · have ha : M.CanPush t (M.pushEdges t j N) :=
      hN.canPush (not_isPassable_corner ht.isBad j) le_rfl (parity_corner t j)
        (fun hm => ht.isBad.1 ((sameFace_corner t j).marked_iff.2 hm)) ht.isBad.1
    have hlt := IsPivot.complexity_push_lt ht hN ha hne hj hjn hcov
    refine ⟨_, ht.reflTransGen_trackedStep_push hN hne ha lab hK, hlt, fun i => ?_⟩
    have := ht.isKeptSquare_push hN ha hcov hlt (hk i)
    erw [← Set.range_comp] at this
    exact this
  · have hs := ht.canSlide hN hret hjn
    have hlt := IsPivot.complexity_slide_lt ht hN hret hjn hs hcov
    refine ⟨⟨M.slide t _ hs, fun y => .inl (lab y)⟩, .single (Or.inr ⟨t, _, hs,
      ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => .rfl⟩,
      hK, fun _ => rfl⟩), hlt, fun i => ?_⟩
    have := ht.isKeptSquare_slide hN hret hs hcov hlt (hk i)
    erw [← Set.range_comp] at this
    exact this

/-- In a class of planar covered maps closed under the moves the unmarked faces can be made
bigons and squares, the given squares being kept as stacks. -/
theorem exists_half_le_two_isKeptSquare (P : (Σ L : SquareMap, D → L.Dart) → Prop)
    (hstep : ∀ M N, P M → TrackedStep (Set.range x ∪ Set.range z) M N → P N)
    (hreg : ∀ M, P M → M.1.IsPlanar ∧ M.1.IsCovered) (M : Σ L : SquareMap, D → L.Dart) (hM : P M)
    (hk : ∀ i, M.1.IsKeptSquare (Set.range M.2) (M.2 (x i)) (M.2 (x' i)) (M.2 (z i)) (M.2 (z' i))) :
    ∃ N, P N ∧ (∀ y, ¬ N.1.marked y → N.1.half y ≤ 2) ∧ ∀ i, N.1.IsKeptSquare (Set.range N.2)
      (N.2 (x i)) (N.2 (x' i)) (N.2 (z i)) (N.2 (z' i)) := by
  have hclosed : ∀ {A B}, Relation.ReflTransGen (TrackedStep (Set.range x ∪ Set.range z)) A B →
      P A → P B := fun h hA => by
    induction h with
    | refl => exact hA
    | tail _ h ih => exact hstep _ _ ih h
  suffices key : ∀ c, ∀ M : Σ L : SquareMap, D → L.Dart, P M → M.1.complexity = c →
      (∀ i, M.1.IsKeptSquare (Set.range M.2) (M.2 (x i)) (M.2 (x' i)) (M.2 (z i)) (M.2 (z' i))) →
      ∃ N, P N ∧ (∀ y, ¬ N.1.marked y → N.1.half y ≤ 2) ∧ ∀ i, N.1.IsKeptSquare (Set.range N.2)
        (N.2 (x i)) (N.2 (x' i)) (N.2 (z i)) (N.2 (z' i)) from key _ M hM rfl hk
  intro c
  induction c using WellFoundedLT.induction with
  | _ c ih =>
    intro M hM hc hk
    by_cases hbad : ∃ y, M.1.IsBad y
    · obtain ⟨N, hMN, hlt, hk'⟩ :=
        exists_trackedStep_complexity_lt (hreg M hM).1 (hreg M hM).2 hbad hk
      exact ih _ (hc ▸ hlt) N (hclosed hMN hM) rfl hk'
    · push Not at hbad
      exact ⟨M, hM, fun y hy => not_lt.1 fun h => hbad y ⟨hy, h⟩, hk⟩

end Canon.Floer.Heegaard.SquareMap

end
