import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Lift
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Walks

/-!
# A chart of bands

A closed path off the loops can be flipped down either to a new loop or to a cycle of two edges
with one leg on each side, along which the graph is cut into two loops. The flips used keep all
the loops, so those of a cut graph are flips of the graph before it. Repeating this gives a chart
that successive cuts turn into trees whose leaves are loops.

## Main definitions

* `ConjectureProofs.FGDuality.Cut.AwayWord`: a word of flips that keep the loops.
* `ConjectureProofs.FGDuality.Cut.CutsToTree`: successive cuts end in trees with loops as
  leaves.

## Main results

* `exists_cutsToTree`: every graph has such a chart.
-/

namespace ConjectureProofs.FGDuality.Cut

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

variable {E : Type*}

/-- The edge `k` is not a loop and no loop starts at one of its two vertices. -/
def LoopsAway (Γ : TrivalentRibbonGraph E) (k : E) : Prop :=
  ¬ Γ.IsLoop k ∧ ∀ b, ¬ Γ.IsLoop (Γ.rot (k, b)).1 ∧ ¬ Γ.IsLoop (Γ.rot (Γ.rot (k, b))).1

/-- An edge of a closed path off the loops has no loop at its vertices. -/
theorem IsWalk.loopsAway {Γ : TrivalentRibbonGraph E} {n : ℕ} {f : ℕ → E × Bool}
    (h : IsWalk Γ n f) (k : ℕ) : LoopsAway Γ (f k).1 := by
  refine ⟨h.not_loop k, fun b => ?_⟩
  have hv : SameVertex Γ (f k) ((f k).1, b) ∨ SameVertex Γ (otherEnd (f k)) ((f k).1, b) := by
    obtain ⟨e, c⟩ := f k
    cases b <;> cases c <;>
      first | exact Or.inl (SameVertex.refl Γ _) | exact Or.inr (SameVertex.refl Γ _)
  exact ⟨h.not_isLoop_rot k (hv.imp SameVertex.rot SameVertex.rot),
    h.not_isLoop_rot k (hv.imp (fun e => e.rot.rot) fun e => e.rot.rot)⟩

variable [DecidableEq E]

/-- A word of flips at edges that have no loop at their vertices. -/
def AwayWord (Γ : TrivalentRibbonGraph E) : List E → Prop
  | [] => True
  | k :: w => LoopsAway Γ k ∧ AwayWord (Γ.flip k) w

/-- Two such words one after the other form such a word. -/
theorem AwayWord.append {Γ : TrivalentRibbonGraph E} {v w : List E} (hv : AwayWord Γ v)
    (hw : AwayWord (flips Γ v) w) : AwayWord Γ (v ++ w) := by
  induction v generalizing Γ with
  | nil => exact hw
  | cons k v ih => exact ⟨hv.1, ih hv.2 hw⟩

/-- A flip away from the loops keeps them. -/
theorem LoopsAway.isLoop_flip {Γ : TrivalentRibbonGraph E} {k l : E} (h : LoopsAway Γ k)
    (hl : Γ.IsLoop l) : (Γ.flip k).IsLoop l := by
  have hne : ∀ z : E × Bool, ¬ Γ.IsLoop z.1 → ∀ b, (l, b) ≠ z := fun z hz b e => hz (e ▸ hl)
  have same : ∀ b, (Γ.flip k).rot (l, b) = Γ.rot (l, b) := fun b =>
    flip_rot_of_ne Γ k _ (hne (k, false) h.1 b) (hne (k, true) h.1 b) (hne _ (h.2 false).1 b)
      (hne _ (h.2 false).2 b) (hne _ (h.2 true).1 b) (hne _ (h.2 true).2 b)
  unfold TrivalentRibbonGraph.IsLoop at hl ⊢
  rwa [same, same]

section Lift

variable {Γ Γ' : TrivalentRibbonGraph E} {z₀ z₁ : E} {leg : Bool → E × Bool}

omit [DecidableEq E] in
/-- Both sides of a cut cycle are loops. -/
theorem isLoop_cut (hc : IsCut Γ Γ' z₀ z₁ leg) : Γ'.IsLoop z₀ ∧ Γ'.IsLoop z₁ :=
  ⟨Or.inr (hc.cut_rot_loop false), Or.inr (hc.cut_rot_loop true)⟩

omit [DecidableEq E] in
/-- The loops of a graph are loops of the cut graph. -/
theorem isLoop_of_isCut (hc : IsCut Γ Γ' z₀ z₁ leg) {l : E} (hl : Γ.IsLoop l) : Γ'.IsLoop l := by
  have n0 : l ≠ z₀ := by
    rintro rfl
    rcases hl with e | e <;> rw [hc.rot_first] at e
    · exact (hc.leg_fst_ne false).1 (congrArg Prod.fst e)
    · exact (hc.leg_fst_ne true).1 (congrArg Prod.fst e)
  have n1 : l ≠ z₁ := by
    rintro rfl
    rcases hl with e | e <;> rw [hc.rot_second] at e <;> exact hc.ne (congrArg Prod.fst e)
  have nl : ∀ b i, (l, b) ≠ leg i := by
    intro b i e
    have h' : Γ.rot (leg i) = otherEnd (leg i) ∨ Γ.rot (otherEnd (leg i)) = leg i :=
      (Reversal.isLoop_iff_rot Γ _).1 (by rw [← e]; exact hl)
    rcases h' with h' | h'
    · rw [hc.rot_leg, ← e] at h'
      exact n1 (congrArg Prod.fst h').symm
    · have := Γ.rot.injective (h'.trans (hc.rot_first i).symm)
      rw [← e] at this
      exact n0 (congrArg Prod.fst this)
  have same : ∀ b, Γ'.rot (l, b) = Γ.rot (l, b) := fun b => hc.rot_eq _ n0 n1 (nl b)
  unfold TrivalentRibbonGraph.IsLoop at hl ⊢
  rwa [same, same]

/-- **A flip of the cut graph away from its loops is a flip of the graph.** -/
theorem isCut_flip (hc : IsCut Γ Γ' z₀ z₁ leg) {k : E} (h : LoopsAway Γ' k) :
    IsCut (Γ.flip k) (Γ'.flip k) z₀ z₁ leg ∧ LoopsAway Γ k := by
  obtain ⟨l0, l1⟩ := isLoop_cut hc
  have off : ∀ d : E × Bool, ¬ Γ'.IsLoop d.1 → ¬ Γ'.IsLoop (Γ'.rot d).1 →
      d.1 ≠ z₀ ∧ d.1 ≠ z₁ ∧ (∀ i, d ≠ leg i) ∧ Γ'.rot d = Γ.rot d := by
    intro d hd hr
    have n0 : d.1 ≠ z₀ := fun e => hd (e ▸ l0)
    have n1 : d.1 ≠ z₁ := fun e => hd (e ▸ l1)
    have nl : ∀ i, d ≠ leg i := by
      intro i e
      rw [e, hc.cut_rot_leg] at hr
      cases i
      · exact hr l0
      · exact hr l1
    exact ⟨n0, n1, nl, hc.rot_eq d n0 n1 nl⟩
  have ha : ∀ b, (k : E) ≠ z₀ ∧ k ≠ z₁ ∧ (∀ i, (k, b) ≠ leg i) ∧
      Γ'.rot (k, b) = Γ.rot (k, b) := fun b => off (k, b) h.1 (h.2 b).1
  have hp : ∀ b, (Γ.rot (k, b)).1 ≠ z₀ ∧ (Γ.rot (k, b)).1 ≠ z₁ ∧
      (∀ i, Γ.rot (k, b) ≠ leg i) ∧ Γ'.rot (Γ.rot (k, b)) = Γ.rot (Γ.rot (k, b)) := fun b =>
    off _ ((ha b).2.2.2 ▸ (h.2 b).1) ((ha b).2.2.2 ▸ (h.2 b).2)
  have hq : ∀ b, (Γ.rot (Γ.rot (k, b))).1 ≠ z₀ ∧ (Γ.rot (Γ.rot (k, b))).1 ≠ z₁ ∧
      (∀ i, Γ.rot (Γ.rot (k, b)) ≠ leg i) ∧
      Γ'.rot (Γ.rot (Γ.rot (k, b))) = Γ.rot (Γ.rot (Γ.rot (k, b))) := fun b => by
    refine off _ ?_ ?_
    · rw [← (hp b).2.2.2, ← (ha b).2.2.2]
      exact (h.2 b).2
    · rw [← (hp b).2.2.2, ← (ha b).2.2.2, Γ'.rot_rot_rot]
      exact h.1
  have away : LoopsAway Γ k :=
    ⟨fun e => h.1 (isLoop_of_isCut hc e),
      fun b => ⟨fun e => (h.2 b).1 ((ha b).2.2.2 ▸ isLoop_of_isCut hc e),
        fun e => (h.2 b).2 ((ha b).2.2.2 ▸ (hp b).2.2.2 ▸ isLoop_of_isCut hc e)⟩⟩
  have keep : ∀ d : E × Bool, (∀ b, d ≠ (k, b) ∧ d ≠ Γ.rot (k, b) ∧ d ≠ Γ.rot (Γ.rot (k, b))) →
      (Γ.flip k).rot d = Γ.rot d ∧ (Γ'.flip k).rot d = Γ'.rot d := fun d hd => by
    refine ⟨flip_rot_of_ne Γ k d (hd false).1 (hd true).1 (hd false).2.1 (hd false).2.2
      (hd true).2.1 (hd true).2.2, flip_rot_of_ne Γ' k d (hd false).1 (hd true).1 ?_ ?_ ?_ ?_⟩ <;>
      simp only [(ha false).2.2.2, (ha true).2.2.2, (hp false).2.2.2, (hp true).2.2.2] <;>
      first | exact (hd false).2.1 | exact (hd false).2.2 | exact (hd true).2.1 |
        exact (hd true).2.2
  have keepz : ∀ d : E × Bool, (d.1 = z₀ ∨ d.1 = z₁ ∨ ∃ i, d = leg i) →
      (Γ.flip k).rot d = Γ.rot d ∧ (Γ'.flip k).rot d = Γ'.rot d := by
    refine fun d hd => keep d fun b => ⟨?_, ?_, ?_⟩ <;> rintro rfl <;>
      rcases hd with e | e | ⟨i, e⟩
    · exact (ha b).1 e
    · exact (ha b).2.1 e
    · exact (ha b).2.2.1 i e
    · exact (hp b).1 e
    · exact (hp b).2.1 e
    · exact (hp b).2.2.1 i e
    · exact (hq b).1 e
    · exact (hq b).2.1 e
    · exact (hq b).2.2.1 i e
  have hloop : ∀ i : Bool, (cond i z₁ z₀) = z₀ ∨ (cond i z₁ z₀) = z₁ := fun i => by
    cases i <;> simp
  refine ⟨⟨hc.ne, hc.leg_fst_ne, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_,
    fun i => ?_, fun d d0 d1 dl => ?_⟩, away⟩
  · rw [(keepz _ (Or.inl rfl)).1, hc.rot_first]
  · rw [(keepz _ (Or.inr (Or.inr ⟨i, rfl⟩))).1, hc.rot_leg]
  · rw [(keepz _ (Or.inr (Or.inl rfl))).1, hc.rot_second]
  · rw [(keepz _ (Or.inr (Or.inr ⟨i, rfl⟩))).2, hc.cut_rot_leg]
  · rw [(keepz _ ((hloop i).imp_right Or.inl)).2, hc.cut_rot_loop]
  · rw [(keepz _ ((hloop i).imp_right Or.inl)).2, hc.cut_rot_loop']
  · obtain ⟨f1, f2, f3, f4, f5, f6⟩ := flip_rot Γ k away.1
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := flip_rot Γ' k h.1
    simp only [(ha false).2.2.2, (ha true).2.2.2, (hp false).2.2.2, (hp true).2.2.2]
      at g1 g2 g3 g4 g5 g6
    by_cases h1 : d = (k, false)
    · rw [h1, f1, g1]
    by_cases h2 : d = (k, true)
    · rw [h2, f4, g4]
    by_cases h3 : d = Γ.rot (k, false)
    · rw [h3, f6, g6]
    by_cases h4 : d = Γ.rot (Γ.rot (k, false))
    · rw [h4, f2, g2]
    by_cases h5 : d = Γ.rot (k, true)
    · rw [h5, f3, g3]
    by_cases h6 : d = Γ.rot (Γ.rot (k, true))
    · rw [h6, f5, g5]
    obtain ⟨e, e'⟩ := keep d fun b => by
      cases b
      · exact ⟨h1, h3, h4⟩
      · exact ⟨h2, h5, h6⟩
    rw [e, e', hc.rot_eq d d0 d1 dl]

/-- **A word of the cut graph away from its loops is a word of the graph.** -/
theorem isCut_flips (hc : IsCut Γ Γ' z₀ z₁ leg) {w : List E} (hw : AwayWord Γ' w) :
    AwayWord Γ w ∧ IsCut (flips Γ w) (flips Γ' w) z₀ z₁ leg := by
  induction w generalizing Γ Γ' with
  | nil => exact ⟨trivial, hc⟩
  | cons k w ih =>
    obtain ⟨hc', ha⟩ := isCut_flip hc hw.1
    exact ⟨⟨ha, (ih hc' hw.2).1⟩, (ih hc' hw.2).2⟩

end Lift

/-- A cycle of two edges whose second edge comes just before the first at both vertices can be
cut. -/
theorem exists_isCut (Γ : TrivalentRibbonGraph E) {z₀ z₁ : E} (hne : z₀ ≠ z₁)
    (h : ∀ i, Γ.rot (z₁, i) = (z₀, i)) : ∃ Γ' leg, IsCut Γ Γ' z₀ z₁ leg := by
  set σ : Equiv.Perm (E × Bool) := Equiv.swap (z₁, false) (z₀, true) with hσ
  have fix : ∀ d : E × Bool, d ≠ (z₁, false) → d ≠ (z₀, true) → σ d = d := fun d a b =>
    Equiv.swap_apply_of_ne_of_ne a b
  have hr : ∀ d, (Γ.conj σ).rot d = σ (Γ.rot (σ d)) := fun d => by
    simp [hσ, TrivalentRibbonGraph.conj]
  have hleg : ∀ i, Γ.rot (Γ.rot (z₀, i)) = (z₁, i) := fun i => by
    rw [← h i, Γ.rot_rot_rot]
  have lne : ∀ i, (Γ.rot (z₀, i)).1 ≠ z₀ ∧ (Γ.rot (z₀, i)).1 ≠ z₁ := by
    refine fun i => ⟨fun e => ?_, fun e => ?_⟩
    · have e' : Γ.rot (z₀, i) = (z₀, (Γ.rot (z₀, i)).2) := Prod.ext e rfl
      exact hne (congrArg Prod.fst (Γ.rot.injective (e'.trans (h _).symm)))
    · have e' : Γ.rot (z₀, i) = (z₁, (Γ.rot (z₀, i)).2) := Prod.ext e rfl
      have h2 := hleg i
      rw [e', h] at h2
      exact hne (congrArg Prod.fst h2)
  have sleg : ∀ i, σ (Γ.rot (z₀, i)) = Γ.rot (z₀, i) := fun i =>
    fix _ (fun e => (lne i).2 (congrArg Prod.fst e)) fun e => (lne i).1 (congrArg Prod.fst e)
  have sz0 : σ (z₀, false) = (z₀, false) := fix _ (fun e => hne (congrArg Prod.fst e)) (by simp)
  have sz1 : σ (z₁, true) = (z₁, true) := fix _ (by simp) (fun e => hne (congrArg Prod.fst e).symm)
  have sl : σ (z₀, true) = (z₁, false) := Equiv.swap_apply_right _ _
  have sr : σ (z₁, false) = (z₀, true) := Equiv.swap_apply_left _ _
  refine ⟨Γ.conj σ, fun i => Γ.rot (z₀, i), hne, lne, fun _ => rfl, hleg, h, fun i => ?_,
    fun i => ?_, fun i => ?_, fun d d0 d1 dl => ?_⟩
  · rw [hr, sleg, hleg]
    cases i
    · exact sr
    · exact sz1
  · rw [hr]
    cases i
    · rw [cond_false, sl, h, sz0]
    · rw [cond_true, sz1, h, sl]
  · rw [hr]
    cases i
    · rw [cond_false, sz0, sleg]
    · rw [cond_true, sr, sleg]
  · rw [hr, fix d (fun e => d1 (congrArg Prod.fst e)) fun e => d0 (congrArg Prod.fst e)]
    refine fix _ (fun e => dl false (Γ.rot.injective (e.trans (hleg false).symm))) fun e => ?_
    exact d1 (congrArg Prod.fst (Γ.rot.injective (e.trans (h true).symm)))

variable [Fintype E]

/-- The number of loops. -/
def loopCount (Γ : TrivalentRibbonGraph E) : ℕ :=
  (Finset.univ.filter Γ.IsLoop).card

/-- Some flips that keep the loops give a new loop, or a cycle whose cut has more loops. -/
def HasMoreLoops (Γ : TrivalentRibbonGraph E) : Prop :=
  ∃ w, AwayWord Γ w ∧ (loopCount Γ < loopCount (flips Γ w) ∨
    ∃ Γ' z₀ z₁ leg, IsCut (flips Γ w) Γ' z₀ z₁ leg ∧ loopCount Γ < loopCount Γ')

/-- A flip away from the loops does not lose a loop. -/
theorem loopCount_le_flip {Γ : TrivalentRibbonGraph E} {k : E} (h : LoopsAway Γ k) :
    loopCount Γ ≤ loopCount (Γ.flip k) :=
  Finset.card_le_card fun _ hl => Finset.mem_filter.2
    ⟨Finset.mem_univ _, h.isLoop_flip (Finset.mem_filter.1 hl).2⟩

/-- More loops can be reached from before such a flip if they can from after it. -/
theorem HasMoreLoops.of_flip {Γ : TrivalentRibbonGraph E} {k : E} (h : LoopsAway Γ k)
    (hp : HasMoreLoops (Γ.flip k)) : HasMoreLoops Γ := by
  obtain ⟨w, hw, hc⟩ := hp
  have hle := loopCount_le_flip h
  refine ⟨k :: w, ⟨h, hw⟩, hc.imp (lt_of_le_of_lt hle) ?_⟩
  rintro ⟨Γ', z₀, z₁, leg, hcut, hlt⟩
  exact ⟨Γ', z₀, z₁, leg, hcut, lt_of_le_of_lt hle hlt⟩

/-- A new loop gives more loops. -/
theorem loopCount_lt_of_new {Γ Δ : TrivalentRibbonGraph E} {l : E}
    (hkeep : ∀ e, Γ.IsLoop e → Δ.IsLoop e) (hl : ¬ Γ.IsLoop l) (hl' : Δ.IsLoop l) :
    loopCount Γ < loopCount Δ := by
  refine Finset.card_lt_card ⟨fun e he => Finset.mem_filter.2
    ⟨Finset.mem_univ _, hkeep e (Finset.mem_filter.1 he).2⟩, fun hsub => ?_⟩
  exact hl (Finset.mem_filter.1 (hsub (Finset.mem_filter.2 ⟨Finset.mem_univ l, hl'⟩))).2

variable {Γ : TrivalentRibbonGraph E} {n : ℕ} {f : ℕ → E × Bool}

/-- A cycle of two edges whose ends are named alike gives a cut. -/
theorem IsShortest.hasMoreLoops_band (h : IsShortest Γ 2 f) (hL : f 1 = Γ.left (f 0))
    (hR : f 2 = Γ.right (f 1)) (hb : (f 1).2 = !(f 0).2) : HasMoreLoops Γ := by
  rw [h.toIsWalk.apply_self] at hR
  have r1 : Γ.rot (f 1) = otherEnd (f 0) := by rw [hL, rot_left]
  have r0 : Γ.rot (otherEnd (f 1)) = f 0 := by rw [hR, right_apply]
  have hne : (f 0).1 ≠ (f 1).1 := by
    intro e
    by_cases hf : (f 1).2 = (f 0).2
    · rw [hb] at hf
      exact Bool.not_ne_self _ hf
    · have e1 : f 1 = otherEnd (f 0) := Prod.ext e.symm hb
      exact Γ.rot_ne (f 1) (r1.trans e1.symm)
  have hz : ∀ i, Γ.rot ((f 1).1, i) = ((f 0).1, i) := by
    intro i
    by_cases hi : i = (f 1).2
    · subst hi
      exact r1.trans (Prod.ext rfl hb.symm)
    · have hi' : i = !(f 1).2 := Bool.eq_not.2 hi
      subst hi'
      exact r0.trans (Prod.ext rfl (by rw [hb, Bool.not_not]))
  obtain ⟨Γ', leg, hc⟩ := exists_isCut Γ hne hz
  exact ⟨[], trivial, Or.inr ⟨Γ', _, _, leg, hc,
    loopCount_lt_of_new (fun _ => isLoop_of_isCut hc) (h.not_loop 0) (isLoop_cut hc).1⟩⟩

/-- A shortest path of two edges gives more loops. -/
theorem IsShortest.hasMoreLoops_two (h : IsShortest Γ 2 f) : HasMoreLoops Γ := by
  have key : ∀ g, IsShortest Γ 2 g → g 1 = Γ.left (g 0) → HasMoreLoops Γ := by
    intro g hg hL
    have haway : LoopsAway Γ (g 1).1 := hg.toIsWalk.loopsAway 1
    rcases hg.step 1 with hL' | hR
    · refine ⟨[(g 1).1], ⟨haway, trivial⟩, Or.inl ?_⟩
      refine loopCount_lt_of_new (l := (g 0).1) (fun _ => haway.isLoop_flip) (hg.not_loop 0) ?_
      refine (Reversal.isLoop_iff_rot _ _).2 (Or.inl ?_)
      obtain ⟨-, g2, -⟩ : (Γ.flip (g 1).1).rot _ = _ ∧ (Γ.flip (g 1).1).rot _ = _ ∧
          (Γ.flip (g 1).1).rot _ = _ :=
        (flip_vertices Γ _ (u := otherEnd (g 1)) rfl (hg.not_loop 1)).1
      have hp : Γ.rot (g 1) = otherEnd (g 0) := by rw [hL, rot_left]
      have hs : Γ.rot (Γ.rot (otherEnd (g 1))) = g 2 := by
        rw [← rot_left Γ (g 1), ← hL', Γ.rot_rot_rot]
      rw [otherEnd_otherEnd_eq, hp, hs, hg.toIsWalk.apply_self] at g2
      exact g2
    · by_cases hb : (g 1).2 = !(g 0).2
      · exact hg.hasMoreLoops_band hL hR hb
      obtain ⟨hw, t1, t2⟩ := hg.exchange hL hR
      set g' : ℕ → E × Bool := fun i => if i % 2 = 1 then otherEnd (g 1) else g i with hg'
      refine HasMoreLoops.of_flip haway ?_
      have hs : IsShortest (Γ.flip (g 1).1) 2 g' := ⟨hw, fun m u hu => hu.two_le⟩
      refine (hs.shift 1).hasMoreLoops_band ?_ ?_ ?_
      · simpa [hg'] using t2
      · simpa [hg', hg.periodic 1, hg.toIsWalk.apply_self] using t1
      · have hb' : (g 1).2 = (g 0).2 := by simpa using hb
        simp [hg', hg.toIsWalk.apply_self, otherEnd, hb']
  rcases h.step 0 with hL | hR
  · exact key f h hL
  rcases h.step 1 with hL | hR'
  · exact key _ (h.shift 1) hL
  have haway : LoopsAway Γ (f 1).1 := h.toIsWalk.loopsAway 1
  refine ⟨[(f 1).1], ⟨haway, trivial⟩, Or.inl ?_⟩
  refine loopCount_lt_of_new (l := (f 0).1) (fun _ => haway.isLoop_flip) (h.not_loop 0) ?_
  refine (Reversal.isLoop_iff_rot _ _).2 (Or.inr ?_)
  obtain ⟨-, g2, -⟩ := (flip_vertices Γ _ rfl (h.not_loop 1)).1
  have hq : Γ.rot (Γ.rot (f 1)) = otherEnd (f 0) := by
    rw [hR, right_apply, Γ.rot_rot_rot]
  rw [hq, ← right_apply Γ (f 1), ← hR', h.toIsWalk.apply_self] at g2
  exact g2

/-- **A closed path off the loops gives more loops.** -/
theorem IsWalk.hasMoreLoops (h : IsWalk Γ n f) : HasMoreLoops Γ := by
  induction n using Nat.strong_induction_on generalizing Γ f with
  | _ n ih =>
    have small : ∀ {Δ : TrivalentRibbonGraph E} {g : ℕ → E × Bool}, IsWalk Δ n g →
        ¬ IsShortest Δ n g → HasMoreLoops Δ := by
      intro Δ g hg hns
      obtain ⟨m, u, hu, hlt⟩ : ∃ m u, IsWalk Δ m u ∧ m < n := by
        by_contra hcon
        push Not at hcon
        exact hns ⟨hg, hcon⟩
      exact ih m hlt hu
    rcases (by have := h.two_le; omega : n = 2 ∨ 3 ≤ n) with rfl | hn
    · exact (⟨h, fun m u hu => hu.two_le⟩ : IsShortest Γ 2 f).hasMoreLoops_two
    have pair : ∀ {Δ : TrivalentRibbonGraph E} {g : ℕ → E × Bool}, IsWalk Δ n g → ∀ k,
        (g (k + 1) = Δ.left (g k) ∧ g (k + 2) = Δ.left (g (k + 1)) ∨
          g (k + 1) = Δ.right (g k) ∧ g (k + 2) = Δ.right (g (k + 1))) → HasMoreLoops Δ := by
      intro Δ g hg k hturn
      by_cases hs : IsShortest Δ n g
      · exact .of_flip ((hg.shift k).loopsAway 1) (ih _ (by omega) ((hs.shift k).shorten hn hturn))
      · exact small hg hs
    by_cases hs : IsShortest Γ n f
    swap
    · exact small h hs
    by_cases hp : ∃ k, (f (k + 1) = Γ.left (f k) ∧ f (k + 2) = Γ.left (f (k + 1))) ∨
        (f (k + 1) = Γ.right (f k) ∧ f (k + 2) = Γ.right (f (k + 1)))
    · obtain ⟨k, hk⟩ := hp
      exact pair h k hk
    push Not at hp
    obtain ⟨s, hsL⟩ : ∃ s, f (s + 1) = Γ.left (f s) := by
      rcases h.step 0 with e | e
      · exact ⟨0, e⟩
      · exact ⟨1, (h.step 1).resolve_right ((hp 0).2 e)⟩
    set g : ℕ → E × Bool := fun i => f (s + i) with hg
    have hgs : IsShortest Γ n g := hs.shift s
    have hL : g 1 = Γ.left (g 0) := hsL
    have hR : g 2 = Γ.right (g 1) := (h.step (s + 1)).resolve_left ((hp s).1 hsL)
    obtain ⟨hw, t1, -⟩ := hgs.exchange hL hR
    have hlast : g n = Γ.right (g (n - 1)) := by
      refine (congrArg g (show n = n - 1 + 1 by omega)).trans
        ((hgs.step (n - 1)).resolve_left fun e => ?_)
      · have h' := (hp (s + (n - 1))).1 e
        refine h' ?_
        show f _ = Γ.left (f _)
        rw [show s + (n - 1) + 2 = s + 1 + n by omega, show s + (n - 1) + 1 = s + n by omega,
          h.periodic, h.periodic]
        exact hsL
    obtain ⟨-, tr⟩ := hgs.turns_flip hn (j := n - 1) (by omega) (by omega)
    refine .of_flip (hgs.toIsWalk.loopsAway 1) (pair hw (n - 1) (Or.inr ⟨?_, ?_⟩))
    · simp only [show n - 1 + 1 = n by omega, Nat.mod_self,
        Nat.mod_eq_of_lt (show n - 1 < n by omega), show n - 1 ≠ 1 by omega, zero_ne_one, if_false]
      rw [tr]
      exact hlast
    · simp only [show n - 1 + 1 = n by omega, show n - 1 + 2 = n + 1 by omega, Nat.mod_self,
        Nat.add_mod_left, Nat.mod_eq_of_lt (show 1 < n by omega), zero_ne_one, if_false, if_pos,
        hgs.toIsWalk.apply_self]
      exact t1

/-- Successive cuts of the graph end in trees whose leaves are loops. -/
inductive CutsToTree : TrivalentRibbonGraph E → Prop
  | tree {Γ : TrivalentRibbonGraph E} : IsLoopTree Γ → CutsToTree Γ
  | cut {Γ Γ' : TrivalentRibbonGraph E} {z₀ z₁ : E} {leg : Bool → E × Bool} :
      IsCut Γ Γ' z₀ z₁ leg → CutsToTree Γ' → CutsToTree Γ

/-- **A chart of bands.** Some flips that keep the loops give a chart that successive cuts turn
into trees with loops as leaves. -/
theorem exists_cutsToTree (Γ : TrivalentRibbonGraph E) :
    ∃ w, AwayWord Γ w ∧ CutsToTree (flips Γ w) := by
  induction hm : Fintype.card E - loopCount Γ using Nat.strong_induction_on generalizing Γ with
  | _ m ih =>
    have hub : ∀ Δ : TrivalentRibbonGraph E, loopCount Δ ≤ Fintype.card E := fun Δ =>
      Finset.card_le_univ _
    rcases exists_isWalk_or_isLoopTree Γ with ⟨n, f, hf⟩ | ht
    swap
    · exact ⟨[], trivial, .tree ht⟩
    obtain ⟨w, hw, hlt | ⟨Γ', z₀, z₁, leg, hc, hlt⟩⟩ := hf.hasMoreLoops
    · obtain ⟨u, hu, hcut⟩ := ih _ (by have := hub (flips Γ w); omega) (flips Γ w) rfl
      exact ⟨w ++ u, hw.append hu, by rwa [flips_append]⟩
    · obtain ⟨u, hu, hcut⟩ := ih _ (by have := hub Γ'; omega) Γ' rfl
      obtain ⟨hu', hc'⟩ := isCut_flips hc hu
      exact ⟨w ++ u, hw.append hu', by rw [flips_append]; exact .cut hc' hcut⟩

end ConjectureProofs.FGDuality.Cut
