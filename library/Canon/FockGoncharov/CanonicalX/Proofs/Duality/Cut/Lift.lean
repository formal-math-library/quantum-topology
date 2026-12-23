import Canon.FockGoncharov.CanonicalX.Proofs.Duality.AtomicA.Segments
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Tropical

/-!
# The segment criterion of a graph cut along a cycle of two edges

A cycle of two edges `z₀, z₁` with one leg on each side is replaced by two loops, one at each
leg. For coordinates `m` that are not positive on `z₀` and have a non-negative sum `b` on the
cycle, the cut point has the coordinate `b` on both loops and the old ones elsewhere. A segment
of a leaf that never runs from one leg to the other is a segment of the cut point; one that does
is cut at the legs into such segments and a winding around the cycle.

## Main results

* `IsCut.rightLeftNonpos`: the segment criterion passes from the cut graph to the graph.
-/

namespace ConjectureProofs.FGDuality

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

variable {E : Type*}

/-- The graph `Γ'` is `Γ` with the cycle of the two edges `z₀, z₁` replaced by two loops: the
loop at the leg `leg false` is named `z₀`, the one at `leg true` is named `z₁`. -/
structure IsCut (Γ Γ' : TrivalentRibbonGraph E) (z₀ z₁ : E) (leg : Bool → E × Bool) : Prop where
  /-- The two edges are different. -/
  ne : z₀ ≠ z₁
  /-- The legs do not lie on the cycle. -/
  leg_fst_ne : ∀ i, (leg i).1 ≠ z₀ ∧ (leg i).1 ≠ z₁
  /-- The leg follows the end of the first edge. -/
  rot_first : ∀ i, Γ.rot (z₀, i) = leg i
  /-- The end of the second edge follows the leg. -/
  rot_leg : ∀ i, Γ.rot (leg i) = (z₁, i)
  /-- The end of the first edge follows that of the second. -/
  rot_second : ∀ i, Γ.rot (z₁, i) = (z₀, i)
  /-- The loop follows the leg. -/
  cut_rot_leg : ∀ i, Γ'.rot (leg i) = (cond i z₁ z₀, true)
  /-- The second end of the loop follows the first. -/
  cut_rot_loop : ∀ i, Γ'.rot (cond i z₁ z₀, true) = (cond i z₁ z₀, false)
  /-- The leg follows the loop. -/
  cut_rot_loop' : ∀ i, Γ'.rot (cond i z₁ z₀, false) = leg i
  /-- The other vertices are untouched. -/
  rot_eq : ∀ d : E × Bool, d.1 ≠ z₀ → d.1 ≠ z₁ → (∀ i, d ≠ leg i) → Γ'.rot d = Γ.rot d

namespace IsCut

variable {Γ Γ' : TrivalentRibbonGraph E} {z₀ z₁ : E} {leg : Bool → E × Bool}

variable (hc : IsCut Γ Γ' z₀ z₁ leg)

include hc

/-- The turns into the cycle from a leg. -/
theorem turns_leg {d : E × Bool} {i : Bool} (hd : otherEnd d = leg i) :
    Γ.left d = (z₀, i) ∧ Γ.right d = (z₁, i) ∧
      Γ'.left d = (cond i z₁ z₀, false) ∧ Γ'.right d = (cond i z₁ z₀, true) :=
  ⟨(left_eq_iff _ _ _).2 ((hc.rot_first i).trans hd.symm),
    by rw [right_apply, hd, hc.rot_leg],
    (left_eq_iff _ _ _).2 ((hc.cut_rot_loop' i).trans hd.symm),
    by rw [right_apply, hd, hc.cut_rot_leg]⟩

/-- The turns on the cycle. -/
theorem turns_cycle (i : Bool) :
    Γ.left (z₀, i) = (z₁, !i) ∧ Γ.right (z₀, i) = leg (!i) ∧
      Γ.left (z₁, i) = leg (!i) ∧ Γ.right (z₁, i) = (z₀, !i) :=
  ⟨(left_eq_iff _ _ _).2 (hc.rot_second (!i)), hc.rot_first (!i),
    (left_eq_iff _ _ _).2 (hc.rot_leg (!i)), hc.rot_second (!i)⟩

/-- The turns out of a loop. -/
theorem turns_loop (i : Bool) :
    Γ'.right (cond i z₁ z₀, true) = leg i ∧ Γ'.left (cond i z₁ z₀, false) = leg i :=
  ⟨hc.cut_rot_loop' i, (left_eq_iff _ _ _).2 (hc.cut_rot_leg i)⟩

/-- The turns away from the cycle are the same and stay away from it. -/
theorem turns_off {d : E × Bool} (h0 : d.1 ≠ z₀) (h1 : d.1 ≠ z₁)
    (hl : ∀ i, otherEnd d ≠ leg i) :
    Γ'.left d = Γ.left d ∧ Γ'.right d = Γ.right d ∧ ((Γ.left d).1 ≠ z₀ ∧ (Γ.left d).1 ≠ z₁) ∧
      ((Γ.right d).1 ≠ z₀ ∧ (Γ.right d).1 ≠ z₁) := by
  have hr : Γ.rot (Γ.left d) = otherEnd d := rot_left Γ d
  have g0 : (Γ.left d).1 ≠ z₀ := fun h => hl (Γ.left d).2 (by
    rw [← hr, ← hc.rot_first, ← h])
  have g1 : (Γ.left d).1 ≠ z₁ := fun h => h0 (by
    have h2 : otherEnd d = (z₀, (Γ.left d).2) := by rw [← hr, ← hc.rot_second, ← h]
    exact congrArg Prod.fst h2)
  have gl : ∀ i, Γ.left d ≠ leg i := fun i h => h1 (by
    have h2 : otherEnd d = (z₁, i) := by rw [← hr, h, hc.rot_leg]
    exact congrArg Prod.fst h2)
  have r0 : (Γ.right d).1 ≠ z₀ := fun h => h1 (by
    have h2 : otherEnd d = (z₁, (Γ.right d).2) := Γ.rot.injective <| by
      rw [hc.rot_second, ← right_apply, ← h]
    exact congrArg Prod.fst h2)
  have r1 : (Γ.right d).1 ≠ z₁ := fun h => hl (Γ.right d).2 (Γ.rot.injective <| by
    rw [hc.rot_leg, ← right_apply, ← h])
  refine ⟨(left_eq_iff _ _ _).2 ((hc.rot_eq _ g0 g1 gl).trans hr), ?_, ⟨g0, g1⟩, r0, r1⟩
  rw [right_apply, right_apply]
  exact hc.rot_eq _ h0 h1 hl

variable [Fintype E] [DecidableEq E]

/-- **The segment criterion lifts from the cut graph.** The weight is arbitrary; on each loop it
is the sum over the cycle. The last hypothesis bounds the weight of the windings that can join
the two legs. -/
theorem rightLeftNonpos {m m' W W' : E → ℤ}
    (hb : 0 ≤ m z₀ + m z₁) (hz : m z₀ ≤ 0)
    (hm : ∀ e, e ≠ z₀ → e ≠ z₁ → m' e = m e) (hm₀ : m' z₀ = m z₀ + m z₁)
    (hm₁ : m' z₁ = m z₀ + m z₁)
    (hW : ∀ e, e ≠ z₀ → e ≠ z₁ → W' e = W e) (hW₀ : W' z₀ = W z₀ + W z₁)
    (hW₁ : W' z₁ = W z₀ + W z₁)
    (h' : RightLeftNonpos Γ' m' W')
    (hj : ∀ j : ℕ, (j : ℤ) * (m z₀ + m z₁) ≤ 2 * (m z₀ + m z₁) - m z₀ →
      W z₀ + j * (W z₀ + W z₁) ≤ 0) :
    RightLeftNonpos Γ m W := by
  set f := leafNext Γ m with hf
  set f' := leafNext Γ' m' with hf'
  have cons : ∀ s n, segmentSum Γ m W s (n + 1) = W s.1.1 + segmentSum Γ m W (f s) n := by
    intro s n
    rw [Nat.add_comm n 1]
    exact (segmentSum_add Γ m W s 0 n).trans (by rw [segmentSum_zero]; rfl)
  have cons' : ∀ s n, segmentSum Γ' m' W' s (n + 1) =
      W' s.1.1 + segmentSum Γ' m' W' (f' s) n := by
    intro s n
    rw [Nat.add_comm n 1]
    exact (segmentSum_add Γ' m' W' s 0 n).trans (by rw [segmentSum_zero]; rfl)
  have hloopm : ∀ i, m' (cond i z₁ z₀) = m z₀ + m z₁ := fun i => by
    cases i
    · exact hm₀
    · exact hm₁
  have hloopW : ∀ i, W' (cond i z₁ z₀) = W z₀ + W z₁ := fun i => by
    cases i
    · exact hW₀
    · exact hW₁
  have key : ∀ n : ℕ,
      (∀ s : (E × Bool) × ℤ, s.1.1 ≠ z₀ → s.1.1 ≠ z₁ → ∀ c : ℤ,
        (∀ k, (f'^[k] s).2 < 0 → c + segmentSum Γ' m' W' s k ≤ 0) →
          (f^[n] s).2 < 0 → c + segmentSum Γ m W s n ≤ 0) ∧
      ∀ (i : Bool) (w : ℤ) (j : ℕ), m z₀ ≤ w →
        (j = 0 ∨ m z₀ + j * (m z₀ + m z₁) ≤ w + (m z₀ + m z₁) ∧ w < m z₀ + m z₁) →
          (f^[n] ((z₀, i), w)).2 < 0 →
            j * (W z₀ + W z₁) + segmentSum Γ m W ((z₀, i), w) n ≤ 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    constructor
    · rintro ⟨d, u⟩ h0 h1 c hyp hn
      dsimp only at h0 h1
      by_cases hlegs : ∀ i, otherEnd d ≠ leg i
      · obtain ⟨el, er, ⟨l0, l1⟩, r0, r1⟩ := hc.turns_off h0 h1 hlegs
        rcases n with _ | n
        · simpa [segmentSum_zero, hW d.1 h0 h1] using hyp 0 hn
        have heq : f' (d, u) = f (d, u) ∧ (f (d, u)).1.1 ≠ z₀ ∧ (f (d, u)).1.1 ≠ z₁ := by
          rw [hf, hf']
          rcases lt_or_ge u 0 with hu | hu
          · rw [leafNext_of_neg Γ m hu, leafNext_of_neg Γ' m' hu, el, hm _ l0 l1]
            exact ⟨rfl, l0, l1⟩
          · rw [leafNext_of_nonneg Γ m hu, leafNext_of_nonneg Γ' m' hu, er, hm _ r0 r1]
            exact ⟨rfl, r0, r1⟩
        rw [cons, ← add_assoc]
        rw [Function.iterate_succ_apply] at hn
        refine (ih n n.lt_succ_self).1 _ heq.2.1 heq.2.2 _ (fun k hk => ?_) hn
        have h := hyp (k + 1) (by rwa [Function.iterate_succ_apply, heq.1])
        rwa [cons', heq.1, hW d.1 h0 h1, ← add_assoc] at h
      · obtain ⟨i, hi⟩ : ∃ i, otherEnd d = leg i := not_forall_not.1 hlegs
        obtain ⟨el, er, el', er'⟩ := hc.turns_leg hi
        obtain ⟨c0l, c0r, -, -⟩ := hc.turns_cycle i
        obtain ⟨-, -, c1l, c1r⟩ := hc.turns_cycle (!i)
        obtain ⟨-, c0r', -, -⟩ := hc.turns_cycle (!i)
        obtain ⟨-, -, c1l', c1r'⟩ := hc.turns_cycle i
        rw [Bool.not_not] at c1l c1r c0r'
        obtain ⟨lr, ll⟩ := hc.turns_loop i
        obtain ⟨g0, g1⟩ := hc.leg_fst_ne i
        rcases lt_or_ge u 0 with hu | hu
        · have hv : c + W d.1 ≤ 0 := by
            simpa [segmentSum_zero, hW d.1 h0 h1] using hyp 0 hu
          rcases n with _ | n
          · simpa [segmentSum_zero] using hv
          have e1 : f (d, u) = ((z₀, i), u + m z₀) := by rw [hf, leafNext_of_neg Γ m hu, el]
          have e1' : f' (d, u) = ((cond i z₁ z₀, false), u + (m z₀ + m z₁)) := by
            rw [hf', leafNext_of_neg Γ' m' hu, el', hloopm]
          rw [Function.iterate_succ_apply, e1] at hn
          rw [cons, e1]
          have hW0 : W z₀ ≤ 0 := by simpa using hj 0 (by omega)
          rcases n with _ | n
          · simp only [segmentSum_zero]
            omega
          have e2 : f ((z₀, i), u + m z₀) = ((z₁, !i), u + (m z₀ + m z₁)) := by
            rw [hf, leafNext_of_neg Γ m (show u + m z₀ < 0 by omega), c0l]
            exact Prod.ext rfl (add_assoc u _ _)
          rw [Function.iterate_succ_apply, e2] at hn
          rw [cons, e2]
          rcases lt_or_ge (u + (m z₀ + m z₁)) 0 with hu2 | hu2
          · have hv2 : c + W d.1 + (W z₀ + W z₁) ≤ 0 := by
              have h := hyp 1 (by rw [Function.iterate_one, e1']; exact hu2)
              rw [cons', e1', segmentSum_zero, hW d.1 h0 h1, hloopW] at h
              linarith
            rcases n with _ | n
            · simp only [segmentSum_zero]
              linarith
            have e3 : f ((z₁, !i), u + (m z₀ + m z₁)) =
                (leg i, u + (m z₀ + m z₁) + m (leg i).1) := by
              rw [hf, leafNext_of_neg Γ m hu2, c1l]
            have e3' : f' ((cond i z₁ z₀, false), u + (m z₀ + m z₁)) =
                (leg i, u + (m z₀ + m z₁) + m (leg i).1) := by
              rw [hf', leafNext_of_neg Γ' m' hu2, ll, hm _ g0 g1]
            rw [Function.iterate_succ_apply, e3] at hn
            rw [cons, e3]
            have h := (ih n (by omega)).1 (leg i, u + (m z₀ + m z₁) + m (leg i).1) g0 g1
              (c + W d.1 + (W z₀ + W z₁)) (fun k hk => ?_) hn
            · dsimp only
              linarith
            have h := hyp (k + 2) (by
              rwa [Function.iterate_succ_apply, e1', Function.iterate_succ_apply, e3'])
            rw [cons', e1', cons', e3', hW d.1 h0 h1, hloopW] at h
            linarith
          · rcases n with _ | n
            · simp only [Function.iterate_zero_apply] at hn
              omega
            have e3 : f ((z₁, !i), u + (m z₀ + m z₁)) =
                ((z₀, i), u + (m z₀ + m z₁) + m z₀) := by
              rw [hf, leafNext_of_nonneg Γ m hu2, c1r]
            rw [Function.iterate_succ_apply, e3] at hn
            rw [cons, e3]
            have h := (ih n (by omega)).2 i (u + (m z₀ + m z₁) + m z₀) 1 (by omega)
              (Or.inr ⟨by push_cast; linarith, by omega⟩) hn
            push_cast at h
            dsimp only
            linarith
        · rcases n with _ | n
          · simp only [Function.iterate_zero_apply] at hn
            omega
          have e1 : f (d, u) = ((z₁, i), u + m z₁) := by rw [hf, leafNext_of_nonneg Γ m hu, er]
          have e1' : f' (d, u) = ((cond i z₁ z₀, true), u + (m z₀ + m z₁)) := by
            rw [hf', leafNext_of_nonneg Γ' m' hu, er', hloopm]
          rw [Function.iterate_succ_apply, e1] at hn
          rw [cons, e1]
          rcases n with _ | n
          · simp only [Function.iterate_zero_apply] at hn
            omega
          have e2 : f ((z₁, i), u + m z₁) = ((z₀, !i), u + (m z₀ + m z₁)) := by
            rw [hf, leafNext_of_nonneg Γ m (show 0 ≤ u + m z₁ by omega), c1r']
            exact Prod.ext rfl (by ring)
          rw [Function.iterate_succ_apply, e2] at hn
          rw [cons, e2]
          rcases n with _ | n
          · simp only [Function.iterate_zero_apply] at hn
            omega
          have e3 : f ((z₀, !i), u + (m z₀ + m z₁)) =
              (leg i, u + (m z₀ + m z₁) + m (leg i).1) := by
            rw [hf, leafNext_of_nonneg Γ m (show 0 ≤ u + (m z₀ + m z₁) by omega), c0r']
          have e3' : f' ((cond i z₁ z₀, true), u + (m z₀ + m z₁)) =
              (leg i, u + (m z₀ + m z₁) + m (leg i).1) := by
            rw [hf', leafNext_of_nonneg Γ' m' (show 0 ≤ u + (m z₀ + m z₁) by omega), lr,
              hm _ g0 g1]
          rw [Function.iterate_succ_apply, e3] at hn
          rw [cons, e3]
          have h := (ih n (by omega)).1 (leg i, u + (m z₀ + m z₁) + m (leg i).1) g0 g1
            (c + W d.1 + (W z₀ + W z₁)) (fun k hk => ?_) hn
          · dsimp only
            linarith
          have h := hyp (k + 2) (by
            rwa [Function.iterate_succ_apply, e1', Function.iterate_succ_apply, e3'])
          rw [cons', e1', cons', e3', hW d.1 h0 h1, hloopW] at h
          linarith
    · intro i w j hw hinv hn
      have hbound : (w < m z₀ + m z₁ ∨ j = 0) →
          W z₀ + j * (W z₀ + W z₁) ≤ 0 := fun h => by
        rcases hinv with rfl | ⟨h2, h3⟩
        · exact hj 0 (by push_cast; omega)
        · exact hj j (by omega)
      have hend : W z₀ + j * (W z₀ + W z₁) ≤ 0 :=
        hbound (hinv.elim Or.inr fun h => Or.inl h.2)
      obtain ⟨c0l, c0r, -, -⟩ := hc.turns_cycle i
      obtain ⟨-, -, -, c1r⟩ := hc.turns_cycle (!i)
      rw [Bool.not_not] at c1r
      obtain ⟨g0, g1⟩ := hc.leg_fst_ne (!i)
      rcases n with _ | n
      · simp only [segmentSum_zero]
        linarith
      rcases lt_or_ge w 0 with hw0 | hw0
      · have e1 : f ((z₀, i), w) = ((z₁, !i), w + m z₁) := by
          rw [hf, leafNext_of_neg Γ m hw0, c0l]
        rw [Function.iterate_succ_apply, e1] at hn
        rw [cons, e1]
        rcases n with _ | n
        · simp only [Function.iterate_zero_apply] at hn
          omega
        have e2 : f ((z₁, !i), w + m z₁) = ((z₀, i), w + (m z₀ + m z₁)) := by
          rw [hf, leafNext_of_nonneg Γ m (show 0 ≤ w + m z₁ by omega), c1r]
          exact Prod.ext rfl (by ring)
        rw [Function.iterate_succ_apply, e2] at hn
        rw [cons, e2]
        have hstep : m z₀ + ((j + 1 : ℕ) : ℤ) * (m z₀ + m z₁) ≤
            w + (m z₀ + m z₁) + (m z₀ + m z₁) := by
          push_cast
          rcases hinv with rfl | ⟨h2, -⟩
          · push_cast
            linarith
          · linarith
        have h := (ih n (by omega)).2 i (w + (m z₀ + m z₁)) (j + 1) (by omega)
          (Or.inr ⟨hstep, by omega⟩) hn
        push_cast at h
        dsimp only
        linarith
      · have e1 : f ((z₀, i), w) = (leg (!i), w + m (leg (!i)).1) := by
          rw [hf, leafNext_of_nonneg Γ m hw0, c0r]
        rw [Function.iterate_succ_apply, e1] at hn
        rw [cons, e1]
        have h := (ih n n.lt_succ_self).1 (leg (!i), w + m (leg (!i)).1) g0 g1 0 (fun k hk => ?_) hn
        · dsimp only
          linarith
        rw [zero_add]
        exact h' _ (by rw [hm _ g0 g1]; dsimp only; omega) k hk
  rintro ⟨⟨e, i⟩, u⟩ hu n hn
  dsimp only at hu
  by_cases h0 : e = z₀
  · subst h0
    simpa using (key n).2 i u 0 hu (Or.inl rfl) hn
  by_cases h1 : e = z₁
  · subst h1
    obtain ⟨-, -, -, c1r⟩ := hc.turns_cycle i
    obtain ⟨-, c0r, -, -⟩ := hc.turns_cycle (!i)
    rw [Bool.not_not] at c0r
    obtain ⟨g0, g1⟩ := hc.leg_fst_ne i
    rcases n with _ | n
    · simp only [Function.iterate_zero_apply] at hn
      omega
    have e1 : leafNext Γ m ((e, i), u) = ((z₀, !i), u + m z₀) := by
      rw [leafNext_of_nonneg Γ m (show 0 ≤ u by omega), c1r]
    rw [Function.iterate_succ_apply, e1] at hn
    rw [cons, hf, e1]
    rcases n with _ | n
    · simp only [Function.iterate_zero_apply] at hn
      omega
    have e2 : f ((z₀, !i), u + m z₀) = (leg i, u + m z₀ + m (leg i).1) := by
      rw [hf, leafNext_of_nonneg Γ m (show 0 ≤ u + m z₀ by omega), c0r]
    have e2' : f' ((cond i e z₀, true), u + m z₀) = (leg i, u + m z₀ + m (leg i).1) := by
      rw [hf', leafNext_of_nonneg Γ' m' (show 0 ≤ u + m z₀ by omega), (hc.turns_loop i).1,
        hm _ g0 g1]
    rw [Function.iterate_succ_apply, ← hf, e2] at hn
    rw [cons, e2]
    have h := (key n).1 (leg i, u + m z₀ + m (leg i).1) g0 g1 (W z₀ + W e) (fun k hk => ?_) hn
    · dsimp only
      linarith
    have h := h' ((cond i e z₀, true), u + m z₀) (by rw [hloopm i]; dsimp only; omega) (k + 1)
      (by rw [Function.iterate_succ_apply, ← hf', e2']; exact hk)
    rw [cons', e2', hloopW i] at h
    exact h
  · have h := (key n).1 ((e, i), u) h0 h1 0 (fun k hk => ?_) hn
    · simpa using h
    rw [zero_add]
    exact h' _ (by rw [hm e h0 h1]; exact hu) k hk

end IsCut

end ConjectureProofs.FGDuality
