import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Cherry

/-!
# The root of a tree of loop-like parts

An edge with a loop-like part at either end satisfies the segment criterion as soon as the few
weights of the segments that run through this edge only are not positive.

## Main definitions

* `RootBound`: the condition on the weights at one side.

## Main results

* `LoopLike.root`: the segments through a component with two loop-like parts.
-/

namespace ConjectureProofs.FGDuality

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The weights of the segments at the root on the side of a part of coordinate `β` and weight
`P`, the other part having `β'` and `P'`: the root edge has the coordinate `g` and the weight
`w`. -/
def RootBound (g w β P β' P' : ℤ) : Prop :=
  (g < 0 → w ≤ 0) ∧ (β + g < 0 → w + P ≤ 0) ∧
    ∀ j : ℕ, (j : ℤ) * (2 * g + β + β') + β + g < 0 →
      (j : ℤ) * (P + P' + 2 * w) + 2 * w + P ≤ 0

variable {Γ : TrivalentRibbonGraph E} {m W : E → ℤ}

/-- Runs that start on the root edge, in either direction. The degree of the face around the
root is not negative. -/
theorem LoopLike.root_edge {d : E × Bool} {β β' P P' : ℤ} {S S' : Set (E × Bool)}
    (h : LoopLike Γ m W d β P S) (h' : LoopLike Γ m W (otherEnd d) β' P' S')
    (hD : 0 ≤ 2 * m d.1 + β + β') (hb : RootBound (m d.1) (W d.1) β P β' P')
    (hb' : RootBound (m d.1) (W d.1) β' P' β P) (n : ℕ) (u : ℤ) :
    (m d.1 ≤ u → ((leafNext Γ m)^[n] (d, u)).2 < 0 → segmentSum Γ m W (d, u) n ≤ 0) ∧
      (m d.1 ≤ u → ((leafNext Γ m)^[n] (otherEnd d, u)).2 < 0 →
        segmentSum Γ m W (otherEnd d, u) n ≤ 0) := by
  suffices key : ∀ n : ℕ, ∀ (d : E × Bool) (β β' P P' : ℤ) (S S' : Set (E × Bool)),
      LoopLike Γ m W d β P S → LoopLike Γ m W (otherEnd d) β' P' S' →
        0 ≤ 2 * m d.1 + β + β' → RootBound (m d.1) (W d.1) β P β' P' →
          RootBound (m d.1) (W d.1) β' P' β P →
            (∀ u : ℤ, m d.1 ≤ u → ((leafNext Γ m)^[n] (d, u)).2 < 0 →
              segmentSum Γ m W (d, u) n ≤ 0) ∧
            ∀ (u : ℤ) (j : ℕ), 0 ≤ u → (j : ℤ) * (2 * m d.1 + β + β') ≤ u →
              ((leafNext Γ m)^[n] (d, u)).2 < 0 →
                (j : ℤ) * (P + P' + 2 * W d.1) + segmentSum Γ m W (d, u) n ≤ 0 by
    refine ⟨(key n d β β' P P' S S' h h' hD hb hb').1 u, ?_⟩
    have hod : (otherEnd d).1 = d.1 := rfl
    have h2 := (key n (otherEnd d) β' β P' P S' S h' (by rwa [otherEnd_otherEnd_eq])
      (by rw [hod]; linarith) (by rwa [hod]) (by rwa [hod])).1 u
    rwa [hod] at h2
  clear h h' hD hb hb' n u
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro d β β' P P' S S' h h' hD hb hb'
  have hod : (otherEnd d).1 = d.1 := rfl
  have hsym : ∀ k < n, ∀ u : ℤ, m d.1 ≤ u → ((leafNext Γ m)^[k] (otherEnd d, u)).2 < 0 →
      segmentSum Γ m W (otherEnd d, u) k ≤ 0 := fun k hk u => by
    have h2 := (ih k hk (otherEnd d) β' β P' P S' S h' (by rwa [otherEnd_otherEnd_eq])
      (by rw [hod]; linarith) (by rwa [hod]) (by rwa [hod])).1 u
    rwa [hod] at h2
  obtain ⟨hb0, hb1, hb2⟩ := hb
  have hnn := h.nonneg
  have hnn' := h'.nonneg
  -- the chain of right passes
  have chain : ∀ (u : ℤ) (j : ℕ), 0 ≤ u → (j : ℤ) * (2 * m d.1 + β + β') ≤ u →
      ((leafNext Γ m)^[n] (d, u)).2 < 0 →
        (j : ℤ) * (P + P' + 2 * W d.1) + segmentSum Γ m W (d, u) n ≤ 0 := by
    intro u j hu hj hn
    rcases n with _ | n
    · simp only [Function.iterate_zero_apply] at hn
      omega
    rw [segmentSum_succ_left, ← add_assoc]
    refine h.enter u n _ hn (fun h0 => absurd h0 (by omega)) (fun h0 => absurd h0 (by omega))
      (fun _ k hk hk' => ?_) (fun u' k hk hu' hk' => hsym k (by omega) u' hu' hk')
    rcases k with _ | k
    · simp only [Function.iterate_zero_apply] at hk'
      simp only [segmentSum_zero, hod]
      have := hb2 j (by linarith)
      linarith
    rw [segmentSum_succ_left, ← add_assoc, hod]
    refine h'.enter _ k _ hk' (fun h0 => ?_) (fun h0 h1 => ?_) (fun hcase i hi hi' => ?_)
      (fun u' i hi hu' hi' => ?_)
    · have := hb2 j (by linarith)
      linarith
    · exfalso
      linarith
    · have hz : 0 ≤ u + β + m d.1 := by
        rcases hcase with h0 | h0
        · exact h0
        · exfalso
          linarith
      simp only [hod, otherEnd_otherEnd_eq] at hi' ⊢
      have hval : u + β + m d.1 + β' + m d.1 = u + (2 * m d.1 + β + β') := by ring
      rw [hval] at hi' ⊢
      have h2 := (ih i (by omega) d β β' P P' S S' h h' hD ⟨hb0, hb1, hb2⟩ hb').2
        (u + (2 * m d.1 + β + β')) (j + 1) (by linarith) (by push_cast; linarith) hi'
      push_cast at h2
      linarith
    · simp only [hod, otherEnd_otherEnd_eq] at hu' hi' ⊢
      exact (ih i (by omega) d β β' P P' S S' h h' hD ⟨hb0, hb1, hb2⟩ hb').1 u' hu' hi'
  refine ⟨fun u hu hn => ?_, chain⟩
  rcases lt_or_ge u 0 with hu0 | hu0
  · rcases n with _ | n
    · simp only [segmentSum_zero]
      exact hb0 (by omega)
    rw [segmentSum_succ_left]
    refine h.enter u n _ hn (fun _ => hb0 (by omega)) (fun _ h1 => hb1 (by omega))
      (fun hcase k hk hk' => ?_) (fun u' k hk hu' hk' => hsym k (by omega) u' hu' hk')
    have hlt : u + β < 0 := hcase.resolve_left (by omega)
    have hj0 := hb2 0 (by push_cast; omega)
    push_cast at hj0
    rcases k with _ | k
    · simp only [segmentSum_zero, hod]
      linarith
    rw [segmentSum_succ_left, ← add_assoc, hod]
    refine h'.enter _ k _ hk' (fun _ => by linarith) (fun _ h1 => absurd h1 (by omega))
      (fun hcase' i hi hi' => ?_) (fun u' i hi hu' hi' => ?_)
    · exfalso
      rcases hcase' with h2 | h2 <;> omega
    · simp only [hod, otherEnd_otherEnd_eq] at hu' hi' ⊢
      exact (ih i (by omega) d β β' P P' S S' h h' hD ⟨hb0, hb1, hb2⟩ hb').1 u' hu' hi'
  · simpa using chain u 0 hu0 (by simpa using hu0) hn

/-- A segment that starts at the loop of the part beyond `d` and leaves it is not positive. -/
theorem LoopLike.root_exit {d : E × Bool} {β β' P P' : ℤ} {S S' : Set (E × Bool)}
    (h : LoopLike Γ m W d β P S) (h' : LoopLike Γ m W (otherEnd d) β' P' S')
    (hD : 0 ≤ 2 * m d.1 + β + β') (hb : RootBound (m d.1) (W d.1) β P β' P')
    (hb' : RootBound (m d.1) (W d.1) β' P' β P) :
    ∀ (n : ℕ) (u : ℤ), β + m d.1 ≤ u → ((leafNext Γ m)^[n] (otherEnd d, u)).2 < 0 →
      P + segmentSum Γ m W (otherEnd d, u) n ≤ 0 := by
  have hod : (otherEnd d).1 = d.1 := rfl
  have hnn := h.nonneg
  have hnn' := h'.nonneg
  have hedge := fun k u' => LoopLike.root_edge h h' hD hb hb' k u'
  -- a pass to the right around the root never leaves by a left turn
  have turn : ∀ (n : ℕ) (c u : ℤ), 0 ≤ u → β + m d.1 ≤ u →
      ((leafNext Γ m)^[n] (otherEnd d, u)).2 < 0 →
        c + segmentSum Γ m W (otherEnd d, u) n ≤ 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro c u hu0 hu hn
    rcases n with _ | n
    · simp only [Function.iterate_zero_apply] at hn
      omega
    rw [segmentSum_succ_left, ← add_assoc]
    refine h'.enter u n _ hn (fun h0 => absurd h0 (by omega)) (fun h0 => absurd h0 (by omega))
      (fun _ k hk hk' => ?_) (fun u' k hk hu' hk' => ?_)
    · simp only [hod, otherEnd_otherEnd_eq] at hk' ⊢
      have hz : 0 ≤ u + β' + m d.1 := by linarith
      rcases k with _ | k
      · simp only [Function.iterate_zero_apply] at hk'
        omega
      rw [segmentSum_succ_left, ← add_assoc]
      refine h.enter _ k _ hk' (fun h1 => absurd h1 (by omega)) (fun h1 => absurd h1 (by omega))
        (fun _ i hi hi' => ?_) (fun u' i _ hu' hi' => (hedge i u').2 hu' hi')
      exact ih i (by omega) _ _ (by linarith) (by linarith) hi'
    · simp only [hod, otherEnd_otherEnd_eq] at hu' hk' ⊢
      exact (hedge k u').1 hu' hk'
  intro n u hu hn
  rcases lt_or_ge u 0 with hu0 | hu0
  · have hcP : W d.1 + P ≤ 0 := hb.2.1 (by omega)
    rcases n with _ | n
    · simp only [segmentSum_zero, hod]
      linarith
    rw [segmentSum_succ_left, ← add_assoc, hod]
    refine h'.enter u n _ hn (fun _ => by linarith) (fun _ h1 => absurd h1 (by omega))
      (fun hcase k _ hk' => ?_) (fun u' k hk hu' hk' => ?_)
    · exfalso
      rcases hcase with h0 | h0 <;> omega
    · simp only [hod, otherEnd_otherEnd_eq] at hu' hk' ⊢
      exact (hedge k u').1 hu' hk'
  · exact turn n P u hu0 hu hn

/-- **A component with two loop-like parts satisfies the segment criterion.** -/
theorem LoopLike.root {d : E × Bool} {β β' P P' : ℤ} {S S' : Set (E × Bool)}
    (h : LoopLike Γ m W d β P S) (h' : LoopLike Γ m W (otherEnd d) β' P' S')
    (hD : 0 ≤ 2 * m d.1 + β + β') (hb : RootBound (m d.1) (W d.1) β P β' P')
    (hb' : RootBound (m d.1) (W d.1) β' P' β P) {s : (E × Bool) × ℤ}
    (hs : s.1 ∈ S ∪ S' ∪ {d, otherEnd d}) (hu : m s.1.1 ≤ s.2) {n : ℕ}
    (hn : ((leafNext Γ m)^[n] s).2 < 0) : segmentSum Γ m W s n ≤ 0 := by
  have hod : (otherEnd d).1 = d.1 := rfl
  obtain ⟨y, u⟩ := s
  rcases hs with (hs | hs) | hs
  · exact h.inside _ n hs hu hn (fun u' k _ hu' hk' => (root_edge h h' hD hb hb' k u').2 hu' hk')
      (fun u' k _ hu' hk' => root_exit h h' hD hb hb' k u' hu' hk')
  · refine h'.inside _ n hs hu hn (fun u' k _ hu' hk' => ?_) (fun u' k _ hu' hk' => ?_)
    · rw [otherEnd_otherEnd_eq] at hk' ⊢
      rw [hod] at hu'
      exact (root_edge h h' hD hb hb' k u').1 hu' hk'
    · rw [otherEnd_otherEnd_eq] at hk' ⊢
      rw [hod] at hu'
      have h2 := root_exit (d := otherEnd d) (β := β') (β' := β) (P := P') (P' := P) h'
        (by rwa [otherEnd_otherEnd_eq]) (by rw [hod]; linarith) (by rwa [hod]) (by rwa [hod]) k u'
        (by rwa [hod])
      rw [otherEnd_otherEnd_eq] at h2
      exact h2 hk'
  · rcases hs with rfl | rfl
    · exact (root_edge h h' hD hb hb' n u).1 hu hn
    · exact (root_edge h h' hD hb hb' n u).2 hu hn

end ConjectureProofs.FGDuality
