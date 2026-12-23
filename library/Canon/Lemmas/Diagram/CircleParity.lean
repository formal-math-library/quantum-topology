/-
Parity of the number of circles of a state of a link diagram.
-/
import Canon.Lemmas.Diagram.CircleCount
import Canon.Lemmas.Diagram.MergeSplit
import Canon.Lemmas.StateCircles.StateSum

/-!
# Parity of the number of circles of a state

Two pairings of the darts of a diagram that differ at one crossing only, and that both reverse
a two-colouring of the darts which the arcs reverse as well, have numbers of closed curves that
differ by exactly one (`StateCircles.numCircles_of_two_reversing`).  For the orientation of a
diagram this compares the link with its oriented smoothing, for the checkerboard colouring of a
planar diagram it compares two states.  Hence:

* `Diagram.PD.numCircles_seifert_parity`: the number of Seifert circles of an oriented diagram
  has the parity of the number of components plus the number of crossings;
* `Diagram.PD.IsPlanar.numCircles_update`: on a planar diagram, changing a state at one crossing
  changes the number of circles by exactly one;
* `Diagram.PD.IsPlanar.numCircles_parity`: on a planar oriented diagram the number of circles of
  a state, plus its number of `B`-smoothings, plus the number of positive crossings, has the
  parity of the number of components.
-/

namespace StateCircles

variable {H C : Type*}

/-- Two pairings `τ1 = {a b | c d}` and `τ2 = {a c | b d}` at one crossing that agree elsewhere:
if a two-colouring of the darts is reversed by the arcs, by `τ1`, and by `τ2` at `a`, then the
numbers of closed curves of the two pairings differ by exactly one. -/
theorem numCircles_of_two_reversing [Finite H] (α τ1 τ2 : H → H) (a b c d : H)
    (hα : ∀ x, α (α x) = x) (hαf : ∀ x, α x ≠ x)
    (hτ : ∀ x, τ1 (τ1 x) = x) (hτf : ∀ x, τ1 x ≠ x)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h1 : τ1 a = b ∧ τ1 c = d)
    (h2 : ∀ x, x ≠ a → x ≠ b → x ≠ c → x ≠ d → τ2 x = τ1 x)
    (h2' : τ2 a = c ∧ τ2 c = a ∧ τ2 b = d ∧ τ2 d = b)
    (ι : H → Bool) (hια : ∀ x, ι (α x) = !ι x) (hι1 : ∀ x, ι (τ1 x) = !ι x)
    (hι2 : ι c = !ι a) :
    numCircles α τ1 = numCircles α τ2 + 1 ∨ numCircles α τ1 + 1 = numCircles α τ2 := by
  classical
  have key := three_transitions_cases α τ1 τ2
    (fun x => if x = a then d else if x = d then a else if x = b then c else if x = c then b
      else τ1 x) a b c d hα hαf hτ hτf hab hac had hbc hbd hcd h1 h2 h2'
    (fun x xa xb xc xd => by simp [xa, xb, xc, xd])
    ⟨by simp, by simp [had.symm], by simp [hab.symm, hbd], by simp [hac.symm, hcd, hbc.symm]⟩
  rcases key with ⟨n1, _, _, _⟩ | ⟨n1, _, _⟩ | ⟨_, _, _, col⟩
  · exact Or.inl n1.symm
  · exact Or.inr n1
  · exfalso
    have hd := col ι hια (fun x _ _ _ _ => hι1 x)
    have hd' : ι d = !ι c := by
      rw [← h1.2]
      exact hι1 c
    rw [hι2, hd] at hd'
    cases h : ι a <;> simp [h] at hd'

/-- The three pairings at a crossing: the smoothing `a`, the smoothing `b`, and passing through. -/
theorem triPairing_eq_tri (a b : H → H) (cr : H → C) (g : C → Fin 3) (x : H) :
    triPairing a b cr g x = triPairing a b cr (fun _ => g (cr x)) x := rfl

section Pair

variable {α a b : H → H} {cr : H → C}

theorem IsSmoothingPair.triPairing_comm (hS : IsSmoothingPair α a b cr) (k l : Fin 3) (x : H) :
    triPairing a b cr (fun _ => k) (triPairing a b cr (fun _ => l) x) =
      triPairing a b cr (fun _ => l) (triPairing a b cr (fun _ => k) x) := by
  fin_cases k <;> fin_cases l <;>
    simp [triPairing, hS.a_b, hS.a_a, hS.b_b]

theorem IsSmoothingPair.triPairing_ne_triPairing (hS : IsSmoothingPair α a b cr)
    (hne : ∀ d, a d ≠ b d) {k l : Fin 3} (hkl : k ≠ l) (x : H) :
    triPairing a b cr (fun _ => k) x ≠ triPairing a b cr (fun _ => l) x := by
  have h1 : a x ≠ a (b x) := fun h => hS.b_ne x (by
    have := congrArg a h
    rw [hS.a_a, hS.a_a] at this
    exact this.symm)
  have h2 : b x ≠ a (b x) := fun h => hS.a_ne (b x) h.symm
  fin_cases k <;> fin_cases l <;> simp [triPairing] at hkl ⊢
  · exact hne x
  · exact h1
  · exact (hne x).symm
  · exact h2
  · exact h1.symm
  · exact h2.symm

theorem IsSmoothingPair.fibre_triPairing (hS : IsSmoothingPair α a b cr)
    {k l : Fin 3} (hkl : k ≠ l) (x y : H) (hy : cr y = cr x) :
    y = x ∨ y = triPairing a b cr (fun _ => k) x ∨ y = triPairing a b cr (fun _ => l) x ∨
      y = triPairing a b cr (fun _ => k) (triPairing a b cr (fun _ => l) x) := by
  have hf := hS.fibre x y hy
  fin_cases k <;> fin_cases l <;> simp [triPairing, hS.a_a, hS.b_b, ← hS.a_b] at hkl ⊢ <;> tauto

/-- **Changing the pairing at one crossing.** Let `g` choose one of the three pairings at every
crossing and let `ι` be a two-colouring of the darts that is reversed by the arcs and by the
pairing of `g`.  If another pairing `k` at the crossing of `d₀` also reverses `ι` at `d₀`, then
replacing the pairing at that crossing by `k` changes the number of closed curves by exactly
one. -/
theorem IsSmoothingPair.numCircles_triPairing_update [Finite H] [DecidableEq C]
    (hS : IsSmoothingPair α a b cr) (hne : ∀ d, a d ≠ b d) (g : C → Fin 3) (d₀ : H) (k : Fin 3)
    (hk : k ≠ g (cr d₀)) (ι : H → Bool) (hια : ∀ x, ι (α x) = !ι x)
    (hι : ∀ x, ι (triPairing a b cr g x) = !ι x)
    (hι' : ι (triPairing a b cr (fun _ => k) d₀) = !ι d₀) :
    numCircles α (triPairing a b cr (Function.update g (cr d₀) k)) =
        numCircles α (triPairing a b cr g) + 1 ∨
      numCircles α (triPairing a b cr (Function.update g (cr d₀) k)) + 1 =
        numCircles α (triPairing a b cr g) := by
  have e1 : ∀ x, cr x = cr d₀ →
      triPairing a b cr g x = triPairing a b cr (fun _ => g (cr d₀)) x := by
    intro x hx
    exact triPairing_congr (by rw [hx])
  have e2 : ∀ x, cr x = cr d₀ →
      triPairing a b cr (Function.update g (cr d₀) k) x = triPairing a b cr (fun _ => k) x := by
    intro x hx
    exact triPairing_congr (by rw [hx, Function.update_self])
  have c1 : cr (triPairing a b cr (fun _ => g (cr d₀)) d₀) = cr d₀ := hS.cr_triPairing _ _
  have c2 : cr (triPairing a b cr (fun _ => k) d₀) = cr d₀ := hS.cr_triPairing _ _
  have c3 : cr (triPairing a b cr (fun _ => g (cr d₀)) (triPairing a b cr (fun _ => k) d₀)) =
      cr d₀ := (hS.cr_triPairing _ _).trans c2
  have hcomm := hS.triPairing_comm (g (cr d₀)) k d₀
  have hne12 := hS.triPairing_ne_triPairing hne hk d₀
  have hinv1 := hS.triPairing_triPairing (fun _ => g (cr d₀))
  have hinv2 := hS.triPairing_triPairing (fun _ => k)
  have hfp1 := hS.triPairing_ne hne (fun _ => g (cr d₀))
  have hfp2 := hS.triPairing_ne hne (fun _ => k)
  have res := numCircles_of_two_reversing α (triPairing a b cr g)
    (triPairing a b cr (Function.update g (cr d₀) k)) d₀
    (triPairing a b cr (fun _ => g (cr d₀)) d₀) (triPairing a b cr (fun _ => k) d₀)
    (triPairing a b cr (fun _ => g (cr d₀)) (triPairing a b cr (fun _ => k) d₀))
    hS.α_α hS.α_ne (hS.triPairing_triPairing g) (hS.triPairing_ne hne g)
    (hfp1 d₀).symm (hfp2 d₀).symm ?_ hne12.symm ?_ (hfp1 _).symm
    ⟨e1 d₀ rfl, e1 _ c2⟩ ?_ ⟨e2 d₀ rfl, ?_, ?_, ?_⟩ ι hια hι hι'
  · rcases res with h | h
    · exact Or.inr h.symm
    · exact Or.inl h.symm
  · intro h
    apply hne12
    have := congrArg (triPairing a b cr (fun _ => g (cr d₀))) h
    rw [hinv1] at this
    exact this.symm
  · intro h
    apply hfp2 d₀
    have := congrArg (triPairing a b cr (fun _ => g (cr d₀))) h
    rw [hinv1, hinv1] at this
    exact this.symm
  · intro x x1 x2 x3 x4
    have hx : cr x ≠ cr d₀ := by
      intro hx
      rcases hS.fibre_triPairing (Ne.symm hk) d₀ x hx with h | h | h | h
      · exact x1 h
      · exact x2 h
      · exact x3 h
      · exact x4 h
    exact triPairing_congr (by rw [Function.update_of_ne hx])
  · rw [e2 _ c2, hinv2]
  · rw [e2 _ c1, hcomm]
  · rw [e2 _ c3, hcomm, hinv2]

end Pair

end StateCircles

namespace Diagram

namespace PD

open StateCircles

variable (D : PD)

/-- The smoothing of a state chooses, at every crossing, the first or the second of the three
pairings. -/
theorem smooth_eq_triPairing (s : D.State) :
    D.smooth s = triPairing (D.smooth fun _ => false) (D.smooth fun _ => true)
      (Prod.fst : D.Dart → D.Crossing) (fun c => if s c = false then 0 else 1) := by
  rw [smooth_eq_statePairing, statePairing_eq_triPairing]
  congr 1
  funext c
  simp

/-- Passing through every crossing is the third of the three pairings. -/
theorem opp_eq_triPairing :
    D.opp = triPairing (D.smooth fun _ => false) (D.smooth fun _ => true)
      (Prod.fst : D.Dart → D.Crossing) (fun _ => 2) := by
  rw [triPairing_const_two]
  funext x
  exact (D.smooth_false_smooth_true x).symm

/-- **Changing a state at one crossing of a planar diagram** changes the number of circles by
exactly one. -/
theorem IsPlanar.numCircles_update {D : PD} (h : D.IsPlanar) (s : D.State) (c : D.Crossing) :
    D.numCircles (Function.update s c (!s c)) = D.numCircles s + 1 ∨
      D.numCircles (Function.update s c (!s c)) + 1 = D.numCircles s := by
  obtain ⟨χ, h1, h2⟩ := h.exists_checkerboard
  rw [numCircles_eq, numCircles_eq, D.smooth_eq_triPairing (Function.update s c (!s c)),
    D.smooth_eq_triPairing s]
  have hg : (fun c' => if Function.update s c (!s c) c' = false then (0 : Fin 3) else 1) =
      Function.update (fun c' => if s c' = false then (0 : Fin 3) else 1) c
        (if s c = false then 1 else 0) := by
    funext c'
    by_cases hc : c' = c
    · subst hc
      cases s c' <;> simp
    · simp [Function.update_of_ne hc]
  rw [hg]
  have res := D.isSmoothingPair.numCircles_triPairing_update D.smooth_false_ne_smooth_true
    (fun c' => if s c' = false then (0 : Fin 3) else 1) (c, 0) (if s c = false then 1 else 0)
    ?_ χ h2 ?_ ?_
  · dsimp only at res
    rcases res with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · cases s c <;> simp
  · intro x
    rw [← smooth_eq_triPairing]
    exact D.checkerboard_smooth h1 h2 s x
  · have e := D.smooth_eq_triPairing (fun _ => !s c)
    have e' : (fun _ : D.Crossing => if (!s c) = false then (0 : Fin 3) else 1) =
        fun _ => if s c = false then 1 else 0 := by
      funext _
      cases s c <;> rfl
    rw [e'] at e
    rw [← e]
    exact D.checkerboard_smooth h1 h2 _ _

/-- **Seifert circles.** Smoothing every crossing of an oriented diagram along the orientation
(the `A`-smoothing at the positive crossings, the `B`-smoothing at the negative ones) gives a
number of circles whose parity is that of the number of components plus the number of
crossings.  No planarity is needed. -/
theorem numCircles_seifert_parity (o : D.Orientation) :
    (D.numCircles (fun c => decide (D.sign o c = -1)) + D.numCrossings) % 2 =
      D.numComponentsB % 2 := by
  classical
  have hι : ∀ (T : Finset D.Crossing) (x : D.Dart),
      o.out (triPairing (D.smooth fun _ => false) (D.smooth fun _ => true)
        (Prod.fst : D.Dart → D.Crossing)
        (fun c => if c ∈ T then (if D.sign o c = 1 then 0 else 1) else 2) x) = !o.out x := by
    intro T x
    obtain ⟨c, i⟩ := x
    by_cases hc : c ∈ T
    · by_cases hs : D.sign o c = 1
      · rw [triPairing_zero (by simp [hc, hs])]
        exact (D.sign_eq_one_iff o c).1 hs i
      · have hs' : D.sign o c = -1 := (D.sign_eq_one_or o c).resolve_left hs
        rw [triPairing_one (by simp [hc, hs])]
        exact (D.sign_eq_neg_one_iff o c).1 hs' i
    · rw [triPairing_two (by simp [hc]), smooth_false_smooth_true]
      exact o.out_opp _
  have step : ∀ T : Finset D.Crossing,
      (StateCircles.numCircles D.edge (triPairing (D.smooth fun _ => false)
        (D.smooth fun _ => true) (Prod.fst : D.Dart → D.Crossing)
        (fun c => if c ∈ T then (if D.sign o c = 1 then 0 else 1) else 2)) + T.card) % 2 =
      StateCircles.numCircles D.edge D.opp % 2 := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have e : (fun c : D.Crossing => if c ∈ (∅ : Finset D.Crossing) then
          (if D.sign o c = 1 then (0 : Fin 3) else 1) else 2) = fun _ => 2 := by
        funext c
        simp
      rw [e, ← opp_eq_triPairing]
      simp
    | insert c T hc ih =>
      have hg : (fun c' : D.Crossing => if c' ∈ insert c T then
          (if D.sign o c' = 1 then (0 : Fin 3) else 1) else 2) =
          Function.update (fun c' : D.Crossing => if c' ∈ T then
            (if D.sign o c' = 1 then (0 : Fin 3) else 1) else 2) c
            (if D.sign o c = 1 then 0 else 1) := by
        funext c'
        by_cases h : c' = c
        · subst h
          simp
        · simp [h]
      have res := D.isSmoothingPair.numCircles_triPairing_update D.smooth_false_ne_smooth_true
        (fun c' : D.Crossing => if c' ∈ T then (if D.sign o c' = 1 then (0 : Fin 3) else 1)
          else 2) (c, 0) (if D.sign o c = 1 then 0 else 1) ?_ o.out o.out_edge (hι T) ?_
      · dsimp only at res
        rw [← hg] at res
        rw [Finset.card_insert_of_notMem hc]
        rcases res with h | h <;> omega
      · simp only [hc, if_false]
        split <;> decide
      · by_cases hs : D.sign o c = 1
        · rw [if_pos hs]
          exact (D.sign_eq_one_iff o c).1 hs 0
        · have hs' : D.sign o c = -1 := (D.sign_eq_one_or o c).resolve_left hs
          rw [if_neg hs]
          exact (D.sign_eq_neg_one_iff o c).1 hs' 0
  have hu := step Finset.univ
  have e : (fun c : D.Crossing => if c ∈ (Finset.univ : Finset D.Crossing) then
      (if D.sign o c = 1 then (0 : Fin 3) else 1) else 2) =
      fun c => if decide (D.sign o c = -1) = false then 0 else 1 := by
    funext c
    rcases D.sign_eq_one_or o c with h | h <;> simp [h]
  rw [e, ← smooth_eq_triPairing, Finset.card_univ, Fintype.card_fin] at hu
  rw [numCircles_eq, numComponents_eq]
  omega

/-- On a planar diagram the parity of the number of circles of a state plus its number of
`B`-smoothings does not depend on the state. -/
theorem IsPlanar.numCircles_add_card_mod_two {D : PD} (h : D.IsPlanar) (s s' : D.State) :
    (D.numCircles s + (Finset.univ.filter fun c => s c = true).card) % 2 =
      (D.numCircles s' + (Finset.univ.filter fun c => s' c = true).card) % 2 := by
  classical
  have flip : ∀ (s : D.State) (c : D.Crossing),
      (D.numCircles (Function.update s c (!s c)) +
        (Finset.univ.filter fun c' => Function.update s c (!s c) c' = true).card) % 2 =
      (D.numCircles s + (Finset.univ.filter fun c' => s c' = true).card) % 2 := by
    intro s c
    have hcard : ∀ t : D.State, (Finset.univ.filter fun c' => t c' = true).card =
        ((Finset.univ.erase c).filter fun c' => t c' = true).card + (if t c = true then 1 else 0) := by
      intro t
      rw [← Finset.insert_erase (Finset.mem_univ c), Finset.filter_insert]
      split
      · rw [Finset.card_insert_of_notMem (by simp)]
        simp
      · simp
    have hsame : ((Finset.univ.erase c).filter fun c' => Function.update s c (!s c) c' = true) =
        (Finset.univ.erase c).filter fun c' => s c' = true := by
      apply Finset.filter_congr
      intro c' hc'
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hc')]
    rw [hcard (Function.update s c (!s c)), hcard s, hsame, Function.update_self]
    have h' := h.numCircles_update s c
    cases hs : s c <;> rw [hs] at h' <;> simp only [Bool.not_false, Bool.not_true, if_true,
      Bool.false_eq_true, if_false] at h' ⊢ <;> omega
  have key : ∀ (T : Finset D.Crossing) (s s' : D.State), (∀ c, c ∉ T → s c = s' c) →
      (D.numCircles s + (Finset.univ.filter fun c => s c = true).card) % 2 =
        (D.numCircles s' + (Finset.univ.filter fun c => s' c = true).card) % 2 := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro s s' hss
      have : s = s' := funext fun c => hss c (by simp)
      rw [this]
    | insert c T _ ih =>
      intro s s' hss
      have h1 : ∀ c', c' ∉ T → Function.update s c (s' c) c' = s' c' := by
        intro c' hc'
        by_cases hcc : c' = c
        · subst hcc
          simp
        · rw [Function.update_of_ne hcc]
          exact hss c' (by simp [hcc, hc'])
      rw [← ih (Function.update s c (s' c)) s' h1]
      by_cases hsc : s' c = s c
      · rw [hsc, Function.update_eq_self]
      · have hsc' : s' c = !s c := by
          cases h1 : s' c <;> cases h2 : s c <;> simp_all
        rw [hsc']
        exact (flip s c).symm
  exact key Finset.univ s s' (fun c hc => absurd (Finset.mem_univ c) hc)

/-- **Parity of the number of circles of a state.** On a planar oriented diagram, the number of
circles of a state, plus the number of its `B`-smoothings, plus the number of positive
crossings, has the parity of the number of components of the link. -/
theorem IsPlanar.numCircles_parity {D : PD} (h : D.IsPlanar) (o : D.Orientation) (s : D.State) :
    (D.numCircles s + (Finset.univ.filter fun c => s c = true).card +
      (Finset.univ.filter fun c => D.sign o c = 1).card) % 2 = D.numComponentsB % 2 := by
  classical
  have h1 := h.numCircles_add_card_mod_two s (fun c => decide (D.sign o c = -1))
  have h2 := D.numCircles_seifert_parity o
  have h3 : (Finset.univ.filter fun c => D.sign o c = 1).card +
      (Finset.univ.filter fun c => decide (D.sign o c = -1) = true).card = D.numCrossings := by
    have hdisj : Disjoint (Finset.univ.filter fun c => D.sign o c = 1)
        (Finset.univ.filter fun c => decide (D.sign o c = -1) = true) := by
      rw [Finset.disjoint_filter]
      intro c _ h1 h2
      rw [h1] at h2
      simp at h2
    rw [← Finset.card_union_of_disjoint hdisj]
    have hun : (Finset.univ.filter fun c => D.sign o c = 1) ∪
        (Finset.univ.filter fun c => decide (D.sign o c = -1) = true) = Finset.univ := by
      ext c
      rcases D.sign_eq_one_or o c with h | h <;> simp [h]
    rw [hun, Finset.card_univ, Fintype.card_fin]
  omega

end PD

end Diagram
