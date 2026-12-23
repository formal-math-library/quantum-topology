import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Bands

/-!
# Cutting several bands

Bands without a common edge can be cut one after the other. The cut graph has two loops for each
band and the other vertices of the graph, and the segment criterion lifts through all the cuts at
once.

## Main definitions

* `Stable.IsAlignedBands`: bands without a common edge, the ends named alike.
* `Stable.cutSum`: the coordinates on the cut graph.
* `Stable.IsCutAlong`: the graph with all the bands of a list cut.

## Main results

* `Stable.exists_isCutAlong`: all the bands can be cut.
* `Stable.IsCutAlong.rightLeftNonpos`: the segment criterion lifts.
-/

namespace ConjectureProofs.FGDuality.Stable

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

variable {E : Type*}

/-- No pair of `L` shares an edge with another one, and in each pair the first edge follows both
ends of the second at the ends with the same names. -/
def IsAlignedBands (Γ : TrivalentRibbonGraph E) (L : List (E × E)) : Prop :=
  L.Pairwise (fun p q => p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
    ∀ p ∈ L, p.1 ≠ p.2 ∧ ∀ i, Γ.rot (p.2, i) = (p.1, i)

/-- The edge `e` lies on none of the pairs. -/
def IsOffBands (L : List (E × E)) (e : E) : Prop :=
  ∀ p ∈ L, e ≠ p.1 ∧ e ≠ p.2

/-- The graph `T` is the graph `Γ` with the bands of the list cut one after the other. -/
inductive IsCutAlong : TrivalentRibbonGraph E → List (E × E) → TrivalentRibbonGraph E → Prop
  | nil {Γ : TrivalentRibbonGraph E} : IsCutAlong Γ [] Γ
  | cons {Γ Γ' T : TrivalentRibbonGraph E} {z₀ z₁ : E} {leg : Bool → E × Bool} {L : List (E × E)}
      (hc : IsCut Γ Γ' z₀ z₁ leg) (h₀ : IsOffBands L z₀) (h₁ : IsOffBands L z₁)
      (h : IsCutAlong Γ' L T) : IsCutAlong Γ ((z₀, z₁) :: L) T

variable {Γ : TrivalentRibbonGraph E} {L : List (E × E)}

section Exists

variable [DecidableEq E]

/-- **All the bands can be cut.** The other vertices stay, and at the two legs of each band there
are loops. -/
theorem exists_isCutAlong (h : IsAlignedBands Γ L) :
    ∃ T, IsCutAlong Γ L T ∧
      (∀ d : E × Bool, IsOffBands L d.1 → IsOffBands L (Γ.rot d).1 → T.rot d = Γ.rot d) ∧
      ∀ p ∈ L, ∀ i, T.rot (Γ.rot (p.1, i)) = (cond i p.2 p.1, true) ∧
        T.rot (cond i p.2 p.1, true) = (cond i p.2 p.1, false) ∧
          T.rot (cond i p.2 p.1, false) = Γ.rot (p.1, i) := by
  induction L generalizing Γ with
  | nil => exact ⟨Γ, .nil, fun _ _ _ => rfl, fun p hp => absurd hp List.not_mem_nil⟩
  | cons a L ih =>
    obtain ⟨z₀, z₁⟩ := a
    obtain ⟨hpw, hb⟩ := h
    rw [List.pairwise_cons] at hpw
    obtain ⟨hne, hz⟩ := hb (z₀, z₁) List.mem_cons_self
    obtain ⟨Γ', leg, hc⟩ := Cut.exists_isCut Γ hne hz
    have o₀ : IsOffBands L z₀ := fun q hq => ⟨(hpw.1 q hq).1, (hpw.1 q hq).2.1⟩
    have o₁ : IsOffBands L z₁ := fun q hq => ⟨(hpw.1 q hq).2.2.1, (hpw.1 q hq).2.2.2⟩
    have keep : ∀ d : E × Bool, d.1 ≠ z₀ → d.1 ≠ z₁ → (Γ.rot d).1 ≠ z₁ → Γ'.rot d = Γ.rot d :=
      fun d d0 d1 dr => hc.rot_eq d d0 d1 fun i e => dr (by rw [e, hc.rot_leg])
    have hrest : ∀ q ∈ L, ∀ i, Γ'.rot (q.2, i) = (q.1, i) := fun q hq i => by
      have e := (hb q (List.mem_cons_of_mem _ hq)).2 i
      rw [keep (q.2, i) (fun e' => (o₀ q hq).2 e'.symm) (fun e' => (o₁ q hq).2 e'.symm)
        (by rw [e]; exact fun e' => (o₁ q hq).1 e'.symm), e]
    obtain ⟨T, hT, hoff, hon⟩ := ih
      ⟨hpw.2, fun q hq => ⟨(hb q (List.mem_cons_of_mem _ hq)).1, hrest q hq⟩⟩
    have hleg : ∀ i, Γ.rot (z₀, i) = leg i := hc.rot_first
    refine ⟨T, .cons hc o₀ o₁ hT, fun d hd hr => ?_, fun p hp i => ?_⟩
    · obtain ⟨d0, d1⟩ := hd (z₀, z₁) List.mem_cons_self
      obtain ⟨-, r1⟩ := hr (z₀, z₁) List.mem_cons_self
      rw [← keep d d0 d1 r1]
      exact hoff d (fun q hq => hd q (List.mem_cons_of_mem _ hq))
        (keep d d0 d1 r1 ▸ fun q hq => hr q (List.mem_cons_of_mem _ hq))
    rcases List.mem_cons.1 hp with rfl | hp
    · have ho : IsOffBands L (cond i z₁ z₀) := by cases i <;> assumption
      have hl : IsOffBands L (leg i).1 := fun q hq => by
        have hne' : ∀ j, Γ.rot (q.2, j) ≠ (z₁, i) := fun j e => (o₁ q hq).1
          ((congrArg Prod.fst ((hb q (List.mem_cons_of_mem _ hq)).2 j)).symm.trans
            (congrArg Prod.fst e)).symm
        refine ⟨fun e => ?_, fun e => hne' (leg i).2 (by rw [← e]; exact hc.rot_leg i)⟩
        have h0 := (hb q (List.mem_cons_of_mem _ hq)).2 (leg i).2
        rw [← e, ← hleg] at h0
        exact (o₀ q hq).2 (congrArg Prod.fst (Γ.rot.injective h0)).symm
      refine ⟨?_, ?_, ?_⟩
      · rw [hleg, hoff _ hl (by rw [hc.cut_rot_leg]; exact ho), hc.cut_rot_leg]
      · rw [hoff _ ho (by rw [hc.cut_rot_loop]; exact ho), hc.cut_rot_loop]
      · rw [hleg, hoff _ ho (by rw [hc.cut_rot_loop']; exact hl), hc.cut_rot_loop']
    · obtain ⟨pne, prot⟩ := hb p (List.mem_cons_of_mem _ hp)
      have e : Γ'.rot (p.1, i) = Γ.rot (p.1, i) := by
        refine keep _ (fun e => (o₀ p hp).1 e.symm) (fun e => (o₁ p hp).1 e.symm) fun e => ?_
        have e' := hc.rot_leg (Γ.rot (p.1, i)).2
        rw [show ((z₁, (Γ.rot (p.1, i)).2) : E × Bool) = Γ.rot (p.1, i) from
          Prod.ext e.symm rfl] at e'
        have e'' := congrArg Prod.fst (Γ.rot.injective e')
        have l2 : Γ.rot (Γ.rot (p.1, i)) = (p.2, i) := by rw [← prot i, Γ.rot_rot_rot]
        have z2 := hc.rot_second (Γ.rot (p.1, i)).2
        rw [show ((z₁, (Γ.rot (p.1, i)).2) : E × Bool) = Γ.rot (p.1, i) from
          Prod.ext e.symm rfl, l2] at z2
        exact (o₀ p hp).2 (congrArg Prod.fst z2).symm
      have := hon p hp i
      rwa [e] at this

end Exists

section Sum

variable [DecidableEq E]

/-- The coordinates on the graph with the bands of the list cut: both edges of a band get the
sum over the band. -/
def cutSum : List (E × E) → (E → ℤ) → E → ℤ
  | [], m => m
  | p :: L, m => cutSum L fun e => if e = p.1 ∨ e = p.2 then m p.1 + m p.2 else m e

/-- Away from the bands nothing changes. -/
theorem cutSum_of_isOffBands (m : E → ℤ) {e : E} (he : IsOffBands L e) : cutSum L m e = m e := by
  induction L generalizing m with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨h0, h1⟩ := he p List.mem_cons_self
    rw [cutSum, ih _ fun q hq => he q (List.mem_cons_of_mem _ hq)]
    simp [h0, h1]

/-- On a band both edges get the sum. -/
theorem cutSum_of_mem (m : E → ℤ)
    (h : L.Pairwise fun p q => p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) {p : E × E}
    (hp : p ∈ L) : cutSum L m p.1 = m p.1 + m p.2 ∧ cutSum L m p.2 = m p.1 + m p.2 := by
  induction L generalizing m with
  | nil => exact absurd hp List.not_mem_nil
  | cons a L ih =>
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.1 hp with rfl | hp'
    · rw [cutSum, cutSum_of_isOffBands _ fun q hq => ⟨(h.1 q hq).1, (h.1 q hq).2.1⟩,
        cutSum_of_isOffBands _ fun q hq => ⟨(h.1 q hq).2.2.1, (h.1 q hq).2.2.2⟩]
      simp
    · obtain ⟨n1, n2, n3, n4⟩ := h.1 p hp'
      obtain ⟨e1, e2⟩ := ih (fun e => if e = a.1 ∨ e = a.2 then m a.1 + m a.2 else m e) h.2 hp'
      rw [cutSum, e1, e2]
      simp [n1.symm, n2.symm, n3.symm, n4.symm]

variable [Fintype E]

/-- **The segment criterion lifts through all the cuts.** -/
theorem IsCutAlong.rightLeftNonpos {T : TrivalentRibbonGraph E} (hL : IsCutAlong Γ L T)
    {m W : E → ℤ}
    (hband : ∀ p ∈ L, 0 ≤ m p.1 + m p.2 ∧ m p.1 ≤ 0 ∧ ∀ j : ℕ,
      (j : ℤ) * (m p.1 + m p.2) ≤ 2 * (m p.1 + m p.2) - m p.1 →
        W p.1 + j * (W p.1 + W p.2) ≤ 0)
    (hT : RightLeftNonpos T (cutSum L m) (cutSum L W)) : RightLeftNonpos Γ m W := by
  induction hL generalizing m W with
  | nil => exact hT
  | @cons Γ Γ' T z₀ z₁ leg L hc h₀ h₁ _ ih =>
    obtain ⟨hb, hz, hj⟩ := hband (z₀, z₁) List.mem_cons_self
    refine hc.rightLeftNonpos (m' := fun e => if e = z₀ ∨ e = z₁ then m z₀ + m z₁ else m e)
      (W' := fun e => if e = z₀ ∨ e = z₁ then W z₀ + W z₁ else W e) hb hz
      (fun e e0 e1 => by simp [e0, e1]) (by simp) (by simp) (fun e e0 e1 => by simp [e0, e1])
      (by simp) (by simp) (ih (fun p hp => ?_) hT) hj
    have n1 := (h₀ p hp).1.symm
    have n2 := (h₀ p hp).2.symm
    have n3 := (h₁ p hp).1.symm
    have n4 := (h₁ p hp).2.symm
    simpa [n1, n2, n3, n4] using hband p (List.mem_cons_of_mem _ hp)

end Sum

end ConjectureProofs.FGDuality.Stable
