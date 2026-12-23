/-
Unwinding the horizontal band of a rational tangle in its denominator closure.
-/
import Canon.Diagram.Rational
import Canon.Diagram.ReidemeisterEquivalence
import Canon.Lemmas.Diagram.DetachThread

/-!
# The last band of a rational tangle and the 2-bridge link

The 2-bridge link `K[aₙ₋₁, …, a₁]` is the denominator closure of the tangle `T(aₙ, aₙ₋₁, …, a₁)`
for every `aₙ`: the crossings of the last band are horizontal, and after the closure they can be
unwound one after the other.  The library closes the tangle with `aₙ = 0`.

## Main results

* `Checks.TwoBridgeUnwinding.addsCurl_denominator_hTwist`: a crossing added on the right of any
  tangle diagram with four ends is a curl of the denominator closure.
* `Checks.TwoBridgeUnwinding.reidemeisterEquivalent_twoBridge`: the denominator closure of
  `T(x, aₙ₋₁, …, a₁)` can be transformed into the diagram `K[aₙ₋₁, …, a₁]` for every integer `x`.
-/

namespace Checks.TwoBridgeUnwinding

open Diagram Sum

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Cutting a pair out of a pairing commutes with an injective map of the points. -/
theorem detach_map {f : α → β} (hf : Function.Injective f) {e : α → α} {e' : β → β}
    (h : ∀ x, e' (f x) = f (e x)) (a b x : α) :
    detach e' (f a) (f b) (f x) = f (detach e a b x) := by
  simp only [detach, h, hf.swap_apply]

omit [DecidableEq α] in
/-- The points in the range of `f` keep their partners when two points outside the range, whose
partners are outside as well, are cut out. -/
theorem detach_of_notMem_range {f : α → β} {e : α → α} {e' : β → β}
    (h : ∀ x, e' (f x) = f (e x)) {a b : β} (ha : ∀ x, f x ≠ a) (hb : ∀ x, f x ≠ e' b) (x : α) :
    detach e' a b (f x) = f (e x) := by
  simp only [detach, Equiv.swap_apply_of_ne_of_ne (ha _) (hb _), h]

/-- **A crossing added on the right is a curl of the denominator closure**: twisting the two right
ends of a tangle diagram about each other adds a curl to its denominator closure, a positive one
if the overcrossing strand has positive slope. -/
theorem addsCurl_denominator_hTwist (pos : Bool) (T : TangleB.PD 2 2) :
    PD.AddsCurl pos (denominator T) (denominator (hTwist pos T)) := by
  obtain ⟨K, hK, hKd, hKe, hNE, hSE, h3, h2⟩ :=
    exists_thread_detach_detach_extendEdge (B := Fin 2 ⊕ Fin 2) T.edge_edge T.edge_ne
      (κ := fun i => 3 - i) (by decide) (by decide) (b₁ := endNE) (b₂ := endSE) (i₁ := 3)
      (i₂ := 2) (by decide) (by decide) (by decide)
  let q : ZMod 4 → (Fin (T.numCrossings + 1) × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) :=
    fun i => inl (Fin.last _, i)
  replace hNE : K (inr endNE) = q 0 := hNE
  replace hSE : K (inr endSE) = q 1 := hSE
  obtain ⟨D, hD⟩ : ∃ D : (Fin (T.numCrossings + 1) × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) →
      (Fin (T.numCrossings + 1) × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2), D = (hTwist pos T).edge := ⟨_, rfl⟩
  have i0 : ∀ x, D (D x) = x := by rw [hD]; exact (hTwist pos T).edge_edge
  have n0 : ∀ x, D x ≠ x := by rw [hD]; exact (hTwist pos T).edge_ne
  replace hK : ∀ x, D (K x) = K (T.edge x) := by rw [hD]; exact hK
  replace h3 : D (q 3) = inr endNE := by rw [hD]; exact h3
  replace h2 : D (q 2) = inr endSE := by rw [hD]; exact h2
  have hq : ∀ i j, i ≠ j → q i ≠ q j := fun i j hij h => hij (by simpa [q] using h)
  have hqr : ∀ i b, q i ≠ inr b := fun i b h => by simp [q] at h
  have hW : ∀ b : Fin 2 ⊕ Fin 2, b ≠ endNE → b ≠ endSE → K (inr b) = inr b := hKe
  have hd : ∀ c i j, K (inl (c, i)) ≠ q j := fun c i j h => by
    rw [hKd] at h
    exact Fin.castSucc_ne_last c (by simpa [q] using congrArg (Sum.elim Prod.fst fun _ => 0) h)
  -- the thread map has a left inverse
  have hv : ∀ x : (Fin T.numCrossings × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2), (∃ c i, x = inl (c, i)) ∨
      x = inr endNE ∨ x = inr endSE ∨ ∃ b, b ≠ endNE ∧ b ≠ endSE ∧ x = inr b := by
    rintro (⟨c, i⟩ | b)
    · exact Or.inl ⟨c, i, rfl⟩
    · by_cases h : b = endNE
      · exact Or.inr (Or.inl (by rw [h]))
      · by_cases h' : b = endSE
        · exact Or.inr (Or.inr (Or.inl (by rw [h'])))
        · exact Or.inr (Or.inr (Or.inr ⟨b, h, h', rfl⟩))
  let L : (Fin (T.numCrossings + 1) × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) →
      (Fin T.numCrossings × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) :=
    Sum.elim (fun d => if h : d.1.val < T.numCrossings then inl (⟨d.1.val, h⟩, d.2) else
      if d.2 = 0 then inr endNE else inr endSE) inr
  have hinj : Function.Injective K := by
    refine Function.LeftInverse.injective (g := L) fun x => ?_
    rcases hv x with ⟨c, i, rfl⟩ | rfl | rfl | ⟨b, hb, hb', rfl⟩
    · rw [hKd]; simp [L]
    · rw [hNE]; simp [L, q]
    · rw [hSE]
      simp [L, q, show ¬ (1 : ZMod 4) = 0 by decide]
    · rw [hW b hb hb']; rfl
  have hK3 : ∀ x, K x ≠ q 3 := by
    intro x
    rcases hv x with ⟨c, i, rfl⟩ | rfl | rfl | ⟨b, hb, hb', rfl⟩
    · exact hd c i 3
    · rw [hNE]; exact hq _ _ (by decide)
    · rw [hSE]; exact hq _ _ (by decide)
    · rw [hW b hb hb']; exact (hqr _ _).symm
  have hK2 : ∀ x, K x ≠ q 2 := by
    intro x
    rcases hv x with ⟨c, i, rfl⟩ | rfl | rfl | ⟨b, hb, hb', rfl⟩
    · exact hd c i 2
    · rw [hNE]; exact hq _ _ (by decide)
    · rw [hSE]; exact hq _ _ (by decide)
    · rw [hW b hb hb']; exact (hqr _ _).symm
  have hKNE : ∀ x, K x ≠ inr endNE := by
    intro x
    rcases hv x with ⟨c, i, rfl⟩ | rfl | rfl | ⟨b, hb, hb', rfl⟩
    · rw [hKd]; simp
    · rw [hNE]; exact hqr _ _
    · rw [hSE]; exact hqr _ _
    · rw [hW b hb hb']; simpa using hb
  -- the closing arcs
  set e₁ := detach T.edge (inr endNW) (inr endSW) with he₁
  set D₁ := detach D (inr endNW) (inr endSW) with hD₁
  have h1 : ∀ x, D₁ (K x) = K (e₁ x) := fun x => by
    have := detach_map hinj hK (inr endNW) (inr endSW) x
    rwa [hW _ (by decide) (by decide), hW _ (by decide) (by decide)] at this
  have i1 : ∀ x, D₁ (D₁ x) = x := detach_detach i0 _ _
  have n1 : ∀ x, D₁ x ≠ x := detach_ne n0 _ _
  have h13 : D₁ (inr endNE) = q 3 :=
    detach_of_pair i0 (by rw [← h3, i0]) (by simp) (hqr _ _) (by simp) (hqr _ _)
  have h12 : D₁ (inr endSE) = q 2 :=
    detach_of_pair i0 (by rw [← h2, i0]) (by simp) (hqr _ _) (by simp) (hqr _ _)
  set D₂ := detach D₁ (inr endNE) (inr endSE) with hD₂
  have i2 : ∀ x, D₂ (D₂ x) = x := detach_detach i1 _ _
  have n2 : ∀ x, D₂ x ≠ x := detach_ne n1 _ _
  have h₂ : ∀ x, D₂ (K x) = K (e₁ x) :=
    detach_of_notMem_range h1 hKNE (by rw [h12]; exact hK2)
  have h23 : D₂ (q 3) = q 2 := by
    have := detach_partner i1 n1 (a := inr endNE) (b := inr endSE) (by simp)
    rwa [h13, h12] at this
  have h20 : ∀ x, e₁ x = inr endNE → D₂ (K x) = q 0 := fun x hx => by rw [h₂, hx, hNE]
  have h21 : ∀ x, e₁ x = inr endSE → D₂ (K x) = q 1 := fun x hx => by rw [h₂, hx, hSE]
  have i1' : ∀ x, e₁ (e₁ x) = x := detach_detach T.edge_edge _ _
  have n1' : ∀ x, e₁ x ≠ x := detach_ne T.edge_ne _ _
  -- the two strands through the new crossing are pulled straight
  set D₃ := detach D₂ (q 0) (q 2) with hD₃
  have i3 : ∀ x, D₃ (D₃ x) = x := detach_detach i2 _ _
  have n3 : ∀ x, D₃ x ≠ x := detach_ne n2 _ _
  have h32 : D₂ (q 2) = q 3 := by rw [← h23, i2]
  have hK0 : ∀ x, K x = q 0 → x = inr endNE := fun x hx => hinj (hx.trans hNE.symm)
  have hK1 : ∀ x, K x = q 1 → x = inr endSE := fun x hx => hinj (hx.trans hSE.symm)
  have e3 : ∀ x, x ≠ inr endNE → e₁ x ≠ inr endNE → D₃ (K x) = K (e₁ x) := fun x hx hx' => by
    rw [← h₂]
    exact detach_apply_of_ne_of_ne i2 (fun h => hx (hK0 x h)) (hK2 x)
      (fun h => hx' (hK0 _ ((h₂ x).symm.trans h))) (fun h => hK2 _ ((h₂ x).symm.trans h))
  have e3' : ∀ x, e₁ x = inr endNE → D₃ (K x) = q 3 := fun x hx => by
    rw [← h32]
    exact detach_apply_of_eq_left i2 n2 (hq _ _ (by decide)) (h20 x hx)
  have e33 : D₃ (q 3) = K (e₁ (inr endNE)) := by
    rw [← h₂, hNE]
    exact detach_apply_of_eq_right i2 n2 (hq _ _ (by decide)) h23
  have e4 : ∀ x, x ≠ inr endNE → x ≠ inr endSE →
      detach D₃ (q 1) (q 3) (K x) = K (detach e₁ (inr endNE) (inr endSE) x) := fun x hx hx' => by
    have hne : (inr endNE : (Fin T.numCrossings × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2)) ≠ inr endSE := by
      simp
    have hSE' : e₁ x = inr endNE → e₁ (inr endSE) ≠ inr endNE := fun h h' =>
      hx' (by rw [← i1' x, h, ← h', i1'])
    by_cases h : e₁ x = inr endNE
    · rw [detach_apply_of_eq_left i1' n1' hne h,
        detach_apply_of_eq_right i3 n3 (hq _ _ (by decide)) (e3' x h), ← hSE]
      exact e3 _ hne.symm (hSE' h)
    · by_cases h' : e₁ x = inr endSE
      · rw [detach_apply_of_eq_right i1' n1' hne h', ← e33]
        exact detach_apply_of_eq_left i3 n3 (hq _ _ (by decide)) (by rw [e3 x hx h, h', hSE])
      · rw [detach_apply_of_ne_of_ne i1' hx hx' h h', ← e3 x hx h]
        refine detach_apply_of_ne_of_ne i3 (fun hh => hx' (hK1 x hh)) (hK3 x) ?_ ?_
        · rw [e3 x hx h]
          exact fun hh => h' (hK1 _ hh)
        · rw [e3 x hx h]
          exact hK3 _
  -- back to the diagrams
  let c : (denominator (hTwist pos T)).Crossing := Fin.last T.numCrossings
  have hE : ∀ b : Fin (T.numCrossings + 1) × ZMod 4,
      D₂ (inl b) = inl ((denominator (hTwist pos T)).edge b) := fun b => by
    rw [hD₂, hD₁, hD]
    exact detach_detach_inl (hTwist pos T) (by decide) b
  have hs : ∀ b : Fin (T.numCrossings + 1) × ZMod 4, detach D₃ (q 1) (q 3) (inl b) =
      inl ((denominator (hTwist pos T)).straightened [c] b) := fun b =>
    detach_map inl_injective (detach_map inl_injective hE (c, 0) (c, 2)) (c, 1) (c, 3) b
  refine ⟨(c, 2), ?_, ?_, Fin.castSucc, fun _ => 0, ?_, Fin.castSucc_injective _, ?_, ?_, ?_⟩
  · exact inl_injective ((hE _).symm.trans h32)
  · have hl : (hTwist pos T).oddOver (Fin.last T.numCrossings) = pos :=
      dif_neg (lt_irrefl T.numCrossings)
    show (decide ((2 : ZMod 4) = 1 ∨ (2 : ZMod 4) = 3) ==
      (hTwist pos T).oddOver (Fin.last T.numCrossings)) = !pos
    rw [hl]
    cases pos <;> decide
  · have l0 : D (inr endNW) = inr endSW ↔ T.edge (inr endNW) = inr endSW := by
      have hN := hK (inr endNW)
      rw [hW endNW (by decide) (by decide)] at hN
      have hS := hW endSW (by decide) (by decide)
      exact ⟨fun h => hinj (hN.symm.trans (h.trans hS.symm)), fun h => hN.trans (by rw [h, hS])⟩
    have l1 : D₁ (inr endNE) ≠ inr endSE := by rw [h13]; exact hqr _ _
    have l2 : D₂ (q 0) ≠ q 2 := by rw [← hNE, h₂]; exact hK2 _
    have l3 : D₃ (q 1) = q 3 ↔ e₁ (inr endNE) = inr endSE := by
      rw [← hSE]
      constructor
      · intro h
        by_contra hne
        have hne' : e₁ (inr endSE) ≠ inr endNE := fun hh => hne (by rw [← hh, i1'])
        exact hK3 _ ((e3 (inr endSE) (by simp) hne').symm.trans h)
      · intro h
        exact e3' _ (by rw [← h, i1'])
    have m0 : (hTwist pos T).edge (inr endNW) = inr endSW ↔ T.edge (inr endNW) = inr endSW := by
      rw [← hD]; exact l0
    have m1 : ¬ detach (hTwist pos T).edge (inr endNW) (inr endSW) (inr endNE) = inr endSE := by
      rw [← hD]; exact l1
    have m2 : ¬ (denominator (hTwist pos T)).edge (c, 0) = (c, 2) := fun h =>
      l2 ((hE (c, 0)).trans (congrArg inl h))
    have m3 : detach (denominator (hTwist pos T)).edge (c, 0) (c, 2) (c, 1) = (c, 3) ↔
        e₁ (inr endNE) = inr endSE := by
      rw [← l3]
      have := detach_map inl_injective hE (c, 0) (c, 2) (c, 1)
      exact ⟨fun h => this.trans (congrArg inl h), fun h => inl_injective (this.symm.trans h)⟩
    show T.loops + (if T.edge (inr endNW) = inr endSW then 1 else 0) +
        (if e₁ (inr endNE) = inr endSE then 1 else 0) =
      T.loops + (if (hTwist pos T).edge (inr endNW) = inr endSW then 1 else 0) +
        (if detach (hTwist pos T).edge (inr endNW) (inr endSW) (inr endNE) = inr endSE
          then 1 else 0) +
        (0 + (if (denominator (hTwist pos T)).edge (c, 0) = (c, 2) then 1 else 0) +
          if detach (denominator (hTwist pos T)).edge (c, 0) (c, 2) (c, 1) = (c, 3)
            then 1 else 0)
    rw [if_congr m0 rfl rfl, if_neg m1, if_neg m2, if_congr m3 rfl rfl]
    omega
  · refine fun b => ⟨fun hb x hx => ?_, fun hb => ?_⟩
    · rw [List.mem_singleton] at hb
      exact Fin.castSucc_ne_last x (hx.trans hb)
    · rw [List.mem_singleton]
      rcases Fin.eq_castSucc_or_eq_last b with ⟨x, rfl⟩ | h
      · exact absurd rfl (hb x)
      · exact h
  · intro (x : Fin T.numCrossings) i
    have ht : detach e₁ (inr endNE) (inr endSE) (inl (x, i)) =
        inl ((denominator T).edge (x, i)) := detach_detach_inl T (by decide) (x, i)
    have := e4 (inl (x, i)) (by simp) (by simp)
    rw [hKd, ht] at this
    have hx : (denominator (hTwist pos T)).straightened [c] (x.castSucc, i) =
        (((denominator T).edge (x, i)).1.castSucc, ((denominator T).edge (x, i)).2) :=
      inl_injective ((hs (x.castSucc, i)).symm.trans (this.trans (hKd _ _)))
    have hy := add_zero ((denominator T).edge (x, i)).2
    show (denominator (hTwist pos T)).straightened [c] (x.castSucc, i + 0) =
      (((denominator T).edge (x, i)).1.castSucc, ((denominator T).edge (x, i)).2 + 0)
    rw [add_zero i, hx, hy]
  · intro x i
    rw [add_zero]
    have hx : (hTwist pos T).oddOver x.castSucc = T.oddOver x := dif_pos x.isLt
    show (decide (i = 1 ∨ i = 3) == (hTwist pos T).oddOver x.castSucc) =
      (decide (i = 1 ∨ i = 3) == T.oddOver x)
    rw [hx]

/-- **The last band of the rational tangle does not matter**: for every integer `x` the denominator
closure of the diagram of `T(x, aₙ₋₁, …, a₁)` can be transformed into the diagram
`K[aₙ₋₁, …, a₁]` by Reidemeister moves. -/
theorem reidemeisterEquivalent_twoBridge (x : ℤ) (a : List ℤ) :
    (denominator (rationalTangle (x :: a))).ReidemeisterEquivalent (twoBridge a) := by
  have key : ∀ (pos : Bool) (n : ℕ) (T : TangleB.PD 2 2),
      (denominator ((hTwist pos)^[n] T)).ReidemeisterEquivalent (denominator T) := by
    intro pos n T
    induction n with
    | zero => exact Relation.ReflTransGen.refl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact Relation.ReflTransGen.head
        (Or.inr (Or.inl (Or.inr ⟨pos, addsCurl_denominator_hTwist pos _⟩))) ih
  exact key _ _ _

end Checks.TwoBridgeUnwinding
