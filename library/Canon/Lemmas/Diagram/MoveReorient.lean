/-
Reidemeister moves between plane diagrams with some components reversed.
-/
import Canon.Lemmas.Diagram.MoveCrossings
import Canon.Lemmas.Diagram.PlaneSymmetry

/-!
# Moves between diagrams with reversed components

Two diagrams that differ by a Reidemeister move differ by one again when the same components of
both are reversed: each arc of the disc is run through backwards or not with the component that
carries it, also when several arcs lie on one component.

## Main results

* `Diagram.PlaneDiagram.AddsKink.exists_reorient`;
* `Diagram.PlaneDiagram.AddsBigon.exists_reorient`;
* `Diagram.PlaneDiagram.SlidesTriangle.exists_reorient`.
-/

open Set

namespace Diagram

namespace PlaneDiagram

variable {n : ℕ} (ε : Fin n → Bool) {D D' : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
  {i j k : Fin n} {a b a' b' a'' b'' : ℝ}

/-- The parameters of an interval, possibly reversed. -/
theorem flipParam_mem_Icc_iff (e : Bool) {a b t : ℝ} :
    t ∈ Icc (cond e (-b) a) (cond e (-a) b) ↔ flipParam e t ∈ Icc a b := by
  cases e
  · exact Iff.rfl
  · exact ⟨fun h => ⟨le_neg_of_le_neg h.2, neg_le.1 h.1⟩,
      fun h => ⟨neg_le.2 h.2, le_neg_of_le_neg h.1⟩⟩

/-- The closed arcs of the reversed circles. -/
theorem onArc_reorient_iff (i : Fin n) (a b : ℝ) (l : Fin n) (u : ℝ) :
    OnArc i (cond (ε i) (-b) a) (cond (ε i) (-a) b) l u ↔ OnArc i a b l (flipParam (ε l) u) := by
  by_cases hl : l = i
  · subst hl
    cases h : ε l
    · exact Iff.rfl
    · exact onArc_neg
  · exact ⟨fun h => absurd h.1 hl, fun h => absurd h.1 hl⟩

/-- The open arcs of the reversed circles. -/
theorem inArc_reorient_iff (i : Fin n) (a b : ℝ) (l : Fin n) (u : ℝ) :
    InArc i (cond (ε i) (-b) a) (cond (ε i) (-a) b) l u ↔ InArc i a b l (flipParam (ε l) u) := by
  by_cases hl : l = i
  · subst hl
    cases h : ε l
    · exact Iff.rfl
    · exact inArc_neg
  · exact ⟨fun h => absurd h.1 hl, fun h => absurd h.1 hl⟩

/-- A disc meets the diagram with components reversed in the same arcs. -/
theorem MeetsDisc.reorient {C O C₁ O₁ : Fin n → ℝ → Prop} (h : D.MeetsDisc c r C O)
    (hC : ∀ l u, C₁ l u ↔ C l (flipParam (ε l) u))
    (hO : ∀ l u, O₁ l u ↔ O l (flipParam (ε l) u)) :
    (D.reorient ε).MeetsDisc c r C₁ O₁ :=
  ⟨fun l u => (h.1 l _).trans (hC l u).symm, fun l u => (h.2 l _).trans (hO l u).symm⟩

/-- Diagrams changed in a disc are changed in it after reversing components. -/
theorem ChangedInDisc.reorient {C O C₁ O₁ : Fin n → ℝ → Prop} (h : ChangedInDisc D D' c r C O)
    (hC : ∀ l u, C₁ l u ↔ C l (flipParam (ε l) u))
    (hO : ∀ l u, O₁ l u ↔ O l (flipParam (ε l) u)) :
    ChangedInDisc (D.reorient ε) (D'.reorient ε) c r C₁ O₁ :=
  ⟨fun l u hu => h.1 l _ fun hv => hu ((hO l u).2 hv), h.2.1.reorient ε hC hO,
    h.2.2.reorient ε hC hO⟩

/-- The points where two arcs of the reversed circles meet. -/
theorem mem_arcMeet_reorient_iff (E : PlaneDiagram n) (i j : Fin n) (a b a' b' : ℝ) (p : ℝ × ℝ) :
    p ∈ (E.reorient ε).arcMeet i (cond (ε i) (-b) a) (cond (ε i) (-a) b) j
        (cond (ε j) (-b') a') (cond (ε j) (-a') b') ↔
      (flipParam (ε i) p.1, flipParam (ε j) p.2) ∈ E.arcMeet i a b j a' b' :=
  and_congr (flipParam_mem_Icc_iff _) (and_congr (flipParam_mem_Icc_iff _) Iff.rfl)

/-- Two arcs of the reversed circles that meet once meet once at the reversed parameters. -/
theorem arcMeet_reorient_singleton {x : ℝ × ℝ} (h : D.arcMeet i a b j a' b' = {x}) :
    (D.reorient ε).arcMeet i (cond (ε i) (-b) a) (cond (ε i) (-a) b) j
        (cond (ε j) (-b') a') (cond (ε j) (-a') b') =
      {(flipParam (ε i) x.1, flipParam (ε j) x.2)} := by
  ext p
  rw [mem_arcMeet_reorient_iff, h, mem_singleton_iff, mem_singleton_iff]
  constructor
  · rintro rfl
    simp only [flipParam_flipParam]
  · rintro rfl
    simp only [flipParam_flipParam]

/-- Double points of an arc of a reversed circle. -/
theorem mem_arcSelfMeet_reorient_cond_iff (E : PlaneDiagram n) (i : Fin n) (a b : ℝ) (p : ℝ × ℝ) :
    p ∈ (E.reorient ε).arcSelfMeet i (cond (ε i) (-b) a) (cond (ε i) (-a) b) ↔
      cond (ε i) (-p.2, -p.1) p ∈ E.arcSelfMeet i a b := by
  simp only [arcSelfMeet, mem_ofPred_eq, flipParam_mem_Icc_iff, reorient_apply]
  cases ε i
  · exact Iff.rfl
  · simp only [flipParam, cond_true, neg_lt_neg_iff]
    exact ⟨fun h => ⟨h.2.1, h.1, h.2.2.1, h.2.2.2.symm⟩,
      fun h => ⟨h.2.1, h.1, h.2.2.1, h.2.2.2.symm⟩⟩

/-- An arc without double points stays one. -/
theorem arcSelfMeet_reorient_eq_empty {E : PlaneDiagram n} (h : E.arcSelfMeet i a b = ∅) :
    (E.reorient ε).arcSelfMeet i (cond (ε i) (-b) a) (cond (ε i) (-a) b) = ∅ :=
  eq_empty_of_forall_notMem fun p hp => by
    have hp' := (mem_arcSelfMeet_reorient_cond_iff ε E i a b p).1 hp
    rw [h] at hp'
    exact hp'

/-- A crossing passed over is passed over at the reversed parameter. -/
theorem isOver_reorient_flipParam {E : PlaneDiagram n} {t : ℝ} (h : E.IsOver i t) :
    (E.reorient ε).IsOver i (flipParam (ε i) t) := by
  rw [reorient_over_iff, flipParam_flipParam]
  exact h

/-- **A first move** between diagrams with the same components reversed. -/
theorem AddsKink.exists_reorient {s t : ℝ} (h : AddsKink D D' c r i a b s t) :
    ∃ a₁ b₁ s₁ t₁, AddsKink (D.reorient ε) (D'.reorient ε) c r i a₁ b₁ s₁ t₁ := by
  obtain ⟨hC, h1, h2⟩ := h
  refine ⟨_, _, (cond (ε i) (-t, -s) (s, t)).1, (cond (ε i) (-t, -s) (s, t)).2,
    hC.reorient ε (onArc_reorient_iff ε i a b) (inArc_reorient_iff ε i a b),
    arcSelfMeet_reorient_eq_empty ε h1, ?_⟩
  ext p
  rw [mem_arcSelfMeet_reorient_cond_iff, h2, mem_singleton_iff, mem_singleton_iff, Prod.mk.eta]
  cases ε i
  · exact Iff.rfl
  · simp only [cond_true]
    constructor
    · intro e
      rw [Prod.ext_iff] at e ⊢
      exact ⟨le_antisymm (le_neg.2 e.2.ge) (neg_le.2 e.2.le), le_antisymm (le_neg.2 e.1.ge)
          (neg_le.2 e.1.le)⟩
    · rintro rfl
      simp

/-- **A second move** between diagrams with the same components reversed. -/
theorem AddsBigon.exists_reorient {p q : ℝ × ℝ} (h : AddsBigon D D' c r i j a b a' b' p q) :
    ∃ a₁ b₁ a₁' b₁' p₁ q₁,
      AddsBigon (D.reorient ε) (D'.reorient ε) c r i j a₁ b₁ a₁' b₁' p₁ q₁ := by
  obtain ⟨hC, h1, h2, h3, h1', h2', hpq, hlt, op, oq⟩ := h
  set φ : ℝ × ℝ → ℝ × ℝ := fun x => (flipParam (ε i) x.1, flipParam (ε j) x.2)
  have hφ : ∀ x, φ (φ x) = x := fun x => by simp only [φ, flipParam_flipParam]
  have hφ' : ∀ x y, φ x = y ↔ x = φ y := fun x y =>
    ⟨fun e => by rw [← e, hφ], fun e => by rw [e, hφ]⟩
  have hmeet : (D.reorient ε).arcMeet i (cond (ε i) (-b) a) (cond (ε i) (-a) b) j
      (cond (ε j) (-b') a') (cond (ε j) (-a') b') = ∅ :=
    eq_empty_of_forall_notMem fun x hx => by
      have hx' := (mem_arcMeet_reorient_iff ε D i j a b a' b' x).1 hx
      rw [h3] at hx'
      exact hx'
  have hpq' : (D'.reorient ε).arcMeet i (cond (ε i) (-b) a) (cond (ε i) (-a) b) j
      (cond (ε j) (-b') a') (cond (ε j) (-a') b') = {φ p, φ q} := by
    ext x
    rw [mem_arcMeet_reorient_iff, hpq]
    exact or_congr (hφ' x p) (hφ' x q)
  have hCh : ChangedInDisc (D.reorient ε) (D'.reorient ε) c r
      (fun l u => OnArc i (cond (ε i) (-b) a) (cond (ε i) (-a) b) l u ∨
        OnArc j (cond (ε j) (-b') a') (cond (ε j) (-a') b') l u)
      (fun l u => InArc i (cond (ε i) (-b) a) (cond (ε i) (-a) b) l u ∨
        InArc j (cond (ε j) (-b') a') (cond (ε j) (-a') b') l u) :=
    hC.reorient ε
      (fun l u => or_congr (onArc_reorient_iff ε i a b l u) (onArc_reorient_iff ε j a' b' l u))
      fun l u => or_congr (inArc_reorient_iff ε i a b l u) (inArc_reorient_iff ε j a' b' l u)
  cases hi : ε i
  · refine ⟨_, _, _, _, φ p, φ q, hCh, arcSelfMeet_reorient_eq_empty ε h1,
      arcSelfMeet_reorient_eq_empty ε h2, hmeet, arcSelfMeet_reorient_eq_empty ε h1',
      arcSelfMeet_reorient_eq_empty ε h2', hpq', ?_, isOver_reorient_flipParam ε op,
      isOver_reorient_flipParam ε oq⟩
    simpa [φ, hi, flipParam] using hlt
  · refine ⟨_, _, _, _, φ q, φ p, hCh, arcSelfMeet_reorient_eq_empty ε h1,
      arcSelfMeet_reorient_eq_empty ε h2, hmeet, arcSelfMeet_reorient_eq_empty ε h1',
      arcSelfMeet_reorient_eq_empty ε h2', hpq'.trans (pair_comm _ _), ?_,
      isOver_reorient_flipParam ε oq, isOver_reorient_flipParam ε op⟩
    simpa [φ, hi, flipParam] using hlt

/-- Two parameters of one circle met in opposite orders stay so when the circle is reversed. -/
theorem opposite_order_flipParam (e : Bool) {s t s' t' : ℝ}
    (h : s < t ∧ t' < s' ∨ t < s ∧ s' < t') :
    flipParam e s < flipParam e t ∧ flipParam e t' < flipParam e s' ∨
      flipParam e t < flipParam e s ∧ flipParam e s' < flipParam e t' := by
  cases e
  · exact h
  · simp only [flipParam, cond_true, neg_lt_neg_iff]
    exact h.symm

/-- A triangle of a diagram with components reversed. -/
theorem IsTriangle.reorient {x y z : ℝ × ℝ}
    (h : D.IsTriangle c r i j k a b a' b' a'' b'' x y z) :
    (D.reorient ε).IsTriangle c r i j k (cond (ε i) (-b) a) (cond (ε i) (-a) b)
      (cond (ε j) (-b') a') (cond (ε j) (-a') b') (cond (ε k) (-b'') a'') (cond (ε k) (-a'') b'')
      (flipParam (ε i) x.1, flipParam (ε j) x.2) (flipParam (ε i) y.1, flipParam (ε k) y.2)
      (flipParam (ε j) z.1, flipParam (ε k) z.2) := by
  obtain ⟨hM, h1, h2, h3, hx, hy, hz, ox, oy, oz⟩ := h
  exact ⟨hM.reorient ε
      (fun l u => or_congr (onArc_reorient_iff ε i a b l u)
        (or_congr (onArc_reorient_iff ε j a' b' l u) (onArc_reorient_iff ε k a'' b'' l u)))
      fun l u => or_congr (inArc_reorient_iff ε i a b l u)
        (or_congr (inArc_reorient_iff ε j a' b' l u) (inArc_reorient_iff ε k a'' b'' l u)),
    arcSelfMeet_reorient_eq_empty ε h1, arcSelfMeet_reorient_eq_empty ε h2,
    arcSelfMeet_reorient_eq_empty ε h3, arcMeet_reorient_singleton ε hx,
    arcMeet_reorient_singleton ε hy, arcMeet_reorient_singleton ε hz,
    isOver_reorient_flipParam ε ox, isOver_reorient_flipParam ε oy,
    isOver_reorient_flipParam ε oz⟩

/-- **A third move** between diagrams with the same components reversed. -/
theorem SlidesTriangle.exists_reorient {x y z x' y' z' : ℝ × ℝ}
    (h : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z') :
    ∃ a₁ b₁ a₁' b₁' a₁'' b₁'' x₁ y₁ z₁ x₁' y₁' z₁', SlidesTriangle (D.reorient ε) (D'.reorient ε)
      c r i j k a₁ b₁ a₁' b₁' a₁'' b₁'' x₁ y₁ z₁ x₁' y₁' z₁' := by
  obtain ⟨h0, hT, hT', o1, o2, o3⟩ := h
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _,
    fun l u hi hj hk => h0 l _ (fun hv => hi ((inArc_reorient_iff ε i a b l u).2 hv))
      (fun hv => hj ((inArc_reorient_iff ε j a' b' l u).2 hv))
      fun hv => hk ((inArc_reorient_iff ε k a'' b'' l u).2 hv),
    hT.reorient ε, hT'.reorient ε, opposite_order_flipParam _ o1, opposite_order_flipParam _ o2,
    opposite_order_flipParam _ o3⟩

end PlaneDiagram

end Diagram
