/-
Every oriented third move from one braid-like form and second moves.
-/
import Canon.Lemmas.Diagram.TriangleBigon
import Canon.Lemmas.Diagram.OrientedMoves

/-!
# The oriented third moves from one braid-like form

The eight oriented forms of the third Reidemeister move follow from the form with three positive
crossings, that of the braid relation `σ₁σ₂σ₁ = σ₂σ₁σ₂`, and second moves, on codes: a move at a
triangle with a negative crossing is a second move, a move at a triangle with one negative
crossing less (`Diagram.PD.exists_sideTriangle`) and a second move.  All intermediate codes are
diagrams on the sphere.

## Main definitions

* `Diagram.PD.braidlikeForms`: the second moves and the third move with three positive crossings.

## Main results

* `Diagram.PD.FlipsOrientedTriangle.orientedReidemeisterEquivalent`,
  `Diagram.PD.IsOrientedReidemeisterMove.orientedReidemeisterEquivalent_braidlike`: every oriented
  third move is a composite of relabellings and moves of these forms.
-/

open Equiv

namespace Diagram

namespace PD

/-- The oriented forms of the second move and the oriented form of the third move with three
positive crossings. -/
def braidlikeForms : Set (Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool) :=
  insert (.inr (.inr (true, true, true))) (Set.range fun τ => .inr (.inl τ))

variable {D : PD} {a b c : D.Dart}

/-- The corners of a triangle may be named from the second one. -/
theorem orientedReidemeisterEquivalent_rotate (o : D.Orientation) (hab : a.1 ≠ b.1)
    (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1) (h₁ : D.edge (D.rot a) = b) (h₂ : D.edge (D.rot b) = c)
    (h₃ : D.edge (D.rot c) = a)
    (h : OrientedReidemeisterEquivalent braidlikeForms ⟨D, o⟩
      ⟨D.flipTriangle b c a, o.conjEdge _ (o.out_trianglePerm h₂ h₃ h₁)⟩) :
    OrientedReidemeisterEquivalent braidlikeForms ⟨D, o⟩
      ⟨D.flipTriangle a b c, o.conjEdge _ (o.out_trianglePerm h₁ h₂ h₃)⟩ := by
  refine h.trans (OrientedReidemeisterEquivalent.of_isoCarrying ?_)
  have hcongr : ∀ ρ ρ' : Perm D.Dart, ρ = ρ' →
      IsoCarrying (D.conjEdge ρ) (D.conjEdge ρ') o.out o.out := by
    rintro ρ _ rfl
    exact IsoCarrying.refl _ _
  exact hcongr _ _ (D.trianglePerm_rotate hab hbc hac)

/-- A strand is moved across a triangle with three positive crossings by moves of the forms
`Diagram.PD.braidlikeForms`. -/
theorem orientedReidemeisterEquivalent_flip_of_positive (o : D.Orientation) (hab : a.1 ≠ b.1)
    (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1) (h₁ : D.edge (D.rot a) = b) (h₂ : D.edge (D.rot b) = c)
    (h₃ : D.edge (D.rot c) = a) (hnc : ¬ (D.isOver a = D.isOver b ∧ D.isOver b = D.isOver c))
    (sa : D.sign o a.1 = 1) (sb : D.sign o b.1 = 1) (sc : D.sign o c.1 = 1) :
    OrientedReidemeisterEquivalent braidlikeForms ⟨D, o⟩
      ⟨D.flipTriangle a b c, o.conjEdge _ (o.out_trianglePerm h₁ h₂ h₃)⟩ := by
  have key : ∀ {a b c : D.Dart}, a.1 ≠ b.1 → b.1 ≠ c.1 → a.1 ≠ c.1 →
      ∀ (h₁ : D.edge (D.rot a) = b) (h₂ : D.edge (D.rot b) = c) (h₃ : D.edge (D.rot c) = a),
      D.sign o a.1 = 1 → D.sign o b.1 = 1 → D.sign o c.1 = 1 →
      D.isOver a = true → D.isOver c = false →
      OrientedReidemeisterEquivalent braidlikeForms ⟨D, o⟩
        ⟨D.flipTriangle a b c, o.conjEdge _ (o.out_trianglePerm h₁ h₂ h₃)⟩ := by
    intro a b c hab hbc hac h₁ h₂ h₃ sa sb sc ha hc
    refine OrientedReidemeisterEquivalent.of_move
      (τ := .inr (.inr (true, true, true))) (Set.mem_insert _ _) (Or.inl ?_)
    refine flipsOrientedTriangle_iff.2 ⟨a, b, c, hab, hbc, hac, h₁, h₂, h₃, ha, hc,
      iff_of_true rfl ?_, iff_of_true rfl ?_, iff_of_true rfl sb, IsoCarrying.refl _ _⟩
    · split
      exacts [sa, sc]
    · split
      exacts [sc, sa]
  cases ha : D.isOver a <;> cases hb : D.isOver b <;> cases hc : D.isOver c
  · exact absurd ⟨ha.trans hb.symm, hb.trans hc.symm⟩ hnc
  · exact orientedReidemeisterEquivalent_rotate o hab hbc hac h₁ h₂ h₃
      (orientedReidemeisterEquivalent_rotate o hbc hac.symm hab.symm h₂ h₃ h₁
        (key hac.symm hab hbc.symm h₃ h₁ h₂ sc sa sb hc hb))
  · exact orientedReidemeisterEquivalent_rotate o hab hbc hac h₁ h₂ h₃
      (key hbc hac.symm hab.symm h₂ h₃ h₁ sb sc sa hb ha)
  · exact orientedReidemeisterEquivalent_rotate o hab hbc hac h₁ h₂ h₃
      (key hbc hac.symm hab.symm h₂ h₃ h₁ sb sc sa hb ha)
  · exact key hab hbc hac h₁ h₂ h₃ sa sb sc ha hc
  · exact orientedReidemeisterEquivalent_rotate o hab hbc hac h₁ h₂ h₃
      (orientedReidemeisterEquivalent_rotate o hbc hac.symm hab.symm h₂ h₃ h₁
        (key hac.symm hab hbc.symm h₃ h₁ h₂ sc sa sb hc hb))
  · exact key hab hbc hac h₁ h₂ h₃ sa sb sc ha hc
  · exact absurd ⟨ha.trans hb.symm, hb.trans hc.symm⟩ hnc

/-- The number of negative crossings at the corners of a triangle. -/
abbrev negativeCorners (o : D.Orientation) (a b c : D.Dart) : ℕ :=
  (if D.sign o a.1 = 1 then 0 else 1) + (if D.sign o b.1 = 1 then 0 else 1) +
    (if D.sign o c.1 = 1 then 0 else 1)

/-- A strand is moved across a triangle whose strands lie in three layers, whatever the
directions, by moves of the forms `Diagram.PD.braidlikeForms`. -/
theorem orientedReidemeisterEquivalent_flipTriangle (o : D.Orientation) (hab : a.1 ≠ b.1)
    (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1) (h₁ : D.edge (D.rot a) = b) (h₂ : D.edge (D.rot b) = c)
    (h₃ : D.edge (D.rot c) = a)
    (hnc : ¬ (D.isOver a = D.isOver b ∧ D.isOver b = D.isOver c)) :
    OrientedReidemeisterEquivalent braidlikeForms ⟨D, o⟩
      ⟨D.flipTriangle a b c, o.conjEdge _ (o.out_trianglePerm h₁ h₂ h₃)⟩ := by
  induction hN : negativeCorners o a b c using Nat.strong_induction_on generalizing D with
  | _ N ih =>
  -- a move at a triangle whose first corner is negative
  have step : ∀ {a b c : D.Dart}, a.1 ≠ b.1 → b.1 ≠ c.1 → a.1 ≠ c.1 →
      ∀ (h₁ : D.edge (D.rot a) = b) (h₂ : D.edge (D.rot b) = c) (h₃ : D.edge (D.rot c) = a),
      ¬ (D.isOver a = D.isOver b ∧ D.isOver b = D.isOver c) → negativeCorners o a b c = N →
      D.sign o a.1 ≠ 1 → OrientedReidemeisterEquivalent braidlikeForms ⟨D, o⟩
        ⟨D.flipTriangle a b c, o.conjEdge _ (o.out_trianglePerm h₁ h₂ h₃)⟩ := by
    intro a b c hab hbc hac h₁ h₂ h₃ hnc hN sa
    obtain ⟨B, oB, a', b', c', hA, hB, hC, e₁, e₂, e₃, G, τ, τ', hncB, sA, sB, sC, hDB, hFG,
      hiso⟩ := exists_sideTriangle o hab hbc hac h₁ h₂ h₃ hnc
    have hlt : negativeCorners oB a' b' c' < N := by
      have hC1 : B.sign oB c'.1 = 1 := by
        rw [sC]
        rcases D.sign_eq_one_or o a.1 with h | h
        · exact absurd h sa
        · rw [h]
          rfl
      rw [← hN]
      unfold negativeCorners
      rw [sA, sB, if_pos hC1, if_neg sa]
      omega
    have h := ih _ hlt oB hA hB hC e₁ e₂ e₃ hncB rfl
    have hmem : ∀ τ : Bool × Bool, (.inr (.inl τ) : Bool × Bool ⊕ Bool × Bool ⊕
        Bool × Bool × Bool) ∈ braidlikeForms := fun τ => Set.mem_insert_of_mem _ ⟨τ, rfl⟩
    exact (OrientedReidemeisterEquivalent.of_move (hmem τ) (Or.inl hDB)).trans
      (h.trans ((OrientedReidemeisterEquivalent.of_isoCarrying hiso).trans
        (OrientedReidemeisterEquivalent.of_move (hmem τ') (Or.inr hFG))))
  have hnc₂ : ¬ (D.isOver b = D.isOver c ∧ D.isOver c = D.isOver a) :=
    fun h => hnc ⟨(h.1.trans h.2).symm, h.1⟩
  have hnc₃ : ¬ (D.isOver c = D.isOver a ∧ D.isOver a = D.isOver b) :=
    fun h => hnc ⟨h.2, (h.1.trans h.2).symm⟩
  by_cases sa : D.sign o a.1 = 1
  · by_cases sb : D.sign o b.1 = 1
    · by_cases sc : D.sign o c.1 = 1
      · exact orientedReidemeisterEquivalent_flip_of_positive o hab hbc hac h₁ h₂ h₃ hnc sa sb sc
      · refine orientedReidemeisterEquivalent_rotate o hab hbc hac h₁ h₂ h₃
          (orientedReidemeisterEquivalent_rotate o hbc hac.symm hab.symm h₂ h₃ h₁
            (step hac.symm hab hbc.symm h₃ h₁ h₂ hnc₃ ?_ sc))
        rw [← hN]
        unfold negativeCorners
        omega
    · refine orientedReidemeisterEquivalent_rotate o hab hbc hac h₁ h₂ h₃
        (step hbc hac.symm hab.symm h₂ h₃ h₁ hnc₂ ?_ sb)
      rw [← hN]
      unfold negativeCorners
      omega
  · exact step hab hbc hac h₁ h₂ h₃ hnc hN sa

/-- **Every oriented third move from one braid-like form.**  Two oriented diagrams that differ by
a third move of any oriented form are joined by relabellings, oriented second moves and third
moves with three positive crossings. -/
theorem FlipsOrientedTriangle.orientedReidemeisterEquivalent {tm tb mb : Bool}
    {X Y : Σ D : PD, D.Orientation} (h : FlipsOrientedTriangle tm tb mb X Y) :
    OrientedReidemeisterEquivalent braidlikeForms X Y := by
  obtain ⟨D, o⟩ := X
  obtain ⟨a, b, c, hab, hbc, hac, h₁, h₂, h₃, ha, hc, -, -, -, hiso⟩ :=
    flipsOrientedTriangle_iff.1 h
  have hnc : ¬ (D.isOver a = D.isOver b ∧ D.isOver b = D.isOver c) := fun h => by
    rw [← h.1, ha, hc] at h
    exact Bool.noConfusion h.2
  exact (orientedReidemeisterEquivalent_flipTriangle o hab hbc hac h₁ h₂ h₃ hnc).trans
    (OrientedReidemeisterEquivalent.of_isoCarrying hiso)

/-- An oriented Reidemeister move of the third kind, in either direction and of any of the eight
forms, is a composite of relabellings, oriented second moves and third moves with three positive
crossings. -/
theorem IsOrientedReidemeisterMove.orientedReidemeisterEquivalent_braidlike
    {σ : Bool × Bool × Bool} {X Y : Σ D : PD, D.Orientation}
    (h : IsOrientedReidemeisterMove (.inr (.inr σ)) X Y) :
    OrientedReidemeisterEquivalent braidlikeForms X Y := by
  rcases h with ⟨h, -⟩ | ⟨h, -⟩
  · exact FlipsOrientedTriangle.orientedReidemeisterEquivalent h
  · exact (FlipsOrientedTriangle.orientedReidemeisterEquivalent h).symm

end PD

end Diagram
