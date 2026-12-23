/-
Every face of a lifted triangulation is reached from every other across common sides.
-/
import Canon.Lemmas.FareySet.DualTree

/-!
# Induction over the faces of a lifted triangulation

A property of corners that holds at one corner, passes to the next corner of the same face and
passes across common sides holds at all corners: the number of edges separating a face from the
first drops across one of its sides.

* `FareySet.IdealTriangulation.forall_isCorner`.
-/

namespace FareySet.IdealTriangulation

variable {S E G C ι : Type*} [TopologicalSpace S] [TopologicalSpace E] [Group G] [CircularOrder C]
  [MulAction G C] [MulAction G E] [SimplyConnectedSpace E] {p : E → S} {cusp : C → Filter E}
  (T : IdealTriangulation G p cusp ι)

/-- A property of corners closed under rotation and under passing to the face across a side holds
at every corner once it holds at one. -/
theorem forall_isCorner {a b c : C} (hA : IsCorner T.label a b c) {P : C → C → C → Prop}
    (h0 : P a b c) (hrot : ∀ v x y, IsCorner T.label v x y → P v x y → P x y v)
    (hstep : ∀ v x y z, IsCorner T.label v x y → IsCorner T.label x v z → P v x y → P x v z)
    {v x y : C} (h : IsCorner T.label v x y) : P v x y := by
  induction hn : (sepSet T.label (a, b, c) (v, x, y)).ncard using Nat.strong_induction_on
    generalizing v x y with
  | _ n ih =>
    subst hn
    have hdiag := T.label_eq_none_of_isDiag
    have hnc := T.not_crosses
    have hswap : ∀ {u w : C}, (T.label s(u, w)).isSome → (T.label s(w, u)).isSome := fun hu => by
      rwa [Sym2.eq_swap]
    -- the face across the side `u w` of a rotation of the face
    have across : ∀ u w r, IsCorner T.label u w r → TripleOnArc u w (a, b, c) →
        sepSet T.label (a, b, c) (u, w, r) = sepSet T.label (a, b, c) (v, x, y) →
        P u w r := by
      intro u w r hu hon heq
      obtain ⟨t, ht⟩ : ∃ t, sbtw u t w := by
        rcases exists_sbtw_of_tripleOnArc hA.1 hon with h | h | h <;> exact ⟨_, h⟩
      obtain ⟨z, hz, hz1, hz2⟩ :=
        exists_face_of_label hnc T.finite_crosses T.exists_crosses hu.2.1 ht
      have hY : IsCorner T.label w u z := ⟨sbtw_cyclic_right hz, hswap hu.2.1, hz1, hz2⟩
      rcases ncard_sepSet_adjacent hdiag hnc T.finite_crosses hA hu hY with h1 | h1
      · exact hstep w u z r hY hu (ih _ (by rw [← heq, h1.2]; omega) hY rfl)
      · exact absurd ⟨hon, h1.1⟩ (not_tripleOnArc_both hA.1)
    have sep : ∀ A : C × C × C, sepSet T.label A (x, y, v) = sepSet T.label A (v, x, y) ∧
        sepSet T.label A (y, v, x) = sepSet T.label A (v, x, y) := fun A => by
      have hperm : ∀ p q : C,
          (TripleOnArc p q (x, y, v) ↔ TripleOnArc p q (v, x, y)) ∧
            (TripleOnArc p q (y, v, x) ↔ TripleOnArc p q (v, x, y)) := fun p q => by
        simp only [TripleOnArc]
        tauto
      simp only [sepSet, Separates, hperm, and_self]
    have h' : IsCorner T.label x y v := ⟨sbtw_cyclic_left h.1, h.2.2.1, h.2.2.2, h.2.1⟩
    have h'' : IsCorner T.label y v x := ⟨sbtw_cyclic_right h.1, h.2.2.2, h.2.1, h.2.2.1⟩
    rcases hA.tripleOnArc_or hdiag hnc h.2.1 with h1 | h1
    · exact across v x y h h1 rfl
    rcases hA.tripleOnArc_or hdiag hnc h.2.2.1 with h2 | h2
    · exact hrot _ _ _ h'' (hrot _ _ _ h' (across x y v h' h2 (sep _).1))
    rcases hA.tripleOnArc_or hdiag hnc h.2.2.2 with h3 | h3
    · exact hrot _ _ _ h'' (across y v x h'' h3 (sep _).2)
    rcases eq_rotation_of_tripleOnArc h.1 hA.1 h1 h2 h3 with e | e | e <;>
      simp only [Prod.mk.injEq] at e <;> obtain ⟨rfl, rfl, rfl⟩ := e
    · exact h0
    · exact hrot _ _ _ h'' (hrot _ _ _ h' h0)
    · exact hrot _ _ _ h'' h0

end FareySet.IdealTriangulation
