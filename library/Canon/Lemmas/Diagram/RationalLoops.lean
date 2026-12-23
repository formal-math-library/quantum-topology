/-
The components without crossings of the closures of rational tangle diagrams.
-/
import Canon.Diagram.Rational
import Canon.Lemmas.Diagram.DetachThread
import Canon.Lemmas.Diagram.DetachSmooth

/-!
# Components without crossings of closed rational tangles

An arc of the diagram of a rational tangle which joins two ends without meeting a crossing joins
either two neighbours on the top or bottom side, and then the numerator of the fraction vanishes,
or two neighbours on the left or right side, and then the denominator vanishes.  Hence the
numerator closure has no component without crossings unless the numerator or the denominator of
the fraction vanishes.

## Main results

* `Diagram.loops_numerator_rationalTangle`
-/

namespace Diagram

open Sum (inl inr)

/-- An arc without crossings between two ends of a diagram with one crossing more was such an arc
before the crossing was added, and avoids the ends at which it was added. -/
theorem edge_addCrossing_inr {T : TangleB.PD 2 2} {κ : ZMod 4 → ZMod 4} {hκ : ∀ i, κ (κ i) = i}
    {hκ' : ∀ i, κ i ≠ i} {b₁ b₂ : Fin 2 ⊕ Fin 2} {i₁ i₂ : ZMod 4} {pos : Bool} {hP}
    (hb : b₁ ≠ b₂) (hi : i₁ ≠ i₂) (hκi : κ i₁ ≠ i₂) {x y : Fin 2 ⊕ Fin 2}
    (h : (addCrossing T κ hκ hκ' b₁ b₂ i₁ i₂ pos hP).edge (inr x) = inr y) :
    x ∉ [b₁, b₂] ∧ y ∉ [b₁, b₂] ∧ T.edge (inr x) = inr y := by
  set D := addCrossing T κ hκ hκ' b₁ b₂ i₁ i₂ pos hP
  obtain ⟨K, hK, hKslot, hKend, hKb₁, hKb₂, hD₁, hD₂⟩ :=
    exists_thread_detach_detach_extendEdge T.edge_edge T.edge_ne hκ hκ' hb hi hκi
  have hmem : ∀ {u v}, D.edge (inr u) = inr v → u ∉ [b₁, b₂] := by
    intro u v huv hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact Sum.inl_ne_inr (((D.edge_edge _).symm.trans (congrArg D.edge hD₁)).trans huv)
    · exact Sum.inl_ne_inr (((D.edge_edge _).symm.trans (congrArg D.edge hD₂)).trans huv)
  have hx := hmem h
  have hy : y ∉ [b₁, b₂] := hmem (v := x) (by rw [← h, D.edge_edge])
  refine ⟨hx, hy, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx hy
  have h' : K (T.edge (inr x)) = inr y := by
    rw [← hK, hKend x hx.1 hx.2]
    exact h
  rcases hz : T.edge (inr x) with ⟨c, s⟩ | z
  · rw [hz, hKslot] at h'
    exact absurd h' Sum.inl_ne_inr
  · rw [hz] at h'
    rcases eq_or_ne z b₁ with rfl | h₁
    · rw [hKb₁] at h'
      exact absurd h' Sum.inl_ne_inr
    rcases eq_or_ne z b₂ with rfl | h₂
    · rw [hKb₂] at h'
      exact absurd h' Sum.inl_ne_inr
    rw [hKend z h₁ h₂] at h'
    exact congrArg _ (Sum.inr.inj h')

/-- An arc without crossings between two ends of an iterated twist was such an arc before, and
avoids the twisted ends if there is a twist. -/
theorem edge_iterate_inr {g : TangleB.PD 2 2 → TangleB.PD 2 2} {S : List (Fin 2 ⊕ Fin 2)}
    (hg : ∀ {T x y}, (g T).edge (inr x) = inr y → x ∉ S ∧ y ∉ S ∧ T.edge (inr x) = inr y)
    {T : TangleB.PD 2 2} {x y : Fin 2 ⊕ Fin 2} :
    ∀ {n : ℕ}, (g^[n] T).edge (inr x) = inr y →
      (n ≠ 0 → x ∉ S ∧ y ∉ S) ∧ T.edge (inr x) = inr y
  | 0, h => ⟨fun h0 => absurd rfl h0, h⟩
  | n + 1, h => by
    rw [Function.iterate_succ_apply'] at h
    obtain ⟨hx, hy, h⟩ := hg h
    exact ⟨fun _ => ⟨hx, hy⟩, (edge_iterate_inr hg h).2⟩

/-- A band of crossings adds no component without crossings. -/
theorem loops_iterate {g : TangleB.PD 2 2 → TangleB.PD 2 2} (hg : ∀ T, (g T).loops = T.loops)
    (T : TangleB.PD 2 2) : ∀ n : ℕ, (g^[n] T).loops = T.loops
  | 0 => rfl
  | n + 1 => by rw [Function.iterate_succ_apply', hg, loops_iterate hg T n]

/-- The value of a continued fraction whose first band is horizontal if `b` is true, vertical
otherwise. -/
def auxFraction : Bool → List ℤ → ℤ × ℤ
  | true, l => fraction l
  | false, l => (fraction l).swap

/-- The diagram of a rational tangle has no component without crossings, and an arc of it without
crossings joins two neighbours along a side; if this is the top or the bottom side the numerator
of the value vanishes, if it is the left or the right side the denominator does. -/
theorem rationalAux_arcs : ∀ (b : Bool) (l : List ℤ),
    (rationalAux b l).loops = 0 ∧ ∀ x y, (rationalAux b l).edge (inr x) = inr y →
      ((x = endNW ∧ y = endNE ∨ x = endNE ∧ y = endNW ∨ x = endSW ∧ y = endSE ∨
          x = endSE ∧ y = endSW) ∧ (auxFraction b l).1 = 0) ∨
      ((x = endNW ∧ y = endSW ∨ x = endSW ∧ y = endNW ∨ x = endNE ∧ y = endSE ∨
          x = endSE ∧ y = endNE) ∧ (auxFraction b l).2 = 0)
  | true, [] => ⟨rfl, fun x y h => by revert x y; decide⟩
  | false, [] => ⟨rfl, fun x y h => by revert x y; decide⟩
  | true, a :: l => by
    obtain ⟨hl, ih⟩ := rationalAux_arcs false l
    refine ⟨(loops_iterate (g := hTwist (decide (0 < a))) (fun _ => rfl) _ _).trans hl,
      fun x y h => ?_⟩
    obtain ⟨hS, hxy⟩ := edge_iterate_inr (S := [endNE, endSE])
      (fun h => edge_addCrossing_inr (by decide) (by decide) (by decide) h) h
    have key := ih x y hxy
    simp only [auxFraction, fraction, Prod.swap] at key ⊢
    rcases eq_or_ne a 0 with rfl | ha
    · simpa using key
    obtain ⟨hx, hy⟩ := hS (Int.natAbs_ne_zero.2 ha)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx hy
    rcases key with ⟨(h' | h' | h' | h'), -⟩ | ⟨hp, hd⟩
    · exact absurd h'.2 hy.1
    · exact absurd h'.1 hx.1
    · exact absurd h'.2 hy.2
    · exact absurd h'.1 hx.2
    · exact Or.inr ⟨hp, hd⟩
  | false, a :: l => by
    obtain ⟨hl, ih⟩ := rationalAux_arcs true l
    refine ⟨(loops_iterate (g := vTwist (decide (0 < a))) (fun _ => rfl) _ _).trans hl,
      fun x y h => ?_⟩
    obtain ⟨hS, hxy⟩ := edge_iterate_inr (S := [endNW, endNE])
      (fun h => edge_addCrossing_inr (by decide) (by decide) (by decide) h) h
    have key := ih x y hxy
    simp only [auxFraction, fraction, Prod.swap] at key ⊢
    rcases eq_or_ne a 0 with rfl | ha
    · simpa using key
    obtain ⟨hx, hy⟩ := hS (Int.natAbs_ne_zero.2 ha)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx hy
    rcases key with ⟨hp, hn⟩ | ⟨(h' | h' | h' | h'), -⟩
    · exact Or.inl ⟨hp, hn⟩
    · exact absurd h'.1 hx.1
    · exact absurd h'.2 hy.1
    · exact absurd h'.1 hx.2
    · exact absurd h'.2 hy.2

/-- The numerator closure of the rational tangle of a continued fraction whose value has
numerator and denominator different from zero has no component without crossings. -/
theorem loops_numerator_rationalTangle {l : List ℤ} (hp : (fraction l).1 ≠ 0)
    (hq : (fraction l).2 ≠ 0) : (numerator (rationalTangle l)).loops = 0 := by
  obtain ⟨hl, harc⟩ := rationalAux_arcs true l
  set T := rationalAux true l with hT
  have hnone : ∀ x y, T.edge (inr x) ≠ inr y := fun x y h => by
    rcases harc x y h with ⟨-, h⟩ | ⟨-, h⟩
    exacts [hp h, hq h]
  show T.loops + (if T.edge (inr endNW) = inr endNE then 1 else 0) +
    (if detach T.edge (inr endNW) (inr endNE) (inr endSW) = inr endSE then 1 else 0) = 0
  have h₂ : detach T.edge (inr endNW) (inr endNE) (inr endSW) = T.edge (inr endSW) :=
    detach_apply_of_ne_of_ne T.edge_edge (by simp) (by simp) (hnone _ _) (hnone _ _)
  rw [hl, h₂, if_neg (hnone _ _), if_neg (hnone _ _)]

end Diagram
