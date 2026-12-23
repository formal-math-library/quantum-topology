/-
Two discs of a knot diagram that are joined by neighbouring arcs.
-/
import Canon.JonesUnknot.Proofs.Halves.Replace

/-!
# Discs side by side

Two discs of a knot diagram that are joined by neighbouring arcs make up a larger disc.  Either of
them may be replaced by an equivalent disc, since the other one can be counted to the rest of the
diagram instead.

## Main definition

* `RefinedNotions.JonesUnknot.Disc.glue`: the disc made up of two discs.

## Main results

* `RefinedNotions.JonesUnknot.draws_glue_iff`: one of the two discs changes sides.
* `RefinedNotions.JonesUnknot.Disc.glue_equiv`: one of the two discs is replaced.
-/

open Diagram
open scoped Manifold

namespace RefinedNotions.JonesUnknot

namespace Disc

/-- The disc made up of the discs `A` and `T`.  The first `j` arcs that leave `A` lead to `T` and
enter it at the places `j - 1`, …, `1`, `0` of its rim. -/
def glue (A T : Disc) (j : ℕ) : Disc where
  size := A.size + T.size
  over := A.over ++ T.over
  edges := A.edges ++ T.edges.map (Prod.map (4 * A.size + ·) (4 * A.size + ·)) ++
    (A.rim.take j).zip ((T.rim.take j).map (4 * A.size + ·)).reverse
  rim := (T.rim.drop j).map (4 * A.size + ·) ++ A.rim.drop j

variable {A T T' B : Disc} {P : PD} {φ ψ : ℕ → P.Dart} {j : ℕ}

theorem length_rim_glue (A T : Disc) (j : ℕ) :
    (A.glue T j).rim.length = (T.rim.length - j) + (A.rim.length - j) := by
  simp [glue]

theorem IsWellFormed.glue (hA : A.IsWellFormed) (hT : T.IsWellFormed) (j : ℕ) :
    (A.glue T j).IsWellFormed where
  length_over := by simp [Disc.glue, hA.length_over, hT.length_over]
  edge_lt := by
    rintro ⟨x, y⟩ he
    simp only [Disc.glue, List.mem_append, List.mem_map] at he ⊢
    rcases he with (he | ⟨e, he, h⟩) | he
    · have := hA.edge_lt _ he
      lia
    · have := hT.edge_lt _ he
      simp only [Prod.map, Prod.mk.injEq] at h
      omega
    · have h1 := List.of_mem_zip he
      have h2 := hA.rim_lt _ (List.mem_of_mem_take h1.1)
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 h1.2)
      have h3 := hT.rim_lt _ (List.mem_of_mem_take hd)
      omega
  rim_lt := by
    intro d hd
    simp only [Disc.glue, List.mem_append, List.mem_map] at hd ⊢
    rcases hd with ⟨d, hd, rfl⟩ | hd
    · have := hT.rim_lt _ (List.mem_of_mem_drop hd)
      lia
    · have := hA.rim_lt _ (List.mem_of_mem_drop hd)
      lia

/-- A code made up of two codes is placed in a diagram when both are, without a common crossing, and
the first arcs on the rim of one lead to the other one. -/
theorem isPlaced_glue_iff (hA : A.IsWellFormed) (hT : T.IsWellFormed) (h1 : j ≤ A.rim.length)
    (h2 : j ≤ T.rim.length) : (A.glue T j).IsPlaced P φ ↔ A.IsPlaced P φ ∧
      T.IsPlaced P (fun n => φ (4 * A.size + n)) ∧
      (∀ c < A.size, ∀ c' < T.size, (φ (4 * c)).1 ≠ (φ (4 * A.size + 4 * c')).1) ∧
      (T.rim.take j).map (fun n => φ (4 * A.size + n)) =
        (((A.rim.take j).map φ).map P.edge).reverse := by
  have hrim : (∀ e ∈ (A.rim.take j).zip ((T.rim.take j).map (4 * A.size + ·)).reverse,
      P.edge (φ e.1) = φ e.2) ↔ (T.rim.take j).map (fun n => φ (4 * A.size + n)) =
        (((A.rim.take j).map φ).map P.edge).reverse := by
    rw [List.forall_mem_zip_iff (f := fun d => P.edge (φ d)) (g := φ) (by simp; lia),
      List.map_reverse, List.map_map, List.map_map, ← List.reverse_inj, List.reverse_reverse,
      eq_comm]
    rfl
  constructor
  · intro h
    refine ⟨{ toIsWellFormed := hA, injective := fun c hc c' hc' => ?_, turn := fun c hc => ?_,
              isOver := fun c b hb => ?_, edge := fun e he => ?_ },
      { toIsWellFormed := hT, injective := fun c hc c' hc' e => ?_, turn := fun c hc i hi => ?_,
        isOver := fun c b hb => ?_, edge := fun e he => ?_ },
      fun c hc c' hc' e => ?_, hrim.1 fun e he => ?_⟩
    · exact h.injective c (Nat.lt_add_right _ hc) c' (Nat.lt_add_right _ hc')
    · exact h.turn c (Nat.lt_add_right _ hc)
    · refine h.isOver c b ?_
      rw [← hb]
      exact List.getElem?_append_left (List.getElem?_eq_some_iff.1 hb).1
    · exact h.edge e (by simp [glue, he])
    · rw [← mul_add, ← mul_add] at e
      have := h.injective _ (Nat.add_lt_add_left hc _) _ (Nat.add_lt_add_left hc' _) e
      lia
    · have := h.turn _ (Nat.add_lt_add_left hc _) i hi
      rw [mul_add, add_assoc] at this
      exact this
    · have := h.isOver (A.size + c) b (by
        rw [← hA.length_over, glue, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left, hb])
      rw [mul_add, add_assoc] at this
      exact this
    · exact h.edge (4 * A.size + e.1, 4 * A.size + e.2) (by
        simp only [glue, List.mem_append, List.mem_map]
        exact Or.inl (Or.inr ⟨e, he, rfl⟩))
    · rw [← mul_add] at e
      have := h.injective c (Nat.lt_add_right _ hc) _ (Nat.add_lt_add_left hc' _) e
      lia
    · exact h.edge e (by simp only [glue, List.mem_append, he, or_true])
  · rintro ⟨h, h', hne, hr⟩
    have hcases : ∀ c < A.size + T.size, c < A.size ∨ ∃ i < T.size, c = A.size + i := fun c hc =>
      (lt_or_ge c A.size).imp_right fun h => ⟨c - A.size, by omega, by lia⟩
    refine { toIsWellFormed := hA.glue hT j, injective := fun c hc c' hc' e => ?_,
             turn := fun c hc i hi => ?_, isOver := fun c b hb => ?_, edge := fun e he => ?_ }
    · rcases hcases c hc with h3 | ⟨i, hi, rfl⟩ <;> rcases hcases c' hc' with h4 | ⟨i', hi', rfl⟩
      · exact h.injective c h3 c' h4 e
      · rw [mul_add] at e
        exact absurd e (hne c h3 i' hi')
      · rw [mul_add] at e
        exact absurd e.symm (hne c' h4 i hi)
      · rw [mul_add, mul_add] at e
        rw [h'.injective i hi i' hi' e]
    · rcases hcases c hc with h3 | ⟨k, hk, rfl⟩
      · exact h.turn c h3 i hi
      · have := h'.turn k hk i hi
        rw [mul_add, add_assoc]
        exact this
    · simp only [glue] at hb
      by_cases h3 : c < A.size
      · rw [List.getElem?_append_left (by rwa [hA.length_over])] at hb
        exact h.isOver c b hb
      · rw [List.getElem?_append_right (by rw [hA.length_over]; omega), hA.length_over] at hb
        have := h'.isOver _ b hb
        rwa [← add_assoc, ← mul_add, Nat.add_sub_of_le (not_lt.1 h3)] at this
    · simp only [glue, List.mem_append, List.mem_map] at he
      rcases he with (he | ⟨e, he, rfl⟩) | he
      · exact h.edge e he
      · exact h'.edge e he
      · exact hrim.2 hr e he

/-- One of two discs side by side may be given to the other half of the diagram. -/
theorem AreHalves.glue (hA : A.IsWellFormed) (hT : T.IsWellFormed) (h1 : j ≤ A.rim.length)
    (h2 : j ≤ T.rim.length) (h : (A.glue T j).AreHalves B P φ ψ) :
    T.AreHalves ((A.rotate j).glue B (A.rim.length - j)) P (fun n => φ (4 * A.size + n))
      fun n => if n < 4 * A.size then φ n else ψ (n - 4 * A.size) := by
  set χ : ℕ → P.Dart := fun n => if n < 4 * A.size then φ n else ψ (n - 4 * A.size) with hχ
  have hl : ∀ n < 4 * A.size, χ n = φ n := fun n hn => if_pos hn
  have hr : ∀ n, χ (4 * A.size + n) = ψ n := fun n => by simp [hχ]
  obtain ⟨hA', hT', hne, hrim⟩ := (isPlaced_glue_iff hA hT h1 h2).1 h.left
  have hB := h.right
  have hlen : B.rim.length = (T.rim.length - j) + (A.rim.length - j) := by
    rw [← length_rim_glue]
    simpa using congrArg List.length h.rim
  have hmap : ∀ l : List ℕ, (∀ d ∈ l, d ∈ A.rim) → l.map χ = l.map φ := fun l hl' =>
    List.map_congr_left fun d hd => hl d (hA.rim_lt d (hl' d hd))
  have hmap' : ∀ l : List ℕ, (l.map (4 * A.size + ·)).map χ = l.map ψ := fun l => by
    rw [List.map_map]
    exact List.map_congr_left fun d _ => hr d
  -- the rim of the other half
  have hR := h.rim
  rw [← List.take_append_drop (A.rim.length - j) B.rim, List.map_append, Disc.glue,
    List.map_append, List.map_append, List.reverse_append] at hR
  obtain ⟨hX, hY⟩ := List.append_inj hR (by simp; omega)
  have hrot : (A.rotate j).rim = A.rim.drop j ++ A.rim.take j :=
    List.rotate_eq_drop_append_take h1
  have hdrop : (A.rim.drop j).length = A.rim.length - j := List.length_drop
  refine ⟨hT', (isPlaced_glue_iff (hA.rotate j) hB.toIsWellFormed ?_ ?_).2
    ⟨(hA'.congr hl).rotate j, ?_, fun c hc c' hc' => ?_, ?_⟩, fun c hc c' hc' => ?_, ?_, ?_⟩
  · rw [length_rim_rotate]
    lia
  · lia
  · exact hB.congr fun n _ => hr n
  · change c < A.size at hc
    change (χ (4 * c)).1 ≠ (χ (4 * A.size + 4 * c')).1
    rw [hl _ (by lia), hr]
    exact h.ne c (Nat.lt_add_right _ hc) c' hc'
  · change (B.rim.take _).map (fun n => χ (4 * A.size + n)) = _
    rw [hrot, List.take_left' hdrop, hmap _ fun d hd => List.mem_of_mem_drop hd, ← hX]
    exact List.map_congr_left fun d _ => hr d
  · change c' < A.size + B.size at hc'
    rcases lt_or_ge c' A.size with h3 | h3
    · rw [hl _ (by lia)]
      exact (hne c' h3 c hc).symm
    · rw [show 4 * c' = 4 * A.size + 4 * (c' - A.size) by lia, hr, ← mul_add]
      exact h.ne _ (Nat.add_lt_add_left hc _) _ (by lia)
  · change ((B.rim.drop _).map (4 * A.size + ·) ++ (A.rotate j).rim.drop _).map χ = _
    rw [hrot, List.drop_left' hdrop, List.map_append, hmap', hY,
      hmap _ fun d hd => List.mem_of_mem_take hd]
    have h3 : (A.rim.take j).map φ =
        (((T.rim.take j).map fun n => φ (4 * A.size + n)).map P.edge).reverse := by
      rw [hrim]
      simp [P.edge_edge, Function.comp_def]
    rw [h3, ← List.reverse_append, ← List.map_append, List.map_map (f := (4 * A.size + ·))]
    exact congrArg (fun l => (l.map P.edge).reverse)
      (List.map_append.symm.trans (congrArg _ (List.take_append_drop j _)))
  · have := h.card
    change P.numCrossings = A.size + T.size + B.size at this
    change P.numCrossings = T.size + (A.size + B.size)
    lia

end Disc

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {A T T' B : Disc}
  {j : ℕ}

/-- **One of two discs side by side changes sides**: it may be counted to the other half of the
diagram. -/
theorem draws_glue_iff (hA : A.IsWellFormed) (hT : T.IsWellFormed) (hB : B.IsWellFormed)
    (h1 : j ≤ A.rim.length) (h2 : j ≤ T.rim.length)
    (hl : B.rim.length = (T.rim.length - j) + (A.rim.length - j)) :
    Draws K (A.glue T j) B ↔ Draws K T ((A.rotate j).glue B (A.rim.length - j)) := by
  constructor
  · rintro ⟨P, o, φ, ψ, hP, h, hmin⟩
    exact ⟨P, o, _, _, hP, h.glue hA hT h1 h2, hmin⟩
  · intro h
    obtain ⟨P, o, φ, ψ, hP, h, hmin⟩ := h.symm
    have h3 := h.glue (hA.rotate j) hB (by rw [Disc.length_rim_rotate]; omega) (by lia)
    rw [Disc.rotate_rotate, Nat.add_sub_of_le h1, Disc.rotate_eq_self _ dvd_rfl,
      Disc.length_rim_rotate, Nat.sub_sub_self h1] at h3
    exact Draws.symm ⟨P, o, _, _, hP, h3, hmin⟩

namespace Disc

/-- **One of two discs side by side may be replaced** by an equivalent one. -/
theorem glue_equiv (hA : A.IsWellFormed) (hT : T.IsWellFormed) (hT' : T'.IsWellFormed) (h : T ≈ T')
    (h1 : j ≤ A.rim.length) (h2 : j ≤ T.rim.length) : A.glue T j ≈ A.glue T' j := by
  have key : ∀ T T' : Disc, T.IsWellFormed → T'.IsWellFormed → T ≈ T' → j ≤ T.rim.length →
      ∀ K B, Draws K (A.glue T j) B → Draws K (A.glue T' j) B := fun T T' hT hT' h h2 K B hB => by
    have hl := hB.length_rim
    rw [length_rim_glue] at hl
    have hB' := hB.symm.isWellFormed
    refine (draws_glue_iff hA hT' hB' h1 (h.1 ▸ h2) (h.1 ▸ hl)).2 ((h.2 K _).1 ?_)
    exact (draws_glue_iff hA hT hB' h1 h2 hl).1 hB
  exact ⟨by rw [length_rim_glue, length_rim_glue, h.1], fun K B =>
    ⟨key T T' hT hT' h h2 K B, key T' T hT' hT (Setoid.symm h) (h.1 ▸ h2) K B⟩⟩

/-- A disc that contains a disc which is no part of a least diagram is no part of one either. -/
theorem Shrinks.glue (h : T.Shrinks) (hA : A.IsWellFormed) (hT : T.IsWellFormed)
    (h1 : j ≤ A.rim.length) (h2 : j ≤ T.rim.length) : (A.glue T j).Shrinks := fun K B hB => by
  have hl := hB.length_rim
  rw [length_rim_glue] at hl
  exact h K _ ((draws_glue_iff hA hT hB.symm.isWellFormed h1 h2 hl).1 hB)

end Disc

end RefinedNotions.JonesUnknot
