/-
Two discs make up a knot diagram.
-/
import Canon.JonesUnknot.Proofs.Halves.Growth

/-!
# Discs that make up a diagram

A disc of a prime knot diagram and the rest of the diagram are two discs with the same rim.  Their
codes tell the whole diagram, and a crossing on the rim may be counted to either of them.

## Main definitions and results

* `RefinedNotions.JonesUnknot.Disc.AreHalves.isPlaced_join`: the code put together from the two discs
  is that of the diagram.
* `RefinedNotions.JonesUnknot.Disc.receive`: a disc with one more crossing, which comes from the other
  side of its rim.
* `RefinedNotions.JonesUnknot.Draws.receive`, `RefinedNotions.JonesUnknot.Draws.attach`: a crossing
  changes sides, and comes back.
* `RefinedNotions.JonesUnknot.exists_draws`: a knot with prime diagrams is drawn by the codes of two
  swept parts of its diagram.
-/

open Diagram
open scoped Manifold

namespace RefinedNotions.JonesUnknot

/-- A condition on the pairs formed by two lists. -/
theorem _root_.List.forall_mem_zip_iff {α β γ : Type*} {f : α → γ} {g : β → γ} {l₁ : List α}
    {l₂ : List β} (h : l₁.length = l₂.length) :
    (∀ e ∈ l₁.zip l₂, f e.1 = g e.2) ↔ l₁.map f = l₂.map g := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => simp
    | cons b l₂ => simp at h
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp at h
    | cons b l₂ =>
      rw [List.zip_cons_cons, List.forall_mem_cons, ih (by simpa using h), List.map_cons,
        List.map_cons, List.cons.injEq]

namespace Disc

variable {A B : Disc} {P : PD} {φ ψ : ℕ → P.Dart} {r : ℕ} {b : Bool}

/-- The code put together from the two discs of a diagram is the code of the diagram. -/
theorem AreHalves.isPlaced_join (h : A.AreHalves B P φ ψ) :
    (A.join B).IsPlaced P fun n => if n < 4 * A.size then φ n else ψ (n - 4 * A.size) := by
  set χ : ℕ → P.Dart := fun n => if n < 4 * A.size then φ n else ψ (n - 4 * A.size) with hχ
  have hl : ∀ n < 4 * A.size, χ n = φ n := fun n hn => if_pos hn
  have hr : ∀ n, χ (4 * A.size + n) = ψ n := fun n => by simp [hχ]
  have hr' : ∀ c, ¬ c < A.size → ∀ i, χ (4 * c + i) = ψ (4 * (c - A.size) + i) := by
    intro c hc i
    rw [← hr]
    congr 1
    lia
  have hlen : A.rim.length = B.rim.length := by simpa using (congrArg List.length h.rim).symm
  refine { length_over := by simp [join, h.left.length_over, h.right.length_over],
           edge_lt := fun e he => ?_, rim_lt := by simp [join],
           injective := fun c hc c' hc' e => ?_, turn := fun c hc i hi => ?_,
           isOver := fun c b hb => ?_, edge := fun e he => ?_ }
  · simp only [join, List.mem_append, List.mem_map] at he ⊢
    rcases he with (he | ⟨e, he, rfl⟩) | he
    · have := h.left.edge_lt e he
      lia
    · have := h.right.edge_lt e he
      simp only [Prod.map]
      lia
    · obtain ⟨h1, h2⟩ := List.of_mem_zip (a := e.1) (b := e.2) he
      obtain ⟨d, hd, hd'⟩ := List.mem_map.1 (List.mem_reverse.1 h2)
      have := h.left.rim_lt _ h1
      have := h.right.rim_lt d hd
      lia
  · change c < A.size + B.size at hc
    change c' < A.size + B.size at hc'
    have h0 := hr' c
    have h0' := hr' c'
    by_cases h1 : c < A.size <;> by_cases h2 : c' < A.size
    · rw [hl _ (by lia), hl _ (by omega)] at e
      exact h.left.injective c h1 c' h2 e
    · rw [hl _ (by omega), ← add_zero (4 * c'), h0' h2, add_zero] at e
      exact absurd e (h.ne c h1 _ (by omega))
    · rw [hl (4 * c') (by omega), ← add_zero (4 * c), h0 h1, add_zero] at e
      exact absurd e.symm (h.ne c' h2 _ (by omega))
    · rw [← add_zero (4 * c), ← add_zero (4 * c'), h0 h1, h0' h2, add_zero, add_zero] at e
      have := h.right.injective _ (by omega) _ (by omega) e
      lia
  · change c < A.size + B.size at hc
    by_cases h1 : c < A.size
    · rw [hl _ (by lia), hl _ (by omega), h.left.turn c h1 i hi]
    · rw [hr' c h1, ← add_zero (4 * c), hr' c h1, add_zero,
        h.right.turn (c - A.size) (by omega) i hi]
  · change (A.over ++ B.over)[c]? = some b at hb
    by_cases h1 : c < A.size
    · rw [List.getElem?_append_left (by rwa [h.left.length_over])] at hb
      rw [hl _ (by omega), h.left.isOver c b hb]
    · rw [List.getElem?_append_right (by rw [h.left.length_over]; omega), h.left.length_over] at hb
      rw [hr' c h1, h.right.isOver _ b hb]
  · simp only [join, List.mem_append, List.mem_map] at he
    rcases he with (he | ⟨e, he, rfl⟩) | he
    · rw [hl _ (h.left.edge_lt e he).1, hl _ (h.left.edge_lt e he).2, h.left.edge e he]
    · simp only [Prod.map, hr, h.right.edge e he]
    · refine (List.forall_mem_zip_iff (f := fun d => P.edge (χ d)) (g := χ) (by simpa using hlen)).2
        ?_ e he
      rw [List.map_reverse, List.map_map, ← List.reverse_inj, List.reverse_reverse,
        List.map_congr_left fun d hd => congrArg P.edge (hl d (h.left.rim_lt d hd))]
      simpa [Function.comp_def, hr] using h.rim.symm

/-- Only the places of the darts of a code matter. -/
theorem IsPlaced.congr (h : A.IsPlaced P φ) (hφ : ∀ n < 4 * A.size, ψ n = φ n) :
    A.IsPlaced P ψ where
  toIsWellFormed := h.toIsWellFormed
  injective c hc c' hc' e := h.injective c hc c' hc' (by
    rwa [hφ _ (by omega), hφ _ (by omega)] at e)
  turn c hc i hi := by rw [hφ _ (by lia), hφ _ (by omega), h.turn c hc i hi]
  isOver c b hb := by
    have := (List.getElem?_eq_some_iff.1 hb).1
    rw [h.length_over] at this
    rw [hφ _ (by omega), h.isOver c b hb]
  edge e he := by rw [hφ _ (h.edge_lt e he).1, hφ _ (h.edge_lt e he).2, h.edge e he]

/-- The two halves of a diagram may be exchanged. -/
theorem AreHalves.symm (h : A.AreHalves B P φ ψ) : B.AreHalves A P ψ φ where
  left := h.right
  right := h.left
  ne c hc c' hc' := (h.ne c' hc' c hc).symm
  rim := by simp [h.rim, P.edge_edge, Function.comp_def]
  card := by rw [h.card, add_comm]

/-- A placed code may be read from any place of its rim. -/
theorem IsPlaced.rotate (h : A.IsPlaced P φ) (p : ℕ) : (A.rotate p).IsPlaced P φ where
  __ := h.toIsWellFormed.rotate p
  __ := h

/-- The rims of the two halves of a diagram may be read from any place. -/
theorem AreHalves.rotate (h : A.AreHalves B P φ ψ) (p : ℕ) :
    (A.rotate p).AreHalves (B.rotate (B.rim.length - p % B.rim.length)) P φ ψ where
  left := h.left.rotate p
  right := h.right.rotate _
  ne := h.ne
  rim := by
    have hl : A.rim.length = B.rim.length := by simpa using (congrArg List.length h.rim).symm
    simp only [Disc.rotate, List.map_rotate, h.rim, List.reverse_rotate, List.length_map, hl]
  card := h.card

theorem length_rim_rotate (A : Disc) (p : ℕ) : (A.rotate p).rim.length = A.rim.length :=
  List.length_rotate _ _

theorem rotate_rotate (A : Disc) (p q : ℕ) : (A.rotate p).rotate q = A.rotate (p + q) := by
  simp [rotate, List.rotate_rotate]

/-- A rim that is turned round several times is read from its first place again. -/
theorem rotate_eq_self (A : Disc) {p : ℕ} (h : A.rim.length ∣ p) : A.rotate p = A := by
  rw [rotate, ← List.rotate_mod, Nat.mod_eq_zero_of_dvd h, List.rotate_zero]

theorem length_rim_attach (A : Disc) (r : ℕ) (b : Bool) :
    (A.attach r b).rim.length = 4 - r + (A.rim.length - r) := by
  simp [attach]

/-- A code with one more crossing is placed in a diagram when the old code is, and the new crossing
is joined to it by the first arcs on its rim. -/
theorem isPlaced_attach_iff (hA : A.IsWellFormed) (h4 : r ≤ 4) (hr : r ≤ A.rim.length) :
    (A.attach r b).IsPlaced P φ ↔ A.IsPlaced P φ ∧
      (∀ c < A.size, (φ (4 * c)).1 ≠ (φ (4 * A.size)).1) ∧
      (∀ i < 4, φ (4 * A.size + i) = ((φ (4 * A.size)).1, (φ (4 * A.size)).2 + i)) ∧
      P.isOver (φ (4 * A.size + 1)) = b ∧
      (List.range' (4 * A.size) r).map φ = (((A.rim.take r).map φ).map P.edge).reverse := by
  have hrim : (∀ e ∈ (A.rim.take r).zip (List.range' (4 * A.size) r).reverse,
      P.edge (φ e.1) = φ e.2) ↔
      (List.range' (4 * A.size) r).map φ = (((A.rim.take r).map φ).map P.edge).reverse := by
    rw [List.forall_mem_zip_iff (f := fun d => P.edge (φ d)) (g := φ) (by simpa using hr),
      List.map_reverse, List.map_map, ← List.reverse_inj, List.reverse_reverse, eq_comm]
    rfl
  constructor
  · intro h
    refine ⟨{ toIsWellFormed := hA, injective := fun c hc c' hc' => ?_, turn := fun c hc => ?_,
              isOver := fun c b hb => ?_, edge := fun e he => ?_ },
      fun c hc e => ?_, ?_, ?_, hrim.1 fun e he => ?_⟩
    · exact h.injective c (Nat.lt_add_right _ hc) c' (Nat.lt_add_right _ hc')
    · exact h.turn c (Nat.lt_add_right _ hc)
    · refine h.isOver c b ?_
      rw [← hb]
      exact List.getElem?_append_left (List.getElem?_eq_some_iff.1 hb).1
    · exact h.edge e (by simp [attach, he])
    · exact hc.ne (h.injective c (Nat.lt_add_right _ hc) A.size (Nat.lt_succ_self _) e)
    · exact h.turn A.size (Nat.lt_succ_self _)
    · refine h.isOver A.size b ?_
      rw [← hA.length_over]
      simp [attach]
    · exact h.edge e (by simp only [attach, List.mem_append, he, or_true])
  · rintro ⟨h, hne, ht, ho, hr⟩
    refine { toIsWellFormed := hA.attach h4 b, injective := fun c hc c' hc' e => ?_,
             turn := fun c hc i hi => ?_, isOver := fun c b hb => ?_, edge := fun e he => ?_ }
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hc with h1 | rfl <;>
        rcases Nat.lt_succ_iff_lt_or_eq.1 hc' with h2 | rfl
      · exact h.injective c h1 c' h2 e
      · exact absurd e (hne c h1)
      · exact absurd e.symm (hne c' h2)
      · rfl
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hc with h1 | rfl
      · exact h.turn c h1 i hi
      · exact ht i hi
    · simp only [attach] at hb
      by_cases h1 : c < A.size
      · rw [List.getElem?_append_left (by rwa [hA.length_over])] at hb
        exact h.isOver c b hb
      · rw [List.getElem?_append_right (by rw [hA.length_over]; lia), hA.length_over,
          List.getElem?_singleton] at hb
        split_ifs at hb with h2
        obtain rfl : c = A.size := by omega
        rw [ho, Option.some.inj hb]
    · simp only [attach, List.mem_append] at he
      rcases he with he | he
      · exact h.edge e he
      · exact hrim.2 hr e he

/-- The disc `B` with one more crossing, which comes from the other side of its rim: there it is
the crossing that `attach r b` adds. -/
def receive (B : Disc) (r : ℕ) (b : Bool) : Disc :=
  ((B.rotate (B.rim.length - (4 - r))).attach (4 - r) (b ^^ decide (r % 2 = 1))).rotate r

theorem IsWellFormed.receive (h : B.IsWellFormed) (r : ℕ) (b : Bool) :
    (B.receive r b).IsWellFormed :=
  ((h.rotate _).attach (Nat.sub_le _ _) _).rotate r

theorem length_rim_receive (h4 : r ≤ 4) (B : Disc) (b : Bool) :
    (B.receive r b).rim.length = r + (B.rim.length - (4 - r)) := by
  rw [Disc.receive, length_rim_rotate, length_rim_attach, length_rim_rotate]
  lia

/-- The labels of the darts of a crossing alternate. -/
theorem _root_.Diagram.PD.isOver_add_natCast (P : PD) (c : P.Crossing) (i : ZMod 4) (r : ℕ) :
    P.isOver (c, i + r) = (P.isOver (c, i) ^^ decide (r % 2 = 1)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.cast_succ, ← add_assoc, P.isOver_rot, ih]
    rcases Nat.mod_two_eq_zero_or_one r with h | h <;>
      cases P.isOver (c, i) <;> simp [Nat.add_mod, h]

/-- A crossing on the rim of one half of a diagram may be given to the other half. -/
theorem AreHalves.receive (hA : A.IsWellFormed) (h4 : r ≤ 4) (hr : r ≤ A.rim.length)
    (h : (A.attach r b).AreHalves B P φ ψ) :
    A.AreHalves (B.receive r b) P φ
      (B.place ψ ((φ (4 * A.size)).1, (φ (4 * A.size)).2 + r)) := by
  obtain ⟨h1, h2, h3, h5, h6⟩ := (isPlaced_attach_iff hA h4 hr).1 h.left
  have hl : B.rim.length = 4 - r + (A.rim.length - r) := by
    rw [← length_rim_attach A r b]
    simpa using congrArg List.length h.rim
  set x : P.Dart := ((φ (4 * A.size)).1, (φ (4 * A.size)).2 + r) with hx
  have hψ : ∀ n < 4 * B.size, B.place ψ x n = ψ n := fun n hn => place_of_lt x hn
  have h0 : B.place ψ x (4 * B.size) = x := by simpa using place_add (A := B) (φ := ψ) x 0
  -- the last arcs on the rim of the second half lead to the crossing
  have hrim := h.rim
  rw [← List.take_append_drop (B.rim.length - (4 - r)) B.rim, List.map_append, attach,
    List.map_append, List.map_append, List.reverse_append] at hrim
  obtain ⟨hX, hY⟩ := List.append_inj hrim (by simp; lia)
  have hrot : (B.rotate (B.rim.length - (4 - r))).rim =
      B.rim.drop (B.rim.length - (4 - r)) ++ B.rim.take (B.rim.length - (4 - r)) :=
    List.rotate_eq_drop_append_take (Nat.sub_le _ _)
  have hlen : (B.rim.drop (B.rim.length - (4 - r))).length = 4 - r := by
    rw [List.length_drop]
    lia
  have hmap : ∀ l : List ℕ, (∀ d ∈ l, d ∈ B.rim) → l.map (B.place ψ x) = l.map ψ := fun l hl =>
    List.map_congr_left fun d hd => hψ d (h.right.rim_lt d (hl d hd))
  have hrange : ∀ s n t : ℕ, t + n ≤ 4 → ((r + s : ℕ) : ZMod 4) = t →
      (List.range' (4 * B.size + s) n).map (B.place ψ x) =
        (List.range' (4 * A.size + t) n).map φ := by
    intro s n t htn hst
    rw [List.range'_eq_map_range, List.range'_eq_map_range, List.map_map, List.map_map]
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    rw [Function.comp_apply, Function.comp_apply, add_assoc, place_add, add_assoc (4 * A.size),
      h3 _ (by lia), Nat.cast_add, Nat.cast_add, ← hst, Nat.cast_add, hx]
    simp only [add_assoc]
  refine ⟨h1, ?_, fun c hc c' hc' => ?_, ?_, h.card.trans (Nat.succ_add_eq_add_succ _ _)⟩
  · refine ((isPlaced_attach_iff (h.right.toIsWellFormed.rotate _) (Nat.sub_le _ _)
      (by rw [length_rim_rotate]; lia)).2 ⟨(h.right.congr hψ).rotate _, fun c hc => ?_,
        fun i hi => ?_, ?_, ?_⟩).rotate r
    · change (B.place ψ x (4 * c)).1 ≠ (B.place ψ x (4 * B.size)).1
      rw [h0, hψ _ (Nat.mul_lt_mul_of_pos_left hc four_pos)]
      exact (h.ne A.size (Nat.lt_succ_self _) c hc).symm
    · change B.place ψ x (4 * B.size + i) = ((B.place ψ x (4 * B.size)).1, _)
      rw [place_add]
      change _ = (_, (B.place ψ x (4 * B.size)).2 + _)
      rw [h0]
    · change P.isOver (B.place ψ x (4 * B.size + 1)) = _
      rw [place_add, ← h5, h3 1 (by norm_num), ← P.isOver_add_natCast, hx, add_right_comm]
    · rw [hrot, List.take_left' hlen, hmap _ fun d hd => List.mem_of_mem_drop hd, hY]
      have e := hrange 0 (4 - r) r (by lia) rfl
      change (List.range' (4 * B.size) (4 - r)).map _ = _
      simpa [P.edge_edge, Function.comp_def] using e
  · change c' < B.size + 1 at hc'
    rcases Nat.lt_succ_iff_lt_or_eq.1 hc' with h7 | rfl
    · rw [hψ _ (Nat.mul_lt_mul_of_pos_left h7 four_pos)]
      exact h.ne c (Nat.lt_add_right _ hc) c' h7
    · rw [h0]
      exact h2 c hc
  · have e : (B.receive r b).rim = B.rim.take (B.rim.length - (4 - r)) ++
        List.range' (4 * B.size + (4 - r)) r := by
      have e1 : (B.receive r b).rim = (List.range' (4 * B.size + (4 - r)) (4 - (4 - r)) ++
        (B.rotate (B.rim.length - (4 - r))).rim.drop (4 - r)).rotate r := rfl
      have e2 := List.rotate_append_length_eq (List.range' (4 * B.size + (4 - r)) r)
        (B.rim.take (B.rim.length - (4 - r)))
      rw [List.length_range'] at e2
      rw [e1, hrot, List.drop_left' hlen, Nat.sub_sub_self h4, e2]
    have e3 := hrange (4 - r) r 0 (by lia) (by rw [Nat.add_sub_cancel' h4]; rfl)
    rw [add_zero] at e3
    rw [e, List.map_append, hmap _ fun d hd => List.mem_of_mem_take hd, hX, e3, h6,
      ← List.reverse_append, ← List.map_append, ← List.map_append, List.take_append_drop]

/-- A crossing that has changed sides may come back. -/
theorem AreHalves.exists_attach (hB : B.IsWellFormed) (h0 : 0 < r) (h4 : r < 4)
    (hr : 4 - r ≤ B.rim.length) (h : A.AreHalves (B.receive r b) P φ ψ) :
    ∃ φ', (A.attach r b).AreHalves B P φ' ψ := by
  have hl : A.rim.length = r + (B.rim.length - (4 - r)) := by
    rw [← length_rim_receive h4.le B b]
    simpa using (congrArg List.length h.rim).symm
  have h1 := h.symm.rotate (A.rim.length - r)
  rw [Nat.mod_eq_of_lt (by lia), Nat.sub_sub_self (by lia), Disc.receive, rotate_rotate,
    rotate_eq_self _ (by
      rw [length_rim_attach, length_rim_rotate]
      exact dvd_of_eq (by lia))] at h1
  have h2 := h1.receive (hB.rotate _) (Nat.sub_le _ _) (by rwa [length_rim_rotate])
  have e : (A.rotate r).receive (4 - r) (b ^^ decide (r % 2 = 1)) =
      (A.attach r b).rotate (4 - r) := by
    have hb : (decide (r % 2 = 1) ^^ decide ((4 - r) % 2 = 1)) = false := by
      interval_cases r <;> rfl
    rw [Disc.receive, length_rim_rotate, Nat.sub_sub_self h4.le, rotate_rotate,
      Nat.add_sub_of_le (by omega), rotate_eq_self _ dvd_rfl, Bool.xor_assoc, hb, Bool.xor_false]
  have h3 := (e ▸ h2).symm.rotate (B.rim.length - (4 - r))
  rw [rotate_rotate, length_rim_rotate, Nat.mod_eq_of_lt (by lia), Nat.sub_sub_self hr,
    rotate_rotate, Nat.sub_add_cancel hr, rotate_eq_self B dvd_rfl, rotate_eq_self _ (by
      rw [length_rim_attach]
      exact dvd_of_eq (by lia))] at h3
  exact ⟨_, h3⟩

/-- A placed code has as many crossings as the disc. -/
theorem IsPlaced.ncard_crossings (h : A.IsPlaced P φ) : (A.crossings φ).ncard = A.size := by
  have h1 : A.crossings φ = (fun c => (φ (4 * c)).1) '' (Finset.range A.size : Set ℕ) := by
    ext x
    simp [crossings]
  have h2 : Set.InjOn (fun c => (φ (4 * c)).1) (Finset.range A.size : Set ℕ) := fun c hc c' hc' e =>
    h.injective c (by simpa using hc) c' (by simpa using hc') e
  rw [h1, h2.ncard_image, Set.ncard_coe_finset, Finset.card_range]

/-- A disc of a diagram and the rest of the diagram make up the diagram, when their rims are read
from the right places. -/
theorem IsPartOf.exists_areHalves (hA : A.IsPartOf P φ) (hB : B.IsPartOf P ψ)
    (hS : P.IsDiscPart (B.crossings ψ)) (h : B.crossings ψ = (A.crossings φ)ᶜ) :
    ∃ p, A.AreHalves (B.rotate p) P φ ψ := by
  have h1 : P.IsRim (B.crossings ψ) ((A.rim.map φ).map P.edge).reverse := h ▸ hA.isRim.compl
  obtain ⟨p, hp⟩ := hB.isRim.isRotated hS h1
  refine ⟨p, hA.toIsPlaced, hB.toIsPlaced.rotate p, fun c hc c' hc' e => ?_, ?_, ?_⟩
  · exact h.le ⟨c', hc', rfl⟩ ⟨c, hc, e⟩
  · rw [← hp]
    exact List.map_rotate ψ B.rim p
  · have h2 := Set.ncard_add_ncard_compl (A.crossings φ)
    rw [← h, hA.ncard_crossings, hB.ncard_crossings, Nat.card_fin] at h2
    exact h2.symm

end Disc

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {A B : Disc}
  {r : ℕ} {b : Bool}

/-- The two discs of a diagram have as many arcs on their rims. -/
theorem Draws.length_rim (h : Draws K A B) : B.rim.length = A.rim.length := by
  obtain ⟨P, o, φ, ψ, -, h, -⟩ := h
  simpa using congrArg List.length h.rim

/-- The two discs of a diagram may be exchanged. -/
theorem Draws.symm (h : Draws K A B) : Draws K B A := by
  obtain ⟨P, o, φ, ψ, hP, h, hmin⟩ := h
  exact ⟨P, o, ψ, φ, hP, h.symm, hmin⟩

/-- The rims of the two discs of a diagram may be read from any place. -/
theorem Draws.rotate (h : Draws K A B) (p : ℕ) :
    Draws K (A.rotate p) (B.rotate (B.rim.length - p % B.rim.length)) := by
  obtain ⟨P, o, φ, ψ, hP, h, hmin⟩ := h
  exact ⟨P, o, φ, ψ, hP, h.rotate p, hmin⟩

/-- **A crossing changes sides.**  A knot that is drawn by the disc `A` with a crossing added on its
rim and the disc `B` is drawn by `A` and the disc `B` with this crossing. -/
theorem Draws.receive (hA : A.IsWellFormed) (h4 : r ≤ 4) (hr : r ≤ A.rim.length)
    (h : Draws K (A.attach r b) B) : Draws K A (B.receive r b) := by
  obtain ⟨P, o, φ, ψ, hP, h, hmin⟩ := h
  exact ⟨P, o, φ, _, hP, h.receive hA h4 hr, hmin⟩

/-- A crossing that has changed sides may come back. -/
theorem Draws.attach (hB : B.IsWellFormed) (h0 : 0 < r) (h4 : r < 4) (hr : 4 - r ≤ B.rim.length)
    (h : Draws K A (B.receive r b)) : Draws K (A.attach r b) B := by
  obtain ⟨P, o, φ, ψ, hP, h, hmin⟩ := h
  obtain ⟨φ', h⟩ := h.exists_attach hB h0 h4 hr
  exact ⟨P, o, φ', ψ, hP, h, hmin⟩

/-- **A knot with prime diagrams is drawn by two discs that grow.**  A diagram with the least number
of crossings that is swept by discs from both sides is made up of two codes to which crossings are
added one by one. -/
theorem exists_draws {P : PD} {o : P.Orientation} (hK : P.IsDiagramOfSphere o K)
    (hmin : ∀ (Q : PD) (q : Q.Orientation), Q.IsDiagramOfSphere q K →
      P.numCrossings ≤ Q.numCrossings ∧ (Q.numCrossings = P.numCrossings → Q.IsPrime))
    {S : Set P.Crossing} {m m' : ℕ} (hS : P.IsSwept m S) (hS' : P.IsSwept m' Sᶜ) :
    ∃ A B : Disc, A.IsGrown m ∧ B.IsGrown m' ∧ A.size = S.ncard ∧ B.size = Sᶜ.ncard ∧
      Draws K A B := by
  have hP := (hmin P o hK).2 rfl
  obtain ⟨A, φ, hA, hφ, rfl⟩ := Disc.exists_isGrown hP hS (hS'.isDiscPart hP).nonempty
  obtain ⟨B, ψ, hB, hψ, h⟩ := Disc.exists_isGrown hP hS'
    (by rw [compl_compl]; exact (hS.isDiscPart hP).nonempty)
  obtain ⟨p, hp⟩ := hφ.exists_areHalves hψ (h ▸ hS'.isDiscPart hP) h
  exact ⟨A, B.rotate p, hA, hB.rotate p, hφ.ncard_crossings.symm,
    by rw [← h, hψ.ncard_crossings]; rfl, P, o, φ, ψ, hK, hp, hmin⟩

end RefinedNotions.JonesUnknot
