/-
Discs of knot diagrams that can take each other's place.
-/
import Canon.JonesUnknot.Proofs.Halves.Gluing

/-!
# Replacing a disc of a knot diagram

Let a knot diagram with the least number of crossings be made up of two discs.  A move inside the
first disc that keeps the number of crossings gives another disc, which can take its place.  This
relation between discs is kept when the same crossing is added to both of them, because the crossing
can be counted as a part of the second disc instead.  So moves have to be studied on the rim of a
disc only.

In the same way a disc that is no part of such a diagram stays so when a crossing is added to it.

## Main definitions

* `RefinedNotions.JonesUnknot.Disc.setoid`: two discs are equivalent if they can take each other's
  place in every knot diagram with the least number of crossings.
* `RefinedNotions.JonesUnknot.Disc.Shrinks`: a disc that is no part of such a diagram.

## Main results

* `RefinedNotions.JonesUnknot.Disc.attach_equiv`: the same crossing may be added to equivalent discs.
* `RefinedNotions.JonesUnknot.Disc.IsGrown.shrinks`: a disc with two arcs on its rim is no part of a
  prime diagram.
* `RefinedNotions.JonesUnknot.not_draws_of_shrinks`: one crossing changes sides.
-/

namespace RefinedNotions.JonesUnknot

/-- Two discs are equivalent if they can take each other's place in every knot diagram with the
least number of crossings. -/
instance Disc.setoid : Setoid Disc where
  r A A' := A.rim.length = A'.rim.length ∧ ∀ K B, Draws K A B ↔ Draws K A' B
  iseqv :=
    { refl := fun _ => ⟨rfl, fun _ _ => Iff.rfl⟩
      symm := fun h => ⟨h.1.symm, fun K B => (h.2 K B).symm⟩
      trans := fun h h' => ⟨h.1.trans h'.1, fun K B => (h.2 K B).trans (h'.2 K B)⟩ }

variable {A A' B B' : Disc} {r : ℕ}

/-- The discs of a diagram may be replaced by equivalent ones. -/
theorem Draws.congr {K} (h : Draws K A B) (hA : A ≈ A') (hB : B ≈ B') : Draws K A' B' :=
  ((hB.2 K A').1 ((hA.2 K B).1 h).symm).symm

theorem Draws.isWellFormed {K} (h : Draws K A B) : A.IsWellFormed :=
  let ⟨_, _, _, _, _, h, _⟩ := h
  h.left.toIsWellFormed

/-- A rim that is turned round is read from its first place again. -/
theorem Disc.rotate_add_sub_mod (A : Disc) (p : ℕ) :
    A.rotate (p + (A.rim.length - p % A.rim.length)) = A := by
  rcases A.rim.length.eq_zero_or_pos with h | h
  · rw [Disc.rotate, List.length_eq_zero_iff.1 h, List.rotate_nil, ← List.length_eq_zero_iff.1 h]
  · refine A.rotate_eq_self ⟨p / A.rim.length + 1, ?_⟩
    have := Nat.mod_lt p h
    have := Nat.div_add_mod p A.rim.length
    rw [mul_add]
    omega

/-- The rim of either disc of a diagram may be turned instead of the other one. -/
theorem draws_rotate {K} {p : ℕ} : Draws K (A.rotate p) B ↔ Draws K A (B.rotate p) := by
  have key : ∀ A B : Disc, Draws K A (B.rotate p) → Draws K (A.rotate p) B := fun A B h => by
    have h1 := h.rotate p
    rwa [Disc.length_rim_rotate, Disc.rotate_rotate, B.rotate_add_sub_mod] at h1
  exact ⟨fun h => (key _ _ h.symm).symm, key A B⟩

namespace Disc

/-- The disc is no part of a knot diagram with the least number of crossings. -/
def Shrinks (A : Disc) : Prop := ∀ K B, ¬ Draws K A B

/-- Equivalent discs stay so when their rims are read from another place. -/
theorem rotate_equiv (h : A ≈ A') (p : ℕ) : A.rotate p ≈ A'.rotate p :=
  ⟨by simpa only [length_rim_rotate] using h.1, fun K B => by
    rw [draws_rotate, draws_rotate, h.2]⟩

/-- Equivalent discs stay so when the same crossing is added to both of them. -/
theorem attach_equiv (hA : A.IsWellFormed) (hA' : A'.IsWellFormed) (h : A ≈ A') (h0 : 0 < r)
    (h4 : r < 4) (hr : r ≤ A.rim.length) (b : Bool) : A.attach r b ≈ A'.attach r b := by
  have key : ∀ A A' : Disc, A.IsWellFormed → A ≈ A' → r ≤ A.rim.length → ∀ K B,
      Draws K (A.attach r b) B → Draws K (A'.attach r b) B := fun A A' hA h hr K B hB => by
    have hl := hB.length_rim
    rw [length_rim_attach] at hl
    exact ((h.2 K _).1 (hB.receive hA h4.le hr)).attach hB.symm.isWellFormed h0 h4 (by lia)
  exact ⟨by rw [length_rim_attach, length_rim_attach, h.1], fun K B =>
    ⟨key A A' hA h hr K B, key A' A hA' (Setoid.symm h) (h.1 ▸ hr) K B⟩⟩

/-- Every dart of a grown code lies on an arc of the code or on the rim. -/
theorem IsGrown.mem_rim_or_edge {m d : ℕ} (h : A.IsGrown m) (hd : d < 4 * A.size) :
    d ∈ A.rim ∨ ∃ e ∈ A.edges, e.1 = d ∨ e.2 = d := by
  induction h with
  | single b =>
    left
    change d < 4 at hd
    change d ∈ [0, 1, 2, 3]
    interval_cases d <;> simp
  | rotate _ p ih => exact (ih hd).imp_left List.mem_rotate.2
  | @attach A _ r _ h4 hr b _ ih =>
    have h1 : ∀ x ∈ A.rim.take r, ∃ e ∈ (A.attach r b).edges, e.1 = x ∨ e.2 = x := fun x hx => by
      rw [← List.map_fst_zip (l₁ := A.rim.take r) (l₂ := (List.range' (4 * A.size) r).reverse)
        (by simp)] at hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      exact ⟨e, List.mem_append_right _ he, Or.inl rfl⟩
    have h2 : ∀ x ∈ (List.range' (4 * A.size) r).reverse,
        ∃ e ∈ (A.attach r b).edges, e.1 = x ∨ e.2 = x := fun x hx => by
      rw [← List.map_snd_zip (l₁ := A.rim.take r) (l₂ := (List.range' (4 * A.size) r).reverse)
        (by simp; lia)] at hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      exact ⟨e, List.mem_append_right _ he, Or.inr rfl⟩
    rcases lt_or_ge d (4 * A.size) with h3 | h3
    · rcases ih h3 with h5 | ⟨e, he, h5⟩
      · rw [← List.take_append_drop r A.rim] at h5
        exact (List.mem_append.1 h5).elim (fun h => Or.inr (h1 d h))
          fun h => Or.inl (List.mem_append_right _ h)
      · exact Or.inr ⟨e, List.mem_append_left _ he, h5⟩
    · change d < 4 * (A.size + 1) at hd
      rcases lt_or_ge d (4 * A.size + r) with h5 | h5
      · exact Or.inr (h2 d (List.mem_reverse.2 (List.mem_range'_1.2 ⟨h3, h5⟩)))
      · exact Or.inl (List.mem_append_left _ (List.mem_range'_1.2 ⟨h5, by omega⟩))

/-- The darts of a code belong to its crossings. -/
theorem IsPlaced.fst_eq {P : Diagram.PD} {φ : ℕ → P.Dart} (h : A.IsPlaced P φ) {d : ℕ}
    (hd : d < 4 * A.size) : (φ d).1 = (φ (4 * (d / 4))).1 := by
  rw [← congrArg Prod.fst (h.turn (d / 4) (by lia) (d % 4) (by omega)), Nat.div_add_mod]

/-- If all darts of some crossings are joined to one another, apart from two of them, then the
diagram is not prime. -/
theorem IsPlaced.not_isPrime {P : Diagram.PD} {φ : ℕ → P.Dart} (h : A.IsPlaced P φ) {S : Set ℕ}
    (hS : ∀ c ∈ S, c < A.size) {x y : ℕ} (hx : x / 4 ∈ S)
    (hx' : ∀ c ∈ S, (φ (4 * c)).1 ≠ (P.edge (φ x)).1)
    (hd : ∀ d, d / 4 ∈ S → d = x ∨ d = y ∨
      ∃ e ∈ A.edges, e.1 = d ∧ e.2 / 4 ∈ S ∨ e.2 = d ∧ e.1 / 4 ∈ S) : ¬ P.IsPrime := by
  intro hP
  have hlt : ∀ d, d / 4 ∈ S → d < 4 * A.size := fun d hd => by
    have := hS _ hd
    lia
  refine hP.not_forall_eq_or_eq (K := {v | ∃ c ∈ S, (φ (4 * c)).1 = v}) (x := φ x)
    ⟨x / 4, hx, (h.fst_eq (hlt x hx)).symm⟩ (fun ⟨c, hc, e⟩ => hx' c hc e) (φ y) ?_
  rintro d ⟨c, hc, hcd⟩ hd'
  obtain ⟨i, hi, rfl⟩ : ∃ i < 4, d = φ (4 * c + i) := ⟨_, ZMod.val_lt (d.2 - (φ (4 * c)).2), by
    rw [h.turn c (hS c hc) _ (ZMod.val_lt _), ZMod.natCast_zmod_val, add_sub_cancel, hcd]⟩
  rcases hd (4 * c + i) (by rwa [show (4 * c + i) / 4 = c by lia]) with e | e | ⟨e, he, h1⟩
  · exact Or.inl (congrArg φ e)
  · exact Or.inr (congrArg φ e)
  · refine absurd ?_ hd'
    have h2 := h.edge e he
    rcases h1 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [← h3, h2]
      exact ⟨_, h4, (h.fst_eq (hlt _ h4)).symm⟩
    · rw [← h3, ← h2, P.edge_edge]
      exact ⟨_, h4, (h.fst_eq (hlt _ h4)).symm⟩

/-- **Two discs meet in more than two arcs.**  A disc with two arcs on its rim is no part of a prime
diagram. -/
theorem IsGrown.shrinks {m : ℕ} (h : A.IsGrown m) (h2 : A.rim.length = 2) : A.Shrinks := by
  rintro K B ⟨P, o, φ, ψ, hK, hAB, hmin⟩
  obtain ⟨x, y, hxy⟩ := List.length_eq_two.1 h2
  have hx : x ∈ A.rim := by simp [hxy]
  have hx' := hAB.left.rim_lt x hx
  refine hAB.left.not_isPrime (S := {c | c < A.size}) (fun _ => id) (x := x) (y := y)
    (show x / 4 < A.size by lia) (fun c hc e => ?_) (fun d hd => ?_) ((hmin P o hK).2 rfl)
  · have h3 : P.edge (φ x) ∈ B.rim.map ψ := by
      rw [hAB.rim, List.mem_reverse]
      exact List.mem_map_of_mem (List.mem_map_of_mem hx)
    obtain ⟨z, hz, hz'⟩ := List.mem_map.1 h3
    have hz4 := hAB.right.rim_lt z hz
    exact hAB.ne c hc (z / 4) (by lia) (by rw [e, ← hz', hAB.right.fst_eq hz4])
  · change d / 4 < A.size at hd
    rcases h.mem_rim_or_edge (d := d) (by omega) with h5 | ⟨e, he, h5⟩
    · rw [hxy, List.mem_pair] at h5
      exact h5.imp_right Or.inl
    · have h6 := hAB.left.edge_lt e he
      exact Or.inr (Or.inr ⟨e, he, h5.imp (fun h => ⟨h, show e.2 / 4 < A.size by lia⟩)
        fun h => ⟨h, show e.1 / 4 < A.size by lia⟩⟩)

theorem Shrinks.congr (h : A.Shrinks) (h' : A ≈ A') : A'.Shrinks :=
  fun K B hB => h K B ((h'.2 K B).2 hB)

theorem Shrinks.rotate (h : A.Shrinks) (p : ℕ) : (A.rotate p).Shrinks :=
  fun K _ hB => h K _ (draws_rotate.1 hB)

theorem Shrinks.attach (h : A.Shrinks) (hA : A.IsWellFormed) (h4 : r ≤ 4)
    (hr : r ≤ A.rim.length) (b : Bool) : (A.attach r b).Shrinks :=
  fun K _ hB => h K _ (hB.receive hA h4 hr)

end Disc

/-- **One crossing changes sides.**  A knot diagram does not have the least number of crossings if
it is made up of two discs, the first of them has a crossing on its rim, and the second disc with
this crossing is no part of a diagram with the least number of crossings. -/
theorem not_draws_of_shrinks {K} {b : Bool} (h : A ≈ A'.attach r b) (hA : A'.IsWellFormed)
    (h4 : r ≤ 4) (hr : r ≤ A'.rim.length) (hB : (B.receive r b).Shrinks) : ¬ Draws K A B :=
  fun hK => hB K A' (((h.2 K B).1 hK).receive hA h4 hr).symm

end RefinedNotions.JonesUnknot
