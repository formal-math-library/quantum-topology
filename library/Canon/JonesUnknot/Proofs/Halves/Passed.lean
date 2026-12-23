import Canon.JonesUnknot.Proofs.Halves.Replace

/-!
# An arc along the rim of a disc

A strand that crosses some neighbouring arcs that leave a disc, always above them or always below,
makes a larger disc.  Its code arises when the crossings are added one after the other.

## Main definitions and results

* `RefinedNotions.JonesUnknot.Disc.passed`: the larger disc.
* `RefinedNotions.JonesUnknot.Disc.isPlaced_passed_iff`: what it means that it is placed in a diagram.
-/

open Diagram

namespace RefinedNotions.JonesUnknot.Disc

variable {A X : Disc} {b : Bool} {p : ℕ} {P : PD} {φ : ℕ → P.Dart}

/-- Whether a code is placed in a diagram does not depend on the first place of its rim. -/
theorem isPlaced_rotate_iff : (A.rotate p).IsPlaced P φ ↔ A.IsPlaced P φ :=
  ⟨fun h => by
    have := h.rotate (A.rim.length - p % A.rim.length)
    rwa [rotate_rotate, A.rotate_add_sub_mod] at this, fun h => h.rotate p⟩

/-- The disc together with a strand that crosses the first `p` arcs on its rim, counterclockwise,
above them if `b` holds and below them otherwise.  Then the rim begins with the last of these arcs
and the end of the strand. -/
def passed (X : Disc) (b : Bool) : ℕ → Disc
  | 0 => X
  | 1 => (X.attach 1 b).rotate 1
  | p + 2 => ((X.passed b (p + 1)).rotate 1).attach 2 b

theorem size_passed (X : Disc) (b : Bool) : ∀ p, (X.passed b p).size = X.size + p
  | 0 => rfl
  | 1 => rfl
  | p + 2 => congrArg (· + 1) (size_passed X b (p + 1))

/-- The rim begins with the last arc under the strand and the end of the strand. -/
theorem rim_passed (hp : p < X.rim.length) : (X.passed b (p + 1)).rim =
    (4 * (X.size + p) + 2) :: (4 * (X.size + p) + 3) :: (X.rim.drop (p + 1) ++
      (4 * X.size + 1) :: (List.range p).map fun i => 4 * (X.size + i) + 2) := by
  induction p with
  | zero => simp [passed, attach, rotate, List.range']
  | succ p ih =>
    have h := ih (by omega)
    obtain ⟨y, hy⟩ : ∃ y, X.rim.drop (p + 1) = y :: X.rim.drop (p + 2) :=
      ⟨_, List.drop_eq_getElem_cons hp⟩
    rw [passed, attach, rotate, h, size_passed, hy, List.range_succ]
    simp [List.range', add_assoc]

theorem IsWellFormed.passed (hX : X.IsWellFormed) (b : Bool) : ∀ p, (X.passed b p).IsWellFormed
  | 0 => hX
  | 1 => (hX.attach (by norm_num) b).rotate 1
  | p + 2 => ((IsWellFormed.passed hX b (p + 1)).rotate 1).attach (by norm_num) b

/-- The crossing of the strand with the arc at the place `i` of the rim. -/
structure IsCrossedAt (X : Disc) (b : Bool) (P : PD) (φ : ℕ → P.Dart) (i : ℕ) : Prop where
  /-- It is not one of the crossings before. -/
  ne : ∀ c < X.size + i, (φ (4 * c)).1 ≠ (φ (4 * (X.size + i))).1
  /-- Its darts follow each other counterclockwise. -/
  turn : ∀ k < 4, φ (4 * (X.size + i) + k) =
    ((φ (4 * (X.size + i))).1, (φ (4 * (X.size + i))).2 + k)
  /-- The strand is the upper one if `b` holds. -/
  isOver : P.isOver (φ (4 * (X.size + i) + 1)) = b
  /-- The arc on the rim of the disc leads to the first dart. -/
  edge : ∀ d, X.rim[i]? = some d → P.edge (φ d) = φ (4 * (X.size + i))
  /-- The strand comes from the crossing before. -/
  edge_one : ∀ j, i = j + 1 → P.edge (φ (4 * (X.size + j) + 3)) = φ (4 * (X.size + i) + 1)

/-- The disc with the strand is placed in a diagram when the disc is and the strand crosses the
arcs. -/
theorem isPlaced_passed_iff (hX : X.IsWellFormed) (hp : p < X.rim.length) :
    (X.passed b (p + 1)).IsPlaced P φ ↔ X.IsPlaced P φ ∧ ∀ i ≤ p, IsCrossedAt X b P φ i := by
  induction p with
  | zero =>
    obtain ⟨y, l, hy⟩ := List.exists_cons_of_length_pos hp
    rw [passed, isPlaced_rotate_iff, isPlaced_attach_iff hX (by norm_num) hp]
    simp only [Nat.le_zero, forall_eq, hy]
    refine and_congr_right fun _ => ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, ?_, ?_⟩, fun h =>
      ⟨h.ne, h.turn, h.isOver, ?_⟩⟩
    · intro d hd
      rw [hy] at hd
      obtain rfl : y = d := by simpa using hd
      simpa [List.range', eq_comm] using h4
    · intro j hj
      omega
    · simpa [List.range', eq_comm] using h.edge y (by simp [hy])
  | succ p ih =>
    have hp' : p < X.rim.length := by omega
    obtain ⟨y, hy⟩ : ∃ y, X.rim.drop (p + 1) = y :: X.rim.drop (p + 2) :=
      ⟨_, List.drop_eq_getElem_cons hp⟩
    have hy' : X.rim[p + 1]? = some y := by
      rw [← List.head?_drop, hy]
      rfl
    rw [passed, isPlaced_attach_iff ((hX.passed b _).rotate 1) (by norm_num) (by
      rw [length_rim_rotate, rim_passed hp']
      simp), isPlaced_rotate_iff, ih hp', and_assoc]
    simp only [Nat.le_succ_iff, or_imp, forall_and, forall_eq]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    rw [rotate, size_passed, rim_passed hp', hy]
    have e : (List.map φ (List.range' (4 * (X.size + (p + 1))) 2) = (List.map P.edge (List.map φ
        (List.take 2 (((4 * (X.size + p) + 2) :: (4 * (X.size + p) + 3) ::
          (y :: X.rim.drop (p + 2) ++ (4 * X.size + 1) ::
            (List.range p).map fun i => 4 * (X.size + i) + 2)).rotate 1)))).reverse) ↔
        P.edge (φ y) = φ (4 * (X.size + (p + 1))) ∧
          P.edge (φ (4 * (X.size + p) + 3)) = φ (4 * (X.size + (p + 1)) + 1) := by
      simp [List.range', eq_comm]
    refine ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, ?_, ?_⟩, fun h => ⟨h.ne, h.turn, h.isOver, ?_⟩⟩
    · rintro d hd
      obtain rfl : y = d := by simpa [hy'] using hd
      exact (e.1 h4).1
    · rintro j hj
      obtain rfl : p = j := by omega
      exact (e.1 h4).2
    · exact e.2 ⟨h.edge y hy', h.edge_one p rfl⟩

end RefinedNotions.JonesUnknot.Disc
