/-
The times and offsets of the copies in the static construction of null caps.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# The offsets of the copies

The static construction of caps with trivial double point labels takes copies of child stages and
caps at diagonal offsets and resolves a hole by three numbers `r < p < q`: the radius of the hole,
the offset of the dual cap copy and the offset of the dual stage copy.  The numbers are read off
a periodic clock.  A cap has a side `c` (its stage hangs on the first or second curve of a pair)
and a half `h` (its curve is a first or second curve).  A sheet covers, at a crossing, the copies
of level at most `b`, so of the two sheets at a crossing exactly one covers the other when the
first sheet uses its level for `b` and the second one less.

## Main results

* `DiscEmbedding.cap_time_ne_slot`, `DiscEmbedding.cap_time_lt_slot_iff`: in the slot of a hole
  no copy of the cap it aims at is placed, and the copies before it are those of level at most `b`.
* `DiscEmbedding.stage_time_lt_slot_or_rim_lt`: no stage copy of the parent's side lies between
  a slot and the following rim.
* `DiscEmbedding.copyValue_lt_of_time_lt`, `DiscEmbedding.copyValue_injective`: the offsets.
-/

namespace DiscEmbedding

/-- The time of the holes which cover the levels up to `b` and aim at caps of side `c` and
half `h`. -/
def slotTime (b : ℕ) (c h : Bool) : ℕ :=
  6 * b + 2 + (if c then 3 else 0) + (if h then 5 else 0)

/-- The time of the stage copies which follow a slot. -/
def rimTime (b : ℕ) (c h : Bool) : ℕ :=
  slotTime b c h + if h then 2 else 1

/-- A slot comes before its rim. -/
theorem slotTime_lt_rimTime (b : ℕ) (c h : Bool) : slotTime b c h < rimTime b c h := by
  cases h <;> simp [rimTime]

/-- The times at which stage copies of side `c` are placed: the root, and the rims after the
slots of the other side. -/
def IsStageTime (c : Bool) (T : ℕ) : Prop :=
  T = 0 ∨ ∃ b h, T = rimTime b (!c) h

/-- The times at which copies of caps of side `c` and half `h` are placed: the slots of the other
half, and for the first half the stage copies. -/
def IsCapTime (c h : Bool) (T : ℕ) : Prop :=
  (∃ b, T = slotTime b c (!h)) ∨ h = false ∧ IsStageTime c T

/-- No copy of a cap is placed in a slot aiming at it. -/
theorem cap_time_ne_slot {c h : Bool} {T : ℕ} (hT : IsCapTime c h T) (b : ℕ) :
    T ≠ slotTime b c h := by
  rcases hT with ⟨b', rfl⟩ | ⟨rfl, rfl | ⟨b', h', rfl⟩⟩
  · cases c <;> cases h <;> simp [slotTime] <;> omega
  · cases c <;> simp [slotTime]
  · cases c <;> cases h' <;> simp [slotTime, rimTime] <;> omega

/-- The copies of a cap before a slot aiming at it are those of level at most `b`. -/
theorem cap_time_lt_slot_iff {c h : Bool} {T : ℕ} (hT : IsCapTime c h T) (b : ℕ) :
    T < slotTime b c h ↔ T / 6 ≤ b := by
  rcases hT with ⟨b', rfl⟩ | ⟨rfl, rfl | ⟨b', h', rfl⟩⟩
  · cases c <;> cases h <;> simp [slotTime] <;> omega
  · cases c <;> simp [slotTime]
  · cases c <;> cases h' <;> simp [slotTime, rimTime] <;> omega

/-- No stage copy of side `c` is placed between a slot of that side and the following rim. -/
theorem stage_time_lt_slot_or_rim_lt {c : Bool} {T : ℕ} (hT : IsStageTime c T) (b : ℕ) (h : Bool) :
    T < slotTime b c h ∨ rimTime b c h < T := by
  rcases hT with rfl | ⟨b', h', rfl⟩
  · left
    cases c <;> cases h <;> simp [slotTime]
  · cases c <;> cases h <;> cases h' <;> simp [slotTime, rimTime] <;> omega

/-- The offset of the field `f` of the move `i` at the time `T`, for `N` moves and the unit `ε`. -/
def copyValue (ε : ℝ) (N T : ℕ) (i : Fin N) (f : Fin 3) : ℝ :=
  ε * ((T * N + i) * 3 + f + 1 : ℕ)

/-- The offsets are positive. -/
theorem copyValue_pos {ε : ℝ} (hε : 0 < ε) (N T : ℕ) (i : Fin N) (f : Fin 3) :
    0 < copyValue ε N T i f :=
  mul_pos hε (Nat.cast_pos.2 (Nat.succ_pos _))

/-- The offsets increase with the time. -/
theorem copyValue_lt_of_time_lt {ε : ℝ} (hε : 0 < ε) {N T T' : ℕ} (h : T < T') (i i' : Fin N)
    (f f' : Fin 3) : copyValue ε N T i f < copyValue ε N T' i' f' := by
  refine mul_lt_mul_of_pos_left (Nat.cast_lt.2 ?_) hε
  have h1 := i.2
  have h2 := f.2
  have h3 : (T + 1) * N ≤ T' * N := Nat.mul_le_mul_right N h
  rw [add_one_mul] at h3
  omega

/-- The offsets of different moves or fields differ. -/
theorem copyValue_injective {ε : ℝ} (hε : 0 < ε) {N T T' : ℕ} {i i' : Fin N} {f f' : Fin 3}
    (h : copyValue ε N T i f = copyValue ε N T' i' f') : T = T' ∧ i = i' ∧ f = f' := by
  have hT : T = T' := by
    rcases lt_trichotomy T T' with hlt | heq | hgt
    · exact absurd h (copyValue_lt_of_time_lt hε hlt i i' f f').ne
    · exact heq
    · exact absurd h.symm (copyValue_lt_of_time_lt hε hgt i' i f' f).ne
  subst hT
  have h' : (T * N + i) * 3 + f + 1 = (T * N + i') * 3 + f' + 1 :=
    Nat.cast_injective (mul_left_cancel₀ hε.ne' h)
  exact ⟨rfl, Fin.ext (by omega), Fin.ext (by omega)⟩

/-- Within one slot the three fields of a move increase. -/
theorem copyValue_lt_of_field_lt {ε : ℝ} (hε : 0 < ε) {N T : ℕ} {i : Fin N} {f f' : Fin 3}
    (h : f < f') : copyValue ε N T i f < copyValue ε N T i f' := by
  refine mul_lt_mul_of_pos_left (Nat.cast_lt.2 ?_) hε
  have : (f : ℕ) < f' := h
  omega

/-- The offsets up to a time are below a common bound. -/
theorem copyValue_le {ε : ℝ} (hε : 0 < ε) {N T T₀ : ℕ} (h : T ≤ T₀) (i : Fin N) (f : Fin 3) :
    copyValue ε N T i f ≤ ε * ((T₀ + 1) * N * 3 : ℕ) := by
  refine mul_le_mul_of_nonneg_left (Nat.cast_le.2 ?_) hε.le
  have h1 := i.2
  have h2 := f.2
  have h3 : (T + 1) * N ≤ (T₀ + 1) * N := Nat.mul_le_mul_right N (by omega)
  rw [add_one_mul] at h3
  omega

end DiscEmbedding
