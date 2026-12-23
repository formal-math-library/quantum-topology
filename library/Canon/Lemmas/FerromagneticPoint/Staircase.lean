/-
A staircase of four rooms around the torus.
-/
import Canon.Lemmas.FerromagneticPoint.Ring
import Canon.Lemmas.FerromagneticPoint.TorusFrames

/-!
# A staircase of four rooms around the torus

On a torus of side `32 * M` four rooms of width `15 * M` form a ring: a wall passes to the right,
up, to the right and up again, and closes after one turn in both directions.  The rooms are the
images of one room under the powers of a glide reflection, and the gates between them can be moved
in squares of side `M`.

## Main definitions

* `AdditionalLemmas.RandomBond.glide`, `AdditionalLemmas.RandomBond.glideBond`: the glide reflection.
* `AdditionalLemmas.RandomBond.leftGate`, `AdditionalLemmas.RandomBond.topGate`: the gates.
* `AdditionalLemmas.RandomBond.stairSide`: the two sides of a wall.

## Main result

* `AdditionalLemmas.RandomBond.isRoomRing_stair`: the four rooms form a ring.
-/

open Finset
open ComparisonTheorems.RandomBond
open scoped Classical
open ToricCode (edgeFaces)

namespace AdditionalLemmas.RandomBond

variable {L M : ℕ} {i : Fin 4}

section Glide

/-- The powers of the glide reflection `(x, y) ↦ (y + 16 * M, x)`. -/
def glide (M : ℕ) (i : Fin 4) (v : ℤ × ℤ) : ℤ × ℤ :=
  ![v, (v.2 + 16 * M, v.1), (v.1 + 16 * M, v.2 + 16 * M), (v.2 + 32 * M, v.1 + 16 * M)] i

/-- What the powers of the glide reflection do to the bonds. -/
def glideBond (M : ℕ) (i : Fin 4) (e : ℤ × ℤ × Fin 2) : ℤ × ℤ × Fin 2 :=
  ((glide M i (e.1, e.2.1)).1, (glide M i (e.1, e.2.1)).2, ![e.2.2, e.2.2.rev, e.2.2, e.2.2.rev] i)

/-- There are four rooms. -/
theorem fin_four_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  revert i
  decide

/-- The faces at a bond are kept. -/
theorem planeEnds_glideBond (i : Fin 4) (e : ℤ × ℤ × Fin 2) :
    planeEnds (glideBond M i e) = Prod.map (glide M i) (glide M i) (planeEnds e) := by
  obtain ⟨x, y, k⟩ := e
  rcases fin_four_cases i with rfl | rfl | rfl | rfl <;> fin_cases k <;>
    simp [glideBond, glide, planeEnds, sub_add_eq_add_sub]

/-- Different faces have different images. -/
theorem glide_injective (M : ℕ) (i : Fin 4) : Function.Injective (glide M i) := fun v v' h => by
  rcases fin_four_cases i with rfl | rfl | rfl | rfl <;>
    simp only [glide, Matrix.cons_val, Prod.mk.injEq, add_left_inj] at h
  exacts [h, Prod.ext h.2 h.1, Prod.ext h.1 h.2, Prod.ext h.2 h.1]

/-- The bonds are permuted. -/
theorem glideBond_bijective (M : ℕ) (i : Fin 4) : Function.Bijective (glideBond M i) := by
  refine ⟨fun e e' h => ?_, fun e => ⟨![e, (e.2.1, e.1 - 16 * M, e.2.2.rev),
    (e.1 - 16 * M, e.2.1 - 16 * M, e.2.2), (e.2.1 - 16 * M, e.1 - 32 * M, e.2.2.rev)] i, ?_⟩⟩
  · have h₁ := glide_injective M i (Prod.ext (congrArg (·.1) h) (congrArg (·.2.1) h))
    have h₂ := congrArg (·.2.2) h
    rw [Prod.mk.injEq] at h₁
    refine Prod.ext h₁.1 (Prod.ext h₁.2 ?_)
    rcases fin_four_cases i with rfl | rfl | rfl | rfl
    exacts [h₂, Fin.rev_injective h₂, h₂, Fin.rev_injective h₂]
  · rcases fin_four_cases i with rfl | rfl | rfl | rfl <;> simp [glideBond, glide]

/-- Small pieces of the plane are mapped injectively to the torus. -/
theorem torusFace_glide_inj {v v' : ℤ × ℤ}
    (h : torusFace L (glide M i v) = torusFace L (glide M i v'))
    (h₁ : v.1 < v'.1 + L ∧ v'.1 < v.1 + L) (h₂ : v.2 < v'.2 + L ∧ v'.2 < v.2 + L) : v = v' := by
  refine glide_injective M i (torusFace_inj h ?_ ?_) <;>
    rcases fin_four_cases i with rfl | rfl | rfl | rfl <;>
    simp only [glide, Matrix.cons_val] <;> omega

end Glide

section Coordinates

/-- Equal coordinates on the torus. -/
theorem eq_or_eq_of_intCast_eq {a b : ℤ} (h : (a : ZMod L) = b) (h₁ : a < b + 2 * L)
    (h₂ : b < a + 2 * L) : a = b ∨ a = b + L ∨ b = a + L := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub a b L).1 h
  have h₃ : (0 : ℤ) < L := by omega
  have h₄ : k < 2 := by nlinarith
  have h₅ : -2 < k := by nlinarith
  obtain rfl | rfl | rfl : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  all_goals omega

variable [NeZero L]

/-- An integer as a coordinate of the torus. -/
theorem val_intCast_cases {a : ℤ} (h : -L ≤ a) (h' : a < 2 * L) :
    (a < 0 ∧ ((a : ZMod L).val : ℤ) = a + L ∨ (0 ≤ a ∧ a < L) ∧ ((a : ZMod L).val : ℤ) = a) ∨
      L ≤ a ∧ ((a : ZMod L).val : ℤ) = a - L := by
  have h₁ := (a : ZMod L).val_lt
  have h₂ := eq_or_eq_of_intCast_eq (L := L) (a := a) (b := (a : ZMod L).val) (by simp) (by omega)
    (by omega)
  omega

/-- A coordinate of the torus as an integer. -/
theorem intCast_eq_of_val {X : ZMod L} {a : ℤ} (h : a = X.val ∨ a + L = X.val ∨ a = X.val + L) :
    (a : ZMod L) = X := by
  rcases h with rfl | h | rfl
  · simp
  · simp [eq_sub_of_add_eq h]
  · simp

end Coordinates

/-- The face below the gate `w` in the left side of a room. -/
def leftGate (w : Fin M × Fin M) : ℤ × ℤ :=
  (w.1, w.2 - 8 * M)

/-- The face to the left of the gate `w` in the upper side of a room. -/
def topGate (w : Fin M × Fin M) : ℤ × ℤ :=
  (8 * M + w.2, w.1)

/-- The room `i` with its rim, for given gates. -/
def stairRoom (w : Fin 4 → Fin M × Fin M) (i : Fin 4) : Set (ℤ × ℤ) :=
  {v | ((leftGate (w i)).1 ≤ v.1 ∧ v.1 ≤ (leftGate (w i)).1 + (15 * M : ℕ)) ∧
    (topGate (w (i + 1))).2 - (15 * M : ℕ) ≤ v.2 ∧ v.2 ≤ (topGate (w (i + 1))).2}

/-- The hidden faces of the room `i`, for given gates. -/
def stairCore (w : Fin 4 → Fin M × Fin M) (i : Fin 4) : Set (ℤ × ℤ) :=
  planeCore (15 * M : ℕ) (leftGate (w i)) (topGate (w (i + 1)))

/-- The faces of the torus on one side of a wall through the gates `w`.  The sides are exchanged at
the seams of the torus. -/
def stairSide (L : ℕ) (w : Fin 4 → Fin M × Fin M) : Set (ZMod L × ZMod L) :=
  {v | v.2.val ≤ 8 * M + (w 2).2 ∧ 8 * M + (w 1).2 < v.1.val ∨
    (8 * M + (w 2).2 < v.2.val ∧ v.2.val ≤ 24 * M + (w 0).2) ∧ 24 * M + (w 3).2 < v.1.val ∨
      24 * M + (w 0).2 < v.2.val ∧ v.1.val ≤ 8 * M + (w 1).2}

variable {w : Fin 4 → Fin M × Fin M}

/-- The rooms are disjoint. -/
theorem torusFace_glide_ne (hL : L = 32 * M) {j : Fin 4} (hij : i ≠ j) {v v' : ℤ × ℤ}
    (hv : v ∈ stairCore w i) (hv' : v' ∈ stairRoom w j) :
    torusFace L (glide M i v) ≠ torusFace L (glide M j v') := fun h => by
  have h₀ := (w 0).1.is_lt
  have h₁ := (w 1).1.is_lt
  have h₂ := (w 2).1.is_lt
  have h₃ := (w 3).1.is_lt
  have h₄ := congrArg Prod.fst h
  have h₅ := congrArg Prod.snd h
  rcases fin_four_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin_four_cases j with rfl | rfl | rfl | rfl <;>
    first
    | exact hij rfl
    | simp only [leftGate, topGate, stairCore, stairRoom, planeCore, torusFace, glide,
        Matrix.cons_val, Set.mem_ofPred_eq, Fin.isValue, Fin.reduceAdd, zero_add] at hv hv' h₄ h₅
      have h₄ := eq_or_eq_of_intCast_eq h₄ (by omega) (by omega)
      have h₅ := eq_or_eq_of_intCast_eq h₅ (by omega) (by omega)
      omega

variable [NeZero L]

/-- The wall in the room `i`. -/
theorem mem_stairSide_iff (hL : L = 32 * M) {v : ℤ × ℤ} (hv : v ∈ stairRoom w i) :
    (torusFace L (glide M i v) ∈ stairSide L w ↔
      (v.1 ≤ (topGate (w (i + 1))).1 ∧ (leftGate (w i)).2 < v.2)) ↔
        ![v.2 < 0, True, False, v.2 < 0] i := by
  have h₀ := (w 0).1.is_lt
  have h₁ := (w 1).1.is_lt
  have h₂ := (w 2).1.is_lt
  have h₃ := (w 3).1.is_lt
  have h₀' := (w 0).2.is_lt
  have h₁' := (w 1).2.is_lt
  have h₂' := (w 2).2.is_lt
  have h₃' := (w 3).2.is_lt
  rcases fin_four_cases i with rfl | rfl | rfl | rfl
  all_goals
    simp only [leftGate, topGate, stairSide, stairRoom, torusFace, glide, Matrix.cons_val,
      Set.mem_ofPred_eq, Fin.isValue, Fin.reduceAdd, zero_add, iff_true, iff_false] at hv ⊢
  · have h₄ := val_intCast_cases (L := L) (a := v.1) (by omega) (by omega)
    have h₅ := val_intCast_cases (L := L) (a := v.2) (by omega) (by omega)
    omega
  · have h₄ := val_intCast_cases (L := L) (a := v.1) (by omega) (by omega)
    have h₅ := val_intCast_cases (L := L) (a := v.2 + 16 * M) (by omega) (by omega)
    omega
  · have h₄ := val_intCast_cases (L := L) (a := v.1 + 16 * M) (by omega) (by omega)
    have h₅ := val_intCast_cases (L := L) (a := v.2 + 16 * M) (by omega) (by omega)
    omega
  · have h₄ := val_intCast_cases (L := L) (a := v.1 + 16 * M) (by omega) (by omega)
    have h₅ := val_intCast_cases (L := L) (a := v.2 + 32 * M) (by omega) (by omega)
    omega

/-- The seams of the torus in the room `i`. -/
theorem seamBonds_torusBond_glideBond (hL : L = 32 * M) {e : ℤ × ℤ × Fin 2}
    (he : (planeEnds e).1 ∈ stairRoom w i) (he' : (planeEnds e).2 ∈ stairRoom w i) :
    seamBonds L ![1, 1] (torusBond L (glideBond M i e)) =
      if ![(planeEnds e).1.2 < 0, True, False, (planeEnds e).1.2 < 0] i ↔
        ![(planeEnds e).2.2 < 0, True, False, (planeEnds e).2.2 < 0] i then 0 else 1 := by
  have h₀ := (w 0).1.is_lt
  have h₁ := (w 1).1.is_lt
  have h₂ := (w 2).1.is_lt
  have h₃ := (w 3).1.is_lt
  have h₄ : ∀ X : ZMod L, X = 0 ↔ X.val = 0 := fun X => (ZMod.val_eq_zero X).symm
  have h₅ : Fin.rev (0 : Fin 2) = 1 ∧ Fin.rev (1 : Fin 2) = 0 := by decide
  obtain ⟨x, y, k⟩ := e
  rcases fin_four_cases i with rfl | rfl | rfl | rfl <;>
    rcases (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) k with rfl | rfl <;>
    simp only [leftGate, topGate, stairRoom, Set.mem_ofPred_eq, seamBonds, torusBond, glideBond,
      glide, planeEnds, Matrix.cons_val, Fin.isValue, Fin.reduceAdd, zero_add, h₄, h₅, if_true,
      one_ne_zero, if_false] at he he' ⊢
  · have h₆ := val_intCast_cases (L := L) (a := y) (by omega) (by omega)
    split_ifs <;> first | rfl | omega
  · have h₆ := val_intCast_cases (L := L) (a := x) (by omega) (by omega)
    split_ifs <;> first | rfl | omega
  · have h₆ := val_intCast_cases (L := L) (a := y + 16 * M) (by omega) (by omega)
    split_ifs <;> first | rfl | omega
  · have h₆ := val_intCast_cases (L := L) (a := x) (by omega) (by omega)
    split_ifs <;> first | rfl | omega
  · have h₆ := val_intCast_cases (L := L) (a := y + 16 * M) (by omega) (by omega)
    split_ifs <;> first | rfl | omega
  · have h₆ := val_intCast_cases (L := L) (a := x + 16 * M) (by omega) (by omega)
    split_ifs <;> first | rfl | omega
  · have h₆ := val_intCast_cases (L := L) (a := y + 32 * M) (by omega) (by omega)
    split_ifs <;> first | rfl | omega
  · have h₆ := val_intCast_cases (L := L) (a := x + 16 * M) (by omega) (by omega)
    split_ifs <;> first | rfl | omega

/-- Outside the rooms the wall passes through the gates only. -/
theorem mem_stairSide_iff_of_notMem (hL : L = 32 * M) {e : ZMod L × ZMod L × Fin 2}
    (he : ∀ i, torusBond L (glideBond M i ((leftGate (w i)).1, (leftGate (w i)).2 + 1, 0)) ≠ e)
    (h : ∀ i, ∀ v ∈ stairCore w i, (edgeFaces L e).1 ≠ torusFace L (glide M i v)) :
    ((edgeFaces L e).1 ∈ stairSide L w ↔ (edgeFaces L e).2 ∈ stairSide L w) ↔
      ![e.2.1, e.1] e.2.2 ≠ 0 := by
  have h₀ := (w 0).1.is_lt
  have h₁ := (w 1).1.is_lt
  have h₂ := (w 2).1.is_lt
  have h₃ := (w 3).1.is_lt
  have h₀' := (w 0).2.is_lt
  have h₁' := (w 1).2.is_lt
  have h₂' := (w 2).2.is_lt
  have h₃' := (w 3).2.is_lt
  have hL' : (L : ℤ) = 32 * M := by omega
  have h₄ := val_edgeFaces (by omega) e
  obtain ⟨X, Y, k⟩ := e
  have h₅ : (edgeFaces L (X, Y, k)).1 = (X, Y) := by fin_cases k <;> rfl
  have h₆ := X.val_lt
  have h₇ := Y.val_lt
  rw [h₅] at h h₄ ⊢
  -- the face is in no room
  have hr : ∀ i (x y : ℤ), (((glide M i (x, y)).1 : ℤ) : ZMod L) = X →
      (((glide M i (x, y)).2 : ℤ) : ZMod L) = Y → (x, y) ∉ stairCore w i := fun i x y hx hy hv =>
    h i _ hv (Prod.ext hx hy).symm
  have r₀ := hr 0 X.val Y.val (by simp [glide]) (by simp [glide])
  have r₀' := hr 0 X.val (Y.val - L) (by simp [glide]) (by simp [glide])
  have r₁ := hr 1 Y.val (X.val - 16 * M) (by simp [glide]) (by simp [glide])
  have r₂ := hr 2 (X.val - 16 * M) (Y.val - 16 * M) (by simp [glide]) (by simp [glide])
  have r₃ := hr 3 (Y.val - 16 * M) (X.val - 32 * M) (by simp [glide]) (by simp [glide])
  have r₃' := hr 3 (Y.val - 16 * M) X.val (intCast_eq_of_val (by simp [glide, hL']))
    (by simp [glide])
  simp only [stairCore, planeCore, leftGate, topGate, Set.mem_ofPred_eq, Fin.isValue,
    Fin.reduceAdd, zero_add] at r₀ r₀' r₁ r₂ r₃ r₃'
  -- the bond is not in a gate
  have hg : ∀ i, ![0, 1, 0, 1] i = k →
      ¬((((glide M i ((leftGate (w i)).1, (leftGate (w i)).2 + 1)).1 : ℤ) : ZMod L) = X ∧
        (((glide M i ((leftGate (w i)).1, (leftGate (w i)).2 + 1)).2 : ℤ) : ZMod L) = Y) :=
    fun i hi hX => he i (Prod.ext hX.1 (Prod.ext hX.2 (by
      rcases fin_four_cases i with rfl | rfl | rfl | rfl <;> exact hi)))
  have hg' : ∀ i, ![0, 1, 0, 1] i = k →
      ¬(((glide M i ((leftGate (w i)).1, (leftGate (w i)).2 + 1)).1 = X.val) ∧
        ((glide M i ((leftGate (w i)).1, (leftGate (w i)).2 + 1)).2 = Y.val ∨
          (glide M i ((leftGate (w i)).1, (leftGate (w i)).2 + 1)).2 + L = Y.val)) :=
    fun i hi hX => hg i hi ⟨intCast_eq_of_val (.inl hX.1),
      intCast_eq_of_val (hX.2.imp_right .inl)⟩
  dsimp only at h₄
  rcases h₄ with ⟨rfl, h₄⟩ | ⟨rfl, h₄⟩
  · have g₀ := hg' 0 rfl
    have g₂ := hg' 2 rfl
    simp only [leftGate, glide, Matrix.cons_val] at g₀ g₂
    have h₉ : Y.val = 8 * M + (w 2).2 + 1 → 8 * M + (w 1).2 < X.val →
        24 * M + (w 3).2 < X.val := by
      clear r₀ r₀' r₃ r₃' h₄ g₀
      omega
    have h₁₀ : Y.val = 24 * M + (w 0).2 + 1 →
        8 * M + (w 1).2 < X.val ∧ X.val ≤ 24 * M + (w 3).2 := by
      clear r₀ r₁ r₂ h₄ h₉ g₂
      omega
    clear r₀ r₀' r₁ r₂ r₃ r₃' g₀ g₂
    simp only [stairSide, Set.mem_ofPred_eq, Matrix.cons_val, ne_eq, ← ZMod.val_eq_zero]
    omega
  · have g₁ := hg' 1 rfl
    have g₃ := hg' 3 rfl
    simp only [leftGate, glide, Matrix.cons_val] at g₁ g₃
    have h₉ : X.val = 8 * M + (w 1).2 + 1 →
        8 * M + (w 2).2 < Y.val ∧ Y.val ≤ 24 * M + (w 0).2 := by
      clear r₂ r₃ r₃' h₄ g₃
      omega
    have h₁₀ : X.val = 24 * M + (w 3).2 + 1 →
        Y.val ≤ 8 * M + (w 2).2 ∨ 24 * M + (w 0).2 < Y.val := by
      clear r₀ r₀' r₁ r₃' h₄ h₉ g₁
      omega
    clear r₀ r₀' r₁ r₂ r₃ r₃' g₁ g₃
    simp only [stairSide, Set.mem_ofPred_eq, Matrix.cons_val, ne_eq, ← ZMod.val_eq_zero]
    omega

/-- The hidden faces that a wall through the gates `w` cuts off from the others in their room. -/
def stairCorner (L : ℕ) (w : Fin 4 → Fin M × Fin M) : Set (ZMod L × ZMod L) :=
  {u | ∃ i, ∃ v ∈ stairCore w i, (v.1 ≤ (topGate (w (i + 1))).1 ∧ (leftGate (w i)).2 < v.2) ∧
    torusFace L (glide M i v) = u}

/-- The spins that differ across a wall through the gates `w`.  The hidden spins of a room agree. -/
noncomputable def stairSpin (L : ℕ) (w : Fin 4 → Fin M × Fin M) : ZMod L × ZMod L → ZMod 2 :=
  (stairSide L w).indicator 1 + (stairCorner L w).indicator 1

/-- Signs on the two sides of a wall. -/
theorem ite_add_ite {A Q c s : Prop} [Decidable A] [Decidable (c ∧ Q)] [Decidable (Q ∧ ¬c)]
    [Decidable s] (h : (A ↔ Q) ↔ s) : ((if A then 1 else 0) + if c ∧ Q then 1 else 0 : ZMod 2) =
      (if Q ∧ ¬c then 1 else 0) + if s then 0 else 1 := by
  by_cases hA : A <;> by_cases hQ : Q <;> by_cases hc : c <;> simp_all [CharTwo.add_self_eq_zero]

/-- The spins in the room `i`. -/
theorem stairSpin_torusFace (hL : L = 32 * M) {v : ℤ × ℤ} (hv : v ∈ stairRoom w i) :
    stairSpin L w (torusFace L (glide M i v)) =
      (planeArc (leftGate (w i)) (topGate (w (i + 1)))).indicator 1 v +
        if ![v.2 < 0, True, False, v.2 < 0] i then 0 else 1 := by
  have h₀ := (w i).1.is_lt
  have h₁ := (w i).2.is_lt
  have h₂ := (w (i + 1)).1.is_lt
  have h₃ := (w (i + 1)).2.is_lt
  have h₄ : torusFace L (glide M i v) ∈ stairCorner L w ↔
      v ∈ stairCore w i ∧ v.1 ≤ (topGate (w (i + 1))).1 ∧ (leftGate (w i)).2 < v.2 := by
    refine ⟨fun ⟨j, v', hv', hQ, h⟩ => ?_, fun h => ⟨i, v, h.1, h.2, rfl⟩⟩
    by_cases hij : j = i
    · subst hij
      obtain rfl : v' = v := by
        simp only [stairCore, stairRoom, planeCore, Set.mem_ofPred_eq] at hv hv'
        exact torusFace_glide_inj h (by omega) (by omega)
      exact ⟨hv', hQ⟩
    · exact absurd h (torusFace_glide_ne hL hij hv' hv)
  have h₅ : v ∈ planeArc (leftGate (w i)) (topGate (w (i + 1))) ↔
      (v.1 ≤ (topGate (w (i + 1))).1 ∧ (leftGate (w i)).2 < v.2) ∧ v ∉ stairCore w i := by
    simp only [planeArc, stairCore, stairRoom, planeCore, leftGate, topGate,
      Set.mem_ofPred_eq] at hv ⊢
    omega
  simp only [stairSpin, Pi.add_apply, Set.indicator_apply, h₄, h₅, Pi.one_apply]
  exact ite_add_ite (mem_stairSide_iff hL hv)

/-- **A staircase of four rooms** around the torus. -/
theorem isRoomRing_stair (hL : L = 32 * M) :
    IsRoomRing (X := Fin M × Fin M) (edgeFaces L) ∅ (seamBonds L ![1, 1])
      (fun i v => torusFace L (glide M i v)) (fun i e => torusBond L (glideBond M i e)) leftGate
      topGate M (15 * M) 4 where
  ends_eq i := edgeFaces_torusBond_comp fun e => .inl (planeEnds_glideBond i e)
  exists_eq i _ _ := exists_torusBond_comp_eq (fun e => .inl (planeEnds_glideBond i e))
    (glide_injective M i) (glideBond_bijective M i).2
  injOn i v hv v' hv' h := by
    have := NeZero.pos L
    simp only [Set.mem_ofPred_eq] at hv hv'
    exact torusFace_glide_inj h (by omega) (by omega)
  injOn' i e he e' he' h := by
    have := NeZero.pos L
    simp only [Set.mem_ofPred_eq] at he he'
    refine (glideBond_bijective M i).1 (torusBond_inj h ?_ ?_) <;>
      rcases fin_four_cases i with rfl | rfl | rfl | rfl <;>
      simp only [glideBond, glide, Matrix.cons_val] <;> omega
  le_card := by simp [sq]
  left_injective w w' h := by
    simp only [leftGate, Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  top_injective w w' h := by
    simp only [topGate, Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  le_left w := by
    have := w.1.is_lt
    simp only [leftGate]
    omega
  le_top w := by
    have := w.1.is_lt
    simp only [topGate]
    omega
  le_sub w w' := by
    have := w.1.is_lt
    have := w.2.is_lt
    have := w'.1.is_lt
    have := w'.2.is_lt
    simp only [topGate, leftGate]
    omega
  ne w i j hij v v' := torusFace_glide_ne hL hij
  notMem w i v hv := Set.notMem_empty _
  wall w := by
    refine ⟨stairSpin L w, fun v hv => hv.elim, fun i e he => ?_, univ.image fun i =>
      torusBond L (glideBond M i ((leftGate (w i)).1, (leftGate (w i)).2 + 1, 0)), card_image_le,
        fun e he h => ?_⟩
    · -- a bond in a room
      obtain ⟨h₁, h₂⟩ : (planeEnds e).1 ∈ stairRoom w i ∧ (planeEnds e).2 ∈ stairRoom w i := by
        have h₁ : (planeEnds e).2.1 = (planeEnds e).1.1 ∧
            (planeEnds e).2.2 + 1 = (planeEnds e).1.2 ∨
              (planeEnds e).2.1 + 1 = (planeEnds e).1.1 ∧
                (planeEnds e).2.2 = (planeEnds e).1.2 := by
          simp only [planeEnds]
          split_ifs <;> simp
        simp only [planeCore, stairRoom, Set.mem_ofPred_eq] at he ⊢
        omega
      rw [seamBonds_torusBond_glideBond hL h₁ h₂, cut_apply, edgeFaces_torusBond,
        planeEnds_glideBond, Prod.map_fst, Prod.map_fst, Prod.map_snd, Prod.map_snd,
        stairSpin_torusFace hL h₁, stairSpin_torusFace hL h₂, border, cut_apply]
      generalize ![(planeEnds e).1.2 < 0, True, False, (planeEnds e).1.2 < 0] i = s
      generalize ![(planeEnds e).2.2 < 0, True, False, (planeEnds e).2.2 < 0] i = s'
      by_cases hs : s <;> by_cases hs' : s' <;>
        simp only [hs, hs', if_true, if_false, iff_self] <;> grind
    · -- a bond between told spins
      simp only [mem_image, mem_univ, true_and, not_exists] at he
      have h₁ := mem_stairSide_iff_of_notMem hL he fun i v hv => (h i v hv).1
      have h₂ : ∀ k : Fin 2, (![1, 1] : Fin 2 → ZMod 2) k = 1 := by decide
      have h₃ : (edgeFaces L e).1 ∉ stairCorner L w := fun ⟨i, v, hv, _, hvu⟩ =>
        (h i v hv).1 hvu.symm
      have h₄ : (edgeFaces L e).2 ∉ stairCorner L w := fun ⟨i, v, hv, _, hvu⟩ =>
        (h i v hv).2 hvu.symm
      rw [cut_apply, stairSpin, Pi.add_apply, Pi.add_apply, Set.indicator_of_notMem h₃,
        Set.indicator_of_notMem h₄, seamBonds, h₂]
      simp only [Set.indicator_apply]
      by_cases h₅ : (edgeFaces L e).1 ∈ stairSide L w <;>
        by_cases h₆ : (edgeFaces L e).2 ∈ stairSide L w <;>
        by_cases h₇ : ![e.2.1, e.1] e.2.2 = 0 <;>
        simp_all [CharTwo.add_self_eq_zero]

end AdditionalLemmas.RandomBond
