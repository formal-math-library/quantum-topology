/-
Codes of discs that differ by the names of their darts.
-/
import Canon.JonesUnknot.Proofs.Halves.Replace

/-!
# Renaming the crossings of a disc

The code of a disc depends on the order of its crossings and on the dart of each crossing that comes
first.  Codes that differ in nothing else belong to the same discs.

## Main results

* `RefinedNotions.JonesUnknot.Disc.IsRenamed.equiv`: discs whose codes differ by the names of the darts
  can take each other's place.
-/

open Diagram

namespace RefinedNotions.JonesUnknot.Disc

/-- The new name of a dart, if the crossing with the number `c` gets the number `f c` and its dart
with the number `0` gets the number `k c`. -/
def rename (f : Equiv.Perm ℕ) (k : ℕ → ℕ) (d : ℕ) : ℕ := 4 * f (d / 4) + (k (d / 4) + d % 4) % 4

variable {f : Equiv.Perm ℕ} {k : ℕ → ℕ} {A A' B : Disc} {P : PD} {φ ψ : ℕ → P.Dart}

theorem rename_add {c i : ℕ} (hi : i < 4) : rename f k (4 * c + i) = 4 * f c + (k c + i) % 4 := by
  rw [rename, show (4 * c + i) / 4 = c by lia, show (4 * c + i) % 4 = i by omega]

/-- The old names are new names of the new ones. -/
theorem rename_symm_rename (d : ℕ) :
    rename f.symm (fun c => 4 - k (f.symm c) % 4) (rename f k d) = d := by
  conv_lhs => rw [← Nat.div_add_mod d 4]
  rw [rename_add (Nat.mod_lt _ four_pos), rename_add (Nat.mod_lt _ four_pos), f.symm_apply_apply]
  omega

theorem rename_rename_symm (d : ℕ) :
    rename f k (rename f.symm (fun c => 4 - k (f.symm c) % 4) d) = d := by
  conv_lhs => rw [← Nat.div_add_mod d 4]
  rw [rename_add (Nat.mod_lt _ four_pos), rename_add (Nat.mod_lt _ four_pos), f.apply_symm_apply]
  omega

/-- The code `A` arises from the code `A'` when the darts of `A'` get other names. -/
structure IsRenamed (f : Equiv.Perm ℕ) (k : ℕ → ℕ) (A' A : Disc) : Prop where
  /-- The codes have equally many crossings. -/
  size_eq : A'.size = A.size
  /-- The crossings of one code are numbered by those of the other one. -/
  lt_iff : ∀ c, f c < A.size ↔ c < A.size
  /-- The upper strands are the same. -/
  over : ∀ c, A.over[f c]? = A'.over[c]?.map (· ^^ decide (k c % 2 = 1))
  /-- The arcs are the same. -/
  edge : ∀ x y, (rename f k x, rename f k y) ∈ A.edges ∨ (rename f k y, rename f k x) ∈ A.edges ↔
    (x, y) ∈ A'.edges ∨ (y, x) ∈ A'.edges
  /-- The rims are the same. -/
  rim : A'.rim.map (rename f k) = A.rim

theorem IsRenamed.symm (h : IsRenamed f k A' A) :
    IsRenamed f.symm (fun c => 4 - k (f.symm c) % 4) A A' where
  size_eq := h.size_eq.symm
  lt_iff c := by rw [h.size_eq, ← h.lt_iff, f.apply_symm_apply]
  over c := by
    have h1 := h.over (f.symm c)
    rw [f.apply_symm_apply] at h1
    have h2 : decide ((4 - k (f.symm c) % 4) % 2 = 1) = decide (k (f.symm c) % 2 = 1) :=
      decide_eq_decide.2 (by omega)
    rw [h1, Option.map_map, h2]
    simp [Function.comp_def]
  edge x y := by rw [← h.edge, rename_rename_symm, rename_rename_symm]
  rim := by
    rw [← h.rim, List.map_map]
    exact (List.map_congr_left fun d _ => rename_symm_rename d).trans (List.map_id' _)

/-- A code with other names for the darts is placed in the same diagrams. -/
theorem IsRenamed.isPlaced (h : IsRenamed f k A' A) (hA : A'.IsWellFormed) (hP : A.IsPlaced P φ) :
    A'.IsPlaced P (φ ∘ rename f k) := by
  have turn : ∀ c < A.size, ∀ i < 4, (φ ∘ rename f k) (4 * c + i) =
      ((φ (4 * f c)).1, (φ (4 * f c)).2 + (k c : ℕ) + i) := by
    intro c hc i hi
    rw [Function.comp_apply, rename_add hi, hP.turn _ ((h.lt_iff c).2 hc) _ (Nat.mod_lt _ four_pos),
      ZMod.natCast_mod, Nat.cast_add, add_assoc]
  have turn' : ∀ c < A.size, (φ ∘ rename f k) (4 * c) =
      ((φ (4 * f c)).1, (φ (4 * f c)).2 + (k c : ℕ)) := fun c hc =>
    (turn c hc 0 four_pos).trans (by rw [Nat.cast_zero, add_zero])
  refine ⟨hA, fun c hc c' hc' e => ?_, fun c hc i hi => ?_, fun c b hb => ?_, fun e he => ?_⟩
  · rw [h.size_eq] at hc hc'
    rw [turn' c hc, turn' c' hc'] at e
    exact f.injective (hP.injective _ ((h.lt_iff c).2 hc) _ ((h.lt_iff c').2 hc') e)
  · rw [h.size_eq] at hc
    rw [turn c hc i hi, turn' c hc]
  · have hc : c < A.size := by
      rw [← h.size_eq, ← hA.length_over]
      exact (List.getElem?_eq_some_iff.1 hb).1
    have h1 := hP.isOver (f c) (b ^^ decide (k c % 2 = 1)) (by rw [h.over, hb, Option.map_some])
    rw [hP.turn _ ((h.lt_iff c).2 hc) 1 (by norm_num)] at h1
    rw [turn c hc 1 (by norm_num), add_right_comm, P.isOver_add_natCast, h1, Bool.xor_assoc,
      Bool.xor_self, Bool.xor_false]
  · rcases (h.edge e.1 e.2).2 (Or.inl he) with h1 | h1
    · exact hP.edge _ h1
    · rw [Function.comp_apply, Function.comp_apply, ← hP.edge _ h1, P.edge_edge]

/-- Codes that differ by the names of the darts belong to the same halves of diagrams. -/
theorem IsRenamed.areHalves (h : IsRenamed f k A' A) (hA : A'.IsWellFormed)
    (hP : A.AreHalves B P φ ψ) : A'.AreHalves B P (φ ∘ rename f k) ψ where
  left := h.isPlaced hA hP.left
  right := hP.right
  ne c hc c' hc' := by
    have h1 := (h.lt_iff c).2 (h.size_eq ▸ hc)
    rw [Function.comp_apply, ← add_zero (4 * c), rename_add four_pos,
      hP.left.turn _ h1 _ (Nat.mod_lt _ four_pos)]
    exact hP.ne _ h1 c' hc'
  rim := by rw [hP.rim, ← h.rim, List.map_map, List.map_map, List.map_map, Function.comp_assoc]
  card := by rw [hP.card, h.size_eq]

/-- Discs whose codes differ by the names of the darts can take each other's place. -/
theorem IsRenamed.equiv (h : IsRenamed f k A' A) (hA : A.IsWellFormed) (hA' : A'.IsWellFormed) :
    A' ≈ A := by
  refine ⟨by rw [← h.rim, List.length_map], fun K B => ⟨?_, ?_⟩⟩ <;>
    rintro ⟨P, o, φ, ψ, hP, hφ, hm⟩
  · exact ⟨P, o, _, ψ, hP, h.symm.areHalves hA hφ, hm⟩
  · exact ⟨P, o, _, ψ, hP, h.areHalves hA' hφ, hm⟩

end RefinedNotions.JonesUnknot.Disc
