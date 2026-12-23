import Canon.CombinatorialMap.Branching
import Mathlib.Tactic.Ring

/-!
# The darts at a vertex of a trivalent map

In a trivalent map the darts at the vertex of a dart `r` are `r`, `rot r` and `rot (rot r)`, and
these three are distinct.
-/

namespace CombinatorialMapB

variable {D V E F : Type*} [Finite D] {Γ : CombinatorialMapB D V E F}

/-- Turning a dart keeps its vertex. -/
theorem vert_rot_apply (Γ : CombinatorialMapB D V E F) (d : D) : Γ.vert (Γ.rot d) = Γ.vert d :=
  ((Γ.vert_eq_iff d (Γ.rot d)).2 ⟨1, by simp⟩).symm

/-- Any number of turns keeps the vertex of a dart. -/
theorem vert_rot_pow_apply (Γ : CombinatorialMapB D V E F) (d : D) (n : ℕ) :
    Γ.vert ((Γ.rot ^ n) d) = Γ.vert d :=
  ((Γ.vert_eq_iff d _).2 ⟨n, by simp⟩).symm

/-- The two ends of an edge have the same edge. -/
theorem edge_flip_apply (Γ : CombinatorialMapB D V E F) (d : D) :
    Γ.edge (Γ.flip d) = Γ.edge d :=
  ((Γ.edge_eq_iff d (Γ.flip d)).2 (Or.inr rfl)).symm

namespace IsTrivalent

variable (h : Γ.IsTrivalent)
include h

/-- Three turns bring a dart back to itself. -/
theorem rot_rot_rot (d : D) : Γ.rot (Γ.rot (Γ.rot d)) = d :=
  (h d).1

/-- A turn moves every dart. -/
theorem rot_ne (d : D) : Γ.rot d ≠ d :=
  (h d).2

/-- Two turns move every dart. -/
theorem rot_rot_ne (d : D) : Γ.rot (Γ.rot d) ≠ d := by
  intro h2
  exact h.rot_ne d (by simpa [h2] using h.rot_rot_rot d)

/-- Two successive turns end apart from the first. -/
theorem rot_rot_ne_rot (d : D) : Γ.rot (Γ.rot d) ≠ Γ.rot d :=
  h.rot_ne (Γ.rot d)

/-- The darts at the vertex of `r` are `r` and the two darts after it. -/
theorem eq_or_eq_or_eq_of_vert_eq {r d : D} (hv : Γ.vert d = Γ.vert r) :
    d = r ∨ d = Γ.rot r ∨ d = Γ.rot (Γ.rot r) := by
  obtain ⟨n, rfl⟩ := ((Γ.vert_eq_iff r d).1 hv.symm).exists_nat_pow_eq
  clear hv
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    rcases ih with e | e | e <;> rw [e]
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl (h.rot_rot_rot r)

/-- Of four darts at one vertex two are equal. -/
theorem not_four_distinct {a b c d : D} (hb : Γ.vert b = Γ.vert a) (hc : Γ.vert c = Γ.vert a)
    (hd : Γ.vert d = Γ.vert a) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) : False := by
  rcases h.eq_or_eq_or_eq_of_vert_eq hb with rfl | rfl | rfl <;>
    rcases h.eq_or_eq_or_eq_of_vert_eq hc with rfl | rfl | rfl <;>
    rcases h.eq_or_eq_or_eq_of_vert_eq hd with rfl | rfl | rfl <;>
    contradiction

end IsTrivalent

end CombinatorialMapB
