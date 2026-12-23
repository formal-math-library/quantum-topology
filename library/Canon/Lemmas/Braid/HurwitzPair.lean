/-
Moving pairs of entries by Hurwitz moves.
-/
import Canon.Lemmas.Braid.HurwitzReach
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Group

/-!
# Hurwitz moves on pairs with central product

A pair of neighbours whose product is central passes the other entries of a list, and it can be
conjugated by every element that those entries generate.  The permutation of the places under a
word of moves is recorded.

## Main results

* `Braid.HurwitzReach.pair_move`, `Braid.HurwitzReach.pair_conj`: the two properties of pairs.
* `Braid.hurwitzPerm`: the permutation of a word, read on lists in commutative groups by
  `Braid.getD_hurwitzRun_comm`.
* `Braid.map_hurwitzRun`: moves commute with homomorphisms.
-/

namespace Braid

variable {G G' : Type*} [Group G] [Group G']

/-- A homomorphism commutes with a move. -/
theorem map_hurwitzAt (f : G →* G') : ∀ (i : ℕ) (s : Bool) (L : List G),
    (hurwitzAt i s L).map f = hurwitzAt i s (L.map f)
  | 0, s, a :: b :: l => by cases s <;> simp [hurwitzAt]
  | 0, s, [] => by cases s <;> rfl
  | 0, s, [_] => by cases s <;> rfl
  | _ + 1, _, [] => rfl
  | i + 1, s, a :: l => by simp [hurwitzAt, map_hurwitzAt f i s l]

/-- A homomorphism commutes with a word of moves. -/
theorem map_hurwitzRun (f : G →* G') (w : List (ℕ × Bool)) (L : List G) :
    (hurwitzRun w L).map f = hurwitzRun w (L.map f) := by
  induction w generalizing L with
  | nil => rfl
  | cons a w ih => exact (ih _).trans (congrArg _ (map_hurwitzAt f a.1 a.2 L))

/-- The place from which each place gets its entry under a word of moves. -/
def hurwitzPerm (w : List (ℕ × Bool)) : Equiv.Perm ℕ :=
  (w.map fun a => Equiv.swap a.1 (a.1 + 1)).prod

/-- In a commutative group a word of moves permutes the entries. -/
theorem getD_hurwitzRun_comm {A : Type*} [CommGroup A] (w : List (ℕ × Bool)) (L : List A)
    (hw : ∀ a ∈ w, a.1 + 1 < L.length) (k : ℕ) :
    (hurwitzRun w L).getD k 1 = L.getD (hurwitzPerm w k) 1 := by
  induction w generalizing L with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨i, s⟩ := a
    have hi := hw (i, s) List.mem_cons_self
    rw [hurwitzRun, List.foldl_cons, ← hurwitzRun, ih _ fun b hb => by
      rw [length_hurwitzAt]; exact hw b (List.mem_cons_of_mem _ hb), getD_hurwitzAt i s L hi]
    rw [show hurwitzPerm ((i, s) :: w) k = Equiv.swap i (i + 1) (hurwitzPerm w k) from rfl,
      Equiv.swap_apply_def]
    cases s <;> split_ifs <;> simp_all

/-- The permutation of a word keeps the places beyond those it moves. -/
theorem hurwitzPerm_apply_of_le {w : List (ℕ × Bool)} {M : ℕ} (hw : ∀ a ∈ w, a.1 + 1 < M)
    {k : ℕ} (hk : M ≤ k) : hurwitzPerm w k = k := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have ha := hw a List.mem_cons_self
    rw [show hurwitzPerm (a :: w) k = Equiv.swap a.1 (a.1 + 1) (hurwitzPerm w k) from rfl,
      ih fun b hb => hw b (List.mem_cons_of_mem _ hb)]
    exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)

namespace HurwitzReach

/-- Reachability is mapped by homomorphisms. -/
theorem map {L M : List G} (f : G →* G') (h : HurwitzReach L M) :
    HurwitzReach (L.map f) (M.map f) := by
  obtain ⟨w, hw, rfl⟩ := h
  exact ⟨w, by simpa using hw, (map_hurwitzRun f w L).symm⟩

/-- A pair with central product passes the entries that follow it. -/
theorem pair_move {a b : G} (h : ∀ g, a * b * g = g * (a * b)) :
    ∀ R : List G, HurwitzReach (a :: b :: R) (R ++ [a, b])
  | [] => refl _
  | v :: R => by
    have e : a * (b * v * b⁻¹) * a⁻¹ = v := by
      calc a * (b * v * b⁻¹) * a⁻¹ = a * b * v * (a * b)⁻¹ := by group
        _ = v := by rw [h v, mul_inv_cancel_right]
    have h1 : HurwitzReach [a, b, v] [v, a, b] :=
      ⟨[(1, true), (0, true)], by simp, by simp [hurwitzRun, hurwitzAt, e]⟩
    exact (h1.append_right R).trans ((pair_move h R).append_left [v])

/-- A pair with central product is conjugated by every element that the following entries
generate. -/
theorem pair_conj {R : List G} {h : G} (hh : h ∈ Subgroup.closure {x | x ∈ R}) :
    ∀ a b : G, (∀ g, a * b * g = g * (a * b)) →
      HurwitzReach (a :: b :: R) (h * a * h⁻¹ :: h * b * h⁻¹ :: R) := by
  have hc : ∀ g a b : G, (∀ x, a * b * x = x * (a * b)) →
      g * a * g⁻¹ * (g * b * g⁻¹) = a * b := fun g a b hab => by
    calc g * a * g⁻¹ * (g * b * g⁻¹) = g * (a * b) * g⁻¹ := by group
      _ = a * b := by rw [← hab g, mul_inv_cancel_right]
  have base : ∀ v ∈ R, ∀ a b : G, (∀ g, a * b * g = g * (a * b)) →
      HurwitzReach (a :: b :: R) (v⁻¹ * a * v :: v⁻¹ * b * v :: R) := by
    intro v hv a b hab
    obtain ⟨S, T, rfl⟩ := List.append_of_mem hv
    have h1 : HurwitzReach [a, b, v] [v, v⁻¹ * a * v, v⁻¹ * b * v] :=
      ⟨[(1, false), (0, false)], by simp, by simp [hurwitzRun, hurwitzAt]⟩
    have hab' : ∀ g, v⁻¹ * a * v * (v⁻¹ * b * v) * g = g * (v⁻¹ * a * v * (v⁻¹ * b * v)) := by
      have := hc v⁻¹ a b hab
      rw [inv_inv] at this
      rw [this]
      exact hab
    have h2 : HurwitzReach (a :: b :: (S ++ v :: T)) (S ++ [a, b, v] ++ T) := by
      simpa using (pair_move hab S).append_right (v :: T)
    have h4 := (pair_move hab' (S ++ [v])).symm.append_right T
    exact h2.trans (((h1.append_left S).append_right T).trans (by simpa using h4))
  induction hh using Subgroup.closure_induction with
  | mem v hv =>
    intro a b hab
    have hab' : ∀ g, v * a * v⁻¹ * (v * b * v⁻¹) * g = g * (v * a * v⁻¹ * (v * b * v⁻¹)) := by
      rw [hc v a b hab]
      exact hab
    simpa [mul_assoc] using (base v hv _ _ hab').symm
  | one => exact fun a b _ => by simpa using refl _
  | mul g g' _ _ hg hg' =>
    intro a b hab
    refine (hg' a b hab).trans ?_
    have hab' : ∀ x, g' * a * g'⁻¹ * (g' * b * g'⁻¹) * x =
        x * (g' * a * g'⁻¹ * (g' * b * g'⁻¹)) := by
      rw [hc g' a b hab]
      exact hab
    simpa [mul_assoc] using hg _ _ hab'
  | inv g _ hg =>
    intro a b hab
    have hab' : ∀ x, g⁻¹ * a * g * (g⁻¹ * b * g) * x = x * (g⁻¹ * a * g * (g⁻¹ * b * g)) := by
      have := hc g⁻¹ a b hab
      rw [inv_inv] at this
      rw [this]
      exact hab
    simpa [mul_assoc] using (hg _ _ hab').symm

end HurwitzReach

end Braid
