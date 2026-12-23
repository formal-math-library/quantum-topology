/-
Rays along the loops of a bordered code and the tracks between neighbouring rays.
-/
import Canon.Lemmas.BorderedFloer.CodeGluing.TwoLabels

/-!
# Rays and tracks

The ray from an end at the extra point follows its loop straight on.  Until it returns it meets a
crossing once only.  A track joins two neighbouring rays row by row through the faces between
them; two tracks side by side keep their outer rays apart, for otherwise the ray between them
would meet itself backwards.

## Main definitions

* `BorderedFloer.CodeGluing.ray`: the ends at which the ray arrives.
* `BorderedFloer.CodeGluing.IsTrack`: a row of squares between two neighbouring rays.

## Main statements

* `BorderedFloer.CodeGluing.ray_crossing_injective`: a ray meets a crossing once.
* `BorderedFloer.CodeGluing.IsTrack.fst_ne`: neighbouring tracks keep their outer rays apart.
-/

namespace BorderedFloer.CodeGluing

open Finset Function HeegaardFloer

variable {m g : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {P : Finset (Fin m × ZMod 4)}

/-- The end straight on from an end. -/
def oppEnd (d : Fin m × ZMod 4) : Fin m × ZMod 4 :=
  (d.1, d.2 + 2)

/-- The end at which the ray from the end `k` at the extra point arrives after `i` further
crossings. -/
def ray (p₀ : Fin m) (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (k : ZMod 4) (i : ℕ) :
    Fin m × ZMod 4 :=
  (fun d => edge (oppEnd d))^[i] (edge (p₀, k))

/-- The corner before an arrival. -/
def nearCorner (d : Fin m × ZMod 4) : Fin m × ZMod 4 :=
  (d.1, d.2 - 1)

/-- The ray from `k` does not return within `h` steps. -/
def IsClear (p₀ : Fin m) (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (k : ZMod 4) (h : ℕ) : Prop :=
  ∀ i ≤ h, (ray p₀ edge k i).1 ≠ p₀

/-- The rays from `j` and `j + 1` are joined by faces in each row up to `h`. -/
structure IsTrack (p₀ : Fin m) (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (j : ZMod 4) (h : ℕ) :
    Prop where
  /-- The first ray does not return. -/
  clear_left : IsClear p₀ edge j h
  /-- The second ray does not return. -/
  clear_right : IsClear p₀ edge (j + 1) h
  /-- In each row one face joins them. -/
  row : ∀ i ≤ h, faceNext edge (nearCorner (ray p₀ edge j i)) = ray p₀ edge (j + 1) i

/-- Going straight on twice changes nothing. -/
theorem oppEnd_oppEnd (d : Fin m × ZMod 4) : oppEnd (oppEnd d) = d := by
  refine Prod.ext rfl ?_
  have key : ∀ k : ZMod 4, k + 2 + 2 = k := by decide
  exact key d.2

/-- The next arrival. -/
theorem ray_succ (k : ZMod 4) (i : ℕ) :
    ray p₀ edge k (i + 1) = edge (oppEnd (ray p₀ edge k i)) :=
  iterate_succ_apply' _ _ _

/-- The arc behind an arrival. -/
theorem edge_ray_succ (h : IsLoopCode p₀ edge low P) (k : ZMod 4) (i : ℕ) :
    edge (ray p₀ edge k (i + 1)) = oppEnd (ray p₀ edge k i) := by
  rw [ray_succ, h.edge_edge]

/-- **A ray stays on its loop.** -/
theorem ray_loop (h : IsLoopCode p₀ edge low P) {k : ZMod 4} {H : ℕ}
    (hc : IsClear p₀ edge k H) {i : ℕ} (hi : i ≤ H) :
    ((ray p₀ edge k i).2 = 0 ∨ (ray p₀ edge k i).2 = 2) ∧
      low (ray p₀ edge k i).1 = Sum.inr (endLoop k) := by
  have key : ∀ i ≤ H, IsAlphaEnd p₀ (ray p₀ edge k i) ∧
      alphaLabel p₀ low (ray p₀ edge k i) = Sum.inr (endLoop k) := by
    intro i hi
    induction i with
    | zero =>
      refine ⟨h.isAlphaEnd_edge _ (Or.inl rfl), (h.alphaLabel_edge _ (Or.inl rfl)).trans ?_⟩
      simp [alphaLabel, endLoop]
    | succ i ih =>
      obtain ⟨ha, hl⟩ := ih (Nat.le_of_succ_le hi)
      have hne := hc i (Nat.le_of_succ_le hi)
      have ha' : IsAlphaEnd p₀ (oppEnd (ray p₀ edge k i)) := by
        have hk : ∀ j : ZMod 4, j = 0 ∨ j = 2 → j + 2 = 0 ∨ j + 2 = 2 := by decide
        exact Or.inr (hk _ (ha.resolve_left hne))
      have hl' : alphaLabel p₀ low (oppEnd (ray p₀ edge k i)) = Sum.inr (endLoop k) := by
        rw [← hl]
        simp [alphaLabel, oppEnd, hne]
      rw [ray_succ]
      exact ⟨h.isAlphaEnd_edge _ ha', (h.alphaLabel_edge _ ha').trans hl'⟩
  obtain ⟨ha, hl⟩ := key i hi
  refine ⟨ha.resolve_left (hc i hi), ?_⟩
  simpa [alphaLabel, hc i hi] using hl

/-- **Two rays arrive by one end only when they are one ray at one step.** -/
theorem ray_eq_ray (h : IsLoopCode p₀ edge low P) {k k' : ZMod 4} {H : ℕ}
    (hc : IsClear p₀ edge k H) (hc' : IsClear p₀ edge k' H) {i l : ℕ} (hi : i ≤ H) (hl : l ≤ H)
    (he : ray p₀ edge k i = ray p₀ edge k' l) : k = k' ∧ i = l := by
  induction i generalizing l with
  | zero =>
    cases l with
    | zero =>
      have := congrArg edge he
      simp only [ray, iterate_zero, id, h.edge_edge, Prod.mk.injEq, true_and] at this
      exact ⟨this, rfl⟩
    | succ l =>
      have := congrArg edge he
      rw [edge_ray_succ h] at this
      simp only [ray, iterate_zero, id, h.edge_edge] at this
      exact absurd (congrArg Prod.fst this).symm (hc' l (Nat.le_of_succ_le hl))
  | succ i ih =>
    cases l with
    | zero =>
      have := congrArg edge he
      rw [edge_ray_succ h] at this
      simp only [ray, iterate_zero, id, h.edge_edge] at this
      exact absurd (congrArg Prod.fst this) (hc i (Nat.le_of_succ_le hi))
    | succ l =>
      have := congrArg edge he
      rw [edge_ray_succ h, edge_ray_succ h] at this
      obtain ⟨hk, hil⟩ := ih (Nat.le_of_succ_le hi) (Nat.le_of_succ_le hl)
        (by rw [← oppEnd_oppEnd (ray p₀ edge k i), this, oppEnd_oppEnd])
      exact ⟨hk, by omega⟩

/-- A ray never meets itself backwards. -/
theorem ray_ne_oppEnd (h : IsLoopCode p₀ edge low P) {k : ZMod 4} :
    ∀ {i d : ℕ}, ray p₀ edge k (i + d) ≠ oppEnd (ray p₀ edge k i) := by
  intro i d
  induction d using Nat.strong_induction_on generalizing i with
  | _ d ih =>
    intro he
    match d, ih, he with
    | 0, _, he =>
      have key : ∀ j : ZMod 4, j ≠ j + 2 := by decide
      exact key _ (congrArg Prod.snd he)
    | 1, _, he =>
      rw [ray_succ] at he
      exact h.edge_ne _ he
    | d + 2, ih, he =>
      refine ih d (by omega) (i := i + 1) ?_
      have := congrArg edge he
      rw [show i + (d + 2) = (i + 1 + d) + 1 by omega, edge_ray_succ h,
        ← ray_succ (p₀ := p₀) (edge := edge) k i] at this
      rw [← this, oppEnd_oppEnd]

/-- Two arrivals on α-curves at one crossing are equal or opposite. -/
theorem eq_or_eq_oppEnd {d e : Fin m × ZMod 4} (hd : d.2 = 0 ∨ d.2 = 2) (he : e.2 = 0 ∨ e.2 = 2)
    (hfst : d.1 = e.1) : d = e ∨ d = oppEnd e := by
  obtain ⟨p, j⟩ := d
  obtain ⟨q, k⟩ := e
  obtain rfl : p = q := hfst
  have key : ∀ j k : ZMod 4, (j = 0 ∨ j = 2) → (k = 0 ∨ k = 2) → j = k ∨ j = k + 2 := by decide
  exact (key j k hd he).imp (fun h => by rw [h]) fun h => Prod.ext rfl h

/-- **A ray meets a crossing once.** -/
theorem ray_crossing_injective (h : IsLoopCode p₀ edge low P) {k : ZMod 4} {H : ℕ}
    (hc : IsClear p₀ edge k H) {i l : ℕ} (hi : i ≤ H) (hl : l ≤ H)
    (he : (ray p₀ edge k i).1 = (ray p₀ edge k l).1) : i = l := by
  rcases eq_or_eq_oppEnd (ray_loop h hc hi).1 (ray_loop h hc hl).1 he with h' | h'
  · exact (ray_eq_ray h hc hc hi hl h').2
  · rcases Nat.le_total i l with hle | hle
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      refine absurd ?_ (ray_ne_oppEnd h (k := k) (i := i) (d := d))
      rw [h', oppEnd_oppEnd]
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      exact absurd h' (ray_ne_oppEnd h (k := k) (i := l) (d := d))

namespace IsTrack

variable {j : ZMod 4} {H : ℕ}

/-- The corner that closes the next square of a track. -/
theorem faceNext_back (h : IsLoopCode p₀ edge low P) (ht : IsTrack p₀ edge j H) {i : ℕ}
    (hi : i ≤ H) :
    faceNext edge ((ray p₀ edge (j + 1) i).1, (ray p₀ edge (j + 1) i).2 + 1) =
      oppEnd (ray p₀ edge j i) := by
  have he := ht.row i hi
  generalize ray p₀ edge (j + 1) i = d at he ⊢
  obtain ⟨q, s⟩ := d
  have hb : edge (nearCorner (ray p₀ edge j i)) = (q, s + 1) := edge_eq_of_faceNext_eq he
  have hb' : edge (q, s + 1) = nearCorner (ray p₀ edge j i) := by rw [← hb, h.edge_edge]
  rw [faceNext, hb']
  refine Prod.ext rfl ?_
  have key : ∀ k : ZMod 4, k - 1 - 1 = k + 2 := by decide
  exact key _

/-- **Two tracks side by side keep their outer rays apart.** -/
theorem fst_ne (h : IsLoopCode p₀ edge low P) (ht : IsTrack p₀ edge j H)
    (ht' : IsTrack p₀ edge (j + 1) H) {i l : ℕ} (hi : i ≤ H) (hl : l ≤ H) :
    (ray p₀ edge j i).1 ≠ (ray p₀ edge (j + 1 + 1) l).1 := fun he => by
  rcases eq_or_eq_oppEnd (ray_loop h ht'.clear_right hl).1 (ray_loop h ht.clear_left hi).1 he.symm
    with h' | h'
  · have key : ∀ j : ZMod 4, j + 1 + 1 ≠ j := by decide
    exact key j (ray_eq_ray h ht'.clear_right ht.clear_left hl hi h').1
  · rw [← ht'.row l hl, ← ht.faceNext_back h hi] at h'
    have hb := faceNext_injective h.edge_edge h'
    obtain rfl := ray_crossing_injective h ht.clear_right hl hi (Prod.ext_iff.1 hb).1
    have key : ∀ s : ZMod 4, s - 1 ≠ s + 1 := by decide
    exact key _ (Prod.ext_iff.1 hb).2

end IsTrack

end BorderedFloer.CodeGluing
