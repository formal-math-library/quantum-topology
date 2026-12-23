import Canon.Lemmas.Braid.PlatWalk
import Canon.Lemmas.Braid.ClosureDiagram.Triangle

/-!
# The plat closure and the braid relation

The words `u ++ σᵢ σᵢ₊₁ σᵢ ++ v` and `u ++ σᵢ₊₁ σᵢ σᵢ₊₁ ++ v`, with the three letters of one sign,
have plat closures that differ by a third Reidemeister move, whatever the words `u` and `v`.

The two words have the same length and the same letters outside the three levels of the relation,
so that their pictures have the same half-edges, and a strand is followed in the same way in
both as long as it stays outside the slab of the three letters at the three positions that they
cross (`Braid.PlatModel.Reach.transfer`). A strand enters the slab at one of six half-edges, and
there it meets an end of a crossing after at most one more step in either picture.

## Main statements

* `Braid.PlatModel.BraidSlab.reach_flip`: the walk of the first word from the other side of an
  end of a crossing is matched by a walk of the second word.
* `Braid.PlatModel.platClosure_flipsTriangle`: the plat closures of the two words differ by the
  flip of the triangle of the three crossings.
* `Braid.platClosure_isOmega3_braid`: for three generators, they differ by a third Reidemeister
  move.
-/

namespace Braid.PlatModel

variable {n : ℕ}

/-- The half-edges inside the slab of the three letters, at the three positions that the letters
cross. The three letters are at the levels `m`, `m + 1`, `m + 2` and cross the positions `i`,
`i + 1`, `i + 2`. -/
def braidInner (m i : ℕ) : ℕ × ℕ × Bool → Prop
  | (l, p, s) => (i ≤ p ∧ p ≤ i + 2) ∧
      ((l = m ∧ s = true) ∨ l = m + 1 ∨ l = m + 2 ∨ (l = m + 3 ∧ s = false))

/-- The half-edge of the second word that corresponds to an end of a crossing of the first word:
the ends of the three crossings of the slab are moved, every other half-edge is kept. -/
def braidRho (m i : ℕ) : ℕ × ℕ × Bool → ℕ × ℕ × Bool
  | (l, p, true) =>
    if l = m ∧ p = i then (m + 1, i, true)
    else if l = m + 1 ∧ p = i + 2 then (m, i + 2, true)
    else if l = m + 1 ∧ p = i + 1 then (m + 2, i + 1, true)
    else if l = m + 2 ∧ p = i + 1 then (m + 1, i + 1, true)
    else if l = m + 2 ∧ p = i then (m + 2, i + 2, true)
    else (l, p, true)
  | (l, p, false) =>
    if l = m + 1 ∧ p = i + 1 then (m + 2, i + 1, false)
    else if l = m + 1 ∧ p = i then (m + 1, i + 2, false)
    else if l = m + 2 ∧ p = i + 2 then (m + 3, i + 2, false)
    else if l = m + 2 ∧ p = i + 1 then (m + 1, i + 1, false)
    else if l = m + 3 ∧ p = i then (m + 2, i, false)
    else (l, p, false)

/-- Two words of the same length with the same letters outside the levels `m`, `m + 1`, `m + 2`,
where the first has the letters `i`, `j`, `i` and the second the letters `j`, `i`, `j`, of one
sign `t`, for neighbouring generators `i` and `j = i + 1`. -/
structure BraidSlab (w₁ w₂ : List (Fin (2 * n - 1) × Bool)) (m : ℕ) (i j : Fin (2 * n - 1))
    (t : Bool) : Prop where
  len : w₁.length = w₂.length
  succ : j.val = i.val + 1
  g10 : w₁[m]? = some (i, t)
  g11 : w₁[m + 1]? = some (j, t)
  g12 : w₁[m + 2]? = some (i, t)
  g20 : w₂[m]? = some (j, t)
  g21 : w₂[m + 1]? = some (i, t)
  g22 : w₂[m + 2]? = some (j, t)
  off : ∀ l, ¬ (m ≤ l ∧ l ≤ m + 2) → w₂[l]? = w₁[l]?

variable {w₁ w₂ : List (Fin (2 * n - 1) × Bool)} {m : ℕ} {i j : Fin (2 * n - 1)} {t : Bool}

namespace BraidSlab

/-- If `BraidSlab w₁ w₂ m i j t` holds, then `m + 2 < w₁.length`: the word `w₁` has letters at the
levels `m`, `m + 1`, `m + 2`. -/
theorem lt (h : BraidSlab w₁ w₂ m i j t) : m + 2 < w₁.length := by
  by_contra hlt
  have := h.g12
  rw [List.getElem?_eq_none (by omega)] at this
  cases this

/-- If `BraidSlab w₁ w₂ m i j t` holds, the letter of `w₁` at the level `m` crosses the position `p`
exactly if `p` is `i` or `i + 1`. -/
theorem a0 (h : BraidSlab w₁ w₂ m i j t) (p : ℕ) :
    platTouches w₁ m p = (p == i.val || p == i.val + 1) := by
  simp only [platTouches, h.g10]

/-- If `BraidSlab w₁ w₂ m i j t` holds, the letter of `w₁` at the level `m + 1` crosses the position
`p` exactly if `p` is `i + 1` or `i + 2`. -/
theorem a1 (h : BraidSlab w₁ w₂ m i j t) (p : ℕ) :
    platTouches w₁ (m + 1) p = (p == i.val + 1 || p == i.val + 2) := by
  simp only [platTouches, h.g11, h.succ]

/-- If `BraidSlab w₁ w₂ m i j t` holds, the letter of `w₁` at the level `m + 2` crosses the position
`p` exactly if `p` is `i` or `i + 1`. -/
theorem a2 (h : BraidSlab w₁ w₂ m i j t) (p : ℕ) :
    platTouches w₁ (m + 2) p = (p == i.val || p == i.val + 1) := by
  simp only [platTouches, h.g12]

/-- If `BraidSlab w₁ w₂ m i j t` holds, the letter of `w₂` at the level `m` crosses the position `p`
exactly if `p` is `i + 1` or `i + 2`. -/
theorem b0 (h : BraidSlab w₁ w₂ m i j t) (p : ℕ) :
    platTouches w₂ m p = (p == i.val + 1 || p == i.val + 2) := by
  simp only [platTouches, h.g20, h.succ]

/-- If `BraidSlab w₁ w₂ m i j t` holds, the letter of `w₂` at the level `m + 1` crosses the position
`p` exactly if `p` is `i` or `i + 1`. -/
theorem b1 (h : BraidSlab w₁ w₂ m i j t) (p : ℕ) :
    platTouches w₂ (m + 1) p = (p == i.val || p == i.val + 1) := by
  simp only [platTouches, h.g21]

/-- If `BraidSlab w₁ w₂ m i j t` holds, the letter of `w₂` at the level `m + 2` crosses the position
`p` exactly if `p` is `i + 1` or `i + 2`. -/
theorem b2 (h : BraidSlab w₁ w₂ m i j t) (p : ℕ) :
    platTouches w₂ (m + 2) p = (p == i.val + 1 || p == i.val + 2) := by
  simp only [platTouches, h.g22, h.succ]

/-- If `BraidSlab w₁ w₂ m i j t` holds, then at every level other than `m`, `m + 1`, `m + 2` the
letters of `w₁` and `w₂` cross the same positions. -/
theorem touches_off (h : BraidSlab w₁ w₂ m i j t) (l p : ℕ) (hl : ¬ (m ≤ l ∧ l ≤ m + 2)) :
    platTouches w₂ l p = platTouches w₁ l p := by
  simp only [platTouches, h.off l hl]

/-- Outside the slab the two words have the same ends of crossings. -/
theorem isDart_eq (h : BraidSlab w₁ w₂ m i j t) {x : ℕ × ℕ × Bool}
    (hx : ¬ braidInner m i.val x) : platIsDart w₂ x = platIsDart w₁ x := by
  obtain ⟨l, p, s⟩ := x
  have key : ∀ l', (m ≤ l' ∧ l' ≤ m + 2) → ¬ (i.val ≤ p ∧ p ≤ i.val + 2) →
      platTouches w₂ l' p = platTouches w₁ l' p := by
    intro l' hl' hp
    have e : l' = m ∨ l' = m + 1 ∨ l' = m + 2 := by omega
    have h1 : (p == i.val) = false := by simp; omega
    have h2 : (p == i.val + 1) = false := by simp; omega
    have h3 : (p == i.val + 2) = false := by simp; omega
    rcases e with rfl | rfl | rfl
    · rw [h.a0, h.b0, h1, h2, h3]
    · rw [h.a1, h.b1, h1, h2, h3]
    · rw [h.a2, h.b2, h1, h2, h3]
  cases s
  · rw [platIsDart_false, platIsDart_false]
    by_cases hl : l = 0
    · subst hl
      rfl
    · by_cases hs : m ≤ l - 1 ∧ l - 1 ≤ m + 2
      · rw [key (l - 1) hs fun hp => hx ⟨hp, by simp; omega⟩]
      · rw [h.touches_off _ _ hs]
  · rw [platIsDart_true, platIsDart_true]
    by_cases hs : m ≤ l ∧ l ≤ m + 2
    · rw [key l hs fun hp => hx ⟨hp, by simp; omega⟩]
    · rw [h.touches_off _ _ hs]

end BraidSlab

/-- A half-edge outside the slab is kept. -/
theorem braidRho_of_not_inner {m i : ℕ} {x : ℕ × ℕ × Bool} (hx : ¬ braidInner m i x) :
    braidRho m i x = x := by
  obtain ⟨l, p, s⟩ := x
  cases s
  · simp only [braidRho]
    split_ifs with h1 h2 h3 h4 h5 <;>
    first
    | rfl
    | exact absurd (show braidInner m i (l, p, false) from ⟨by omega, by simp; omega⟩) hx
  · simp only [braidRho]
    split_ifs with h1 h2 h3 h4 h5 <;>
    first
    | rfl
    | exact absurd (show braidInner m i (l, p, true) from ⟨by omega, by simp; omega⟩) hx

namespace BraidSlab

/-- A walk of the first word enters the slab from above, at line `m`, or from below, at line
`m + 3`. -/
theorem entry (h : BraidSlab w₁ w₂ m i j t) {x : ℕ × ℕ × Bool} (hx : ¬ braidInner m i.val x)
    (hS : braidInner m i.val (platStep w₁ x)) :
    ∃ p, (i.val ≤ p ∧ p ≤ i.val + 2) ∧
      (platStep w₁ x = (m, p, true) ∨ platStep w₁ x = (m + 3, p, false)) := by
  obtain ⟨l, p, s⟩ := x
  have hlt := h.lt
  cases s
  · rw [platStep_false] at hS ⊢
    split_ifs at hS ⊢ with hl
    · obtain ⟨hp, hl'⟩ := hS
      refine ⟨p, hp, Or.inr ?_⟩
      have e : l - 1 = m + 3 := by
        by_contra hne
        exact hx ⟨hp, by simp at hl' ⊢; omega⟩
      rw [e]
    · obtain ⟨hp, hl'⟩ := hS
      refine ⟨platMate p, hp, Or.inl ?_⟩
      have e : l = m := by simp at hl'; omega
      rw [e]
  · rw [platStep_true] at hS ⊢
    split_ifs at hS ⊢ with hl
    · obtain ⟨hp, hl'⟩ := hS
      refine ⟨p, hp, Or.inl ?_⟩
      have e : l + 1 = m := by
        by_contra hne
        exact hx ⟨hp, by simp at hl' ⊢; omega⟩
      rw [e]
    · obtain ⟨hp, hl'⟩ := hS
      refine ⟨platMate p, hp, Or.inr ?_⟩
      have e : l = m + 3 := by simp at hl'; omega
      rw [e]

/-- Following a strand of the first word from an upper entry of the slab, and the same strand of
the second word. -/
theorem reach_top (h : BraidSlab w₁ w₂ m i j t) {p : ℕ} (hp : i.val ≤ p ∧ p ≤ i.val + 2)
    {y : ℕ × ℕ × Bool} (hr : Reach w₁ (m, p, true) y) :
    Reach w₂ (m, p, true) (braidRho m i.val y) := by
  have hlt := h.lt
  have hlt₂ : m + 2 < w₂.length := h.len ▸ hlt
  have e : p = i.val ∨ p = i.val + 1 ∨ p = i.val + 2 := by omega
  rcases e with rfl | rfl | rfl
  · have hy : y = (m, i.val, true) :=
      hr.unique (Reach.refl (by rw [platIsDart_true, h.a0]; simp))
    subst hy
    have e : braidRho m i.val (m, i.val, true) = (m + 1, i.val, true) := by simp [braidRho]
    rw [e]
    refine Reach.step (by rw [platIsDart_true, h.b0]; simp) ?_
    rw [platStep_of_lt w₂ (by omega)]
    exact Reach.refl (by rw [platIsDart_true, h.b1]; simp)
  · have hy : y = (m, i.val + 1, true) :=
      hr.unique (Reach.refl (by rw [platIsDart_true, h.a0]; simp))
    subst hy
    have e : braidRho m i.val (m, i.val + 1, true) = (m, i.val + 1, true) := by
      simp [braidRho]
    rw [e]
    exact Reach.refl (by rw [platIsDart_true, h.b0]; simp)
  · have hy : y = (m + 1, i.val + 2, true) :=
      hr.unique (Reach.step (by rw [platIsDart_true, h.a0]; simp)
        (by
          rw [platStep_of_lt w₁ (by omega)]
          exact Reach.refl (by rw [platIsDart_true, h.a1]; simp)))
    subst hy
    have e : braidRho m i.val (m + 1, i.val + 2, true) = (m, i.val + 2, true) := by
      simp [braidRho]
    rw [e]
    exact Reach.refl (by rw [platIsDart_true, h.b0]; simp)

/-- Following a strand of the first word from a lower entry of the slab, and the same strand of
the second word. -/
theorem reach_bottom (h : BraidSlab w₁ w₂ m i j t) {p : ℕ} (hp : i.val ≤ p ∧ p ≤ i.val + 2)
    {y : ℕ × ℕ × Bool} (hr : Reach w₁ (m + 3, p, false) y) :
    Reach w₂ (m + 3, p, false) (braidRho m i.val y) := by
  have d3 : ∀ (w : List (Fin (2 * n - 1) × Bool)) (q : ℕ),
      platIsDart w (m + 3, q, false) = platTouches w (m + 2) q :=
    fun w q => platIsDart_succ_false w (m + 2) q
  have d2 : ∀ (w : List (Fin (2 * n - 1) × Bool)) (q : ℕ),
      platIsDart w (m + 2, q, false) = platTouches w (m + 1) q :=
    fun w q => platIsDart_succ_false w (m + 1) q
  have s3 : ∀ (w : List (Fin (2 * n - 1) × Bool)) (q : ℕ),
      platStep w (m + 3, q, false) = (m + 2, q, false) :=
    fun w q => platStep_succ_false w (m + 2) q
  have e : p = i.val ∨ p = i.val + 1 ∨ p = i.val + 2 := by omega
  rcases e with rfl | rfl | rfl
  · have hy : y = (m + 3, i.val, false) :=
      hr.unique (Reach.refl (by rw [d3, h.a2]; simp))
    subst hy
    have e : braidRho m i.val (m + 3, i.val, false) = (m + 2, i.val, false) := by
      simp [braidRho]
    rw [e]
    refine Reach.step (by rw [d3, h.b2]; simp) ?_
    rw [s3]
    exact Reach.refl (by rw [d2, h.b1]; simp)
  · have hy : y = (m + 3, i.val + 1, false) :=
      hr.unique (Reach.refl (by rw [d3, h.a2]; simp))
    subst hy
    have e : braidRho m i.val (m + 3, i.val + 1, false) = (m + 3, i.val + 1, false) := by
      simp [braidRho]
    rw [e]
    exact Reach.refl (by rw [d3, h.b2]; simp)
  · have hy : y = (m + 2, i.val + 2, false) :=
      hr.unique (Reach.step (by rw [d3, h.a2]; simp)
        (by
          rw [s3]
          exact Reach.refl (by rw [d2, h.a1]; simp)))
    subst hy
    have e : braidRho m i.val (m + 2, i.val + 2, false) = (m + 3, i.val + 2, false) := by
      simp [braidRho]
    rw [e]
    exact Reach.refl (by rw [d3, h.b2]; simp)

/-- A walk of the first word that starts outside the slab is matched by the walk of the second
word from the same half-edge: it stops at the corresponding end of a crossing. -/
theorem reach_of_not_inner (h : BraidSlab w₁ w₂ m i j t) {x y : ℕ × ℕ × Bool}
    (hx : ¬ braidInner m i.val x) (hr : Reach w₁ x y) : Reach w₂ x (braidRho m i.val y) := by
  obtain ⟨y', h1, h2⟩ := hr.transfer h.len (braidInner m i.val)
    (fun y y' => y' = braidRho m i.val y) (fun x hx => h.isDart_eq hx)
    (fun y hy _ => (braidRho_of_not_inner hy).symm)
    (fun x₀ y hx₀ _ hS hr' => by
      obtain ⟨p, hp, e | e⟩ := h.entry hx₀ hS
      · rw [e] at hr' ⊢
        exact ⟨_, h.reach_top hp hr', rfl⟩
      · rw [e] at hr' ⊢
        exact ⟨_, h.reach_bottom hp hr', rfl⟩) hx
  rw [h2] at h1
  exact h1

/-- The walk of the first word from the other side of an end of a crossing is matched by the
walk of the second word from the other side of the corresponding end of a crossing. -/
theorem reach_flip (h : BraidSlab w₁ w₂ m i j t) {x y : ℕ × ℕ × Bool}
    (hx : platIsDart w₁ x = true) (hr : Reach w₁ (platFlip x) y) :
    Reach w₂ (platFlip (braidRho m i.val x)) (braidRho m i.val y) := by
  have hlt := h.lt
  have hlt₂ : m + 2 < w₂.length := h.len ▸ hlt
  have d1 : ∀ (w : List (Fin (2 * n - 1) × Bool)) (q : ℕ),
      platIsDart w (m + 1, q, false) = platTouches w m q :=
    fun w q => platIsDart_succ_false w m q
  have d2 : ∀ (w : List (Fin (2 * n - 1) × Bool)) (q : ℕ),
      platIsDart w (m + 2, q, false) = platTouches w (m + 1) q :=
    fun w q => platIsDart_succ_false w (m + 1) q
  have d3 : ∀ (w : List (Fin (2 * n - 1) × Bool)) (q : ℕ),
      platIsDart w (m + 3, q, false) = platTouches w (m + 2) q :=
    fun w q => platIsDart_succ_false w (m + 2) q
  have s1 : ∀ (w : List (Fin (2 * n - 1) × Bool)) (q : ℕ),
      platStep w (m + 1, q, false) = (m, q, false) :=
    fun w q => platStep_succ_false w m q
  have s2 : ∀ (w : List (Fin (2 * n - 1) × Bool)) (q : ℕ),
      platStep w (m + 2, q, false) = (m + 1, q, false) :=
    fun w q => platStep_succ_false w (m + 1) q
  obtain ⟨l, p, s⟩ := x
  by_cases hin : braidInner m i.val (l, p, s)
  · obtain ⟨hp, hl⟩ := hin
    have e : p = i.val ∨ p = i.val + 1 ∨ p = i.val + 2 := by omega
    cases s
    · have hl' : l = m + 1 ∨ l = m + 2 ∨ l = m + 3 := by simpa using hl
      change Reach w₁ (l, p, true) y at hr
      rcases hl' with rfl | rfl | rfl <;> rcases e with rfl | rfl | rfl
      · have hy : y = (m + 2, i.val, true) :=
          hr.unique (Reach.step (by rw [platIsDart_true, h.a1]; simp)
            (by
              rw [platStep_of_lt w₁ (by omega)]
              exact Reach.refl (by rw [platIsDart_true, h.a2]; simp)))
        subst hy
        have e1 : platFlip (braidRho m i.val (m + 1, i.val, false)) = (m + 1, i.val + 2, true) := by
          simp [braidRho, platFlip]
        have e2 : braidRho m i.val (m + 2, i.val, true) = (m + 2, i.val + 2, true) := by
          simp [braidRho]
        rw [e1, e2]
        refine Reach.step (by rw [platIsDart_true, h.b1]; simp) ?_
        rw [platStep_of_lt w₂ (by omega)]
        exact Reach.refl (by rw [platIsDart_true, h.b2]; simp)
      · have hy : y = (m + 1, i.val + 1, true) :=
          hr.unique (Reach.refl (by rw [platIsDart_true, h.a1]; simp))
        subst hy
        have e1 : platFlip (braidRho m i.val (m + 1, i.val + 1, false)) =
            (m + 2, i.val + 1, true) := by
          simp [braidRho, platFlip]
        have e2 : braidRho m i.val (m + 1, i.val + 1, true) = (m + 2, i.val + 1, true) := by
          simp [braidRho]
        rw [e1, e2]
        exact Reach.refl (by rw [platIsDart_true, h.b2]; simp)
      · rw [d1, h.a0] at hx
        simp at hx
      · rw [d2, h.a1] at hx
        simp at hx
      · have hy : y = (m + 2, i.val + 1, true) :=
          hr.unique (Reach.refl (by rw [platIsDart_true, h.a2]; simp))
        subst hy
        have e1 : platFlip (braidRho m i.val (m + 2, i.val + 1, false)) =
            (m + 1, i.val + 1, true) := by
          simp [braidRho, platFlip]
        have e2 : braidRho m i.val (m + 2, i.val + 1, true) = (m + 1, i.val + 1, true) := by
          simp [braidRho]
        rw [e1, e2]
        exact Reach.refl (by rw [platIsDart_true, h.b1]; simp)
      · have hr' : Reach w₁ (m + 3, i.val + 2, true) y := by
          have := hr.of_step (by rw [platIsDart_true, h.a2]; simp)
          rwa [platStep_of_lt w₁ (by omega)] at this
        have e1 : platFlip (braidRho m i.val (m + 2, i.val + 2, false)) =
            (m + 3, i.val + 2, true) := by
          simp [braidRho, platFlip]
        rw [e1]
        exact h.reach_of_not_inner (by simp [braidInner]) hr'
      · have e1 : platFlip (braidRho m i.val (m + 3, i.val, false)) = (m + 2, i.val, true) := by
          simp [braidRho, platFlip]
        rw [e1]
        refine Reach.step (by rw [platIsDart_true, h.b2]; simp) ?_
        rw [platStep_of_lt w₂ (by omega)]
        exact h.reach_of_not_inner (by simp [braidInner]; omega) hr
      · have e1 : platFlip (braidRho m i.val (m + 3, i.val + 1, false)) =
            (m + 3, i.val + 1, true) := by
          simp [braidRho, platFlip]
        rw [e1]
        exact h.reach_of_not_inner (by simp [braidInner]) hr
      · rw [d3, h.a2] at hx
        simp at hx
    · have hl' : m = l ∨ l = m + 1 ∨ l = m + 2 := by
        simp at hl
        omega
      change Reach w₁ (l, p, false) y at hr
      rcases hl' with rfl | rfl | rfl <;> rcases e with rfl | rfl | rfl
      · have e1 : platFlip (braidRho m i.val (m, i.val, true)) = (m + 1, i.val, false) := by
          simp [braidRho, platFlip]
        rw [e1]
        refine Reach.step (by rw [d1, h.b0]; simp) ?_
        rw [s1]
        exact h.reach_of_not_inner (by simp [braidInner]) hr
      · have e1 : platFlip (braidRho m i.val (m, i.val + 1, true)) = (m, i.val + 1, false) := by
          simp [braidRho, platFlip]
        rw [e1]
        exact h.reach_of_not_inner (by simp [braidInner]) hr
      · rw [platIsDart_true, h.a0] at hx
        simp at hx
      · rw [platIsDart_true, h.a1] at hx
        simp at hx
      · have hy : y = (m + 1, i.val + 1, false) :=
          hr.unique (Reach.refl (by rw [d1, h.a0]; simp))
        subst hy
        have e1 : platFlip (braidRho m i.val (m + 1, i.val + 1, true)) =
            (m + 2, i.val + 1, false) := by
          simp [braidRho, platFlip]
        have e2 : braidRho m i.val (m + 1, i.val + 1, false) = (m + 2, i.val + 1, false) := by
          simp [braidRho]
        rw [e1, e2]
        exact Reach.refl (by rw [d2, h.b1]; simp)
      · have hr' : Reach w₁ (m, i.val + 2, false) y := by
          have := hr.of_step (by rw [d1, h.a0]; simp)
          rwa [s1] at this
        have e1 : platFlip (braidRho m i.val (m + 1, i.val + 2, true)) = (m, i.val + 2, false) := by
          simp [braidRho, platFlip]
        rw [e1]
        exact h.reach_of_not_inner (by simp [braidInner]) hr'
      · have hy : y = (m + 1, i.val, false) :=
          hr.unique (Reach.step (by rw [d2, h.a1]; simp)
            (by
              rw [s2]
              exact Reach.refl (by rw [d1, h.a0]; simp)))
        subst hy
        have e1 : platFlip (braidRho m i.val (m + 2, i.val, true)) = (m + 2, i.val + 2, false) := by
          simp [braidRho, platFlip]
        have e2 : braidRho m i.val (m + 1, i.val, false) = (m + 1, i.val + 2, false) := by
          simp [braidRho]
        rw [e1, e2]
        refine Reach.step (by rw [d2, h.b1]; simp) ?_
        rw [s2]
        exact Reach.refl (by rw [d1, h.b0]; simp)
      · have hy : y = (m + 2, i.val + 1, false) :=
          hr.unique (Reach.refl (by rw [d2, h.a1]; simp))
        subst hy
        have e1 : platFlip (braidRho m i.val (m + 2, i.val + 1, true)) =
            (m + 1, i.val + 1, false) := by
          simp [braidRho, platFlip]
        have e2 : braidRho m i.val (m + 2, i.val + 1, false) = (m + 1, i.val + 1, false) := by
          simp [braidRho]
        rw [e1, e2]
        exact Reach.refl (by rw [d1, h.b0]; simp)
      · rw [platIsDart_true, h.a2] at hx
        simp at hx
  · rw [braidRho_of_not_inner hin]
    by_cases hin' : braidInner m i.val (platFlip (l, p, s))
    · cases s
      · change braidInner m i.val (l, p, true) at hin'
        change Reach w₁ (l, p, true) y at hr
        change Reach w₂ (l, p, true) _
        obtain ⟨hp, hl⟩ := hin'
        have e : l = m := by
          by_contra hne
          exact hin ⟨hp, by simp at hl ⊢; omega⟩
        rw [e] at hr ⊢
        exact h.reach_top hp hr
      · change braidInner m i.val (l, p, false) at hin'
        change Reach w₁ (l, p, false) y at hr
        change Reach w₂ (l, p, false) _
        obtain ⟨hp, hl⟩ := hin'
        have e : l = m + 3 := by
          by_contra hne
          exact hin ⟨hp, by simp at hl ⊢; omega⟩
        rw [e] at hr ⊢
        exact h.reach_bottom hp hr
    · exact h.reach_of_not_inner hin' hr

end BraidSlab

/-! ### The ends of the crossings -/

/-- The half-edge that is the end `k` of a crossing at the level `l` whose letter crosses the
positions `x` and `x + 1`. -/
def dartAt (l x : ℕ) (k : ZMod 4) : ℕ × ℕ × Bool :=
  match k.val with
  | 0 => (l + 1, x + 1, false)
  | 1 => (l, x + 1, true)
  | 2 => (l, x, true)
  | _ => (l + 1, x, false)

/-- The letter at a level of a word, from the entry of the list. -/
theorem get_eq_of_getElem? {w : List (Fin (2 * n - 1) × Bool)} {c : Fin w.length}
    {x : Fin (2 * n - 1) × Bool} (h : w[c.val]? = some x) : w.get c = x := by
  rw [List.getElem?_eq_getElem c.isLt] at h
  exact Option.some.inj h

/-- The twelve ends of the crossings at the levels `m`, `m + 1`, `m + 2` of a word, as darts of
its plat closure. -/
def slabDart (w : List (Fin (2 * n - 1) × Bool)) (m : ℕ) (hlt : m + 2 < w.length)
    (q : Fin 3 × ZMod 4) : (platClosure n w).Dart :=
  (⟨m + q.1.val, show m + q.1.val < w.length by have := q.1.isLt; omega⟩, q.2)

/-- The twelve ends of the crossings at the levels `m`, `m + 1`, `m + 2` of a word are distinct
darts of its plat closure: the map `slabDart w m hlt` is injective. -/
theorem slabDart_injective (w : List (Fin (2 * n - 1) × Bool)) (m : ℕ) (hlt : m + 2 < w.length) :
    Function.Injective (slabDart w m hlt) := by
  rintro ⟨a, k⟩ ⟨a', k'⟩ h
  have h1 : m + a.val = m + a'.val :=
    congrArg (fun d : (platClosure n w).Dart => d.1.val) h
  have h2 : k = k' := congrArg Prod.snd h
  exact Prod.ext (Fin.ext (show a.val = a'.val by omega)) h2

/-- An end of a crossing at one of the levels `m`, `m + 1`, `m + 2` is one of the twelve. -/
theorem exists_slabDart (w : List (Fin (2 * n - 1) × Bool)) (m : ℕ) (hlt : m + 2 < w.length)
    (d : (platClosure n w).Dart) (hd : m ≤ d.1.val ∧ d.1.val ≤ m + 2) :
    ∃ q, d = slabDart w m hlt q :=
  ⟨(⟨d.1.val - m, by omega⟩, d.2),
    Prod.ext (Fin.ext (show d.1.val = m + (d.1.val - m) by omega)) rfl⟩

/-- The matching of the crossings of two words of the same length: the crossings at the levels
`m` and `m + 2` are exchanged, every other crossing keeps its level. -/
def braidSwap (hlen : w₁.length = w₂.length) (hlt : m + 2 < w₁.length) :
    Fin w₁.length ≃ Fin w₂.length where
  toFun c := ⟨if c.val = m then m + 2 else if c.val = m + 2 then m else c.val, by
    have := c.isLt
    split_ifs <;> omega⟩
  invFun c := ⟨if c.val = m then m + 2 else if c.val = m + 2 then m else c.val, by
    have := c.isLt
    split_ifs <;> omega⟩
  left_inv c := by
    apply Fin.ext
    simp only
    split_ifs <;> omega
  right_inv c := by
    apply Fin.ext
    simp only
    split_ifs <;> omega

/-- The matching `braidSwap hlen hlt` sends the level `m` to `m + 2`, the level `m + 2` to `m`, and
every other level to itself. -/
theorem braidSwap_val (hlen : w₁.length = w₂.length) (hlt : m + 2 < w₁.length)
    (c : Fin w₁.length) :
    (braidSwap hlen hlt c).val = if c.val = m then m + 2 else if c.val = m + 2 then m else c.val :=
  rfl

/-- The exchange of passages at the triangle of the three crossings of the slab, on the twelve
ends of these crossings. -/
theorem trianglePerm_slabDart (w : List (Fin (2 * n - 1) × Bool)) (m : ℕ)
    (hlt : m + 2 < w.length) (q : Fin 3 × ZMod 4) :
    (platClosure n w).trianglePerm (slabDart w m hlt (2, 1)) (slabDart w m hlt (0, 3))
        (slabDart w m hlt (1, 2)) (slabDart w m hlt q) =
      slabDart w m hlt (Triangle.modelPerm q) := by
  have e : (platClosure n w).trianglePerm (slabDart w m hlt (2, 1)) (slabDart w m hlt (0, 3))
      (slabDart w m hlt (1, 2)) =
      Equiv.swap (slabDart w m hlt (2, 2)) (slabDart w m hlt (0, 1)) *
        Equiv.swap (slabDart w m hlt (2, 0)) (slabDart w m hlt (0, 3)) *
        Equiv.swap (slabDart w m hlt (0, 0)) (slabDart w m hlt (1, 0)) *
        Equiv.swap (slabDart w m hlt (0, 2)) (slabDart w m hlt (1, 2)) *
        Equiv.swap (slabDart w m hlt (1, 3)) (slabDart w m hlt (2, 3)) *
        Equiv.swap (slabDart w m hlt (1, 1)) (slabDart w m hlt (2, 1)) :=
    Diagram.PD.trianglePerm_mk (platClosure n w) (slabDart w m hlt (0, 0)).1
      (slabDart w m hlt (1, 0)).1 (slabDart w m hlt (2, 0)).1
  rw [e]
  simp only [Triangle.modelPerm, Equiv.Perm.mul_apply, (slabDart_injective w m hlt).swap_apply]

/-- The exchange of passages at the triangle of the three crossings of the slab keeps the ends
of the other crossings. -/
theorem trianglePerm_of_not_slab (w : List (Fin (2 * n - 1) × Bool)) (m : ℕ)
    (hlt : m + 2 < w.length) (d : (platClosure n w).Dart)
    (hd : ¬ (m ≤ d.1.val ∧ d.1.val ≤ m + 2)) :
    (platClosure n w).trianglePerm (slabDart w m hlt (2, 1)) (slabDart w m hlt (0, 3))
        (slabDart w m hlt (1, 2)) d = d := by
  have e : (platClosure n w).trianglePerm (slabDart w m hlt (2, 1)) (slabDart w m hlt (0, 3))
      (slabDart w m hlt (1, 2)) =
      Equiv.swap (slabDart w m hlt (2, 2)) (slabDart w m hlt (0, 1)) *
        Equiv.swap (slabDart w m hlt (2, 0)) (slabDart w m hlt (0, 3)) *
        Equiv.swap (slabDart w m hlt (0, 0)) (slabDart w m hlt (1, 0)) *
        Equiv.swap (slabDart w m hlt (0, 2)) (slabDart w m hlt (1, 2)) *
        Equiv.swap (slabDart w m hlt (1, 3)) (slabDart w m hlt (2, 3)) *
        Equiv.swap (slabDart w m hlt (1, 1)) (slabDart w m hlt (2, 1)) :=
    Diagram.PD.trianglePerm_mk (platClosure n w) (slabDart w m hlt (0, 0)).1
      (slabDart w m hlt (1, 0)).1 (slabDart w m hlt (2, 0)).1
  have hne : ∀ q, d ≠ slabDart w m hlt q := by
    intro q hq
    apply hd
    have := q.1.isLt
    have e : d.1.val = m + q.1.val := congrArg (fun d : (platClosure n w).Dart => d.1.val) hq
    omega
  rw [e]
  simp only [Equiv.Perm.mul_apply]
  rw [Equiv.swap_apply_of_ne_of_ne (hne _) (hne _), Equiv.swap_apply_of_ne_of_ne (hne _) (hne _),
    Equiv.swap_apply_of_ne_of_ne (hne _) (hne _), Equiv.swap_apply_of_ne_of_ne (hne _) (hne _),
    Equiv.swap_apply_of_ne_of_ne (hne _) (hne _), Equiv.swap_apply_of_ne_of_ne (hne _) (hne _)]

/-- The half-edge of one of the twelve ends of the crossings of the slab, from the letter at its
level. -/
theorem platDart_slabDart (w : List (Fin (2 * n - 1) × Bool)) (m : ℕ) (hlt : m + 2 < w.length)
    (a : Fin 3) (k : ZMod 4) (x : Fin (2 * n - 1) × Bool) (hx : w[m + a.val]? = some x) :
    platDart w (slabDart w m hlt (a, k)) = dartAt (m + a.val) x.1.val k := by
  have e : w.get (slabDart w m hlt (a, k)).1 = x := get_eq_of_getElem? hx
  exact congrArg (fun y : Fin (2 * n - 1) × Bool => dartAt (m + a.val) y.1.val k) e

/-- The matching of the crossings, on the three crossings of the slab. -/
theorem braidSwap_slabDart (hlen : w₁.length = w₂.length) (hlt : m + 2 < w₁.length)
    (q : Fin 3 × ZMod 4) :
    ((braidSwap hlen hlt (slabDart w₁ m hlt q).1, (slabDart w₁ m hlt q).2) :
        (platClosure n w₂).Dart) =
      slabDart w₂ m (hlen ▸ hlt) (Equiv.swap 0 2 q.1, q.2) := by
  obtain ⟨a, k⟩ := q
  have ha : a = 0 ∨ a = 1 ∨ a = 2 := by revert a; decide
  refine Prod.ext (Fin.ext ?_) rfl
  rcases ha with rfl | rfl | rfl
  · change (if m + 0 = m then m + 2 else if m + 0 = m + 2 then m else m + 0) = m + 2
    simp
  · change (if m + 1 = m then m + 2 else if m + 1 = m + 2 then m else m + 1) = m + 1
    simp
  · change (if m + 2 = m then m + 2 else if m + 2 = m + 2 then m else m + 2) = m + 0
    simp

namespace BraidSlab

/-- The ends of the three crossings of the slab of the first word, moved by the exchange of
passages at the triangle and by the matching of the crossings, lie at the corresponding
half-edges of the second word. -/
theorem platDart_modelFlip (h : BraidSlab w₁ w₂ m i j t) (q : Fin 3 × ZMod 4) :
    platDart w₂ (slabDart w₂ m (h.len ▸ h.lt) (Triangle.modelFlip q)) =
      braidRho m i.val (platDart w₁ (slabDart w₁ m h.lt q)) := by
  have hlt := h.lt
  have hlt₂ : m + 2 < w₂.length := h.len ▸ hlt
  have hs := h.succ
  obtain ⟨a, k⟩ := q
  have ha : a = 0 ∨ a = 1 ∨ a = 2 := by revert a; decide
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by revert k; decide
  rcases ha with rfl | rfl | rfl <;> rcases hk with rfl | rfl | rfl | rfl
  · rw [show Triangle.modelFlip ((0 : Fin 3), (0 : ZMod 4)) = (1, 0) from by decide,
      platDart_slabDart w₂ m hlt₂ 1 0 _ h.g21, platDart_slabDart w₁ m hlt 0 0 _ h.g10]
    change (m + 1 + 1, i.val + 1, false) = braidRho m i.val (m + 1, i.val + 1, false)
    simp [braidRho]
  · rw [show Triangle.modelFlip ((0 : Fin 3), (1 : ZMod 4)) = (0, 2) from by decide,
      platDart_slabDart w₂ m hlt₂ 0 2 _ h.g20, platDart_slabDart w₁ m hlt 0 1 _ h.g10]
    change (m, j.val, true) = braidRho m i.val (m, i.val + 1, true)
    simp [braidRho, hs]
  · rw [show Triangle.modelFlip ((0 : Fin 3), (2 : ZMod 4)) = (1, 2) from by decide,
      platDart_slabDart w₂ m hlt₂ 1 2 _ h.g21, platDart_slabDart w₁ m hlt 0 2 _ h.g10]
    change (m + 1, i.val, true) = braidRho m i.val (m, i.val, true)
    simp [braidRho]
  · rw [show Triangle.modelFlip ((0 : Fin 3), (3 : ZMod 4)) = (0, 0) from by decide,
      platDart_slabDart w₂ m hlt₂ 0 0 _ h.g20, platDart_slabDart w₁ m hlt 0 3 _ h.g10]
    change (m + 1, j.val + 1, false) = braidRho m i.val (m + 1, i.val, false)
    simp [braidRho, hs]
  · rw [show Triangle.modelFlip ((1 : Fin 3), (0 : ZMod 4)) = (2, 0) from by decide,
      platDart_slabDart w₂ m hlt₂ 2 0 _ h.g22, platDart_slabDart w₁ m hlt 1 0 _ h.g11]
    change (m + 2 + 1, j.val + 1, false) = braidRho m i.val (m + 1 + 1, j.val + 1, false)
    simp [braidRho, hs]
  · rw [show Triangle.modelFlip ((1 : Fin 3), (1 : ZMod 4)) = (0, 1) from by decide,
      platDart_slabDart w₂ m hlt₂ 0 1 _ h.g20, platDart_slabDart w₁ m hlt 1 1 _ h.g11]
    change (m, j.val + 1, true) = braidRho m i.val (m + 1, j.val + 1, true)
    simp [braidRho, hs]
  · rw [show Triangle.modelFlip ((1 : Fin 3), (2 : ZMod 4)) = (2, 2) from by decide,
      platDart_slabDart w₂ m hlt₂ 2 2 _ h.g22, platDart_slabDart w₁ m hlt 1 2 _ h.g11]
    change (m + 2, j.val, true) = braidRho m i.val (m + 1, j.val, true)
    simp [braidRho, hs]
  · rw [show Triangle.modelFlip ((1 : Fin 3), (3 : ZMod 4)) = (0, 3) from by decide,
      platDart_slabDart w₂ m hlt₂ 0 3 _ h.g20, platDart_slabDart w₁ m hlt 1 3 _ h.g11]
    change (m + 1, j.val, false) = braidRho m i.val (m + 1 + 1, j.val, false)
    simp [braidRho, hs]
  · rw [show Triangle.modelFlip ((2 : Fin 3), (0 : ZMod 4)) = (2, 3) from by decide,
      platDart_slabDart w₂ m hlt₂ 2 3 _ h.g22, platDart_slabDart w₁ m hlt 2 0 _ h.g12]
    change (m + 2 + 1, j.val, false) = braidRho m i.val (m + 2 + 1, i.val + 1, false)
    simp [braidRho, hs]
  · rw [show Triangle.modelFlip ((2 : Fin 3), (1 : ZMod 4)) = (1, 1) from by decide,
      platDart_slabDart w₂ m hlt₂ 1 1 _ h.g21, platDart_slabDart w₁ m hlt 2 1 _ h.g12]
    change (m + 1, i.val + 1, true) = braidRho m i.val (m + 2, i.val + 1, true)
    simp [braidRho]
  · rw [show Triangle.modelFlip ((2 : Fin 3), (2 : ZMod 4)) = (2, 1) from by decide,
      platDart_slabDart w₂ m hlt₂ 2 1 _ h.g22, platDart_slabDart w₁ m hlt 2 2 _ h.g12]
    change (m + 2, j.val + 1, true) = braidRho m i.val (m + 2, i.val, true)
    simp [braidRho, hs]
  · rw [show Triangle.modelFlip ((2 : Fin 3), (3 : ZMod 4)) = (1, 3) from by decide,
      platDart_slabDart w₂ m hlt₂ 1 3 _ h.g21, platDart_slabDart w₁ m hlt 2 3 _ h.g12]
    change (m + 1 + 1, i.val, false) = braidRho m i.val (m + 2 + 1, i.val, false)
    simp [braidRho]

/-- The letter of the second word at the crossing matched with a crossing of the first word
outside the slab is the letter of that crossing. -/
theorem get_braidSwap (h : BraidSlab w₁ w₂ m i j t) (c : Fin w₁.length)
    (hc : ¬ (m ≤ c.val ∧ c.val ≤ m + 2)) :
    (braidSwap h.len h.lt c).val = c.val ∧ w₂.get (braidSwap h.len h.lt c) = w₁.get c := by
  have e : (braidSwap h.len h.lt c).val = c.val := by
    rw [braidSwap_val, if_neg (by omega), if_neg (by omega)]
  refine ⟨e, get_eq_of_getElem? ?_⟩
  rw [e, h.off _ hc, List.getElem?_eq_getElem c.isLt]
  rfl

/-- The sign of the letter of the second word at the crossing matched with a crossing of the
first word is the sign of the letter of that crossing. -/
theorem get_braidSwap_snd (h : BraidSlab w₁ w₂ m i j t) (c : Fin w₁.length) :
    (w₂.get (braidSwap h.len h.lt c)).2 = (w₁.get c).2 := by
  by_cases hc : m ≤ c.val ∧ c.val ≤ m + 2
  · have e : c.val = m ∨ c.val = m + 1 ∨ c.val = m + 2 := by omega
    rcases e with e | e | e
    · have e' : (braidSwap h.len h.lt c).val = m + 2 := by rw [braidSwap_val, if_pos e]
      rw [get_eq_of_getElem? (c := braidSwap h.len h.lt c) (by rw [e']; exact h.g22),
        get_eq_of_getElem? (c := c) (by rw [e]; exact h.g10)]
    · have e' : (braidSwap h.len h.lt c).val = m + 1 := by
        rw [braidSwap_val, if_neg (by omega), if_neg (by omega), e]
      rw [get_eq_of_getElem? (c := braidSwap h.len h.lt c) (by rw [e']; exact h.g21),
        get_eq_of_getElem? (c := c) (by rw [e]; exact h.g11)]
    · have e' : (braidSwap h.len h.lt c).val = m := by
        rw [braidSwap_val, if_neg (by omega), if_pos e]
      rw [get_eq_of_getElem? (c := braidSwap h.len h.lt c) (by rw [e']; exact h.g20),
        get_eq_of_getElem? (c := c) (by rw [e]; exact h.g12)]
  · rw [(h.get_braidSwap c hc).2]

/-- The matching of the ends of the crossings of the plat closures of the two words: the
exchange of passages at the triangle of the three crossings of the slab, followed by the matching
of the crossings. -/
def flipDart (h : BraidSlab w₁ w₂ m i j t) (d : (platClosure n w₁).Dart) :
    (platClosure n w₂).Dart :=
  (braidSwap h.len h.lt
      ((platClosure n w₁).trianglePerm (slabDart w₁ m h.lt (2, 1)) (slabDart w₁ m h.lt (0, 3))
        (slabDart w₁ m h.lt (1, 2)) d).1,
    ((platClosure n w₁).trianglePerm (slabDart w₁ m h.lt (2, 1)) (slabDart w₁ m h.lt (0, 3))
      (slabDart w₁ m h.lt (1, 2)) d).2)

/-- The matching of the ends of the crossings carries each end of a crossing of the first word
to the corresponding half-edge of the second word. -/
theorem platDart_flipDart (h : BraidSlab w₁ w₂ m i j t) (d : (platClosure n w₁).Dart) :
    platDart w₂ (h.flipDart d) = braidRho m i.val (platDart w₁ d) := by
  by_cases hd : m ≤ d.1.val ∧ d.1.val ≤ m + 2
  · obtain ⟨q, rfl⟩ := exists_slabDart w₁ m h.lt d hd
    have e : h.flipDart (slabDart w₁ m h.lt q) =
        slabDart w₂ m (h.len ▸ h.lt) (Triangle.modelFlip q) := by
      unfold flipDart
      rw [trianglePerm_slabDart]
      exact braidSwap_slabDart h.len h.lt (Triangle.modelPerm q)
    exact (congrArg (platDart w₂) e).trans (h.platDart_modelFlip q)
  · have e : h.flipDart d = (braidSwap h.len h.lt d.1, d.2) := by
      unfold flipDart
      rw [trianglePerm_of_not_slab w₁ m h.lt d hd]
      rfl
    obtain ⟨e1, e2⟩ := h.get_braidSwap d.1 hd
    have e3 : platDart w₂ (h.flipDart d) = platDart w₁ d := by
      rw [e]
      change dartAt (braidSwap h.len h.lt d.1).val (w₂.get (braidSwap h.len h.lt d.1)).1.val d.2 =
        dartAt d.1.val (w₁.get d.1).1.val d.2
      rw [e1, e2]
    rw [e3]
    refine (braidRho_of_not_inner ?_).symm
    clear e e1 e2 e3
    obtain ⟨c, k⟩ := d
    replace hd : ¬ (m ≤ c.val ∧ c.val ≤ m + 2) := hd
    have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by revert k; decide
    rcases hk with rfl | rfl | rfl | rfl
    · change ¬ braidInner m i.val (c.val + 1, (w₁.get c).1.val + 1, false)
      simp only [braidInner, Bool.false_eq_true, and_false, and_true, false_or, not_and, not_or]
      omega
    · change ¬ braidInner m i.val (c.val, (w₁.get c).1.val + 1, true)
      simp only [braidInner, Bool.true_eq_false, and_false, and_true, or_false, not_and, not_or]
      omega
    · change ¬ braidInner m i.val (c.val, (w₁.get c).1.val, true)
      simp only [braidInner, Bool.true_eq_false, and_false, and_true, or_false, not_and, not_or]
      omega
    · change ¬ braidInner m i.val (c.val + 1, (w₁.get c).1.val, false)
      simp only [braidInner, Bool.false_eq_true, and_false, and_true, false_or, not_and, not_or]
      omega

/-- The matching of the ends of the crossings carries the arcs of the plat closure of the first
word to the arcs of the plat closure of the second word. -/
theorem edge_flipDart (h : BraidSlab w₁ w₂ m i j t) (d : (platClosure n w₁).Dart) :
    (platClosure n w₂).edge (h.flipDart d) = h.flipDart ((platClosure n w₁).edge d) := by
  have hr := h.reach_flip (platDart_spec w₁ d).2.1 (reach_edge w₁ d)
  rw [← h.platDart_flipDart d, ← h.platDart_flipDart ((platClosure n w₁).edge d)] at hr
  exact edge_eq_of_reach hr

/-- The strand through an end of a crossing of the plat closure of a word is the over strand
when the end is the upper right or the lower left one and the letter is a generator, or the end
is one of the other two and the letter is the inverse of a generator. -/
theorem isOver_eq (w : List (Fin (2 * n - 1) × Bool)) (d : (platClosure n w).Dart) :
    (platClosure n w).isOver d = (decide (d.2 = 1 ∨ d.2 = 3) == (w.get d.1).2) := rfl

/-- The letter at one of the three crossings of the slab. -/
theorem get_slabDart (w : List (Fin (2 * n - 1) × Bool)) (m : ℕ) (hlt : m + 2 < w.length)
    (a : Fin 3) (k : ZMod 4) (x : Fin (2 * n - 1) × Bool) (hx : w[m + a.val]? = some x) :
    w.get (slabDart w m hlt (a, k)).1 = x :=
  get_eq_of_getElem? hx

/-- From the upper left end of the third crossing of the slab of the first word, the strand
runs straight up to the lower left end of the first crossing. -/
theorem edge_slabDart_two_two (h : BraidSlab w₁ w₂ m i j t) :
    (platClosure n w₁).edge (slabDart w₁ m h.lt (2, 2)) = slabDart w₁ m h.lt (0, 3) := by
  refine edge_eq_of_reach ?_
  rw [platDart_slabDart w₁ m h.lt 2 2 _ h.g12, platDart_slabDart w₁ m h.lt 0 3 _ h.g10]
  change Reach w₁ (m + 1 + 1, i.val, false) (m + 1, i.val, false)
  refine Reach.step ?_ ?_
  · rw [platIsDart_succ_false, h.a1]
    simp
  · rw [platStep_succ_false]
    refine Reach.refl ?_
    rw [platIsDart_succ_false, h.a0]
    simp

/-- The lower right end of the first crossing of the slab of the first word is joined to the
upper left end of the second crossing. -/
theorem edge_slabDart_zero_zero (h : BraidSlab w₁ w₂ m i j t) :
    (platClosure n w₁).edge (slabDart w₁ m h.lt (0, 0)) = slabDart w₁ m h.lt (1, 2) := by
  refine edge_eq_of_reach ?_
  rw [platDart_slabDart w₁ m h.lt 0 0 _ h.g10, platDart_slabDart w₁ m h.lt 1 2 _ h.g11]
  change Reach w₁ (m + 1, i.val + 1, true) (m + 1, j.val, true)
  rw [h.succ]
  refine Reach.refl ?_
  rw [platIsDart_true, h.a1]
  simp

/-- The lower left end of the second crossing of the slab of the first word is joined to the
upper right end of the third crossing. -/
theorem edge_slabDart_one_three (h : BraidSlab w₁ w₂ m i j t) :
    (platClosure n w₁).edge (slabDart w₁ m h.lt (1, 3)) = slabDart w₁ m h.lt (2, 1) := by
  refine edge_eq_of_reach ?_
  rw [platDart_slabDart w₁ m h.lt 1 3 _ h.g11, platDart_slabDart w₁ m h.lt 2 1 _ h.g12]
  change Reach w₁ (m + 1 + 1, j.val, true) (m + 2, i.val + 1, true)
  rw [h.succ]
  refine Reach.refl ?_
  rw [platIsDart_true, h.a2]
  simp

/-- The three strands through the sides of the triangle of the slab lie in three layers. -/
theorem not_isOver_slabDart (h : BraidSlab w₁ w₂ m i j t) :
    ¬ ((platClosure n w₁).isOver (slabDart w₁ m h.lt (2, 1)) =
        (platClosure n w₁).isOver (slabDart w₁ m h.lt (0, 3)) ∧
      (platClosure n w₁).isOver (slabDart w₁ m h.lt (0, 3)) =
        (platClosure n w₁).isOver (slabDart w₁ m h.lt (1, 2))) := by
  rw [isOver_eq, isOver_eq, isOver_eq, get_slabDart w₁ m h.lt 2 1 _ h.g12,
    get_slabDart w₁ m h.lt 0 3 _ h.g10, get_slabDart w₁ m h.lt 1 2 _ h.g11]
  change ¬ ((decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) == t) =
      (decide ((3 : ZMod 4) = 1 ∨ (3 : ZMod 4) = 3) == t) ∧
    (decide ((3 : ZMod 4) = 1 ∨ (3 : ZMod 4) = 3) == t) =
      (decide ((2 : ZMod 4) = 1 ∨ (2 : ZMod 4) = 3) == t))
  cases t <;> decide

/-- The matching of the crossings carries over strands to over strands. -/
theorem isOver_braidSwap (h : BraidSlab w₁ w₂ m i j t) (x : Fin w₁.length) (k : ZMod 4) :
    (platClosure n w₂).isOver (braidSwap h.len h.lt x, k) = (platClosure n w₁).isOver (x, k) := by
  rw [isOver_eq, isOver_eq]
  change (decide (k = 1 ∨ k = 3) == (w₂.get (braidSwap h.len h.lt x)).2) =
    (decide (k = 1 ∨ k = 3) == (w₁.get x).2)
  rw [h.get_braidSwap_snd]

/-- The plat closure of the second word is, with the matching of the crossings, the plat closure
of the first word with the triangle of the three crossings of the slab flipped, as soon as the
two have the same number of components without crossings. -/
theorem flipsAt (h : BraidSlab w₁ w₂ m i j t)
    (hloops : (platClosure n w₁).loops = (platClosure n w₂).loops) :
    (platClosure n w₁).FlipsAt (slabDart w₁ m h.lt (2, 1)) (slabDart w₁ m h.lt (0, 3))
      (slabDart w₁ m h.lt (1, 2)) (platClosure n w₂) := by
  refine ⟨hloops, braidSwap h.len h.lt, fun _ => 0, fun x k => ?_, fun x k => ?_⟩
  · have e := h.edge_flipDart (((platClosure n w₁).trianglePerm (slabDart w₁ m h.lt (2, 1))
      (slabDart w₁ m h.lt (0, 3)) (slabDart w₁ m h.lt (1, 2))).symm (x, k))
    unfold flipDart at e
    unfold Diagram.PD.flipEdge
    generalize (platClosure n w₁).trianglePerm (slabDart w₁ m h.lt (2, 1))
      (slabDart w₁ m h.lt (0, 3)) (slabDart w₁ m h.lt (1, 2)) = τ at e ⊢
    rw [Equiv.apply_symm_apply] at e
    simp only [add_zero]
    exact e
  · simp only [add_zero]
    exact h.isOver_braidSwap x k

/-- The plat closures of the two words differ by the flip of the triangle of the three crossings
of the slab, as soon as they have the same number of components without crossings. -/
theorem flipsTriangle (h : BraidSlab w₁ w₂ m i j t)
    (hloops : (platClosure n w₁).loops = (platClosure n w₂).loops) :
    (platClosure n w₁).FlipsTriangle (platClosure n w₂) := by
  have hne : ∀ a b : Fin 3, a ≠ b → ∀ k k' : ZMod 4,
      (slabDart w₁ m h.lt (a, k)).1 ≠ (slabDart w₁ m h.lt (b, k')).1 := by
    intro a b hab k k' e
    have e' : m + a.val = m + b.val := congrArg Fin.val e
    exact hab (Fin.ext (by omega))
  exact ⟨slabDart w₁ m h.lt (2, 1), slabDart w₁ m h.lt (0, 3), slabDart w₁ m h.lt (1, 2),
    hne 2 0 (by decide) 1 3, hne 0 1 (by decide) 3 2, hne 2 1 (by decide) 1 2,
    h.edge_slabDart_two_two, h.edge_slabDart_zero_zero, h.edge_slabDart_one_three,
    h.not_isOver_slabDart, h.flipsAt hloops⟩

end BraidSlab

/-- The two sides of the braid relation, in any context. -/
theorem braidSlab_append (u v : List (Fin (2 * n - 1) × Bool)) (i j : Fin (2 * n - 1))
    (hij : i.val + 1 = j.val) (t : Bool) :
    BraidSlab (u ++ (i, t) :: (j, t) :: (i, t) :: v) (u ++ (j, t) :: (i, t) :: (j, t) :: v)
      u.length i j t where
  len := by simp
  succ := hij.symm
  g10 := by simp
  g11 := by simp
  g12 := by simp
  g20 := by simp
  g21 := by simp
  g22 := by simp
  off l hl := by
    by_cases hlu : l < u.length
    · rw [List.getElem?_append_left hlu, List.getElem?_append_left hlu]
    · obtain ⟨k, hk⟩ : ∃ k, l - u.length = k + 3 := ⟨l - u.length - 3, by omega⟩
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hk]
      rfl

/-- The two sides of the braid relation, in any context, have plat closures with the same
number of components without crossings. -/
theorem loops_braid (u v : List (Fin (2 * n - 1) × Bool)) (i j : Fin (2 * n - 1)) (t : Bool) :
    (platClosure n (u ++ (i, t) :: (j, t) :: (i, t) :: v)).loops =
      (platClosure n (u ++ (j, t) :: (i, t) :: (j, t) :: v)).loops := by
  have key : ∀ f : Fin (2 * n - 1) × Bool → Bool,
      (u ++ (i, t) :: (j, t) :: (i, t) :: v).all f =
        (u ++ (j, t) :: (i, t) :: (j, t) :: v).all f := by
    intro f
    simp only [List.all_append, List.all_cons]
    cases f (i, t) <;> cases f (j, t) <;> simp
  have e : ∀ w : List (Fin (2 * n - 1) × Bool), (platClosure n w).loops =
      ((List.range n).filter fun k => w.all fun x =>
        x.1.val + 1 != 2 * k && x.1.val != 2 * k && x.1.val != 2 * k + 1).length := fun _ => rfl
  rw [e, e]
  simp only [key]

/-- The plat closures of the two sides of the braid relation between neighbouring generators,
or between their inverses, in any context, differ by the flip of the triangle of the three
crossings. -/
theorem platClosure_flipsTriangle (u v : List (Fin (2 * n - 1) × Bool)) (i j : Fin (2 * n - 1))
    (hij : i.val + 1 = j.val) (t : Bool) :
    (platClosure n (u ++ (i, t) :: (j, t) :: (i, t) :: v)).FlipsTriangle
      (platClosure n (u ++ (j, t) :: (i, t) :: (j, t) :: v)) :=
  (braidSlab_append u v i j hij t).flipsTriangle (loops_braid u v i j t)

end Braid.PlatModel

/-- The plat closures of the words `u σᵢ σᵢ₊₁ σᵢ v` and `u σᵢ₊₁ σᵢ σᵢ₊₁ v` differ by a third
Reidemeister move, whatever the words `u` and `v`. -/
theorem Braid.platClosure_isOmega3_braid {n : ℕ} (u v : List (Fin (2 * n - 1) × Bool))
    (i j : Fin (2 * n - 1)) (hij : i.val + 1 = j.val) :
    (platClosure n (u ++ (i, true) :: (j, true) :: (i, true) :: v)).IsOmega3
      (platClosure n (u ++ (j, true) :: (i, true) :: (j, true) :: v)) :=
  Or.inl (PlatModel.platClosure_flipsTriangle u v i j hij true)
