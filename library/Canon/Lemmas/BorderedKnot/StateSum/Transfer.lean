/-
The transfer of Kauffman's state weights across one crossing of a sliced diagram.
-/
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Kauffman's state weights across a crossing

A horizontal line through an oriented diagram meets it in `m` strands and is cut into the
intervals `0, …, m`.  The states of the part of the diagram above the line give a function `G`
on the sets of intervals.  When every value of `G` is a multiple of the minor of one matrix
`U` on the columns of the set, the same holds below a crossing, for the matrix in which the
column of the middle interval is changed.  In the potentials `gam * U` the change is the
colouring rule of the Alexander module: the strand above keeps its colour and the strand below
is mixed with it.

## Main results

* `BorderedKnot.StateSum.Rep.crossing`: the minors below a crossing.
* `BorderedKnot.StateSum.colour_over`, `BorderedKnot.StateSum.colour_under`: the colours below
  a crossing.
-/

namespace BorderedKnot.StateSum

open Finset

variable {R : Type*} [CommRing R]

/-- The strands that a horizontal line meets: their number, their directions (`true` upwards)
and the times at which a chosen walk passes them. -/
structure Line where
  /-- The number of strands. -/
  m : ℕ
  /-- Whether a strand points upwards. -/
  up : ℕ → Bool
  /-- The time at which a strand passes the line. -/
  time : ℕ → ℕ

/-- `u` to the sign of a crossing with directions `a`, `b` at its top, whose strand from the
bottom left to the top right is the upper one if `cp`. -/
def signUnit (u : Rˣ) (a b cp : Bool) : Rˣ :=
  if (a == b) == cp then u else u⁻¹

/-- The weight of a quadrant between two outgoing, two incoming or two consecutive ends. -/
def quadrant (s : Rˣ) (bothOut bothIn : Bool) : Rˣ :=
  if bothOut then -s⁻¹ else if bothIn then s else 1

/-- The weight of the northern quadrant. -/
def wN (u : Rˣ) (a b cp : Bool) : Rˣ := quadrant (signUnit u a b cp) (a && b) (!a && !b)

/-- The weight of the southern quadrant. -/
def wS (u : Rˣ) (a b cp : Bool) : Rˣ := quadrant (signUnit u a b cp) (!a && !b) (a && b)

/-- The weight of the western quadrant. -/
def wW (u : Rˣ) (a b cp : Bool) : Rˣ := quadrant (signUnit u a b cp) (a && !b) (!a && b)

/-- The weight of the eastern quadrant. -/
def wE (u : Rˣ) (a b cp : Bool) : Rˣ := quadrant (signUnit u a b cp) (!a && b) (a && !b)

/-- The state weights below a crossing over the interval `i`, from those above it. -/
def crossingOp (u : Rˣ) (i : ℕ) (a b cp : Bool) (G : Finset ℕ → R) (x : Finset ℕ) : R :=
  if i ∈ x then
    wN u a b cp * G x +
      (if i - 1 ∈ x then 0 else wW u a b cp * G (insert (i - 1) (x.erase i))) +
      (if i + 1 ∈ x then 0 else wE u a b cp * G (insert (i + 1) (x.erase i)))
  else wS u a b cp * G x

/-- The potentials below a crossing over the interval `i`. -/
def crossingCol (u : Rˣ) (i : ℕ) (a b cp : Bool) (v : ℕ → R) (j : ℕ) : R :=
  if j = i then
    ((wS u a b cp)⁻¹ : Rˣ) * (wN u a b cp * v i + wW u a b cp * v (i - 1) +
      wE u a b cp * v (i + 1))
  else v j

/-- The minor of `U` on the columns `f`. -/
def minor {k : ℕ} (U : Fin k → ℕ → R) (f : Fin k → ℕ) : R :=
  (Matrix.of fun a s => U a (f s)).det

/-- On the sets of intervals of a line with `m` strands, `G` is `α` times the minors of `U`. -/
def Rep (m : ℕ) (α : R) {k : ℕ} (U : Fin k → ℕ → R) (G : Finset ℕ → R) : Prop :=
  ∀ x ⊆ range (m + 1), G x =
    if h : x.card = k then α * minor U (x.orderEmbOfFin h) else 0

/-- A minor with a repeated column vanishes. -/
theorem minor_eq_zero {k : ℕ} {U : Fin k → ℕ → R} {f : Fin k → ℕ} {s t : Fin k} (hst : s ≠ t)
    (h : f s = f t) : minor U f = 0 :=
  Matrix.det_zero_of_column_eq hst fun a => by simp [h]

/-- Moving one element of an enumeration by one step keeps it increasing. -/
theorem strictMono_update {k : ℕ} {f : Fin k → ℕ} (hf : StrictMono f) (s : Fin k) (j : ℕ)
    (h₁ : j ≤ f s + 1) (h₂ : f s ≤ j + 1) (h₃ : ∀ t, t ≠ s → f t ≠ j) :
    StrictMono (Function.update f s j) := by
  intro p q hpq
  rcases eq_or_ne p s with rfl | hp
  · rw [Function.update_self, Function.update_of_ne hpq.ne']
    have := hf hpq; have := h₃ q hpq.ne'; omega
  rcases eq_or_ne q s with rfl | hq
  · rw [Function.update_self, Function.update_of_ne hp]
    have := hf hpq; have := h₃ p hp; omega
  · rw [Function.update_of_ne hp, Function.update_of_ne hq]
    exact hf hpq

/-- The value of a represented function on the set of an increasing enumeration. -/
theorem Rep.apply {m : ℕ} {α : R} {k : ℕ} {U : Fin k → ℕ → R} {G : Finset ℕ → R}
    (hG : Rep m α U G) {f : Fin k → ℕ} (hf : StrictMono f) (hb : ∀ s, f s ≤ m) :
    G (univ.image f) = α * minor U f := by
  have hc : (univ.image f).card = k := by simp [card_image_of_injective _ hf.injective]
  rw [hG _ (fun j hj => by
    obtain ⟨s, -, rfl⟩ := mem_image.1 hj
    exact mem_range.2 (Nat.lt_succ_of_le (hb s))), dif_pos hc,
    ← orderEmbOfFin_unique hc (fun s => mem_image_of_mem f (mem_univ s)) hf]

/-- A represented function vanishes on the sets of another size. -/
theorem Rep.apply_eq_zero {m : ℕ} {α : R} {k : ℕ} {U : Fin k → ℕ → R} {G : Finset ℕ → R}
    (hG : Rep m α U G) {x : Finset ℕ} (hx : x ⊆ range (m + 1)) (hc : x.card ≠ k) : G x = 0 := by
  rw [hG x hx, dif_neg hc]

/-- **The minors below a crossing.** -/
theorem Rep.crossing {m : ℕ} {α : R} {k : ℕ} {U : Fin k → ℕ → R} {G : Finset ℕ → R}
    (hG : Rep m α U G) (u : Rˣ) {i : ℕ} (hi : 1 ≤ i) (him : i + 1 ≤ m) (a b cp : Bool) :
    Rep m (wS u a b cp * α) (fun r => crossingCol u i a b cp (U r))
      (crossingOp u i a b cp G) := by
  intro x hx
  by_cases hix : i ∈ x
  · have hmove : ∀ j, (j = i - 1 ∨ j = i + 1) →
        (insert j (x.erase i) ⊆ range (m + 1)) ∧
          (j ∉ x → (insert j (x.erase i)).card = x.card) := by
      intro j hj
      refine ⟨insert_subset (mem_range.2 (by omega)) ((erase_subset _ _).trans hx), fun hjx => ?_⟩
      rw [card_insert_of_notMem fun h => hjx (mem_of_mem_erase h), card_erase_of_mem hix]
      have := card_pos.2 ⟨i, hix⟩
      omega
    by_cases hc : x.card = k
    · set f := x.orderEmbOfFin hc with hf
      have hfm : StrictMono f := (x.orderEmbOfFin hc).strictMono
      have hfx : ∀ t, f t ∈ x := x.orderEmbOfFin_mem hc
      obtain ⟨s, hs⟩ : i ∈ Set.range f := by simpa [hf] using hix
      have hval : ∀ j, (j = i - 1 ∨ j = i + 1) → ∀ w : R,
          (if j ∈ x then 0 else w * G (insert j (x.erase i))) =
            w * (α * minor U (Function.update f s j)) := by
        intro j hj w
        by_cases hjx : j ∈ x
        · obtain ⟨t, ht⟩ : j ∈ Set.range f := by simpa [hf] using hjx
          have hts : t ≠ s := by rintro rfl; omega
          rw [if_pos hjx, minor_eq_zero (f := Function.update f s j) hts (by simp [hts, ht])]
          simp
        · have hm := strictMono_update hfm s j (by omega) (by omega)
            fun t _ h => hjx (h ▸ hfx t)
          have hset : univ.image (Function.update (⇑f) s j) = insert j (x.erase i) := by
            refine eq_of_subset_of_card_le (fun y hy => ?_) ?_
            · obtain ⟨t, -, rfl⟩ := mem_image.1 hy
              rcases eq_or_ne t s with rfl | ht
              · simp
              · rw [Function.update_of_ne ht]
                exact mem_insert_of_mem (mem_erase.2 ⟨fun e => ht (hfm.injective (e.trans hs.symm)),
                  hfx t⟩)
            · rw [card_image_of_injective _ hm.injective, (hmove j hj).2 hjx]
              simp [hc]
          rw [if_neg hjx, ← hset, hG.apply hm fun t => Nat.le_of_lt_succ <| mem_range.1 <|
            (hmove j hj).1 <| hset ▸ mem_image_of_mem _ (mem_univ t)]
      rw [crossingOp, if_pos hix, hval _ (Or.inl rfl), hval _ (Or.inr rfl), hG x hx, dif_pos hc,
        dif_pos hc]
      have hrest : ∀ j, minor U (Function.update f s j) =
          ((Matrix.of fun r t => U r (f t)).updateCol s fun r => U r j).det := by
        intro j
        rw [minor]
        congr 1
        ext r t
        rcases eq_or_ne t s with rfl | ht <;> simp [*]
      have hcol : minor (fun r => crossingCol u i a b cp (U r)) f =
          ((Matrix.of fun r t => U r (f t)).updateCol s
            (((((wS u a b cp)⁻¹ : Rˣ) : R) * wN u a b cp) • (fun r => U r (f s)) +
              ((((wS u a b cp)⁻¹ : Rˣ) : R) * wW u a b cp) • (fun r => U r (i - 1)) +
              ((((wS u a b cp)⁻¹ : Rˣ) : R) * wE u a b cp) • (fun r => U r (i + 1)))).det := by
        rw [minor]
        congr 1
        ext r t
        rcases eq_or_ne t s with rfl | ht
        · simp [crossingCol, hs]
          ring
        · have : f t ≠ i := fun e => ht (hfm.injective (e.trans hs.symm))
          simp [crossingCol, ht, this]
      rw [hcol, Matrix.det_updateCol_add, Matrix.det_updateCol_add, Matrix.det_updateCol_smul,
        Matrix.det_updateCol_smul, Matrix.det_updateCol_smul, ← hrest, ← hrest, ← hrest,
        Function.update_eq_self]
      have h1 := (wS u a b cp).mul_inv
      linear_combination -(α * ((wN u a b cp : R) * minor U f +
        (wW u a b cp : R) * minor U (Function.update (⇑f) s (i - 1)) +
        (wE u a b cp : R) * minor U (Function.update (⇑f) s (i + 1)))) * h1
    · have hzero : ∀ j, (j = i - 1 ∨ j = i + 1) → j ∉ x → G (insert j (x.erase i)) = 0 :=
        fun j hj hjx => hG.apply_eq_zero (hmove j hj).1 (by rw [(hmove j hj).2 hjx]; exact hc)
      rw [crossingOp, if_pos hix, hG.apply_eq_zero hx hc, dif_neg hc]
      split_ifs with h₁ h₂ h₂ <;>
        simp [*, hzero _ (Or.inl rfl), hzero _ (Or.inr rfl)]
  · rw [crossingOp, if_neg hix, hG x hx]
    split_ifs with hc
    · rw [mul_assoc]
      congr 2
      rw [minor, minor]
      congr 1
      ext r t
      have : x.orderEmbOfFin hc t ≠ i := fun e => hix (e ▸ x.orderEmbOfFin_mem hc t)
      simp [crossingCol, this]
    · simp

/-- The factor of one strand in the gauge. -/
def gaugeFactor (u : Rˣ) (b : Bool) : Rˣ := if b then u else -u⁻¹

/-- The gauge of an interval: the product of the factors of the strands to its right. -/
def gauge (u : Rˣ) (L : Line) (j : ℕ) : Rˣ := ∏ q ∈ Ico j L.m, gaugeFactor u (L.up q)

/-- The colour of the strand `p` in the potentials `v`. -/
def colour (u : Rˣ) (L : Line) (v : ℕ → R) (p : ℕ) : R :=
  if L.up p then gauge u L (p + 1) * (u * (v p - u * v (p + 1)))
  else gauge u L (p + 1) * (v (p + 1) + u * v p)

/-- The gauge one interval further left. -/
theorem gauge_eq_mul (u : Rˣ) (L : Line) {j : ℕ} (h : j < L.m) :
    gauge u L j = gaugeFactor u (L.up j) * gauge u L (j + 1) :=
  by rw [gauge, gauge, ← Finset.insert_Ico_add_one_left_eq_Ico h, Finset.prod_insert (by simp)]

/-- A crossing carries the strand `p` on to `p + 1` and `p + 1` to `p`. -/
structure CrossRel (L L' : Line) (p : ℕ) : Prop where
  lt : p + 1 < L.m
  m_eq : L'.m = L.m
  up_left : L'.up p = L.up (p + 1)
  up_right : L'.up (p + 1) = L.up p
  up_other : ∀ q, q ≠ p → q ≠ p + 1 → L'.up q = L.up q

/-- The gauge changes only between the two strands of a crossing. -/
theorem CrossRel.gauge_eq {L L' : Line} {p : ℕ} (h : CrossRel L L' p) (u : Rˣ) {j : ℕ}
    (hj : j ≠ p + 1) : gauge u L' j = gauge u L j := by
  have hright : ∀ j, p + 2 ≤ j → gauge u L' j = gauge u L j := fun j hj => by
    rw [gauge, gauge, h.m_eq]
    refine Finset.prod_congr rfl fun q hq => ?_
    rw [h.up_other q (by have := (mem_Ico.1 hq).1; omega) (by have := (mem_Ico.1 hq).1; omega)]
  rcases lt_or_gt_of_ne hj with hlt | hgt
  swap
  · exact hright j hgt
  have hp : gauge u L' p = gauge u L p := by
    rw [gauge_eq_mul u L' (by rw [h.m_eq]; have := h.lt; omega),
      gauge_eq_mul u L' (by rw [h.m_eq]; exact h.lt),
      gauge_eq_mul u L (j := p) (by have := h.lt; omega), gauge_eq_mul u L h.lt, h.up_left,
      h.up_right, hright _ le_rfl, mul_left_comm]
  clear hj
  induction hn : p - j generalizing j with
  | zero => rwa [show j = p by omega]
  | succ n ih =>
    rw [gauge_eq_mul u L' (by rw [h.m_eq]; have := h.lt; omega),
      gauge_eq_mul u L (by have := h.lt; omega), ih (by omega) (by omega),
      h.up_other j (by omega) (by omega)]

/-- The strands beside a crossing keep their colours. -/
theorem colour_other {L L' : Line} {p : ℕ} (h : CrossRel L L' p) (u : Rˣ) (cp : Bool)
    (v : ℕ → R) {q : ℕ} (hq : q ≠ p) (hq' : q ≠ p + 1) :
    colour u L' (crossingCol u (p + 1) (L.up p) (L.up (p + 1)) cp v) q = colour u L v q := by
  simp only [colour, crossingCol, h.up_other q hq hq', h.gauge_eq u (show q + 1 ≠ p + 1 by omega),
    if_neg (show q + 1 ≠ p + 1 by omega), if_neg hq']

/-- The factor with which the colour of the lower strand is carried over to the line below. -/
def underFactor (u : Rˣ) (a b cp : Bool) : Rˣ :=
  if (if cp then a else b) then ((signUnit u a b cp) ^ 2)⁻¹ else (signUnit u a b cp) ^ 2

/-- **The upper strand keeps its colour.**  It leads from `p + 1` to `p` if `cp`, else from `p`
to `p + 1`. -/
theorem colour_over {L L' : Line} {p : ℕ} (h : CrossRel L L' p) (u : Rˣ) (cp : Bool)
    (v : ℕ → R) :
    colour u L' (crossingCol u (p + 1) (L.up p) (L.up (p + 1)) cp v) (if cp then p else p + 1) =
      colour u L v (if cp then p + 1 else p) := by
  have hu := u.mul_inv
  have hg := gauge_eq_mul u L h.lt
  have hg' := gauge_eq_mul u L' (j := p + 1) (by rw [h.m_eq]; exact h.lt)
  have hr := h.gauge_eq u (show p + 1 + 1 ≠ p + 1 by omega)
  rw [h.up_right, hr] at hg'
  cases hcp : cp <;> cases ha : L.up p <;> cases hb : L.up (p + 1) <;>
    simp [colour, crossingCol, wN, wS, wW, wE, quadrant, signUnit, gaugeFactor, h.up_left,
      h.up_right, hr, ha, hb, hg, hg'] <;> grind

/-- **The lower strand is mixed with the upper one.** -/
theorem colour_under {L L' : Line} {p : ℕ} (h : CrossRel L L' p) (u : Rˣ) (cp : Bool)
    (v : ℕ → R) :
    colour u L' (crossingCol u (p + 1) (L.up p) (L.up (p + 1)) cp v) (if cp then p + 1 else p) =
      underFactor u (L.up p) (L.up (p + 1)) cp * colour u L v (if cp then p else p + 1) +
        (1 - underFactor u (L.up p) (L.up (p + 1)) cp) *
          colour u L v (if cp then p + 1 else p) := by
  have hu := u.mul_inv
  have hg := gauge_eq_mul u L h.lt
  have hg' := gauge_eq_mul u L' (j := p + 1) (by rw [h.m_eq]; exact h.lt)
  have hr := h.gauge_eq u (show p + 1 + 1 ≠ p + 1 by omega)
  rw [h.up_right, hr] at hg'
  cases hcp : cp <;> cases ha : L.up p <;> cases hb : L.up (p + 1) <;>
    simp [colour, crossingCol, underFactor, wN, wS, wW, wE, quadrant, signUnit, gaugeFactor,
      h.up_left, h.up_right, hr, ha, hb, hg, hg', pow_two] <;> grind

end BorderedKnot.StateSum
