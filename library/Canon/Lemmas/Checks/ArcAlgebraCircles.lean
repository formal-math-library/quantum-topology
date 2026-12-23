/-
The circles in the plane that two crossingless matchings bound.
-/
import Canon.Khovanov.ArcAlgebra.Closure
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The circles of the composition of two matchings

Khovanov composes a crossingless matching `a` of `2 n` points with the mirror image `W(c)` of
another one: the result is a disjoint union of circles in the plane, and the arc algebra has one
tensor factor for each of them.  `KhovanovArc.Circle` is defined by following the arcs.  Here the
arcs of `a` are drawn as half circles below the real axis and those of `W(c)` as half circles
above it, and the connected components of the drawing are shown to be the elements of
`KhovanovArc.Circle`.

## Main definition and statement

* `Checks.ArcCircles.picture`, `Checks.ArcCircles.exists_equiv_circle`
-/

namespace Checks.ArcCircles

open KhovanovArc TangleB

/-- The lower half of the circle with the diameter from `i` to `j` on the real axis. -/
def lowerArc (i j : ℝ) : Set (ℝ × ℝ) :=
  {p | (p.1 - i) * (p.1 - j) + p.2 ^ 2 = 0 ∧ p.2 ≤ 0}

/-- The upper half of the circle with the diameter from `i` to `j` on the real axis. -/
def upperArc (i j : ℝ) : Set (ℝ × ℝ) :=
  {p | (p.1 - i) * (p.1 - j) + p.2 ^ 2 = 0 ∧ 0 ≤ p.2}

/-- A lower half circle is closed. -/
theorem isClosed_lowerArc (i j : ℝ) : IsClosed (lowerArc i j) :=
  (isClosed_eq (f := fun p : ℝ × ℝ => (p.1 - i) * (p.1 - j) + p.2 ^ 2) (by fun_prop)
    continuous_const).inter (isClosed_le continuous_snd continuous_const)

/-- An upper half circle is closed. -/
theorem isClosed_upperArc (i j : ℝ) : IsClosed (upperArc i j) :=
  (isClosed_eq (f := fun p : ℝ × ℝ => (p.1 - i) * (p.1 - j) + p.2 ^ 2) (by fun_prop)
    continuous_const).inter (isClosed_le continuous_const continuous_snd)

/-- The points between `i` and `j`, by the sign of a product. -/
theorem mem_uIcc_iff_mul_nonpos (i j x : ℝ) : x ∈ Set.uIcc i j ↔ (x - i) * (x - j) ≤ 0 := by
  rw [Set.mem_uIcc, mul_nonpos_iff]
  constructor
  · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩

/-- The upper arc is the graph of a continuous function on an interval. -/
theorem upperArc_eq_image (i j : ℝ) :
    upperArc i j = (fun x : ℝ => (x, √(-((x - i) * (x - j))))) '' Set.uIcc i j := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨h, hy⟩
    refine ⟨x, (mem_uIcc_iff_mul_nonpos i j x).2 (by nlinarith [sq_nonneg y]), ?_⟩
    have : -((x - i) * (x - j)) = y ^ 2 := by linear_combination -h
    simp only [this, Real.sqrt_sq hy]
  · rintro ⟨x', hx, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have := (mem_uIcc_iff_mul_nonpos i j x').1 hx
    exact ⟨by simp only [Real.sq_sqrt (neg_nonneg.2 this)]; ring, Real.sqrt_nonneg _⟩

/-- The lower arc is the mirror image of the upper one. -/
theorem lowerArc_eq_image (i j : ℝ) :
    lowerArc i j = (fun p : ℝ × ℝ => (p.1, -p.2)) '' upperArc i j := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨h, hy⟩
    exact ⟨(x, -y), ⟨by simpa using h, by simpa using hy⟩, by simp⟩
  · rintro ⟨⟨x', y'⟩, ⟨h, hy⟩, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ⟨by simpa using h, by simpa using hy⟩

/-- An upper half circle is connected. -/
theorem isPreconnected_upperArc (i j : ℝ) : IsPreconnected (upperArc i j) := by
  rw [upperArc_eq_image]
  exact isPreconnected_uIcc.image _ (by fun_prop)

/-- A lower half circle is connected. -/
theorem isPreconnected_lowerArc (i j : ℝ) : IsPreconnected (lowerArc i j) := by
  rw [lowerArc_eq_image]
  exact (isPreconnected_upperArc i j).image _ (by fun_prop)

/-- Two half circles whose diameters are nested or disjoint do not meet. -/
theorem mul_ne_mul {i i' j j' x : ℝ} (hi : i < i') (hj : j < j') (hij : i < j)
    (h : i' < j ∨ j' < i') (hx : (x - j) * (x - j') ≤ 0) :
    (x - i) * (x - i') ≠ (x - j) * (x - j') := by
  rcases mul_nonpos_iff.1 hx with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · intro e
    rcases h with h | h
    · nlinarith [mul_pos (show 0 < x - i by linarith) (show 0 < x - i' by linarith)]
    · nlinarith [mul_nonneg h₁ (neg_nonneg.2 h₂), mul_pos (show 0 < x - i by linarith)
        (show 0 < i' - j' by linarith),
        mul_nonneg (show 0 ≤ j - i by linarith) (neg_nonneg.2 h₂)]
  · linarith

variable {n : ℕ}

/-- The arcs of a matching do not cross. -/
theorem not_crossing (a : Matching n) {i j : Fin (2 * n)} (h₁ : i < j) (h₂ : j < a.partner i)
    (h₃ : a.partner i < a.partner j) : False := by
  refine a.2.2.2 (Sum.inr (a.partner j)) (Sum.inr (a.partner i)) ?_ ?_ ?_
  all_goals simp only [a.apply_inr, a.partner_partner, TemperleyLiebB.boundaryPos]
  all_goals omega

/-- The half circles of two different arcs of a matching do not meet. -/
theorem not_meet (a : Matching n) {i j : Fin (2 * n)} {x y : ℝ} (hi : i < a.partner i)
    (hj : j < a.partner j) (hij : i < j)
    (h₁ : (x - (i : ℕ)) * (x - (a.partner i : ℕ)) + y ^ 2 = 0)
    (h₂ : (x - (j : ℕ)) * (x - (a.partner j : ℕ)) + y ^ 2 = 0) : False := by
  have h : a.partner i < j ∨ a.partner j < a.partner i := by
    by_contra! h
    have h₃ : j ≠ a.partner i := fun e => by
      rw [e, a.partner_partner] at hj
      exact absurd (hi.trans hj) (lt_irrefl i)
    have h₄ : a.partner i ≠ a.partner j := fun e =>
      hij.ne (by rw [← a.partner_partner i, e, a.partner_partner])
    exact not_crossing a hij (lt_of_le_of_ne h.1 h₃) (lt_of_le_of_ne h.2 h₄)
  refine mul_ne_mul (x := x) (Nat.cast_lt.2 hi) (Nat.cast_lt.2 hj) (Nat.cast_lt.2 hij)
    (h.imp (fun h => Nat.cast_lt.2 h) fun h => Nat.cast_lt.2 h) ?_ ?_
  · nlinarith [sq_nonneg y]
  · linarith

/-- Two arcs of a matching whose half circles meet are the same arc. -/
theorem eq_or_eq_partner (a : Matching n) {i j : Fin (2 * n)} {x y : ℝ}
    (hi : (x - (i : ℕ)) * (x - (a.partner i : ℕ)) + y ^ 2 = 0)
    (hj : (x - (j : ℕ)) * (x - (a.partner j : ℕ)) + y ^ 2 = 0) : i = j ∨ i = a.partner j := by
  have main : ∀ {i j : Fin (2 * n)}, i < a.partner i → j < a.partner j →
      (x - (i : ℕ)) * (x - (a.partner i : ℕ)) + y ^ 2 = 0 →
      (x - (j : ℕ)) * (x - (a.partner j : ℕ)) + y ^ 2 = 0 → i = j := by
    intro i j h h' e e'
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (not_meet a h h' hij e e').elim
    · exact hij
    · exact (not_meet a h' h hij e' e).elim
  have turn : ∀ {i : Fin (2 * n)}, (x - (i : ℕ)) * (x - (a.partner i : ℕ)) + y ^ 2 = 0 →
      (x - (a.partner i : ℕ)) * (x - (a.partner (a.partner i) : ℕ)) + y ^ 2 = 0 := by
    intro i e
    rw [a.partner_partner, mul_comm]
    exact e
  have back : ∀ {i : Fin (2 * n)}, a.partner i < i → a.partner i < a.partner (a.partner i) := by
    intro i h
    rwa [a.partner_partner]
  rcases (a.partner_ne i).lt_or_gt with h | h <;> rcases (a.partner_ne j).lt_or_gt with h' | h'
  · have := main (back h) (back h') (turn hi) (turn hj)
    exact Or.inl (by rw [← a.partner_partner i, this, a.partner_partner])
  · have := main (back h) h' (turn hi) hj
    exact Or.inr (by rw [← this, a.partner_partner])
  · exact Or.inr (main h (back h') hi (turn hj))
  · exact Or.inl (main h h' hi hj)

/-- The composition `W(c) a` in the plane: the `2 n` points are `0, …, 2 n - 1` on the real axis,
the arcs of `a` lie below it and those of the mirror image of `c` above it. -/
def picture (a c : Matching n) : Set (ℝ × ℝ) :=
  (⋃ i : Fin (2 * n), lowerArc (i : ℕ) (a.partner i : ℕ)) ∪
    ⋃ i : Fin (2 * n), upperArc (i : ℕ) (c.partner i : ℕ)

/-- The part of the picture drawn from the point `i`: the arcs of both matchings that end there. -/
def star (a c : Matching n) (i : Fin (2 * n)) : Set (ℝ × ℝ) :=
  lowerArc (i : ℕ) (a.partner i : ℕ) ∪ upperArc (i : ℕ) (c.partner i : ℕ)

/-- The circle of `W(c) a` through the point `i`. -/
def circleAt (a c : Matching n) (i : Fin (2 * n)) :
    Circle (vertical n) (fun k => k.elim0) a c :=
  Quotient.mk _ (Sum.inl (Sum.inr (Sum.inl i)))

/-- Linked points lie on one circle. -/
theorem mk_eq_of_linked {a c : Matching n} {p q : Point (vertical n)}
    (h : Linked (vertical n) (closing (vertical n) (fun k => k.elim0) a c) p q) :
    (Quotient.mk _ p : Circle (vertical n) (fun k => k.elim0) a c) = Quotient.mk _ q :=
  Quotient.sound (Relation.EqvGen.rel _ _ h)

/-- The upper end of a vertical segment lies on the circle of its lower end. -/
theorem circleAt_eq_top (a c : Matching n) (i : Fin (2 * n)) :
    circleAt a c i = Quotient.mk _ (Sum.inl (Sum.inr (Sum.inr i))) :=
  mk_eq_of_linked (Or.inl rfl)

/-- The two ends of an arc of `a` lie on one circle. -/
theorem circleAt_partner_left (a c : Matching n) (i : Fin (2 * n)) :
    circleAt a c (a.partner i) = circleAt a c i :=
  (mk_eq_of_linked (p := Sum.inl (Sum.inr (Sum.inl i)))
    (q := Sum.inl (Sum.inr (Sum.inl (a.partner i)))) (Or.inr rfl)).symm

/-- The two ends of an arc of `c` lie on one circle. -/
theorem circleAt_partner_right (a c : Matching n) (i : Fin (2 * n)) :
    circleAt a c (c.partner i) = circleAt a c i := by
  rw [circleAt_eq_top, circleAt_eq_top]
  exact (mk_eq_of_linked (p := Sum.inl (Sum.inr (Sum.inr i)))
    (q := Sum.inl (Sum.inr (Sum.inr (c.partner i)))) (Or.inr rfl)).symm

/-- Points on two arcs lie on one circle. -/
theorem circleAt_eq_of_mem (a c : Matching n) {i j : Fin (2 * n)} {p : ℝ × ℝ}
    (hi : p ∈ star a c i) (hj : p ∈ star a c j) : circleAt a c i = circleAt a c j := by
  have mixed : ∀ {i j : Fin (2 * n)}, p ∈ lowerArc (i : ℕ) (a.partner i : ℕ) →
      p ∈ upperArc (j : ℕ) (c.partner j : ℕ) → circleAt a c i = circleAt a c j := by
    rintro i j ⟨h₁, h₂⟩ ⟨h₃, h₄⟩
    have h0 : p.2 = 0 := le_antisymm h₂ h₄
    rw [h0, zero_pow two_ne_zero, add_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero] at h₁ h₃
    have : ∀ {k l : Fin (2 * n)}, p.1 = (k : ℕ) → p.1 = (l : ℕ) → k = l := fun h h' =>
      Fin.ext (Nat.cast_injective (R := ℝ) (h.symm.trans h'))
    rcases h₁ with h₁ | h₁ <;> rcases h₃ with h₃ | h₃
    · rw [this h₁ h₃]
    · rw [this h₁ h₃, circleAt_partner_right]
    · rw [← this h₁ h₃, circleAt_partner_left]
    · rw [← circleAt_partner_left, this h₁ h₃, circleAt_partner_right]
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · rcases eq_or_eq_partner a hi.1 hj.1 with rfl | rfl
    · rfl
    · rw [circleAt_partner_left]
  · exact mixed hi hj
  · exact (mixed hj hi).symm
  · rcases eq_or_eq_partner c hi.1 hj.1 with rfl | rfl
    · rfl
    · rw [circleAt_partner_right]

/-- The arcs at a point belong to the picture. -/
theorem star_subset_picture (a c : Matching n) (i : Fin (2 * n)) : star a c i ⊆ picture a c :=
  Set.union_subset_union
    (Set.subset_iUnion (fun i : Fin (2 * n) => lowerArc (i : ℕ) (a.partner i : ℕ)) i)
    (Set.subset_iUnion (fun i : Fin (2 * n) => upperArc (i : ℕ) (c.partner i : ℕ)) i)

/-- Every point of the picture lies on an arc. -/
theorem exists_mem_star {a c : Matching n} {p : ℝ × ℝ} (hp : p ∈ picture a c) :
    ∃ i, p ∈ star a c i := by
  rcases hp with hp | hp
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hp
    exact ⟨i, Or.inl hi⟩
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hp
    exact ⟨i, Or.inr hi⟩

/-- The point `i` of the real axis, as a point of the picture. -/
def vertex (a c : Matching n) (i : Fin (2 * n)) : picture a c :=
  ⟨((i : ℕ), 0), star_subset_picture a c i (Or.inl (by simp [lowerArc]))⟩

/-- The points of the arcs that end in `i` lie in the component of `i`. -/
theorem mk_eq_of_mem_star {a c : Matching n} {i : Fin (2 * n)} (p : picture a c)
    (hp : p.1 ∈ star a c i) :
    ConnectedComponents.mk p = ConnectedComponents.mk (vertex a c i) := by
  have h : IsPreconnected (star a c i) :=
    (isPreconnected_lowerArc _ _).union (((i : ℕ) : ℝ), (0 : ℝ)) (by simp [lowerArc])
      (by simp [upperArc]) (isPreconnected_upperArc _ _)
  have h' : IsPreconnected ((↑) ⁻¹' star a c i : Set (picture a c)) :=
    (Topology.IsInducing.subtypeVal.isPreconnected_image).1 (by
      rwa [Subtype.image_preimage_coe,
        Set.inter_eq_self_of_subset_right (star_subset_picture a c i)])
  exact ConnectedComponents.coe_eq_coe'.2
    (h'.subset_connectedComponent (Or.inl (by simp [vertex, lowerArc])) hp)

/-- The circle on which a point of the picture lies. -/
noncomputable def circleOf (a c : Matching n) (p : picture a c) :
    Circle (vertical n) (fun k => k.elim0) a c :=
  circleAt a c (exists_mem_star p.2).choose

/-- The circle of a point is that of the ends of its arc. -/
theorem circleOf_eq {a c : Matching n} {p : picture a c} {i : Fin (2 * n)}
    (hp : p.1 ∈ star a c i) : circleOf a c p = circleAt a c i :=
  circleAt_eq_of_mem a c (exists_mem_star p.2).choose_spec hp

/-- The circle of a point does not change along the picture. -/
theorem isLocallyConstant_circleOf (a c : Matching n) : IsLocallyConstant (circleOf a c) := by
  have key : ∀ s : Set (Circle (vertical n) (fun k => k.elim0) a c),
      IsClosed (circleOf a c ⁻¹' s) := by
    intro s
    have : circleOf a c ⁻¹' s =
        ⋃ i : {i : Fin (2 * n) // circleAt a c i ∈ s},
          ((↑) ⁻¹' star a c i : Set (picture a c)) := by
      ext p
      rw [Set.mem_iUnion]
      constructor
      · intro hp
        obtain ⟨i, hi⟩ := exists_mem_star p.2
        exact ⟨⟨i, by rw [← circleOf_eq hi]; exact hp⟩, hi⟩
      · rintro ⟨i, hi⟩
        rw [Set.mem_preimage, circleOf_eq hi]
        exact i.2
    rw [this]
    exact isClosed_iUnion_of_finite fun i =>
      ((isClosed_lowerArc _ _).union (isClosed_upperArc _ _)).preimage continuous_subtype_val
  intro s
  rw [← isClosed_compl_iff, ← Set.preimage_compl]
  exact key sᶜ

/-- The component of the picture that belongs to a point of the closed diagram. -/
def componentOf (a c : Matching n) : Point (vertical n) → ConnectedComponents (picture a c)
  | Sum.inl (Sum.inl x) => x.1.elim0
  | Sum.inl (Sum.inr p) => ConnectedComponents.mk (vertex a c (Sum.elim id id p))
  | Sum.inr l => l.elim0

/-- Linked points belong to one component. -/
theorem componentOf_eq_of_linked {a c : Matching n} {p q : Point (vertical n)}
    (h : Linked (vertical n) (closing (vertical n) (fun k => k.elim0) a c) p q) :
    componentOf a c p = componentOf a c q := by
  have hl : ∀ i, ConnectedComponents.mk (vertex a c (a.partner i)) =
      ConnectedComponents.mk (vertex a c i) := fun i =>
    mk_eq_of_mem_star _ (Or.inl (by simp [vertex, lowerArc]))
  have hr : ∀ i, ConnectedComponents.mk (vertex a c (c.partner i)) =
      ConnectedComponents.mk (vertex a c i) := fun i =>
    mk_eq_of_mem_star _ (Or.inr (by simp [vertex, upperArc]))
  rcases p with (x | i | i) | l
  · exact x.1.elim0
  · rcases q with y | l
    · rcases h with rfl | rfl
      · rfl
      · exact (hl i).symm
    · exact l.elim0
  · rcases q with y | l
    · rcases h with rfl | rfl
      · rfl
      · exact (hr i).symm
    · exact l.elim0
  · exact l.elim0

/-- **The circles of two matchings.**  The elements of `KhovanovArc.Circle` for two crossingless
matchings `a` and `c` are the connected components of the composition `W(c) a`, drawn in the plane;
the component of a point on the axis is the class of that point. -/
theorem exists_equiv_circle (a c : Matching n) :
    ∃ e : ConnectedComponents (picture a c) ≃ Circle (vertical n) (fun k => k.elim0) a c,
      ∀ i, e (ConnectedComponents.mk (vertex a c i)) =
        Quotient.mk _ (Sum.inl (Sum.inr (Sum.inl i))) := by
  let f : ConnectedComponents (picture a c) → Circle (vertical n) (fun k => k.elim0) a c :=
    Quotient.lift (circleOf a c) fun p q h =>
      (isLocallyConstant_circleOf a c).apply_eq_of_isPreconnected
        isPreconnected_connectedComponent mem_connectedComponent
        (by rw [show connectedComponent p = connectedComponent q from h]
            exact mem_connectedComponent)
  have hf : ∀ i, f (ConnectedComponents.mk (vertex a c i)) = circleAt a c i := fun i =>
    circleOf_eq (Or.inl (by simp [vertex, lowerArc]))
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩, hf⟩
  · intro P Q
    obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe P
    obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe Q
    obtain ⟨i, hi⟩ := exists_mem_star p.2
    obtain ⟨j, hj⟩ := exists_mem_star q.2
    rw [show ConnectedComponents.mk p = _ from mk_eq_of_mem_star p hi,
      show ConnectedComponents.mk q = _ from mk_eq_of_mem_star q hj, hf, hf]
    intro h
    have key : ∀ {p q : Point (vertical n)},
        Relation.EqvGen (Linked (vertical n) (closing (vertical n) (fun k => k.elim0) a c)) p q →
          componentOf a c p = componentOf a c q := by
      intro p q h
      induction h with
      | rel _ _ h => exact componentOf_eq_of_linked h
      | refl => rfl
      | symm _ _ _ h => exact h.symm
      | trans _ _ _ _ _ h h' => exact h.trans h'
    exact key (Quotient.exact h)
  · rintro ⟨(x | i | i) | l⟩
    · exact x.1.elim0
    · exact ⟨_, hf i⟩
    · exact ⟨_, (hf i).trans (circleAt_eq_top a c i)⟩
    · exact l.elim0

end Checks.ArcCircles
