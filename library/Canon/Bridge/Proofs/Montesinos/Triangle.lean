/-
The transfer of colourings under the third Reidemeister move.
-/
import Canon.Bridge.Proofs.Montesinos.Moves
import Canon.Bridge.Proofs.Montesinos.TriangleIdentity

/-!
# Colourings under the slide of a triangle

When a triangle is slid, the six outer ends keep their colours and regions, and the upper colour
at the first corner conjugates the whole of the third corner.  The three weights on either side
agree by the identity of `Canon.triangle_identity_odd` and `Canon.triangle_identity_even`.

## Main results

* `Canon.UnorientedDiagram.IsReidemeisterThree.nonempty_colouringTransfer`
-/

namespace Canon

namespace ShadowCocycle

variable {G Y A : Type} [Group G] [MulAction G Y] [AddCommGroup A] {M : InvolutionClass G}
  (Φ : ShadowCocycle M Y A)

/-- A left factor of the four regions is absorbed by the first point. -/
theorem weight_smul (K : G) (r : Fin 4 → G) (h₀ : r 0 * (r 3)⁻¹ ∈ M.carrier)
    (h₃ : r 3 * (r 2)⁻¹ ∈ M.carrier) (h₁ : r 1 * (r 0)⁻¹ ∈ M.carrier) :
    Φ.weight (K • Φ.base) (fun i => K * r i) = Φ.weight Φ.base r := by
  have hconj : ∀ a b : G, K * a * (K * b)⁻¹ = K * (a * b⁻¹) * K⁻¹ := fun a b => by group
  have key : ∀ x u o, u ∈ M.carrier → o ∈ M.carrier →
      Φ.corner (K • Φ.base) (K * x) (K * u * K⁻¹) (K * o * K⁻¹) = Φ.corner Φ.base x u o := by
    intro x u o hu ho
    rw [corner, corner, Φ.axisPoint_conj u hu, Φ.axisPoint_conj o ho, mul_smul, Φ.invariant]
  simp only [weight, hconj, key _ _ _ h₀ h₃, key _ _ _ h₀ h₁]

/-- The point of a conjugate by an involution. -/
theorem axisPoint_conj' {m n : G} (hm : m ∈ M.carrier) (hn : n ∈ M.carrier) :
    Φ.axisPoint (n * m * n) = n • Φ.axisPoint m := by
  have := Φ.axisPoint_conj m hm n
  rwa [M.inv_eq hn] at this

theorem axisPoint_fixed {m : G} (hm : m ∈ M.carrier) : m • Φ.axisPoint m = Φ.axisPoint m := by
  rw [← Φ.axisPoint_conj' hm hm, M.mul_self m hm, one_mul]

/-- The weight at regions given by words in three involutions. -/
theorem weight_triangle (y m p : G) (hy : y ∈ M.carrier) (hm : m ∈ M.carrier)
    (hp : p ∈ M.carrier) :
    Φ.weight Φ.base ![1, y, m * y, m] + Φ.weight Φ.base ![y, 1, p, p * y] +
        Φ.weight Φ.base ![p, 1, m, m * p] =
      Φ.weight Φ.base ![p, p * y, m * p * y, m * p] +
        Φ.weight Φ.base ![m * y, m, m * p, m * p * y] +
        Φ.weight Φ.base ![p * y, y, m * y, m * p * y] ∧
    Φ.weight Φ.base ![1, y, m * y, m] + Φ.weight Φ.base ![y, 1, p, p * y] +
        Φ.weight Φ.base ![1, m, p * m, p] =
      Φ.weight Φ.base ![p, p * y, p * m * y, p * m] +
        Φ.weight Φ.base ![m * y, m, p * m, p * m * y] +
        Φ.weight Φ.base ![y, m * y, p * m * y, p * y] := by
  have iy := M.inv_eq hy
  have im := M.inv_eq hm
  have ip := M.inv_eq hp
  have qy : y * y = 1 := M.mul_self y hy
  have qm : m * m = 1 := M.mul_self m hm
  have qp : p * p = 1 := M.mul_self p hp
  have cy : ∀ z, y * (y * z) = z := fun z => by rw [← mul_assoc, qy, one_mul]
  have cm : ∀ z, m * (m * z) = z := fun z => by rw [← mul_assoc, qm, one_mul]
  have cp : ∀ z, p * (p * z) = z := fun z => by rw [← mul_assoc, qp, one_mul]
  -- the points of the derived involutions
  have a₁ : Φ.axisPoint (m * (y * m)) = m • Φ.axisPoint y := by
    rw [← mul_assoc]; exact Φ.axisPoint_conj' hy hm
  have a₂ : Φ.axisPoint (p * (y * p)) = p • Φ.axisPoint y := by
    rw [← mul_assoc]; exact Φ.axisPoint_conj' hy hp
  have a₃ : Φ.axisPoint (m * (p * m)) = m • Φ.axisPoint p := by
    rw [← mul_assoc]; exact Φ.axisPoint_conj' hp hm
  have a₄ : Φ.axisPoint (p * (m * p)) = p • Φ.axisPoint m := by
    rw [← mul_assoc]; exact Φ.axisPoint_conj' hm hp
  have a₅ : Φ.axisPoint (m * (p * (y * (p * m)))) = m • p • Φ.axisPoint y := by
    rw [← a₂, ← Φ.axisPoint_conj' (by rw [← mul_assoc]; exact M.conj_mem' hy hp) hm]
    simp only [mul_assoc]
  have a₆ : Φ.axisPoint (p * (m * (y * (m * p)))) = p • m • Φ.axisPoint y := by
    rw [← a₁, ← Φ.axisPoint_conj' (by rw [← mul_assoc]; exact M.conj_mem' hy hm) hp]
    simp only [mul_assoc]
  have sy : ∀ z : Y, y • y • z = z := fun z => by rw [smul_smul, qy, one_smul]
  have sm : ∀ z : Y, m • m • z = z := fun z => by rw [smul_smul, qm, one_smul]
  have sp : ∀ z : Y, p • p • z = z := fun z => by rw [smul_smul, qp, one_smul]
  constructor
  · have h := triangle_identity_odd Φ.swap_first Φ.swap_middle Φ.swap_last Φ.degenerate_first
      Φ.closed (ξ := Φ.base) (o := Φ.axisPoint y) (k := Φ.axisPoint p) (s := fun z => y • z)
      (w := fun z => p • z) (u := fun z => m • z) (n := Φ.axisPoint m) sm
      (Φ.axisPoint_fixed hm) (Φ.invariant m)
    simpa only [weight, corner, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      mul_inv_rev, inv_one, iy, im, ip, mul_assoc, cy, cm, cp, qy, qm, qp, one_mul, mul_one,
      one_smul, mul_smul, a₁, a₂, a₃, a₄, a₅, a₆] using h
  · have h := triangle_identity_even Φ.swap_first Φ.swap_middle Φ.swap_last Φ.degenerate_first
      Φ.closed (ξ := Φ.base) (o := Φ.axisPoint y) (n := Φ.axisPoint m) (s := fun z => y • z)
      (u := fun z => m • z) (w := fun z => p • z) (k := Φ.axisPoint p) sp
      (Φ.axisPoint_fixed hp) (Φ.invariant p)
    simpa only [weight, corner, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      mul_inv_rev, inv_one, iy, im, ip, mul_assoc, cy, cm, cp, qy, qm, qp, one_mul, mul_one,
      one_smul, mul_smul, a₁, a₂, a₃, a₄, a₅, a₆] using h

end ShadowCocycle

namespace UnorientedDiagram

variable {D D' : UnorientedDiagram} {a b c : Fin D.numCrossings} {s t u : Fin 4}

/-- The sums of slot numbers that occur at a triangle. -/
theorem slot_arith (x : Fin 4) :
    x + 1 - 1 = x ∧ x + 2 - 1 = x + 1 ∧ x + 3 - 1 = x + 2 ∧ x - 1 = x + 3 ∧
      x + 2 + 1 = x + 3 ∧ x + 2 + 2 = x ∧ x + 2 + 3 = x + 1 := by
  revert x
  decide

/-- The sums of slot numbers read from a slot shifted by one or three. -/
theorem slot_arith' (x : Fin 4) :
    x + 3 + 0 = x + 3 ∧ x + 3 + 1 = x ∧ x + 3 + 2 = x + 1 ∧ x + 3 + 3 = x + 2 := by
  revert x
  decide

namespace IsTriangle

variable (h : D.IsTriangle a b c s t u)
include h

theorem slide_apply :
    D.triangleSlide a b c s t u (a, s + 2) = (b, t) ∧
    D.triangleSlide a b c s t u (b, t) = (a, s + 2) ∧
    D.triangleSlide a b c s t u (a, s) = (b, t + 2) ∧
    D.triangleSlide a b c s t u (b, t + 2) = (a, s) ∧
    D.triangleSlide a b c s t u (b, t + 3) = (c, u) ∧
    D.triangleSlide a b c s t u (c, u) = (b, t + 3) ∧
    D.triangleSlide a b c s t u (b, t + 1) = (c, u + 2) ∧
    D.triangleSlide a b c s t u (c, u + 2) = (b, t + 1) ∧
    D.triangleSlide a b c s t u (c, u + 3) = (a, s + 3) ∧
    D.triangleSlide a b c s t u (a, s + 3) = (c, u + 3) ∧
    D.triangleSlide a b c s t u (c, u + 1) = (a, s + 1) ∧
    D.triangleSlide a b c s t u (a, s + 1) = (c, u + 1) := by
  obtain ⟨hab, hbc, hca, -⟩ := h
  have d : ∀ x : Fin 4, x ≠ x + 1 ∧ x ≠ x + 2 ∧ x ≠ x + 3 ∧ x + 1 ≠ x + 2 ∧ x + 1 ≠ x + 3 ∧
      x + 2 ≠ x + 3 := by decide
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := d s
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := d t
  obtain ⟨u1, u2, u3, u4, u5, u6⟩ := d u
  simp only [triangleSlide, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Prod.mk.injEq, hab,
    hab.symm, hbc, hbc.symm, hca, hca.symm, s1, s2, s3, s4, s5, s6, s1.symm, s2.symm, s3.symm,
    s4.symm, s5.symm, s6.symm, t1, t2, t3, t4, t5, t6, t1.symm, t2.symm, t3.symm, t4.symm,
    t5.symm, t6.symm, u1, u2, u3, u4, u5, u6, u1.symm, u2.symm, u3.symm, u4.symm, u5.symm,
    u6.symm, and_false, false_and, and_self, if_true, if_false]

omit h in
/-- Off the three corners the slide does nothing. -/
theorem slide_apply_of_ne {x : Fin D.numCrossings × Fin 4} (ha : x.1 ≠ a) (hb : x.1 ≠ b)
    (hc : x.1 ≠ c) : D.triangleSlide a b c s t u x = x := by
  have : ∀ j, x.1 ≠ j → ∀ k, x ≠ (j, k) := fun j hj k e => hj (e ▸ rfl)
  simp [triangleSlide, Equiv.swap_apply_def, this a ha, this b hb, this c hc]

theorem slide_slide (x : Fin D.numCrossings × Fin 4) :
    D.triangleSlide a b c s t u (D.triangleSlide a b c s t u x) = x := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12⟩ := h.slide_apply
  obtain ⟨j, k⟩ := x
  by_cases ha : j = a
  · subst ha
    obtain ⟨i, rfl⟩ : ∃ i, k = s + i := ⟨k - s, (add_sub_cancel s k).symm⟩
    fin_cases i <;> simp [p1, p2, p3, p4, p9, p10, p11, p12]
  by_cases hb : j = b
  · subst hb
    obtain ⟨i, rfl⟩ : ∃ i, k = t + i := ⟨k - t, (add_sub_cancel t k).symm⟩
    fin_cases i <;> simp [p1, p2, p3, p4, p5, p6, p7, p8]
  by_cases hc : j = c
  · subst hc
    obtain ⟨i, rfl⟩ : ∃ i, k = u + i := ⟨k - u, (add_sub_cancel u k).symm⟩
    fin_cases i <;> simp [p5, p6, p7, p8, p9, p10, p11, p12]
  have e := slide_apply_of_ne (s := s) (t := t) (u := u) (x := (j, k)) ha hb hc
  rw [e, e]

end IsTriangle

/-- The colours after the slide, at the slots of the code before it. -/
def slideColour {G : Type} [Group G] (D : UnorientedDiagram) (a b c : Fin D.numCrossings)
    (s t u : Fin 4) (C : Fin D.numCrossings × Fin 4 → G) (x : Fin D.numCrossings × Fin 4) : G :=
  if x = (a, s + 1) ∨ x = (c, u + 3) then C (a, 1) * C (c, u + 3) * C (a, 1)
  else if x = (b, t + 3) ∨ x = (c, u + 2) then C (a, 1) * C (c, u + 2) * C (a, 1)
  else C (D.triangleSlide a b c s t u x)

/-- The new code seen on the crossings of the old one. -/
def IsSlideOf (D : UnorientedDiagram) (a b c : Fin D.numCrossings) (s t u : Fin 4)
    (D' : UnorientedDiagram) (e : Fin D.numCrossings ≃ Fin D'.numCrossings) : Prop :=
  D.IsTriangle a b c s t u ∧
    ∀ x, Prod.map e id (D.triangleSlide a b c s t u (D.edge x)) =
      D'.edge (Prod.map e id (D.triangleSlide a b c s t u x))

namespace IsTriangle

variable (h : D.IsTriangle a b c s t u) {G : Type} [Group G] {M : InvolutionClass G}
  (C : D.Colouring M)
include h

/-- The colours of the two upper strands at the first two corners. -/
theorem upper_colour :
    C.slot (a, s) = C.slot (a, 1) ∧ C.slot (a, s + 2) = C.slot (a, 1) ∧
      C.slot (b, t) = C.slot (a, 1) ∧ C.slot (b, t + 2) = C.slot (a, 1) := by
  obtain ⟨-, -, -, e₁, -, -, hs, ht⟩ := h
  have odd : ∀ x : Fin 4, (x : ℕ) % 2 = 1 → ¬ IsLowerSlot x ∧ ¬ IsLowerSlot (x + 2) := by decide
  have h₁ := C.slot_eq_of_not_lower a (odd s hs).1
  have h₂ := C.slot_eq_of_not_lower b (odd t ht).1
  have h₃ : C.slot (b, 1) = C.slot (a, 1) := by rw [← h₁, ← h₂, ← e₁, C.slot_edge]
  exact ⟨h₁, C.slot_eq_of_not_lower a (odd s hs).2, h₂.trans h₃,
    (C.slot_eq_of_not_lower b (odd t ht).2).trans h₃⟩

/-- The slid colours at the twelve slots. -/
theorem slideColour_apply :
    let f := D.slideColour a b c s t u C.slot
    (f (a, s) = C.slot (a, 1) ∧ f (a, s + 1) = C.slot (a, 1) * C.slot (c, u + 3) * C.slot (a, 1) ∧
      f (a, s + 2) = C.slot (a, 1) ∧ f (a, s + 3) = C.slot (c, u + 3)) ∧
    (f (b, t) = C.slot (a, 1) ∧ f (b, t + 1) = C.slot (c, u + 2) ∧ f (b, t + 2) = C.slot (a, 1) ∧
      f (b, t + 3) = C.slot (a, 1) * C.slot (c, u + 2) * C.slot (a, 1)) ∧
    ∀ k, f (c, k) = C.slot (a, 1) * C.slot (c, k) * C.slot (a, 1) := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12⟩ := h.slide_apply
  obtain ⟨ya, ya2, yb, yb2⟩ := h.upper_colour C
  obtain ⟨hab, hbc, hca, e₁, e₂, e₃, hs, ht⟩ := id h
  have d : ∀ x : Fin 4, x ≠ x + 1 ∧ x ≠ x + 2 ∧ x ≠ x + 3 ∧ x + 1 ≠ x + 2 ∧ x + 1 ≠ x + 3 ∧
      x + 2 ≠ x + 3 := by decide
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := d s
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := d t
  obtain ⟨u1, u2, u3, u4, u5, u6⟩ := d u
  have oddlow : ∀ x : Fin 4, (x : ℕ) % 2 = 1 → IsLowerSlot (x + 1) ∧ IsLowerSlot (x + 3) := by
    decide
  have hu0 : C.slot (b, t + 3) = C.slot (a, 1) * C.slot (c, u) * C.slot (a, 1) := by
    have k := C.slot_opposite_eq b (t + 1)
    rw [if_pos (oddlow t ht).1, ← C.slot_edge (b, t + 1), e₂,
      (C.slot_eq_of_not_lower b
        ((show ∀ x : Fin 4, (x : ℕ) % 2 = 1 → ¬ IsLowerSlot x by decide) t ht)).symm, yb] at k
    rwa [(show ∀ x : Fin 4, x + 1 + 2 = x + 3 by decide) t] at k
  have hu1 : C.slot (a, s + 1) = C.slot (a, 1) * C.slot (c, u + 1) * C.slot (a, 1) := by
    have k := C.slot_opposite_eq a (s + 3)
    rw [if_pos (oddlow s hs).2, ← C.slot_edge (a, s + 3), ← e₃, D.edge_edge] at k
    rwa [(show ∀ x : Fin 4, x + 3 + 2 = x + 1 by decide) s] at k
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, fun k => ?_⟩
  case refine_9 =>
    obtain ⟨i, rfl⟩ : ∃ i, k = u + i := ⟨k - u, (add_sub_cancel u k).symm⟩
    fin_cases i
    · simp [slideColour, hbc.symm, hca, u2, u3, p6, hu0]
    · simp [slideColour, hbc.symm, hca, u4, u5, p11, hu1]
    · simp [slideColour, hbc.symm, hca, u6]
    · simp [slideColour]
  all_goals
    simp [slideColour, hab, hab.symm, hbc, hca.symm, s1, s5.symm, t3, t5, t6,
      p1, p2, p3, p4, p7, p10, ya, ya2, yb, yb2]

end IsTriangle

/-- The slid code carries the reversed triangle. -/
theorem IsSlideOf.reverse {e : Fin D.numCrossings ≃ Fin D'.numCrossings}
    (h : D.IsSlideOf a b c s t u D' e) :
    D'.IsSlideOf (e a) (e b) (e c) (s + 2) (t + 2) (u + 2) D e.symm := by
  obtain ⟨ht, hm⟩ := h
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12⟩ := ht.slide_apply
  obtain ⟨hab, hbc, hca, e₁, e₂, e₃, hs, htp⟩ := id ht
  obtain ⟨-, -, -, -, s5, s6, s7⟩ := slot_arith s
  obtain ⟨-, -, -, -, t5, t6, t7⟩ := slot_arith t
  obtain ⟨-, -, -, -, u5, u6, u7⟩ := slot_arith u
  have k₁ := hm (a, s)
  have k₂ := hm (b, t + 1)
  have k₃ := hm (c, u + 1)
  rw [e₁, p2, p3] at k₁
  rw [e₂, p6, p7] at k₂
  rw [e₃, p10, p11] at k₃
  have ht' : D'.IsTriangle (e a) (e b) (e c) (s + 2) (t + 2) (u + 2) := by
    refine ⟨e.injective.ne hab, e.injective.ne hbc, e.injective.ne hca, ?_, ?_, ?_, ?_, ?_⟩
    · have := congrArg D'.edge k₁
      rwa [D'.edge_edge] at this
    · have := congrArg D'.edge k₂
      rw [D'.edge_edge] at this
      rw [t5]
      exact this
    · have := congrArg D'.edge k₃
      rw [D'.edge_edge] at this
      rw [u5, s7]
      exact this
    · revert hs; clear * -; revert s; decide
    · revert htp; clear * -; revert t; decide
  refine ⟨ht', fun y => ?_⟩
  -- the reversed slide is the slide read on the new names
  have hslide : ∀ x, D'.triangleSlide (e a) (e b) (e c) (s + 2) (t + 2) (u + 2) (Prod.map e id x) =
      Prod.map e id (D.triangleSlide a b c s t u x) := by
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12⟩ := ht'.slide_apply
    rw [s6] at q1 q2
    rw [t6] at q3 q4
    rw [t7] at q5 q6
    rw [t5, u6] at q7 q8
    rw [u7, s7] at q9 q10
    rw [u5, s5] at q11 q12
    intro x
    obtain ⟨j, k⟩ := x
    by_cases hja : j = a
    · subst hja
      obtain ⟨i, rfl⟩ : ∃ i, k = s + i := ⟨k - s, (add_sub_cancel s k).symm⟩
      fin_cases i <;> simp [p1, p3, p10, p12, q1, q3, q10, q12]
    by_cases hjb : j = b
    · subst hjb
      obtain ⟨i, rfl⟩ : ∃ i, k = t + i := ⟨k - t, (add_sub_cancel t k).symm⟩
      fin_cases i <;> simp [p2, p4, p5, p7, q2, q4, q5, q7]
    by_cases hjc : j = c
    · subst hjc
      obtain ⟨i, rfl⟩ : ∃ i, k = u + i := ⟨k - u, (add_sub_cancel u k).symm⟩
      fin_cases i <;> simp [p6, p8, p9, p11, q6, q8, q9, q11]
    rw [IsTriangle.slide_apply_of_ne (x := (j, k)) hja hjb hjc,
      IsTriangle.slide_apply_of_ne (D := D') (x := Prod.map e id (j, k)) (e.injective.ne hja)
        (e.injective.ne hjb) (e.injective.ne hjc)]
  obtain ⟨x, rfl⟩ : ∃ x, y = Prod.map e id (D.triangleSlide a b c s t u x) :=
    ⟨D.triangleSlide a b c s t u (Prod.map e.symm id y), by
      rw [ht.slide_slide]; simp [Prod.map]⟩
  have hback : ∀ z : Fin D.numCrossings × Fin 4, Prod.map e.symm id (Prod.map e id z) = z := fun z => by simp [Prod.map]
  rw [← hm, hslide, hslide, ht.slide_slide, ht.slide_slide, hback, hback]

namespace IsSlideOf

variable {e : Fin D.numCrossings ≃ Fin D'.numCrossings} (h : D.IsSlideOf a b c s t u D' e)
  {G : Type} [Group G] {M : InvolutionClass G}
include h

theorem slideColour_edge (C : D.Colouring M) (x : Fin D.numCrossings × Fin 4) :
    D.slideColour a b c s t u C.slot (D.triangleSlide a b c s t u (D.edge x)) =
      D.slideColour a b c s t u C.slot (D.triangleSlide a b c s t u x) := by
  obtain ⟨ht, -⟩ := h
  obtain ⟨⟨fa, fa1, fa2, fa3⟩, ⟨fb, fb1, fb2, fb3⟩, fc⟩ := ht.slideColour_apply C
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12⟩ := ht.slide_apply
  obtain ⟨-, -, -, e₁, e₂, e₃, -, -⟩ := id ht
  have e₁' : D.edge (b, t) = (a, s) := by rw [← e₁, D.edge_edge]
  have e₂' : D.edge (c, u) = (b, t + 1) := by rw [← e₂, D.edge_edge]
  have e₃' : D.edge (a, s + 3) = (c, u + 1) := by rw [← e₃, D.edge_edge]
  -- away from the inner edges the slid colour is the old one
  have hout : ∀ z, z ≠ (c, u + 1) → z ≠ (a, s + 3) → z ≠ (c, u) → z ≠ (b, t + 1) →
      D.slideColour a b c s t u C.slot (D.triangleSlide a b c s t u z) = C.slot z := by
    intro z z₁ z₂ z₃ z₄
    have hne : ∀ w, z ≠ D.triangleSlide a b c s t u w → D.triangleSlide a b c s t u z ≠ w :=
      fun w hw e => hw (by rw [← e, ht.slide_slide])
    have n₁ := hne (a, s + 1) (by rw [p12]; exact z₁)
    have n₂ := hne (c, u + 3) (by rw [p9]; exact z₂)
    have n₃ := hne (b, t + 3) (by rw [p5]; exact z₃)
    have n₄ := hne (c, u + 2) (by rw [p8]; exact z₄)
    simp [slideColour, n₁, n₂, n₃, n₄, ht.slide_slide]
  by_cases x₁ : x = (c, u + 1)
  · subst x₁
    rw [e₃, p10, p11, fc, fa1]
  by_cases x₂ : x = (a, s + 3)
  · subst x₂
    rw [e₃', p11, p10, fc, fa1]
  by_cases x₃ : x = (c, u)
  · subst x₃
    rw [e₂', p7, p6, fc, fb3]
  by_cases x₄ : x = (b, t + 1)
  · subst x₄
    rw [e₂, p6, p7, fc, fb3]
  have hx : ∀ w w', D.edge w' = w → x ≠ w' → D.edge x ≠ w := fun w w' hw hne e =>
    hne (D.edge.injective (e.trans hw.symm))
  rw [hout x x₁ x₂ x₃ x₄, hout _ (hx _ _ e₃' x₂) (hx _ _ e₃ x₁) (hx _ _ e₂ x₄)
    (hx _ _ e₂' x₃), C.slot_edge]

theorem slideColour_rule (C : D.Colouring M) (j : Fin D.numCrossings) :
    D.slideColour a b c s t u C.slot (j, 1) = D.slideColour a b c s t u C.slot (j, 3) ∧
      D.slideColour a b c s t u C.slot (j, 2) = D.slideColour a b c s t u C.slot (j, 1) *
        D.slideColour a b c s t u C.slot (j, 0) * D.slideColour a b c s t u C.slot (j, 1) := by
  obtain ⟨ht, -⟩ := h
  obtain ⟨⟨fa, fa1, fa2, fa3⟩, ⟨fb, fb1, fb2, fb3⟩, fc⟩ := ht.slideColour_apply C
  obtain ⟨-, -, -, -, -, -, hs, htp⟩ := id ht
  have hy := M.mul_self _ (C.slot_mem (a, 1))
  have twice : ∀ z, C.slot (a, 1) * (C.slot (a, 1) * z * C.slot (a, 1)) * C.slot (a, 1) = z :=
    fun z => by
      simp only [← mul_assoc, hy, one_mul]
      rw [mul_assoc, hy, mul_one]
  -- a crossing with one colour on the strand through an odd slot
  have rule : ∀ (f : Fin 4 → G) (k : Fin 4), (k : ℕ) % 2 = 1 → f k = C.slot (a, 1) →
      f (k + 2) = C.slot (a, 1) → f (k + 1) = C.slot (a, 1) * f (k + 3) * C.slot (a, 1) →
        f 1 = f 3 ∧ f 2 = f 1 * f 0 * f 1 := by
    intro f k hk h₀ h₂ h₁
    fin_cases k <;> simp at hk
    · exact ⟨h₀.trans h₂.symm, h₁.trans (by rw [show f 1 = C.slot (a, 1) from h₀]; rfl)⟩
    · refine ⟨h₂.trans h₀.symm, ?_⟩
      rw [show f 1 = C.slot (a, 1) from h₂,
        show f 0 = C.slot (a, 1) * f 2 * C.slot (a, 1) from h₁, twice]
  by_cases ha : j = a
  · subst j
    exact rule (fun k => D.slideColour a b c s t u C.slot (a, k)) s hs fa fa2 (by rw [fa1, fa3])
  by_cases hb : j = b
  · subst j
    refine rule (fun k => D.slideColour a b c s t u C.slot (b, k)) t htp fb fb2 ?_
    rw [fb3, twice, fb1]
  by_cases hc : j = c
  · subst j
    rw [fc, fc, fc, fc, ← C.slot_over c, C.slot_under c]
    refine ⟨rfl, ?_⟩
    simp only [mul_assoc]
    simp only [← mul_assoc (C.slot (a, 1)) (C.slot (a, 1)), hy, one_mul]
  have hj : ∀ k, D.slideColour a b c s t u C.slot (j, k) = C.slot (j, k) := fun k => by
    simp [slideColour, ha, hb, hc, IsTriangle.slide_apply_of_ne (x := (j, k)) ha hb hc]
  rw [hj, hj, hj, hj]
  exact ⟨C.slot_over j, C.slot_under j⟩

omit h in
theorem slideColour_mem_closure (C : D.Colouring M) (x : Fin D.numCrossings × Fin 4) :
    D.slideColour a b c s t u C.slot x ∈ Subgroup.closure C.colours := by
  have hm : ∀ z, C.slot z ∈ Subgroup.closure C.colours := fun z =>
    Subgroup.subset_closure (.inl ⟨z, rfl⟩)
  unfold slideColour
  split_ifs
  exacts [Subgroup.mul_mem _ (Subgroup.mul_mem _ (hm _) (hm _)) (hm _),
    Subgroup.mul_mem _ (Subgroup.mul_mem _ (hm _) (hm _)) (hm _), hm _]

/-- The colouring of the slid code. -/
def slide (hfree : D'.numFreeCircles = D.numFreeCircles) (C : D.Colouring M) :
    D'.Colouring M where
  slot y := D.slideColour a b c s t u C.slot (Prod.map e.symm id y)
  circle i := C.circle (Fin.cast hfree i)
  slot_mem y := by
    unfold slideColour
    split_ifs
    exacts [M.conj_mem' (C.slot_mem _) (C.slot_mem _), M.conj_mem' (C.slot_mem _) (C.slot_mem _),
      C.slot_mem _]
  circle_mem i := C.circle_mem _
  slot_edge y := by
    obtain ⟨x, rfl⟩ : ∃ x, y = Prod.map e id (D.triangleSlide a b c s t u x) :=
      ⟨D.triangleSlide a b c s t u (Prod.map e.symm id y), by
        rw [h.1.slide_slide]; simp [Prod.map]⟩
    rw [← h.2]
    simpa [Prod.map] using h.slideColour_edge C x
  slot_over j := (h.slideColour_rule C (e.symm j)).1
  slot_under j := (h.slideColour_rule C (e.symm j)).2

theorem slide_slide' (hfree : D'.numFreeCircles = D.numFreeCircles) (C : D.Colouring M) :
    h.reverse.slide hfree.symm (h.slide hfree C) = C := by
  obtain ⟨ht, -⟩ := id h
  obtain ⟨⟨fa, fa1, fa2, fa3⟩, ⟨fb, fb1, fb2, fb3⟩, fc⟩ := ht.slideColour_apply C
  obtain ⟨⟨ga, ga1, ga2, ga3⟩, ⟨gb, gb1, gb2, gb3⟩, gc⟩ :=
    h.reverse.1.slideColour_apply (h.slide hfree C)
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12⟩ := ht.slide_apply
  obtain ⟨ya, ya2, yb, yb2⟩ := ht.upper_colour C
  obtain ⟨-, -, -, -, -, -, hs, htp⟩ := id ht
  obtain ⟨-, -, -, -, s5, s6, s7⟩ := slot_arith s
  obtain ⟨-, -, -, -, t5, t6, t7⟩ := slot_arith t
  obtain ⟨-, -, -, -, u5, u6, u7⟩ := slot_arith u
  rw [s6] at ga2
  rw [t6] at gb2
  rw [s5] at ga1
  rw [s7] at ga3
  rw [t5] at gb1
  rw [t7] at gb3
  -- the upper colour is kept
  have hY : (h.slide hfree C).slot (e a, 1) = C.slot (a, 1) := by
    show D.slideColour a b c s t u C.slot (e.symm (e a), 1) = _
    rw [Equiv.symm_apply_apply]
    rcases (show ∀ x : Fin 4, (x : ℕ) % 2 = 1 → x = 1 ∨ x = 3 by decide) s hs with rfl | rfl
    · exact fa
    · exact fa2
  have hval : ∀ x, (h.slide hfree C).slot (e x.1, x.2) = D.slideColour a b c s t u C.slot x :=
    fun x => by simp [slide, Prod.map]
  have hy := M.mul_self _ (C.slot_mem (a, 1))
  have twice : ∀ z, C.slot (a, 1) * (C.slot (a, 1) * z * C.slot (a, 1)) * C.slot (a, 1) = z :=
    fun z => by
      simp only [← mul_assoc, hy, one_mul]
      rw [mul_assoc, hy, mul_one]
  refine Colouring.ext (funext fun x => ?_) (funext fun i => rfl)
  show D'.slideColour (e a) (e b) (e c) (s + 2) (t + 2) (u + 2) (h.slide hfree C).slot
    (e x.1, x.2) = C.slot x
  set g := D'.slideColour (e a) (e b) (e c) (s + 2) (t + 2) (u + 2) (h.slide hfree C).slot
    with hg
  obtain ⟨j, k⟩ := x
  show g (e j, k) = C.slot (j, k)
  have hlow : C.slot (b, t + 3) = C.slot (a, 1) * C.slot (c, u) * C.slot (a, 1) ∧
      C.slot (a, s + 1) = C.slot (a, 1) * C.slot (c, u + 1) * C.slot (a, 1) ∧
      C.slot (a, s + 3) = C.slot (c, u + 1) ∧ C.slot (b, t + 1) = C.slot (c, u) := by
    have k₁ := fc u
    have k₂ := fc (u + 1)
    obtain ⟨hab, hbc, hca, -, e₂, e₃, -, -⟩ := id ht
    have d : ∀ x : Fin 4, x ≠ x + 2 ∧ x ≠ x + 3 ∧ x + 1 ≠ x + 2 ∧ x + 1 ≠ x + 3 := by decide
    obtain ⟨u2, u3, u4, u5⟩ := d u
    simp [slideColour, hca, hbc.symm, u2, u3, u4, u5, p6, p11] at k₁ k₂
    exact ⟨k₁, k₂, (e₃ ▸ C.slot_edge (c, u + 1)), (e₂ ▸ C.slot_edge (b, t + 1)).symm⟩
  by_cases ha : j = a
  · subst j
    obtain ⟨i, rfl⟩ : ∃ i, k = s + i := ⟨k - s, (add_sub_cancel s k).symm⟩
    fin_cases i
    · show g (e a, s + 0) = C.slot (a, s + 0)
      rw [add_zero, ga2, hY, ya]
    · show g (e a, s + 1) = C.slot (a, s + 1)
      rw [ga3, hval (c, u + 2 + 3), u7, fc, hlow.2.1]
    · show g (e a, s + 2) = C.slot (a, s + 2)
      rw [ga, hY, ya2]
    · show g (e a, s + 3) = C.slot (a, s + 3)
      rw [ga1, hY, hval (c, u + 2 + 3), u7, fc, twice, hlow.2.2.1]
  by_cases hb : j = b
  · subst j
    obtain ⟨i, rfl⟩ : ∃ i, k = t + i := ⟨k - t, (add_sub_cancel t k).symm⟩
    fin_cases i
    · show g (e b, t + 0) = C.slot (b, t + 0)
      rw [add_zero, gb2, hY, yb]
    · show g (e b, t + 1) = C.slot (b, t + 1)
      rw [gb3, hY, hval (c, u + 2 + 2), u6, fc, twice, hlow.2.2.2]
    · show g (e b, t + 2) = C.slot (b, t + 2)
      rw [gb, hY, yb2]
    · show g (e b, t + 3) = C.slot (b, t + 3)
      rw [gb1, hval (c, u + 2 + 2), u6, fc, hlow.1]
  by_cases hc : j = c
  · subst j
    rw [gc, hY, hval (c, k), fc, twice]
  have n : ∀ w, (e j, k) ≠ (e a, w) ∧ (e j, k) ≠ (e b, w) ∧ (e j, k) ≠ (e c, w) := fun w =>
    ⟨fun q => ha (e.injective (congrArg Prod.fst q)),
      fun q => hb (e.injective (congrArg Prod.fst q)),
      fun q => hc (e.injective (congrArg Prod.fst q))⟩
  have hid := IsTriangle.slide_apply_of_ne (D := D') (s := s + 2) (t := t + 2) (u := u + 2)
    (x := (e j, k)) (e.injective.ne ha) (e.injective.ne hb) (e.injective.ne hc)
  rw [hg, slideColour, if_neg (by simp [n]), if_neg (by simp [n]), hid, hval (j, k), slideColour,
    if_neg (by simp [ha, hc]), if_neg (by simp [hb, hc]),
    IsTriangle.slide_apply_of_ne (x := (j, k)) ha hb hc]

theorem closure_colours_slide (hfree : D'.numFreeCircles = D.numFreeCircles)
    (C : D.Colouring M) :
    Subgroup.closure (h.slide hfree C).colours = Subgroup.closure C.colours := by
  have key : ∀ {E E' : UnorientedDiagram} {a b c : Fin E.numCrossings} {s t u : Fin 4}
      {e : Fin E.numCrossings ≃ Fin E'.numCrossings} (h : E.IsSlideOf a b c s t u E' e)
      (hfree : E'.numFreeCircles = E.numFreeCircles) (C : E.Colouring M),
      Subgroup.closure (h.slide hfree C).colours ≤ Subgroup.closure C.colours := by
    intro E E' a b c s t u e h hfree C
    rw [Subgroup.closure_le]
    rintro _ (⟨y, rfl⟩ | ⟨i, rfl⟩)
    · exact slideColour_mem_closure C _
    · exact Subgroup.subset_closure (.inr ⟨_, rfl⟩)
  refine le_antisymm (key h hfree C) ?_
  calc Subgroup.closure C.colours
      = Subgroup.closure (h.reverse.slide hfree.symm (h.slide hfree C)).colours := by
        rw [h.slide_slide']
    _ ≤ _ := key h.reverse hfree.symm _

end IsSlideOf

/-- The regions after the slide, at the slots of the code before it. -/
def slideRegion {G : Type} [Group G] (D : UnorientedDiagram) (a b c : Fin D.numCrossings)
    (s t u : Fin 4) (y : G) (R : Fin D.numCrossings × Fin 4 → G)
    (x : Fin D.numCrossings × Fin 4) : G :=
  if x = (a, s + 1) ∨ x = (b, t + 2) ∨ x = (c, u + 2) then R (c, u + 2) * y
  else if x = (a, s + 2) then R (c, u + 2)
  else if x = (b, t + 3) then R (a, s + 1)
  else if x = (c, u + 3) then R (b, t + 2)
  else R (D.triangleSlide a b c s t u x)

namespace IsTriangle

variable (h : D.IsTriangle a b c s t u) {G : Type} [Group G] {M : InvolutionClass G}
  (C : D.Colouring M) {R : Fin D.numCrossings × Fin 4 → G} (hR : C.IsRegion R)
include h

/-- The slid regions at the twelve slots. -/
theorem slideRegion_apply (R : Fin D.numCrossings × Fin 4 → G) :
    let f := D.slideRegion a b c s t u (C.slot (a, 1)) R
    (f (a, s) = R (b, t + 2) ∧ f (a, s + 1) = R (c, u + 2) * C.slot (a, 1) ∧
      f (a, s + 2) = R (c, u + 2) ∧ f (a, s + 3) = R (c, u + 3)) ∧
    (f (b, t) = R (a, s + 2) ∧ f (b, t + 1) = R (c, u + 2) ∧
      f (b, t + 2) = R (c, u + 2) * C.slot (a, 1) ∧ f (b, t + 3) = R (a, s + 1)) ∧
    (f (c, u) = R (b, t + 3) ∧ f (c, u + 1) = R (a, s + 1) ∧
      f (c, u + 2) = R (c, u + 2) * C.slot (a, 1) ∧ f (c, u + 3) = R (b, t + 2)) := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12⟩ := h.slide_apply
  obtain ⟨hab, hbc, hca, -⟩ := id h
  have d : ∀ x : Fin 4, x ≠ x + 1 ∧ x ≠ x + 2 ∧ x ≠ x + 3 ∧ x + 1 ≠ x + 2 ∧ x + 1 ≠ x + 3 ∧
      x + 2 ≠ x + 3 := by decide
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := d s
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := d t
  obtain ⟨u1, u2, u3, u4, u5, u6⟩ := d u
  simp [slideRegion, hab, hab.symm, hbc, hbc.symm, hca, hca.symm, s1, s2, s4.symm, s5.symm,
    s6.symm, t2, t3, t4, t5, t6.symm, u2, u3, u4, u5, u6.symm, p2, p3, p6, p7, p10, p11]

include hR in
/-- The equations between the regions at a triangle. -/
theorem region_eqs :
    (R (b, t) = R (a, s + 3) ∧ R (c, u) = R (b, t) ∧ R (a, s) = R (b, t + 3) ∧
      R (b, t + 1) = R (c, u + 3) ∧ R (c, u + 1) = R (a, s + 2)) ∧
    (R (a, s) = R (a, s + 3) * C.slot (a, 1) ∧ R (a, s + 2) = R (a, s + 1) * C.slot (a, 1) ∧
      R (b, t + 2) = R (b, t + 1) * C.slot (a, 1) ∧
      R (c, u + 1) = R (c, u) * C.slot (c, u + 1) ∧
      R (c, u + 2) = R (c, u + 1) * C.slot (c, u + 2) ∧
      R (c, u + 3) = R (c, u + 2) * C.slot (c, u + 3)) := by
  obtain ⟨ya, ya2, yb, yb2⟩ := h.upper_colour C
  obtain ⟨-, -, -, e₁, e₂, e₃, -, -⟩ := h
  have e₁' : D.edge (b, t) = (a, s) := by rw [← e₁, D.edge_edge]
  have e₂' : D.edge (c, u) = (b, t + 1) := by rw [← e₂, D.edge_edge]
  have e₃' : D.edge (a, s + 3) = (c, u + 1) := by rw [← e₃, D.edge_edge]
  have hp : ∀ (j : Fin D.numCrossings) (x : Fin 4),
      D.prevSlot (j, x) = (j, x + 3) ∧ D.prevSlot (j, x + 1) = (j, x) ∧
        D.prevSlot (j, x + 2) = (j, x + 1) ∧ D.prevSlot (j, x + 3) = (j, x + 2) := fun j x => by
    obtain ⟨q₁, q₂, q₃, q₄, -⟩ := slot_arith x
    simp [prevSlot, q₁, q₂, q₃, q₄]
  have k₁ := hR.2 (a, s)
  have k₂ := hR.2 (b, t + 1)
  have k₃ := hR.2 (b, t)
  have k₄ := hR.2 (c, u)
  have k₅ := hR.2 (a, s + 3)
  have n₁ := hR.1 (a, s)
  have n₂ := hR.1 (a, s + 2)
  have n₃ := hR.1 (b, t + 2)
  have n₄ := hR.1 (c, u + 1)
  have n₅ := hR.1 (c, u + 2)
  have n₆ := hR.1 (c, u + 3)
  rw [e₁, (hp a s).1] at k₁
  rw [e₂, (hp b t).2.1] at k₂
  rw [e₁', (hp b t).1] at k₃
  rw [e₂', (hp c u).1] at k₄
  rw [e₃', (hp a s).2.2.2] at k₅
  rw [(hp a s).1, ya] at n₁
  rw [(hp a s).2.2.1, ya2] at n₂
  rw [(hp b t).2.2.1, yb2] at n₃
  rw [(hp c u).2.1] at n₄
  rw [(hp c u).2.2.1] at n₅
  rw [(hp c u).2.2.2] at n₆
  exact ⟨⟨k₁, k₂, k₃, k₄, k₅⟩, n₁, n₂, n₃, n₄, n₅, n₆⟩

end IsTriangle

namespace IsSlideOf

variable {e : Fin D.numCrossings ≃ Fin D'.numCrossings} (h : D.IsSlideOf a b c s t u D' e)
  {G : Type} [Group G] {M : InvolutionClass G}
include h

theorem isRegion_slide (hfree : D'.numFreeCircles = D.numFreeCircles) (C : D.Colouring M)
    {R : Fin D.numCrossings × Fin 4 → G} (hR : C.IsRegion R) :
    (h.slide hfree C).IsRegion fun y =>
      D.slideRegion a b c s t u (C.slot (a, 1)) R (Prod.map e.symm id y) := by
  obtain ⟨ht, hm⟩ := id h
  obtain ⟨⟨ga, ga1, ga2, ga3⟩, ⟨gb, gb1, gb2, gb3⟩, gc, gc1, gc2, gc3⟩ := ht.slideRegion_apply C R
  obtain ⟨⟨fa, fa1, fa2, fa3⟩, ⟨fb, fb1, fb2, fb3⟩, fc⟩ := ht.slideColour_apply C
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12⟩ := ht.slide_apply
  obtain ⟨⟨k₁, k₂, k₃, k₄, k₅⟩, n₁, n₂, n₃, n₄, n₅, n₆⟩ := ht.region_eqs C hR
  obtain ⟨-, -, -, e₁, e₂, e₃, -, -⟩ := id ht
  have e₁' : D.edge (b, t) = (a, s) := by rw [← e₁, D.edge_edge]
  have e₂' : D.edge (c, u) = (b, t + 1) := by rw [← e₂, D.edge_edge]
  have e₃' : D.edge (a, s + 3) = (c, u + 1) := by rw [← e₃, D.edge_edge]
  have hy := M.mul_self _ (C.slot_mem (a, 1))
  have cy : ∀ z, C.slot (a, 1) * (C.slot (a, 1) * z) = z := fun z => by
    rw [← mul_assoc, hy, one_mul]
  set f := D.slideRegion a b c s t u (C.slot (a, 1)) R with hf
  set g := D.slideColour a b c s t u C.slot with hg
  have hp : ∀ (j : Fin D.numCrossings) (x : Fin 4),
      D.prevSlot (j, x) = (j, x + 3) ∧ D.prevSlot (j, x + 1) = (j, x) ∧
        D.prevSlot (j, x + 2) = (j, x + 1) ∧ D.prevSlot (j, x + 3) = (j, x + 2) := fun j x => by
    obtain ⟨q₁, q₂, q₃, q₄, -⟩ := slot_arith x
    simp [prevSlot, q₁, q₂, q₃, q₄]
  -- away from the corners nothing changes
  have hfar : ∀ j, j ≠ a → j ≠ b → j ≠ c → ∀ k, f (j, k) = R (j, k) ∧
      g (j, k) = C.slot (j, k) := fun j ha hb hc k => by
    simp [hf, hg, slideRegion, slideColour, ha, hb, hc,
      IsTriangle.slide_apply_of_ne (x := (j, k)) ha hb hc]
  -- the nodes
  have node : ∀ x, f x = f (D.prevSlot x) * g x := by
    intro x
    obtain ⟨j, k⟩ := x
    by_cases ha : j = a
    · subst j
      obtain ⟨i, rfl⟩ : ∃ i, k = s + i := ⟨k - s, (add_sub_cancel s k).symm⟩
      fin_cases i
      · show f (a, s + 0) = f (D.prevSlot (a, s + 0)) * g (a, s + 0)
        rw [add_zero, (hp a s).1, ga, ga3, fa, n₃, k₄]
      · show f (a, s + 1) = f (D.prevSlot (a, s + 1)) * g (a, s + 1)
        rw [(hp a s).2.1, ga1, ga, fa1, n₃, k₄, n₆]
        simp only [mul_assoc, cy]
        rw [← mul_assoc (C.slot (c, u + 3)), M.mul_self _ (C.slot_mem _), one_mul]
      · show f (a, s + 2) = f (D.prevSlot (a, s + 2)) * g (a, s + 2)
        rw [(hp a s).2.2.1, ga2, ga1, fa2, mul_assoc, hy, mul_one]
      · show f (a, s + 3) = f (D.prevSlot (a, s + 3)) * g (a, s + 3)
        rw [(hp a s).2.2.2, ga3, ga2, fa3, n₆]
    by_cases hb : j = b
    · subst j
      obtain ⟨i, rfl⟩ : ∃ i, k = t + i := ⟨k - t, (add_sub_cancel t k).symm⟩
      fin_cases i
      · show f (b, t + 0) = f (D.prevSlot (b, t + 0)) * g (b, t + 0)
        rw [add_zero, (hp b t).1, gb, gb3, fb, n₂]
      · show f (b, t + 1) = f (D.prevSlot (b, t + 1)) * g (b, t + 1)
        rw [(hp b t).2.1, gb1, gb, fb1, n₅, k₅]
      · show f (b, t + 2) = f (D.prevSlot (b, t + 2)) * g (b, t + 2)
        rw [(hp b t).2.2.1, gb2, gb1, fb2]
      · show f (b, t + 3) = f (D.prevSlot (b, t + 3)) * g (b, t + 3)
        rw [(hp b t).2.2.2, gb3, gb2, fb3, n₅, k₅, n₂]
        simp only [mul_assoc, cy]
        rw [← mul_assoc (C.slot (c, u + 2)), M.mul_self _ (C.slot_mem _), one_mul, hy, mul_one]
    by_cases hc : j = c
    · subst j
      have n₀ : R (c, u) = R (c, u + 3) * C.slot (c, u) := (hp c u).1 ▸ hR.1 (c, u)
      obtain ⟨i, rfl⟩ : ∃ i, k = u + i := ⟨k - u, (add_sub_cancel u k).symm⟩
      fin_cases i
      · show f (c, u + 0) = f (D.prevSlot (c, u + 0)) * g (c, u + 0)
        rw [add_zero, (hp c u).1, gc, gc3, fc, ← k₃, n₁, ← k₁, ← k₂, n₀, n₃, k₄]
        simp only [mul_assoc, cy]
      · show f (c, u + 1) = f (D.prevSlot (c, u + 1)) * g (c, u + 1)
        rw [(hp c u).2.1, gc1, gc, fc, ← k₃, n₁, ← k₁, ← k₂,
          show R (c, u) * C.slot (a, 1) * (C.slot (a, 1) * C.slot (c, u + 1) * C.slot (a, 1)) =
            R (c, u) * C.slot (c, u + 1) * C.slot (a, 1) by simp only [mul_assoc, cy],
          ← n₄, k₅, n₂, mul_assoc, hy, mul_one]
      · show f (c, u + 2) = f (D.prevSlot (c, u + 2)) * g (c, u + 2)
        rw [(hp c u).2.2.1, gc2, gc1, fc, n₅, k₅, n₂]
        simp only [mul_assoc]
      · show f (c, u + 3) = f (D.prevSlot (c, u + 3)) * g (c, u + 3)
        rw [(hp c u).2.2.2, gc3, gc2, fc, n₃, k₄, n₆]
        simp only [mul_assoc, cy]
    rw [(hfar j ha hb hc k).2, show D.prevSlot (j, k) = (j, k - 1) from rfl,
      (hfar j ha hb hc k).1, (hfar j ha hb hc (k - 1)).1]
    exact hR.1 (j, k)
  -- the regions seen from the outer ends are the old ones
  let τ := D.triangleSlide a b c s t u
  have outer : ∀ z, z ∉ ({(a, s), (a, s + 3), (b, t), (b, t + 1), (c, u), (c, u + 1)} :
      Finset (Fin D.numCrossings × Fin 4)) →
      f (τ z) = R z ∧ f (D.prevSlot (τ z)) = R (D.prevSlot z) := by
    intro z hz
    obtain ⟨j, k⟩ := z
    by_cases ha : j = a
    · subst j
      obtain ⟨i, rfl⟩ : ∃ i, k = s + i := ⟨k - s, (add_sub_cancel s k).symm⟩
      fin_cases i
      · simp at hz
      · show f (τ (a, s + 1)) = R (a, s + 1) ∧
          f (D.prevSlot (τ (a, s + 1))) = R (D.prevSlot (a, s + 1))
        simp only [τ, p12, (hp c u).2.1, (hp a s).2.1, gc1, gc, ← k₃, and_self]
      · show f (τ (a, s + 2)) = R (a, s + 2) ∧
          f (D.prevSlot (τ (a, s + 2))) = R (D.prevSlot (a, s + 2))
        simp only [τ, p1, (hp b t).1, (hp a s).2.2.1, gb, gb3, and_self]
      · simp at hz
    by_cases hb : j = b
    · subst j
      obtain ⟨i, rfl⟩ : ∃ i, k = t + i := ⟨k - t, (add_sub_cancel t k).symm⟩
      fin_cases i
      · simp at hz
      · simp at hz
      · show f (τ (b, t + 2)) = R (b, t + 2) ∧
          f (D.prevSlot (τ (b, t + 2))) = R (D.prevSlot (b, t + 2))
        simp only [τ, p4, (hp a s).1, (hp b t).2.2.1, ga, ga3, k₄, and_self]
      · show f (τ (b, t + 3)) = R (b, t + 3) ∧
          f (D.prevSlot (τ (b, t + 3))) = R (D.prevSlot (b, t + 3))
        simp only [τ, p5, (hp c u).1, (hp b t).2.2.2, gc, gc3, and_self]
    by_cases hc : j = c
    · subst j
      obtain ⟨i, rfl⟩ : ∃ i, k = u + i := ⟨k - u, (add_sub_cancel u k).symm⟩
      fin_cases i
      · simp at hz
      · simp at hz
      · show f (τ (c, u + 2)) = R (c, u + 2) ∧
          f (D.prevSlot (τ (c, u + 2))) = R (D.prevSlot (c, u + 2))
        simp only [τ, p8, (hp b t).2.1, (hp c u).2.2.1, gb1, gb, k₅, and_self]
      · show f (τ (c, u + 3)) = R (c, u + 3) ∧
          f (D.prevSlot (τ (c, u + 3))) = R (D.prevSlot (c, u + 3))
        simp only [τ, p9, (hp a s).2.2.2, (hp c u).2.2.2, ga3, ga2, and_self]
    have e : τ (j, k) = (j, k) := IsTriangle.slide_apply_of_ne ha hb hc
    rw [e]
    exact ⟨(hfar j ha hb hc k).1, (hfar j ha hb hc _).1⟩
  refine ⟨fun y => ?_, fun y => ?_⟩
  · obtain ⟨j, k⟩ := y
    exact node (e.symm j, k)
  obtain ⟨x, rfl⟩ : ∃ x, y = Prod.map e id (τ x) :=
    ⟨τ (Prod.map e.symm id y), by simp only [τ, ht.slide_slide]; simp [Prod.map]⟩
  show f (Prod.map e.symm id (D'.edge (Prod.map e id (τ x)))) = f (Prod.map e.symm id (D'.prevSlot _))
  rw [← hm, show Prod.map e.symm id (D'.prevSlot (Prod.map e id (τ x))) = D.prevSlot (τ x) by
    simp [prevSlot, Prod.map],
    show Prod.map e.symm id (Prod.map e id (D.triangleSlide a b c s t u (D.edge x))) = τ (D.edge x)
      by simp [τ, Prod.map]]
  by_cases hx : x ∈ ({(a, s), (a, s + 3), (b, t), (b, t + 1), (c, u), (c, u + 1)} :
      Finset (Fin D.numCrossings × Fin 4))
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [τ, e₁, p2, p3, (hp b t).2.2.1, ga2, gb1]
    · simp only [τ, e₃', p11, p10, (hp c u).2.2.2, ga1, gc2]
    · simp only [τ, e₁', p3, p2, (hp a s).2.2.1, gb2, ga1]
    · simp only [τ, e₂, p6, p7, (hp c u).2.2.1, gb3, gc1]
    · simp only [τ, e₂', p7, p6, (hp b t).2.2.2, gc2, gb2]
    · simp only [τ, e₃, p10, p11, (hp a s).2.1, gc3, ga]
  · have hx' : D.edge x ∉ ({(a, s), (a, s + 3), (b, t), (b, t + 1), (c, u), (c, u + 1)} :
        Finset (Fin D.numCrossings × Fin 4)) := by
      intro hmem
      refine hx ?_
      rw [← D.edge_edge x]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
      rcases hmem with q | q | q | q | q | q <;> rw [q] <;> simp [e₁, e₂, e₃, e₁', e₂', e₃']
    rw [(outer _ hx').1, (outer _ hx).2, hR.2]

theorem sum_weight_slide (hfree : D'.numFreeCircles = D.numFreeCircles) (C : D.Colouring M)
    {R : Fin D.numCrossings × Fin 4 → G} (hR : C.IsRegion R) {Y A : Type} [MulAction G Y]
    [AddCommGroup A] (Φ : ShadowCocycle M Y A) :
    Φ.value (h.slide hfree C) = Φ.value C := by
  obtain ⟨ht, -⟩ := id h
  have hR' := h.isRegion_slide hfree C hR
  rw [Φ.value_eq _ hR' (R (a, s + 3) • Φ.base), Φ.value_eq C hR (R (a, s + 3) • Φ.base),
    ← Equiv.sum_comp e]
  simp only [Prod.map, id_eq, Equiv.symm_apply_apply]
  obtain ⟨⟨ga, ga1, ga2, ga3⟩, ⟨gb, gb1, gb2, gb3⟩, gc, gc1, gc2, gc3⟩ := ht.slideRegion_apply C R
  set f := D.slideRegion a b c s t u (C.slot (a, 1)) R with hf
  set q := R (a, s + 3) • Φ.base
  obtain ⟨⟨k₁, k₂, k₃, k₄, k₅⟩, n₁, n₂, n₃, n₄, n₅, n₆⟩ := ht.region_eqs C hR
  obtain ⟨hab, hbc, hca, e₁, e₂, e₃, hs, htp⟩ := id ht
  set K := R (a, s + 3) with hK
  set Y' := C.slot (a, 1) with hY'
  set m := C.slot (c, u + 1) with hm'
  set p := C.slot (c, u) with hp'
  have hy : Y' ∈ M.carrier := C.slot_mem _
  have hm : m ∈ M.carrier := C.slot_mem _
  have hp : p ∈ M.carrier := C.slot_mem _
  -- the regions as multiples of the middle one
  have ra : R (a, s) = K * Y' := n₁
  have rc : R (c, u) = K := k₂.trans k₁
  have rc1 : R (c, u + 1) = K * m := by rw [n₄, rc]
  have ra2 : R (a, s + 2) = K * m := k₅.symm.trans rc1
  have ra1 : R (a, s + 1) = K * (m * Y') := by
    rw [← mul_assoc, ← ra2, n₂, mul_assoc, M.mul_self _ hy, mul_one]
  have rc3 : R (c, u + 3) = K * p := by
    have k : R (c, u) = R (c, u + 3) * C.slot (c, u) := by
      simpa [prevSlot, (slot_arith u).2.2.2.1] using hR.1 (c, u)
    rw [← rc, k, ← hp', mul_assoc, M.mul_self _ hp, mul_one]
  have rb1 : R (b, t + 1) = K * p := k₄.trans rc3
  have rb2 : R (b, t + 2) = K * (p * Y') := by rw [n₃, rb1, mul_assoc]
  have rb3 : R (b, t + 3) = K * Y' := k₃.symm.trans ra
  have hcases : (IsLowerSlot u ∧ R (c, u + 2) = K * (p * m)) ∨
      (¬ IsLowerSlot u ∧ R (c, u + 2) = K * (m * p)) := by
    by_cases hu : IsLowerSlot u
    · refine .inl ⟨hu, ?_⟩
      have hu1 : C.slot (c, 1) = m :=
        (C.slot_eq_of_not_lower c ((show ∀ x, IsLowerSlot x → ¬ IsLowerSlot (x + 1) by decide) u
          hu)).symm
      rw [n₅, rc1, C.slot_opposite_eq c u, if_pos hu, hu1, ← hp']
      simp only [mul_assoc]
      rw [← mul_assoc m m, M.mul_self _ hm, one_mul]
    · refine .inr ⟨hu, ?_⟩
      rw [n₅, rc1, C.slot_opposite_eq c u, if_neg hu, mul_assoc]
  -- split off the three corners
  have hsum : ∀ W : Fin D.numCrossings → A,
      ∑ j, W j = ∑ j ∈ ({a, b, c} : Finset _)ᶜ, W j + (W a + W b + W c) := fun W => by
    rw [← Finset.sum_compl_add_sum ({a, b, c} : Finset _), Finset.sum_insert
      (by simp [hab, hca.symm]), Finset.sum_pair hbc, add_assoc (W a)]
  rw [hsum, hsum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j hj => ?_) ?_
  · simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    refine congrArg _ (funext fun k => ?_)
    simp [hf, slideRegion, hj, IsTriangle.slide_apply_of_ne (x := (j, k)) hj.1 hj.2.1 hj.2.2]
  -- read the slots from the side of the triangle
  have turnR : ∀ j (k : Fin 4), ¬ IsLowerSlot k →
      Φ.weight q (fun i => R (j, i)) = Φ.weight q fun i => R (j, k + 3 + i) := by
    intro j k hk
    rcases (show ∀ x, ¬ IsLowerSlot x → x + 3 = 0 ∨ x + 3 = 2 by decide) k hk with e | e <;> rw [e]
    · simp
    · simp only [add_comm (2 : Fin 4)]
      exact (weight_halfTurn Φ C hR q j).symm
  have turnf : ∀ j (k : Fin 4), ¬ IsLowerSlot k →
      Φ.weight q (fun i => f (j, i)) = Φ.weight q fun i => f (j, k + 3 + i) := by
    intro j k hk
    have := weight_halfTurn Φ (h.slide hfree C) hR' q (e j)
    simp only [Prod.map, id_eq, Equiv.symm_apply_apply] at this
    rcases (show ∀ x, ¬ IsLowerSlot x → x + 3 = 0 ∨ x + 3 = 2 by decide) k hk with e' | e' <;>
      rw [e']
    · simp
    · simp only [add_comm (2 : Fin 4)]
      exact this.symm
  have hodd : ∀ x : Fin 4, (x : ℕ) % 2 = 1 → ¬ IsLowerSlot x := by decide
  have flat : ∀ (g : Fin D.numCrossings × Fin 4 → G) (j : Fin D.numCrossings) (k : Fin 4)
      (w₀ w₁ w₂ w₃ : G), g (j, k + 3) = K * w₀ → g (j, k) = K * w₁ → g (j, k + 1) = K * w₂ →
        g (j, k + 2) = K * w₃ → w₀ * w₃⁻¹ ∈ M.carrier → w₃ * w₂⁻¹ ∈ M.carrier →
          w₁ * w₀⁻¹ ∈ M.carrier →
            Φ.weight q (fun i => g (j, k + 3 + i)) = Φ.weight Φ.base ![w₀, w₁, w₂, w₃] := by
    intro g j k w₀ w₁ w₂ w₃ h₀ h₁ h₂ h₃ m₀ m₃ m₁
    obtain ⟨q₀, q₁, q₂, q₃⟩ := slot_arith' k
    rw [← Φ.weight_smul K ![w₀, w₁, w₂, w₃] m₀ m₃ m₁]
    refine congrArg _ (funext fun i => ?_)
    fin_cases i
    · simpa [q₀] using h₀
    · simpa [q₁] using h₁
    · simpa [q₂] using h₂
    · simpa [q₃] using h₃
  have hid := Φ.weight_triangle Y' m p hy hm hp
  have iy := M.inv_eq hy
  have im := M.inv_eq hm
  have ip := M.inv_eq hp
  have sy := M.mul_self _ hy
  have sm := M.mul_self _ hm
  have sp := M.mul_self _ hp
  have my := M.conj_mem' hy hm
  have py := M.conj_mem' hy hp
  have mp := M.conj_mem' hp hm
  have pm := M.conj_mem' hm hp
  have mpy := M.conj_mem' py hm
  have pmy := M.conj_mem' my hp
  simp only [← mul_assoc] at my py mp pm mpy pmy
  have cy : ∀ z, z * Y' * Y' = z := fun z => by rw [mul_assoc, sy, mul_one]
  rw [turnR a s (hodd s hs), turnR b t (hodd t htp), turnf a s (hodd s hs),
    turnf b t (hodd t htp),
    flat R a s 1 Y' (m * Y') m (by rw [mul_one]) ra ra1 ra2 ?_ ?_ ?_,
    flat R b t Y' 1 p (p * Y') rb3 (by rw [k₁, mul_one]) rb1 rb2 ?_ ?_ ?_]
  rotate_left 1
  iterate 6 simp [iy, im, ip, sy, hy, hm, hp, my, py, ← mul_assoc]
  rcases hcases with ⟨hu, rc2⟩ | ⟨hu, rc2⟩
  · have hu' := (show ∀ x, IsLowerSlot x → ¬ IsLowerSlot (x + 1) by decide) u hu
    obtain ⟨u1, u2, u3⟩ := (show ∀ x : Fin 4,
      x + 1 + 3 = x ∧ x + 1 + 1 = x + 2 ∧ x + 1 + 2 = x + 3 by decide) u
    rw [turnR c (u + 1) hu', turnf c (u + 1) hu',
      flat R c (u + 1) 1 m (p * m) p (by rw [u1, rc, mul_one]) rc1 (by rw [u2, rc2])
        (by rw [u3, rc3]) ?_ ?_ ?_,
      flat f a s p (p * Y') (p * m * Y') (p * m) (by rw [ga3, rc3]) (by rw [ga, rb2])
        (by rw [ga1, rc2, mul_assoc]) (by rw [ga2, rc2]) ?_ ?_ ?_,
      flat f b t (m * Y') m (p * m) (p * m * Y') (by rw [gb3, ra1]) (by rw [gb, ra2])
        (by rw [gb1, rc2]) (by rw [gb2, rc2, mul_assoc]) ?_ ?_ ?_,
      flat f c (u + 1) Y' (m * Y') (p * m * Y') (p * Y') (by rw [u1, gc, rb3]) (by rw [gc1, ra1])
        (by rw [u2, gc2, rc2, mul_assoc]) (by rw [u3, gc3, rb2]) ?_ ?_ ?_]
    · exact hid.2.symm
    all_goals simp [iy, im, ip, sy, sm, cy, hm, hp, my, py, pm, pmy, ← mul_assoc]
  · rw [turnR c u hu, turnf c u hu,
      flat R c u p 1 m (m * p) rc3 (by rw [rc, mul_one]) rc1 rc2 ?_ ?_ ?_,
      flat f a s p (p * Y') (m * p * Y') (m * p) (by rw [ga3, rc3]) (by rw [ga, rb2])
        (by rw [ga1, rc2, mul_assoc]) (by rw [ga2, rc2]) ?_ ?_ ?_,
      flat f b t (m * Y') m (m * p) (m * p * Y') (by rw [gb3, ra1]) (by rw [gb, ra2])
        (by rw [gb1, rc2]) (by rw [gb2, rc2, mul_assoc]) ?_ ?_ ?_,
      flat f c u (p * Y') Y' (m * Y') (m * p * Y') (by rw [gc3, rb2]) (by rw [gc, rb3])
        (by rw [gc1, ra1]) (by rw [gc2, rc2, mul_assoc]) ?_ ?_ ?_]
    · exact hid.1.symm
    all_goals simp [iy, im, ip, sy, sp, cy, hm, hp, my, py, mp, mpy, ← mul_assoc]

end IsSlideOf

/-- The third move keeps colourings and their sums. -/
theorem IsReidemeisterThree.nonempty_colouringTransfer (h : D.IsReidemeisterThree D')
    (hD : D.IsPlanar) : Nonempty (ColouringTransfer D D') := by
  obtain ⟨hfree, a, b, c, s, t, u, e, ht, he⟩ := h
  have h : D.IsSlideOf a b c s t u D' e := ⟨ht, he⟩
  let T : ∀ {G : Type} [Group G] (M : InvolutionClass G), D.Colouring M ≃ D'.Colouring M :=
    fun {G} _ M =>
    { toFun := h.slide hfree
      invFun := h.reverse.slide hfree.symm
      left_inv := h.slide_slide' hfree
      right_inv := fun C' => by
        obtain ⟨C, rfl⟩ : ∃ C, h.slide hfree C = C' := by
          refine ⟨h.reverse.slide hfree.symm C', ?_⟩
          have k := h.reverse.slide_slide' hfree.symm C'
          convert k using 1
          congr 1 <;> simp [(slot_arith _).2.2.2.2.2.1]
        rw [h.slide_slide'] }
  refine ⟨⟨T, fun {G H} _ _ {M N} f hf C => Colouring.ext (funext fun y => ?_) rfl,
    fun C => h.closure_colours_slide hfree C, fun {G Y A} _ _ _ {M} Φ C => ?_⟩⟩
  · show D.slideColour a b c s t u (C.map (N := N) f hf).slot _ =
      f (D.slideColour a b c s t u C.slot _)
    simp only [slideColour, Colouring.map, Function.comp_apply, apply_ite f, map_mul]
  · obtain ⟨R, hR⟩ := C.exists_isRegion hD
    exact h.sum_weight_slide hfree C hR Φ

end UnorientedDiagram

end Canon
