import Canon.Algebra.Vertex.Conformal.ModularFunctor

/-!
# The identifications of the plumbing construction

The discs at the three slots of a trinion are disjoint, so a point of the trinions is identified
with at most one other point.
-/

open CFT CFT.Phi3Diagram

noncomputable section

namespace ComplementaryLemmas.Plumbing

/-- The coordinate at a slot separates the points of the trinion. -/
theorem injective_slotCoord (s : Fin 3) : Function.Injective (slotCoord s) := by
  fin_cases s
  · exact fun z z' h => inv_injective (mul_left_cancel₀ three_ne_zero
      ((div_eq_mul_inv (3 : ℂ) z).symm.trans (h.trans (div_eq_mul_inv 3 z'))))
  · exact fun z z' h => sub_left_injective (mul_left_cancel₀ three_ne_zero h)
  · exact fun z z' h => mul_left_cancel₀ three_ne_zero h

/-- The disc at infinity. -/
theorem norm_slotCoord_zero_lt {z : ℂ} (hz : z ≠ 0) : ‖slotCoord 0 z‖ < 1 ↔ 3 < ‖z‖ := by
  show ‖3 / z‖ < 1 ↔ _
  rw [norm_div, div_lt_one (norm_pos_iff.2 hz), Complex.norm_ofNat]

/-- The disc at the point `1`. -/
theorem norm_slotCoord_one_lt {z : ℂ} : ‖slotCoord 1 z‖ < 1 ↔ ‖z - 1‖ < 1 / 3 := by
  show ‖3 * (z - 1)‖ < 1 ↔ _
  rw [norm_mul, Complex.norm_ofNat, lt_div_iff₀' three_pos]

/-- The disc at the point `0`. -/
theorem norm_slotCoord_two_lt {z : ℂ} : ‖slotCoord 2 z‖ < 1 ↔ ‖z‖ < 1 / 3 := by
  show ‖3 * z‖ < 1 ↔ _
  rw [norm_mul, Complex.norm_ofNat, lt_div_iff₀' three_pos]

/-- The discs at different slots of a trinion are at a distance of at least a third. -/
theorem slot_eq_of_norm_sub_lt {s s' : Fin 3} {z z' : ℂ} (hz : z ≠ 0) (hz' : z' ≠ 0)
    (h : ‖slotCoord s z‖ < 1) (h' : ‖slotCoord s' z'‖ < 1) (hd : ‖z - z'‖ ≤ 1 / 3) : s = s' := by
  have h1 := norm_sub_norm_le z z'
  have h2 := norm_sub_rev z z'
  have h3 := norm_sub_norm_le z' z
  have h4 (w : ℂ) : ‖w‖ ≤ ‖w - 1‖ + 1 := by
    have := norm_add_le (w - 1) 1
    rwa [sub_add_cancel, norm_one] at this
  have h5 (w : ℂ) : 1 ≤ ‖w - 1‖ + ‖w‖ := by
    have := norm_add_le (1 - w) w
    rwa [sub_add_cancel, norm_one, norm_sub_rev] at this
  have h6 := h4 z
  have h7 := h4 z'
  have h8 := norm_sub_le_norm_sub_add_norm_sub z z' 1
  have h9 := norm_sub_le_norm_sub_add_norm_sub z' z 1
  have h10 := h5 z
  have h11 := h5 z'
  fin_cases s <;> fin_cases s' <;> first | rfl | exfalso
  all_goals
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, norm_slotCoord_zero_lt hz,
      norm_slotCoord_zero_lt hz', norm_slotCoord_one_lt, norm_slotCoord_two_lt] at h h'
    linarith

variable {g n : ℕ} {Γ : Phi3Diagram g n} {q : Fin Γ.vertices × Fin 3 → ℂ}
  (hq : q ∈ Γ.PlumbingModulus)

include hq

/-- The points of the plumbing fixture lie in the discs of both ends. -/
theorem norm_lt_one_of_mul_eq {x : Fin Γ.vertices × Fin 3} {a b : ℂ} (hx : Γ.pair x ≠ x)
    (ha : ‖q x‖ < ‖a‖) (h : a * b = q x) : ‖b‖ < 1 := by
  have h1 : ‖a‖ * ‖b‖ = ‖q x‖ := by rw [← norm_mul, h]
  have h2 : 0 < ‖q x‖ := norm_pos_iff.2 (hq.1 x hx).2.1
  by_contra! hb
  nlinarith

/-- The identification is symmetric. -/
theorem plumbingRel_symm {p p' : Γ.plumbingPieces q} (h : Γ.PlumbingRel q p p') :
    Γ.PlumbingRel q p' p := by
  obtain ⟨s, s', hp, hne, hlt, hmul⟩ := h
  have hpair : Γ.pair (p'.1.1, s') = (p.1.1, s) := by rw [← hp, Γ.pair_pair]
  have hne' : Γ.pair (p'.1.1, s') ≠ (p'.1.1, s') := by
    rw [hpair, ← hp]
    exact hne.symm
  refine ⟨s', s, hpair, hne', norm_lt_one_of_mul_eq hq hne (p.2.2.2 s hne) hmul, ?_⟩
  rw [mul_comm, hmul, ← hp, (hq.1 _ hne).1]

/-- A point is identified with at most one other point. -/
theorem eq_of_plumbingRel {p p' p'' : Γ.plumbingPieces q} (h : Γ.PlumbingRel q p p')
    (h' : Γ.PlumbingRel q p' p'') : p = p'' := by
  obtain ⟨s, s', hp, hne, hlt, hmul⟩ := h
  obtain ⟨t, t', hp', hne', hlt', hmul'⟩ := h'
  have hlt2 := norm_lt_one_of_mul_eq hq hne (p.2.2.2 s hne) hmul
  obtain rfl : s' = t := slot_eq_of_norm_sub_lt p'.2.1 p'.2.1 hlt2 hlt' (by simp)
  have h1 : (p.1.1, s) = (p''.1.1, t') := by rw [← hp', ← hp, Γ.pair_pair]
  have h2 : slotCoord s' p'.1.2 ≠ 0 := norm_pos_iff.1
    ((norm_nonneg _).trans_lt (p'.2.2.2 s' hne'))
  refine Subtype.ext (Prod.ext (Prod.ext_iff.1 h1).1 (injective_slotCoord s ?_))
  obtain rfl : s = t' := (Prod.ext_iff.1 h1).2
  refine mul_left_cancel₀ h2 ?_
  rw [hmul', ← hp, (hq.1 _ hne).1, ← hmul, mul_comm]

/-- Two points give the same point of the plumbed surface if they are equal or identified by a
plumbing fixture. -/
theorem mk_eq_mk_iff {p p' : Γ.plumbingPieces q} :
    (Quot.mk _ p : Γ.PlumbedSurface q) = Quot.mk _ p' ↔ p = p' ∨ Γ.PlumbingRel q p p' := by
  constructor
  · intro h
    have h1 := Quot.eqvGen_exact h
    clear h
    induction h1 with
    | rel _ _ h => exact Or.inr h
    | refl => exact Or.inl rfl
    | symm _ _ _ ih => exact ih.imp Eq.symm (plumbingRel_symm hq)
    | trans x y z _ _ ih ih' =>
      rcases ih with rfl | h
      · exact ih'
      · rcases ih' with rfl | h'
        · exact Or.inr h
        · exact Or.inl (eq_of_plumbingRel hq h h')
  · rintro (rfl | h)
    · rfl
    · exact Quot.sound h

end ComplementaryLemmas.Plumbing
