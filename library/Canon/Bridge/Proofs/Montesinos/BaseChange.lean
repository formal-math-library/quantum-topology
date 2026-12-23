/-
The change of the weight of a crossing under a change of the first point and the base point.
-/
import Canon.Bridge.Proofs.Montesinos.Colouring

/-!
# Changing the base point of a shadow cochain

When both the first point and the base point of a shadow cochain change, the weight of a crossing
changes by terms at its four slots, each the difference of one function at the two regions beside
the slot.

## Main definitions

* `Canon.ShadowCocycle.withBase`, `Canon.ShadowCocycle.shiftTerm`

## Main results

* `Canon.ShadowCocycle.weight_change`
-/

namespace Canon.ShadowCocycle

open UnorientedDiagram

variable {G Y A : Type*} [Group G] [MulAction G Y] [AddCommGroup A] {M : InvolutionClass G}
  {D : UnorientedDiagram} (Φ : ShadowCocycle M Y A)

/-- The same cochain with another base point. -/
def withBase (y : Y) : ShadowCocycle M Y A :=
  { Φ with base := y }

/-- The term of a region beside a slot with meridian `m` when the first point moves from `q` to
`q'` and the base point from `ξ` to `ξ'`. -/
def shiftTerm (q q' ξ ξ' : Y) (r m : G) : A :=
  Φ.cochain q q' (r • ξ') (Φ.axisPoint m) - Φ.cochain q (r • ξ) (r • ξ') (Φ.axisPoint m)

/-- Changing the base point of a corner. -/
theorem corner_change (q ξ ξ' : Y) (r u o : G) :
    (Φ.withBase ξ').corner q r u o - (Φ.withBase ξ).corner q r u o =
      Φ.cochain (r • ξ) (r • ξ') (Φ.axisPoint u) (Φ.axisPoint o) -
        Φ.cochain q (r • ξ) (r • ξ') (Φ.axisPoint o) +
        Φ.cochain q (r • ξ) (r • ξ') (Φ.axisPoint u) := by
  have h := Φ.closed q (r • ξ) (r • ξ') (Φ.axisPoint u) (Φ.axisPoint o)
  rw [← sub_eq_zero, ← neg_eq_zero]
  refine Eq.trans ?_ h
  simp only [corner, withBase]
  abel

/-- **Changing the first point and the base point of the weight of a crossing.** -/
theorem weight_change (C : D.Colouring M) {R : Fin D.numCrossings × Fin 4 → G} (hR : C.IsRegion R)
    (q q' ξ ξ' : Y) (j : Fin D.numCrossings) :
    (Φ.withBase ξ').weight q' (fun s => R (j, s)) - (Φ.withBase ξ).weight q (fun s => R (j, s)) =
      ∑ s, (Φ.shiftTerm q q' ξ ξ' (R (j, s)) (R (j, s) * (R (D.prevSlot (j, s)))⁻¹) -
        Φ.shiftTerm q q' ξ ξ' (R (D.prevSlot (j, s))) (R (j, s) * (R (D.prevSlot (j, s)))⁻¹)) := by
  have p₀ : D.prevSlot (j, 0) = (j, 3) := rfl
  have p₁ : D.prevSlot (j, 1) = (j, 0) := rfl
  have p₂ : D.prevSlot (j, 2) = (j, 1) := rfl
  have p₃ : D.prevSlot (j, 3) = (j, 2) := rfl
  -- the first point
  have e₁ := (Φ.withBase ξ').weight_sub C hR q q' j
  -- the corners seen from their own regions
  have loc : ∀ r u o : G, u ∈ M.carrier → o ∈ M.carrier →
      Φ.cochain (r • ξ) (r • ξ') (Φ.axisPoint (r * u * r⁻¹)) (Φ.axisPoint (r * o * r⁻¹)) =
        Φ.cochain ξ ξ' (Φ.axisPoint u) (Φ.axisPoint o) := fun r u o hu ho => by
    rw [Φ.axisPoint_conj u hu, Φ.axisPoint_conj o ho, Φ.invariant]
  have hx := C.slot_mem (j, 0)
  have hy := C.slot_mem (j, 1)
  have xx := M.mul_self _ hx
  have yy := M.mul_self _ hy
  have h₀ : R (j, 0) = R (j, 3) * C.slot (j, 0) := hR.1 (j, 0)
  have h₁ : R (j, 1) = R (j, 0) * C.slot (j, 1) := hR.1 (j, 1)
  have h₂ : R (j, 2) = R (j, 3) * C.slot (j, 1) := by
    have h₃ : R (j, 3) = R (j, 2) * C.slot (j, 1) := (C.slot_over j).symm ▸ hR.1 (j, 3)
    rw [h₃, mul_assoc, yy, mul_one]
  have hu := M.conj_mem' hx hy
  have c₃ : Φ.cochain (R (j, 3) • ξ) (R (j, 3) • ξ') (Φ.axisPoint (R (j, 0) * (R (j, 3))⁻¹))
      (Φ.axisPoint (R (j, 3) * (R (j, 2))⁻¹)) =
      Φ.cochain ξ ξ' (Φ.axisPoint (C.slot (j, 0))) (Φ.axisPoint (C.slot (j, 1))) := by
    rw [← loc (R (j, 3)) _ _ hx hy, h₀, h₂, mul_inv_rev, M.inv_eq hy]
    simp only [mul_assoc]
  have c₂ : Φ.cochain (R (j, 2) • ξ) (R (j, 2) • ξ') (Φ.axisPoint (R (j, 0) * (R (j, 3))⁻¹))
      (Φ.axisPoint (R (j, 3) * (R (j, 2))⁻¹)) =
      Φ.cochain ξ ξ' (Φ.axisPoint (C.slot (j, 1) * C.slot (j, 0) * C.slot (j, 1)))
        (Φ.axisPoint (C.slot (j, 1))) := by
    have a : R (j, 0) * (R (j, 3))⁻¹ = R (j, 2) *
        (C.slot (j, 1) * C.slot (j, 0) * C.slot (j, 1)) * (R (j, 2))⁻¹ := by
      rw [h₀, h₂, mul_inv_rev, M.inv_eq hy]
      calc R (j, 3) * C.slot (j, 0) * (R (j, 3))⁻¹
          = R (j, 3) * (C.slot (j, 1) * C.slot (j, 1)) * C.slot (j, 0) *
              (C.slot (j, 1) * C.slot (j, 1)) * (R (j, 3))⁻¹ := by rw [yy, mul_one, mul_one]
        _ = _ := by simp only [mul_assoc]
    have b : R (j, 3) * (R (j, 2))⁻¹ = R (j, 2) * C.slot (j, 1) * (R (j, 2))⁻¹ := by
      rw [h₂, mul_assoc (R (j, 3)) (C.slot (j, 1)), yy, mul_one]
    rw [← loc (R (j, 2)) _ _ hu hy, a, b]
  have c₀ : Φ.cochain (R (j, 0) • ξ) (R (j, 0) • ξ') (Φ.axisPoint (R (j, 0) * (R (j, 3))⁻¹))
      (Φ.axisPoint (R (j, 1) * (R (j, 0))⁻¹)) =
      Φ.cochain ξ ξ' (Φ.axisPoint (C.slot (j, 0))) (Φ.axisPoint (C.slot (j, 1))) := by
    rw [← loc (R (j, 0)) _ _ hx hy, h₁]
    have a : R (j, 0) * (R (j, 3))⁻¹ = R (j, 0) * C.slot (j, 0) * (R (j, 0))⁻¹ := by
      rw [h₀, mul_assoc (R (j, 3)) (C.slot (j, 0)) (C.slot (j, 0)), xx, mul_one, mul_inv_rev,
        M.inv_eq hx, mul_assoc]
    rw [a]
  have c₁ : Φ.cochain (R (j, 1) • ξ) (R (j, 1) • ξ') (Φ.axisPoint (R (j, 0) * (R (j, 3))⁻¹))
      (Φ.axisPoint (R (j, 1) * (R (j, 0))⁻¹)) =
      Φ.cochain ξ ξ' (Φ.axisPoint (C.slot (j, 1) * C.slot (j, 0) * C.slot (j, 1)))
        (Φ.axisPoint (C.slot (j, 1))) := by
    have a : R (j, 0) * (R (j, 3))⁻¹ = R (j, 1) *
        (C.slot (j, 1) * C.slot (j, 0) * C.slot (j, 1)) * (R (j, 1))⁻¹ := by
      rw [h₁, h₀, mul_inv_rev, mul_inv_rev, M.inv_eq hy, M.inv_eq hx]
      calc R (j, 3) * C.slot (j, 0) * (R (j, 3))⁻¹
          = R (j, 3) * C.slot (j, 0) * (C.slot (j, 1) * C.slot (j, 1)) * C.slot (j, 0) *
              (C.slot (j, 1) * C.slot (j, 1)) * C.slot (j, 0) * (R (j, 3))⁻¹ := by
            simp [xx, yy, mul_assoc]
        _ = _ := by simp only [mul_assoc]
    have b : R (j, 1) * (R (j, 0))⁻¹ = R (j, 1) * C.slot (j, 1) * (R (j, 1))⁻¹ := by
      rw [h₁, mul_assoc (R (j, 0)) (C.slot (j, 1)) (C.slot (j, 1)), yy, mul_one, mul_inv_rev,
        M.inv_eq hy, mul_assoc]
    rw [← loc (R (j, 1)) _ _ hu hy, a, b]
  -- the base point
  have f₃ := Φ.corner_change q ξ ξ' (R (j, 3)) (R (j, 0) * (R (j, 3))⁻¹)
    (R (j, 3) * (R (j, 2))⁻¹)
  have f₂ := Φ.corner_change q ξ ξ' (R (j, 2)) (R (j, 0) * (R (j, 3))⁻¹)
    (R (j, 3) * (R (j, 2))⁻¹)
  have f₀ := Φ.corner_change q ξ ξ' (R (j, 0)) (R (j, 0) * (R (j, 3))⁻¹)
    (R (j, 1) * (R (j, 0))⁻¹)
  have f₁ := Φ.corner_change q ξ ξ' (R (j, 1)) (R (j, 0) * (R (j, 3))⁻¹)
    (R (j, 1) * (R (j, 0))⁻¹)
  have hl := lower_meridian C hR j
  simp only [Fin.sum_univ_four, flux, p₀, p₁, p₂, p₃, hl] at e₁
  simp only [Fin.sum_univ_four, shiftTerm, p₀, p₁, p₂, p₃, hl]
  simp only [weight] at e₁ ⊢
  have w : ∀ (y : Y) (m : G), (Φ.withBase y).axisPoint m = Φ.axisPoint m := fun _ _ => rfl
  have w' : ∀ (y : Y) (a b c d : Y), (Φ.withBase y).cochain a b c d = Φ.cochain a b c d :=
    fun _ _ _ _ _ => rfl
  have w'' : ∀ y : Y, (Φ.withBase y).base = y := fun _ => rfl
  simp only [w, w', w''] at e₁
  linear_combination (norm := abel) e₁ + f₃ - f₂ - f₀ + f₁ + c₃ - c₂ - c₀ + c₁

end Canon.ShadowCocycle
