import Canon.Algebra.Ring.Elementary.Units

universe u

namespace RingUnitsAgreement

/-- In a commutative ring, Mathlib's `IsUnit a` holds exactly when `a r = 1` for some `r`, which is
Shoup's definition of a unit (`a` divides `1`). Mathlib's notion is stated for any monoid; here it
is taken in a commutative ring, the source's setting.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §7.1.1, unnumbered.
Catalogue: nt-def-unit-of-a-ring. -/
theorem isUnit_iff_exists_mul_eq_one {R : Type u} [CommRing R] (a : R) :
    IsUnit a ↔ ∃ r, a * r = 1 := by
  rw [isUnit_iff_dvd_one]
  exact ⟨fun ⟨c, hc⟩ => ⟨c, hc.symm⟩, fun ⟨r, hr⟩ => ⟨r, hr.symm⟩⟩

/-- For a unit `a` of a commutative ring, every `r` with `a r = 1` is the inverse carried by the
unit `h.unit` of `Rˣ` that Mathlib attaches to `h : IsUnit a`: this inverse is Shoup's uniquely
determined `a⁻¹`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §7.1.1, unnumbered.
Catalogue: nt-def-unit-of-a-ring. -/
theorem eq_val_unit_inv_of_mul_eq_one {R : Type u} [CommRing R] {a r : R} (h : IsUnit a) :
    a * r = 1 → r = ↑(h.unit⁻¹) := by
  intro hr
  have hu : (h.unit : R) * r = 1 := by rw [h.unit_spec]; exact hr
  exact (Units.inv_eq_of_mul_eq_one_right hu).symm

/-- The unit `h.unit` of `Rˣ` attached to `h : IsUnit a` has value `a`, and its inverse is an
inverse of `a` in the ring: `a` times it is `1`. With the uniqueness above, the inverse of
`h.unit` is exactly Shoup's `a⁻¹`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §7.1.1, unnumbered.
Catalogue: nt-def-unit-of-a-ring. -/
theorem val_unit_and_mul_val_unit_inv {R : Type u} [CommRing R] {a : R} (h : IsUnit a) :
    (h.unit : R) = a ∧ a * ↑(h.unit⁻¹) = 1 := by
  refine ⟨h.unit_spec, ?_⟩
  have hu : (h.unit : R) * ↑(h.unit⁻¹) = 1 := h.unit.mul_inv
  rwa [h.unit_spec] at hu

/-- Mathlib's partial division `b /ₚ h.unit` by the unit attached to `h : IsUnit a` is `b` times
the inverse of that unit, which is Shoup's `b/a := b a⁻¹`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §7.1.1, unnumbered.
Catalogue: nt-def-unit-of-a-ring. -/
theorem divp_unit_eq_mul_val_inv {R : Type u} [CommRing R] (b a : R) (h : IsUnit a) :
    b /ₚ h.unit = b * ↑(h.unit⁻¹) := by
  rw [divp]

/-- For a unit `a` of a commutative ring, `(b /ₚ h.unit) * a = b`: Mathlib's partial division
undoes multiplication by `a`, as Shoup's `b/a` does.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §7.1.1, unnumbered.
Catalogue: nt-def-unit-of-a-ring. -/
theorem divp_unit_mul_cancel {R : Type u} [CommRing R] (b a : R) (h : IsUnit a) :
    (b /ₚ h.unit) * a = b := by
  have hb : (b /ₚ h.unit) * (h.unit : R) = b := divp_mul_cancel b h.unit
  rwa [h.unit_spec] at hb

/-- For a unit `a` of a commutative ring and any `r` with `a r = 1` (Shoup's `a⁻¹`, named by its
defining property only), Mathlib's `b /ₚ h.unit` equals `b r`: the partial division is Shoup's
`b/a := b a⁻¹`, whichever way the inverse is named.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §7.1.1, unnumbered.
Catalogue: nt-def-unit-of-a-ring. -/
theorem divp_unit_eq_mul_of_mul_eq_one {R : Type u} [CommRing R] {a r : R} (b : R)
    (h : IsUnit a) (hr : a * r = 1) : b /ₚ h.unit = b * r := by
  rw [divp_unit_eq_mul_val_inv, ← eq_val_unit_inv_of_mul_eq_one h hr]

end RingUnitsAgreement
