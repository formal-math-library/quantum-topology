/-
The slice of the frames of adapted coordinates.
-/
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Kashiwara
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Adapted
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Frame

/-!
# Coordinate subspaces as slices

For coordinates `(x, y)` of an algebra `B` in characteristic zero the subspace `y = 0` is a slice
of the frame of the differential operators of `B`, with the frame of the differential operators of
`B/(y)` in the coordinates `x`; so Kashiwara's equivalence applies to `D(B/(y)/k)`-modules.

## Main results

* `DerivedGeometry.CoordinateSystem.slice`.
-/

noncomputable section

universe u

namespace DerivedGeometry.CoordinateSystem

variable {k B : Type*} [CommRing k] [CommRing B] [Algebra k B] {ι κ : Type*}

/-- Coordinates with their index set renamed. -/
def reindex (c : CoordinateSystem k B ι) (e : ι ≃ κ) : CoordinateSystem k B κ where
  coord i := c.coord (e.symm i)
  basis := c.basis.reindex e
  basis_apply i := by rw [Module.Basis.reindex_apply, c.basis_apply]

@[simp]
theorem reindex_coord (c : CoordinateSystem k B ι) (e : ι ≃ κ) (i : κ) :
    (c.reindex e).coord i = c.coord (e.symm i) :=
  rfl

theorem deriv_reindex (c : CoordinateSystem k B ι) (e : ι ≃ κ) (i : κ) :
    (c.reindex e).deriv i = c.deriv (e.symm i) :=
  Derivation.ext fun a => by simp [deriv_apply, reindex]

theorem deriv_quotient_mk [Fintype ι] (c : CoordinateSystem k B (ι ⊕ κ)) (i : ι) (b : B) :
    c.quotient.deriv i (Ideal.Quotient.mk c.subspaceIdeal b) =
      Ideal.Quotient.mk c.subspaceIdeal (c.deriv (.inl i) b) := by
  classical
  rw [← quotientDeriv_mk]
  refine Derivation.congr_fun (c.quotient.derivation_ext fun j => ?_) _
  rw [deriv_coord, quotient_coord, quotientDeriv_mk, deriv_coord, apply_ite (Ideal.Quotient.mk _),
    map_one, map_zero]
  simp only [Sum.inl.injEq]

variable {k B : Type u} [Field k] [CharZero k] [CommRing B] [Algebra k B] {r s : ℕ}

/-- A coordinate subspace as a slice of the frames of differential operators. -/
def slice (c : CoordinateSystem k B (Fin r ⊕ Fin s)) :
    DifferentialFrame.Slice (c.reindex finSumFinEquiv).differentialFrame
      c.quotient.differentialFrame where
  proj := Ideal.Quotient.mk c.subspaceIdeal
  proj_surjective := Ideal.Quotient.mk_surjective
  coord j := c.coord (.inr j)
  ker_proj := Ideal.mk_ker
  der_coord i j := by
    classical
    change (c.reindex finSumFinEquiv).deriv i (c.coord (.inr j)) = _
    rw [show c.coord (.inr j) = (c.reindex finSumFinEquiv).coord (Fin.natAdd r j) by simp,
      deriv_coord]
  proj_der i f := by
    change Ideal.Quotient.mk _ ((c.reindex finSumFinEquiv).deriv (Fin.castAdd s i) f) =
      c.quotient.deriv i (Ideal.Quotient.mk _ f)
    rw [deriv_quotient_mk, deriv_reindex, finSumFinEquiv_symm_apply_castAdd]

end DerivedGeometry.CoordinateSystem
