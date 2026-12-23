/-
Frames of differential operators along localisations of algebras with coordinates.
-/
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.CharacteristicLocalization
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Lift
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Frame

/-!
# Differential operators of localisations, through frames

The frames of the differential operators of an algebra given by two coordinate systems have the
same operators of each order, and coordinates give a ring map from the operators of an algebra to
those of a localisation exhibiting a localisation of frames.

## Main results

* `DerivedGeometry.CoordinateSystem.mem_orderLT_differentialFrame_iff`
* `DerivedGeometry.CoordinateSystem.isFrameLocalization_localizationHom`
* `DerivedGeometry.CoordinateSystem.localization_localization`
-/

noncomputable section

universe u

namespace DerivedGeometry.CoordinateSystem

open MvPolynomial

/-- Coordinate systems with the same coordinates are equal. -/
@[ext]
theorem ext {k A ι : Type*} [CommRing k] [CommRing A] [Algebra k A]
    {c c' : CoordinateSystem k A ι} (h : ∀ i, c.coord i = c'.coord i) : c = c' := by
  obtain ⟨x, b, hb⟩ := c
  obtain ⟨x', b', hb'⟩ := c'
  obtain rfl : x = x' := funext h
  obtain rfl : b = b' := Module.Basis.eq_of_apply_eq fun i => by rw [hb, hb']
  rfl

/-- Localising coordinates twice is localising them once. -/
theorem localization_localization {k A B C ι : Type*} [CommRing k] [CommRing A] [CommRing B]
    [CommRing C] [Algebra k A] [Algebra k B] [Algebra k C] [Algebra A B] [Algebra B C]
    [Algebra A C] [IsScalarTower k A B] [IsScalarTower k B C] [IsScalarTower k A C]
    [IsScalarTower A B C] (c : CoordinateSystem k A ι) (S : Submonoid A) (T : Submonoid B)
    (S' : Submonoid A) [IsLocalization S B] [IsLocalization T C] [IsLocalization S' C] :
    (c.localization S B).localization T C = c.localization S' C :=
  ext fun i => (IsScalarTower.algebraMap_apply A B C (c.coord i)).symm

variable {k A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A] {n : ℕ}
  (c : CoordinateSystem k A (Fin n))

/-- A normal form acts as the operator of the polynomial. -/
theorem coe_differentialFrame_nf (p : MvPolynomial (Fin n) A) :
    ((c.differentialFrame.nf p : differentialOperators k A) : Module.End k A) = c.operator p :=
  c.coe_normalFormHom p

/-- The operators of order less than `d + 1` for the frame are those of order at most `d`. -/
theorem mem_orderLT_differentialFrame_iff {d : ℕ} {P : differentialOperators k A} :
    P ∈ c.differentialFrame.orderLT (d + 1) ↔
      IsDifferentialOperatorLE A d (P : Module.End k A) := by
  rw [c.isDifferentialOperatorLE_iff]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, Finset.sup_le fun α hα => Nat.lt_succ_iff.1
      (DifferentialFrame.mem_polyLT.1 hs α (mem_support_iff.1 hα)),
      (c.coe_differentialFrame_nf s).symm⟩
  · rintro ⟨s, hs, hsP⟩
    rw [show P = c.differentialFrame.nf s from
      Subtype.ext (hsP.symm.trans (c.coe_differentialFrame_nf s).symm)]
    exact c.differentialFrame.nf_mem_orderLT (DifferentialFrame.mem_polyLT.2 fun α hα =>
      Nat.lt_succ_of_le ((le_totalDegree (mem_support_iff.2 hα)).trans hs))

/-- The operators of each order do not depend on the coordinates. -/
theorem orderLT_differentialFrame_eq {n' : ℕ} (c' : CoordinateSystem k A (Fin n')) :
    ∀ d, c.differentialFrame.orderLT d = c'.differentialFrame.orderLT d
  | 0 => by rw [DifferentialFrame.orderLT_zero, DifferentialFrame.orderLT_zero]
  | _ + 1 => AddSubgroup.ext fun _ => (mem_orderLT_differentialFrame_iff c).trans
      (mem_orderLT_differentialFrame_iff c').symm

variable (S : Submonoid A) (B : Type u) [CommRing B] [Algebra A B] [Algebra k B]
  [IsScalarTower k A B] [IsLocalization S B]

/-- The map of differential operators to those of a localisation. -/
def localizationHom : differentialOperators k A →+* differentialOperators k B :=
  c.differentialFrame.lift ((c.localization S B).differentialFrame.coeff.comp (algebraMap A B))
    (c.localization S B).differentialFrame.op (c.localization S B).differentialFrame.op_commute
    fun i f => by
      show (c.localization S B).differentialFrame.op i *
          (c.localization S B).differentialFrame.coeff (algebraMap A B f) =
        (c.localization S B).differentialFrame.coeff (algebraMap A B f) *
            (c.localization S B).differentialFrame.op i +
          (c.localization S B).differentialFrame.coeff (algebraMap A B (c.deriv i f))
      rw [← c.deriv_localization S B]
      exact (c.localization S B).differentialFrame.op_coeff i _

/-- Coordinates give a localisation of the frames of differential operators. -/
theorem isFrameLocalization_localizationHom :
    DifferentialFrame.IsFrameLocalization S c.differentialFrame
      (c.localization S B).differentialFrame (c.localizationHom S B) where
  isLocalization := inferInstance
  map_coeff a := DifferentialFrame.lift_coeff _ _ _ _ _ a
  map_op i := DifferentialFrame.lift_op _ _ _ _ _ i

end DerivedGeometry.CoordinateSystem
