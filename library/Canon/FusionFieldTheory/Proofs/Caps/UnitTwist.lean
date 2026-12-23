/-
The Serre twist at copies of the unit.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.DualityTransport
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CornerAdjoint
import Canon.FusionFieldTheory.Proofs.Caps.SerreNatural
import Canon.FusionFieldTheory.Proofs.Caps.SerreUnit

/-!
# The Serre twist at copies of the unit

* `CobordismLow.DimensionTwo.DualPart.IsSerreTwist.nonempty_iso_id_of_unit`: at an object in
  the path component of a unit a Serre twist is the identity.
-/

universe u

open CategoryTheory Bicategory HigherCat HigherCat.Bridge

namespace CobordismLow.DimensionTwo.DualPart

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}

/-- At an object in the path component of a unit a Serre twist is the identity. -/
theorem IsSerreTwist.nonempty_iso_id_of_unit
    (hadj : ∀ f : levelPoint ((C.obj (1 : ℕ)).cells 1) 1,
      IsAdjointable ((C.obj (1 : ℕ)).cells 1) f)
    {a : LabelBicat hC oneLabel} {S : a ⟶ a} (hS : IsSerreTwist a S) (o : LabelBicat hC noLabel)
    (h : SSet.π₀.mk ((labelMap hC (SegalGamma.unitHom oneLabel)).obj o).mark =
      SSet.π₀.mk a.mark) :
    Nonempty (S ≅ 𝟙 a) := by
  obtain ⟨f, f', ⟨u⟩, ⟨u'⟩⟩ := exists_invertible_of_π₀_eq h
  obtain ⟨adj⟩ := Bicategory.nonempty_adjunction_of_iso_id u u'
  obtain ⟨adj'⟩ := Bicategory.nonempty_adjunction_of_iso_id u'.symm u.symm
  obtain ⟨n⟩ := (isSerreTwist_unit o).natural hadj hS adj adj'
  exact ⟨(λ_ S).symm ≪≫ whiskerRightIso u'.symm S ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso f' (n.symm ≪≫ λ_ f) ≪≫ u'⟩

end CobordismLow.DimensionTwo.DualPart
