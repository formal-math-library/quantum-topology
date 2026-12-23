import Canon.HigherFusion.FusionTwo.SyllepticCentre.Unit.Right

/-!
# Existence of the unit object of the sylleptic centre

The canonical 2-morphisms `β_{I,y} ≫ r_y ≅ l_y` and `β_{y,I} ≫ l_y ≅ r_y` of the unit `I` of a
braided monoidal bicategory trivialise its double braiding, naturally and compatibly with the tensor
product. So the sylleptic centre has exactly one unit object.

## Main results

* `Supplements.SyllepticCentre.exists_isUnitObject`: the centre has a unit object.
* `Supplements.SyllepticCentre.IsUnitObject.eq`: it has only one.
-/

universe w v u

open CategoryTheory Bicategory Checks.MonoidalBicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace Supplements

variable {M : Type u} [Bicategory.{w, v} M]

namespace UnitCentre

variable {S : TensorAssociator M} {β : Braiding S} {H : Hexagonators β} {U : TensorUnit S}
  {ν : TwoUnitors U} {π : Pentagonator S}

/-- There is a unital trivialisation. -/
theorem exists_isUnital (H : Hexagonators β) (ν : TwoUnitors U) (y : M) :
    ∃ τ : β.bApp U.unit y ≫ β.bApp y U.unit ≅ 𝟙 (S.tensorObj U.unit y), IsUnital H ν τ := by
  obtain ⟨u, hu⟩ := exists_isLeft H ν y
  obtain ⟨v, hv⟩ := exists_isRight H ν y
  obtain ⟨τ, hτ⟩ := exists_whiskerRightIso (isEquivalence_app U.leftUnitor y)
    (triComp u v ≪≫ (λ_ (U.lApp y)).symm)
  exact ⟨τ, u, v, hu, hv, (Iso.eq_comp_inv _).1 (congrArg Iso.hom hτ)⟩

variable {y : M} {τ : β.bApp U.unit y ≫ β.bApp y U.unit ≅ 𝟙 (S.tensorObj U.unit y)}

/-- There is only one unital trivialisation. -/
theorem IsUnital.unique {τ' : β.bApp U.unit y ≫ β.bApp y U.unit ≅ 𝟙 (S.tensorObj U.unit y)}
    (h : IsUnital H ν τ) (h' : IsUnital H ν τ') : τ = τ' := by
  obtain ⟨u, v, hu, hv, h⟩ := h
  obtain ⟨u', v', hu', hv', h'⟩ := h'
  obtain rfl := hu.unique hu'
  obtain rfl := hv.unique hv'
  exact Iso.ext (cell_eq (isEquivalence_app U.leftUnitor y) h h')

/-- Unital trivialisations are natural. -/
theorem IsUnital.natural {y' : M} (g : y ⟶ y')
    {τ' : β.bApp U.unit y' ≫ β.bApp y' U.unit ≅ 𝟙 (S.tensorObj U.unit y')} (h : IsUnital H ν τ)
    (h' : IsUnital H ν τ') :
    CommutesWith (doubleBraiding β) (p := (U.unit, y)) (p' := (U.unit, y')) τ τ'
      (𝟙 U.unit ×ₘ g) := by
  obtain ⟨u, v, hu, hv, h⟩ := h
  obtain ⟨u', v', hu', hv', h'⟩ := h'
  have e : ((doubleBraiding β).naturality (a := (U.unit, y)) (b := (U.unit, y'))
      (𝟙 U.unit ×ₘ g)).hom = (pasteNat (β.bNat (𝟙 U.unit) g) (β.bNat g (𝟙 U.unit))).hom := by
    simp [doubleBraiding, pasteNat]
    rfl
  have n := respects_pasteNat (hu.natural g hu') (hv.natural g hv')
  have h₁ := h.post g
  rw [triPost_triComp, triPost_leftUnitor] at h₁
  exact cell_eq (isEquivalence_app U.leftUnitor y') (φ := triComp (U.lNat g) (triComp u' v'))
    (ψ := U.lNat g)
    ((e ▸ n).comp ((h₁.whiskerRight (U.lNat g)).comp (respects_leftUnitor _)))
    ((h'.whiskerLeft (U.lNat g)).comp (respects_rightUnitor _))

/-- Unital trivialisations are compatible with tensor products. -/
theorem IsUnital.tensor (p₂ : ν.UnitPrism₂ π) (p₃ : ν.UnitPrism₃ π) (p₄ : ν.UnitPrism₄ π)
    (hsh : H.ShuffleTwoTwo π)
    {τ : ∀ y, β.bApp U.unit y ≫ β.bApp y U.unit ≅ 𝟙 (S.tensorObj U.unit y)}
    (h : ∀ y, IsUnital H ν (τ y)) (y z : M) :
    trivialiseTensor τ y z = trivialiseFactors H τ y z := by
  obtain ⟨u₁, v₁, hu₁, hv₁, h₁⟩ := h y
  obtain ⟨u₂, v₂, hu₂, hv₂, h₂⟩ := h z
  obtain ⟨u, v, hu, hv, h₀⟩ := h (S.tensorObj y z)
  exact cell_eq (SymBicatGeneral.isEquivalence_tensorHom S (isEquivalence_app U.leftUnitor y)
      (isEquivalence_id z))
    (Slice.Hom₂.respects (whole (cell₂₀ h₀)
      (cell₂₀ (respects_unit (assocE S U.unit y z) (ν.leftApp y z)).inverse)))
    (Slice.Hom₂.respects (factors (cell₀₂ (respects_unit (assocE S y z U.unit) (ν.rightApp y z)))
      (cell₃₃ (hu₁.hexR p₂ p₃ p₄ hsh hu₂ hu)) (cell₃₃ (hv₁.hexS p₂ p₃ p₄ hsh hv₂ hv))
      (cell₂₀ (respects_leftCounit y h₂))
      (cell₂₀ (respects_unit (assocE S y U.unit z) (ν.middleApp y z)).inverse)
      (cell₂₀ (respects_rightCounit h₁ z))))

end UnitCentre

open UnitCentre

namespace SyllepticCentre

variable {MB : MonoidalBicategory M} {Br : BraidedMonoidalBicategory MB.toTensorAssociator
  MB.pentagonator MB.associahedron (monoidalUnit MB).toTensorUnit (monoidalUnit MB).twoUnitors}

/-- The sylleptic centre has a unit object. -/
theorem exists_isUnitObject (Br : BraidedMonoidalBicategory MB.toTensorAssociator MB.pentagonator
    MB.associahedron (monoidalUnit MB).toTensorUnit (monoidalUnit MB).twoUnitors) :
    ∃ a : HigherFusion.SyllepticCentre Br, IsUnitObject a := by
  choose τ hτ using exists_isUnital Br.hexagonators (monoidalUnit MB).twoUnitors
  exact ⟨{ obj := MB.tensorUnit.unit
           trivialisation := τ
           natural := fun g => (hτ _).natural g (hτ _)
           tensor := IsUnital.tensor (monoidalUnit MB).unitPrism₂ (monoidalUnit MB).unitPrism₃
            (monoidalUnit MB).unitPrism₄ Br.shuffleTwoTwo hτ }, rfl, τ, HEq.rfl, hτ⟩

/-- The sylleptic centre has only one unit object. -/
theorem IsUnitObject.eq {a b : HigherFusion.SyllepticCentre Br} (ha : IsUnitObject a)
    (hb : IsUnitObject b) : a = b := by
  obtain ⟨ha, τ, hτ, h⟩ := ha
  obtain ⟨hb, τ', hτ', h'⟩ := hb
  obtain rfl : τ = τ' := funext fun y => (h y).unique (h' y)
  exact HigherFusion.SyllepticCentre.ext (ha.trans hb.symm) (hτ.trans hτ'.symm)

end SyllepticCentre

end Supplements
