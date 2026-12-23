/-
The braiding of the unit with itself.
-/
import Canon.Lemmas.ComplementaryLemmas.UnbiasedPoint.UnitHom
import Canon.Lemmas.ComplementaryLemmas.UnbiasedPoint.UnitWords

/-!
# The braiding of the unit with itself

If the braiding of the unit with itself is the operation `β^τ` of an unbiased semistrict structure
and the full twist is made of `X^{τ,τ}` and `X^e`, where `X^e` is an identity on the empty word, then
both are identities.
-/

universe w v u

open CategoryTheory Bicategory

namespace ComplementaryLemmas.UnbiasedPoint

variable {N : SymMonBicat.{w, v, u}} [Bicategory.Strict N.carrier]
  (E : UnbiasedSemistrictSymmetricMonoidal N.monoidal.toTensorAssociator
    N.monoidal.pentagonator N.monoidal.twoUnitors)

theorem hasStrictUnit [UnbiasedStrings.IsNormal E] (hb : ∀ x y : N.carrier,
      N.symmetric.braiding.bApp x y ≍ E.braid (Equiv.swap 0 1) ![x, y])
    (ht : ∀ (x y : N.carrier) {c : N.monoidal.tensorObj x y ⟶ N.monoidal.tensorObj x y}
      (_ : c ≍ E.braid 1 ![x, y])
      (φ : N.symmetric.braiding.bApp x y ≫ N.symmetric.braiding.bApp y x ⟶ c)
      (_ : φ ≍ (E.X (Equiv.swap 0 1) (Equiv.swap 0 1) ![x, y]).hom),
      (N.symmetric.syllepsis.fullTwistIso x y).inv ≫ φ ≍ (E.Xe ![x, y]).hom) :
    HasStrictUnit N := by
  have hN : IsGray N := isGray E
  have hx : ![N.monoidal.tensorUnit.unit, N.monoidal.tensorUnit.unit] = unitWord N 2 := by
    funext i; fin_cases i <;> rfl
  have h₀ : N.monoidal.tensorObj N.monoidal.tensorUnit.unit N.monoidal.tensorUnit.unit =
      tensorPow N.monoidal.toTensorAssociator N.monoidal.tensorUnit (unitWord N 2) :=
    (hN.out.tensorObj_unit_left _).trans (tensorPow_unitWord N 2).symm
  have hb' := hb N.monoidal.tensorUnit.unit N.monoidal.tensorUnit.unit
  have ht' := @ht N.monoidal.tensorUnit.unit N.monoidal.tensorUnit.unit
  rw [hx] at hb' ht'
  have i₁ : IsId₁ (N.symmetric.braiding.bApp N.monoidal.tensorUnit.unit
      N.monoidal.tensorUnit.unit) := IsId₁.of_heq h₀ h₀ hb'
  have h := ht' (IsId₁.heq h₀ (𝟙 _) _) (eqToHom (IsId₁.eq _ _)) (IsId₂.heq h₀ _ _)
  have i₂ : IsId₂ (N.symmetric.syllepsis.fullTwistIso N.monoidal.tensorUnit.unit
      N.monoidal.tensorUnit.unit).symm.hom :=
    IsId₂.of_comp _ (eqToHom _) ⟨UnbiasedStrings.isId_of_heq h₀ h₀ (congr_arg_heq (fun a => 𝟙 a) h₀)
      (IsId₁.heq h₀ _ _) h (UnbiasedStrings.isId_Xe E _)⟩
  exact ⟨i₁, inferInstanceAs (IsId₂ (N.symmetric.syllepsis.fullTwistIso _ _).symm.inv)⟩

end ComplementaryLemmas.UnbiasedPoint
