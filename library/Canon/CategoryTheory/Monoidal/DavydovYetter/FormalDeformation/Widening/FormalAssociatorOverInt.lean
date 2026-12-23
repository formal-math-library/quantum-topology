import Canon.CategoryTheory.Monoidal.DavydovYetter.FormalDeformation
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Linear.Basic

noncomputable section

universe w

open CategoryTheory MonoidalCategory

namespace CategoryTheory.FormalAssociatorWidening

/-- No field `k` makes the category of abelian groups `k`-linear. On the endomorphisms of `ℤ`,
either `2 = 0` in `k`, and then twice the identity would vanish, or `2` is invertible in `k`,
and then the identity would be twice an endomorphism, so that `1` would be even. -/
theorem isEmpty_linear_moduleCat_int (k : Type w) [Field k] :
    IsEmpty (Linear k (ModuleCat.{0} ℤ)) := by
  refine ⟨fun L => ?_⟩
  let _ := L
  have ev : ∀ (n : ℤ) (f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ),
      ModuleCat.Hom.hom (n • f) (1 : ℤ) = n * ModuleCat.Hom.hom f (1 : ℤ) := fun _ _ => rfl
  have ev1 : ModuleCat.Hom.hom (𝟙 (ModuleCat.of ℤ ℤ)) (1 : ℤ) = 1 := rfl
  by_cases h2 : (2 : k) = 0
  · have h : (2 : ℤ) • 𝟙 (ModuleCat.of ℤ ℤ) = 0 := by
      rw [← Int.cast_smul_eq_zsmul k, Int.cast_ofNat, h2, zero_smul]
    have e : ModuleCat.Hom.hom ((2 : ℤ) • 𝟙 (ModuleCat.of ℤ ℤ)) (1 : ℤ) =
        ModuleCat.Hom.hom (0 : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ) (1 : ℤ) := by
      rw [h]
    rw [ev, ev1] at e
    change (2 : ℤ) * 1 = 0 at e
    omega
  · have h : (2 : ℤ) • ((2 : k)⁻¹ • 𝟙 (ModuleCat.of ℤ ℤ)) = 𝟙 (ModuleCat.of ℤ ℤ) := by
      rw [← Int.cast_smul_eq_zsmul k, Int.cast_ofNat, smul_smul, mul_inv_cancel₀ h2, one_smul]
    have e := congrArg (fun f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ =>
      ModuleCat.Hom.hom f (1 : ℤ)) h
    simp only [ev, ev1] at e
    omega

/-- The declaration at the probe: the constant series is a formal associator on the category of
abelian groups, and that category is linear over no field, so it is no (multi)fusion category
over any field. -/
theorem nonempty_formalAssociator_and_isEmpty_linear :
    Nonempty (FormalAssociator (ModuleCat.{0} ℤ)) ∧
      ∀ (k : Type w) [Field k], IsEmpty (Linear k (ModuleCat.{0} ℤ)) :=
  ⟨⟨FormalAssociator.constant _⟩, fun k _ => isEmpty_linear_moduleCat_int k⟩

/-- The constant series on the category of abelian groups, evaluated at `ℤ, ℤ, ℤ`: its constant
term is the associator, its first-order term is zero. -/
theorem constant_moduleCat_int_a :
    (FormalAssociator.constant (ModuleCat.{0} ℤ)).a 0
        (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ) =
      (α_ (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ)).hom ∧
    (FormalAssociator.constant (ModuleCat.{0} ℤ)).a 1
        (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ) = 0 :=
  ⟨rfl, rfl⟩

/-- The first-order class of the constant series on the category of abelian groups vanishes. -/
theorem firstOrderClass_constant_moduleCat_int :
    (FormalAssociator.constant (ModuleCat.{0} ℤ)).firstOrderClass = 0 := by
  funext X
  simp [FormalAssociator.firstOrderClass]
  exact Limits.comp_zero

end CategoryTheory.FormalAssociatorWidening
