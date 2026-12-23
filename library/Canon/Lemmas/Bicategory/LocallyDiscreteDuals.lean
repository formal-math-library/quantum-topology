/-
Dualizable objects of the locally discrete 2-category of a monoidal category.
-/
import Canon.Lemmas.Bicategory.DualPairModels
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Data.ZMod.Basic

/-!
# Dual pairs of a monoidal category seen as a locally discrete 2-category

For a monoidal category `C`, a dual pair of the locally discrete monoidal bicategory of `C` is
the same as an exact pairing of `C`: the two cusp isomorphisms are the two triangle identities.

* `CategoryTheory.LocallyDiscrete.exactPairingOfDualPair P`: the exact pairing of a dual pair.
* `CategoryTheory.LocallyDiscrete.exists_dualPair_left_eq_iff`: an object `Y` of `C` is the left
  object of a dual pair exactly when some object has an exact pairing with `Y`.
* `ModuleCat.isEmpty_exactPairing_zmod_two`: among abelian groups, no object has an exact pairing
  with `ℤ/2`.
-/

universe v u

open CategoryTheory Bicategory MonoidalCategory

namespace CategoryTheory.LocallyDiscrete

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A pairing whose two zigzag composites, written with the unitors at both ends, are
identities is an exact pairing. -/
@[instance_reducible]
def exactPairingOfZigzag {X Y : C} (η : 𝟙_ C ⟶ X ⊗ Y) (ε : Y ⊗ X ⟶ 𝟙_ C)
    (hl : (ρ_ Y).inv ≫ (𝟙 Y ⊗ₘ η) ≫ (α_ Y X Y).inv ≫ (ε ⊗ₘ 𝟙 Y) ≫ (λ_ Y).hom = 𝟙 Y)
    (hr : (λ_ X).inv ≫ (η ⊗ₘ 𝟙 X) ≫ (α_ X Y X).hom ≫ (𝟙 X ⊗ₘ ε) ≫ (ρ_ X).hom = 𝟙 X) :
    ExactPairing X Y where
  coevaluation' := η
  evaluation' := ε
  coevaluation_evaluation' := by
    rw [MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id, Iso.inv_comp_eq,
      Category.comp_id] at hl
    rw [← hl]
    simp
  evaluation_coevaluation' := by
    rw [MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id, Iso.inv_comp_eq,
      Category.comp_id] at hr
    rw [← hr]
    simp

/-- A dual pair of the locally discrete monoidal bicategory of `C` is an exact pairing of `C`:
its right object with its left object, with the same evaluation and coevaluation; the two cusp
isomorphisms are the two triangle identities. -/
@[instance_reducible]
def exactPairingOfDualPair (P : (monoidalBicategory C).DualPair) :
    ExactPairing P.right.as P.left.as :=
  exactPairingOfZigzag P.coev.as P.ev.as (Discrete.eq_of_hom P.cuspLeft.hom)
    (Discrete.eq_of_hom P.cuspRight.hom)

/-- An object `Y` of a monoidal category `C` is the left object of a dual pair of the locally
discrete monoidal bicategory of `C` exactly when some object of `C` has an exact pairing with
`Y`. -/
theorem exists_dualPair_left_eq_iff (Y : C) :
    (∃ P : (monoidalBicategory C).DualPair, P.left = ⟨Y⟩) ↔
      ∃ X : C, Nonempty (ExactPairing X Y) := by
  constructor
  · rintro ⟨P, hP⟩
    have h := exactPairingOfDualPair P
    rw [hP] at h
    exact ⟨P.right.as, ⟨h⟩⟩
  · rintro ⟨X, ⟨h⟩⟩
    exact ⟨@dualPairOfExactPairing C _ _ X Y h, rfl⟩

end CategoryTheory.LocallyDiscrete

/-- Among abelian groups with the tensor product, no object has an exact pairing with `ℤ/2`: an
evaluation `ℤ/2 ⊗ X ⟶ ℤ` is zero, since its source is killed by `2` and `ℤ` has no torsion, and
then the triangle identity would make the identity of `ℤ/2` zero. -/
theorem ModuleCat.isEmpty_exactPairing_zmod_two (X : ModuleCat.{0} ℤ) :
    IsEmpty (ExactPairing X (ModuleCat.of ℤ (ZMod 2))) := by
  refine ⟨fun h => ?_⟩
  have h2 : (𝟙 (ModuleCat.of ℤ (ZMod 2)) + 𝟙 (ModuleCat.of ℤ (ZMod 2)) :
      ModuleCat.of ℤ (ZMod 2) ⟶ ModuleCat.of ℤ (ZMod 2)) = 0 := by
    ext x
    exact CharTwo.add_self_eq_zero (x : ZMod 2)
  have hε2 : ε_ X (ModuleCat.of ℤ (ZMod 2)) + ε_ X (ModuleCat.of ℤ (ZMod 2)) = 0 := by
    have h3 : (𝟙 (ModuleCat.of ℤ (ZMod 2)) + 𝟙 (ModuleCat.of ℤ (ZMod 2))) ▷ X ≫
        ε_ X (ModuleCat.of ℤ (ZMod 2)) = 0 := by
      rw [h2, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp]
    rwa [MonoidalPreadditive.add_whiskerRight, MonoidalCategory.id_whiskerRight, Preadditive.add_comp,
      Category.id_comp] at h3
  have hε : ε_ X (ModuleCat.of ℤ (ZMod 2)) = 0 := by
    have key : ∀ a : ℤ, a + a = 0 → a = 0 := fun a ha => by omega
    ext t
    exact key _ (congrArg (fun f => f.hom t) hε2)
  have h5 := ExactPairing.coevaluation_evaluation X (ModuleCat.of ℤ (ZMod 2))
  rw [hε, MonoidalPreadditive.zero_whiskerRight, Limits.comp_zero, Limits.comp_zero] at h5
  have h6 : 𝟙 (ModuleCat.of ℤ (ZMod 2)) = 0 := by
    have h7 : (ρ_ (ModuleCat.of ℤ (ZMod 2))).inv ≫ (0 : _ ⟶ _) ≫
        (λ_ (ModuleCat.of ℤ (ZMod 2))).hom = 𝟙 (ModuleCat.of ℤ (ZMod 2)) := by
      rw [h5]
      simp
    rw [← h7]
    simp
  have h8 := congrArg (fun f => f.hom (1 : ZMod 2)) h6
  exact one_ne_zero h8
