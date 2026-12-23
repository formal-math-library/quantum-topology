import Canon.ClassicalLanglands.StackLineBundle.TensorPower
import Canon.Lemmas.ClassicalLanglands.BasicLineBundle.TensorPowClass
import Canon.Lemmas.FurtherNotions.StackCharacter

/-!
# Tests for tensor powers on stacks

The exponents of tensor powers add, the first power is the module itself, and the powers of the
structure sheaf are trivial. The comparison maps take powers of sections to powers. On the trivial
torsors of a group the `n`-th power of the line bundle of a character `χ` is trivial exactly if
`χ ^ n` is; so for the sign of `ℤˣ` the even powers are trivial, and no others.

At each point a tensor power is the tensor power of the module there. Powers of line bundles are
line bundles, and the positive powers of the zero module vanish while the zeroth one does not.
-/

noncomputable section

universe u v w

open CategoryTheory Limits FurtherNotions.StackCharacter FurtherNotions.StackTensor

namespace AlgebraicGeometry.StackTensorPowerSanity

open Scheme.Modules hiding pullback

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over B}

/-- The zeroth power is the structure sheaf. -/
theorem nonempty_tensorPow_zero_iso (L : StackModule π) :
    Nonempty (L.tensorPow 0 ≅ StackModule.unit π) :=
  ⟨constUnit π⟩

/-- The first power is the module itself. -/
theorem nonempty_tensorPow_one_iso (L : StackModule π) : Nonempty (L.tensorPow 1 ≅ L) :=
  ⟨StackModule.tensorIsoOfIso (constUnit π) (Iso.refl L) ≪≫ StackModule.unitTensor L⟩

/-- Exponents add in products of tensor powers. -/
theorem nonempty_tensorPow_add_iso (L : StackModule π) (m : ℕ) :
    ∀ n, Nonempty ((L.tensorPow m).tensor (L.tensorPow n) ≅ L.tensorPow (m + n))
  | 0 => ⟨tensorConst _⟩
  | n + 1 =>
    let ⟨e⟩ := nonempty_tensorPow_add_iso L m n
    ⟨(tensorAssoc _ _ _).symm ≪≫ StackModule.tensorIsoOfIso e (Iso.refl L)⟩

/-- The powers of the structure sheaf are trivial. -/
theorem nonempty_unit_tensorPow_iso :
    ∀ n, Nonempty ((StackModule.unit π).tensorPow n ≅ StackModule.unit π)
  | 0 => ⟨constUnit π⟩
  | n + 1 =>
    let ⟨e⟩ := nonempty_unit_tensorPow_iso n
    ⟨StackModule.tensorIsoOfIso e (Iso.refl _) ≪≫ StackModule.unitTensor _⟩

/-- The power of a section. -/
def sectionPow (L : StackModule π) (y : Y) {U : (π.obj y).left.Opens} (l : Γ(L.obj y, U)) :
    ∀ n, Γ((L.tensorPow n).obj y, U)
  | 0 => ((constUnit π).inv.app y).app U (1 : Γ((π.obj y).left, U))
  | n + 1 => tmul (sectionPow L y l n) l

/-- The comparison maps take the power of a section to the power of its image. -/
theorem tensorPow_map_sectionPow (L : StackModule π) {a b : Y} (f : a ⟶ b)
    {U : (π.obj b).left.Opens} (l : Γ(L.obj b, U)) :
    ∀ n, ((L.tensorPow n).map f).app _ (pullbackSec (π.map f).left _ U (sectionPow L b l n)) =
      sectionPow L a ((L.map f).app _ (pullbackSec (π.map f).left _ U l)) n
  | 0 => (StackModule.naturality_pullbackSec (constUnit π).inv f _).trans
      (congrArg (((constUnit π).inv.app a).app _) ((unitPullback_pullbackSec _ _).trans
        (map_one ((π.map f).left.app U).hom)))
  | n + 1 => (StackModule.tensor_map_pullbackSec (L.tensorPow n) L f _ l).trans
      (congrArg (tmul · _) (tensorPow_map_sectionPow L f l n))

section Character

variable {G : Type v} [Group G] (χ : G →* Γ(B, ⊤)ˣ)

/-- The powers of the line bundle of a character are the line bundles of its powers. -/
theorem nonempty_character_tensorPow_iso :
    ∀ n, Nonempty ((character χ).tensorPow n ≅ character (χ ^ n))
  | 0 => ⟨constUnit _ ≪≫ (characterOne B G).symm ≪≫ eqToIso (congrArg character (pow_zero χ).symm)⟩
  | n + 1 =>
    let ⟨e⟩ := nonempty_character_tensorPow_iso n
    ⟨StackModule.tensorIsoOfIso e (Iso.refl _) ≪≫ characterTensor _ _ ≪≫
      eqToIso (congrArg character (pow_succ χ n).symm)⟩

/-- A power of the line bundle of a character is trivial exactly if that of the character is. -/
theorem nonempty_character_tensorPow_iso_unit_iff (n : ℕ) :
    Nonempty ((character χ).tensorPow n ≅ StackModule.unit (torsors B G)) ↔ χ ^ n = 1 := by
  obtain ⟨e⟩ := nonempty_character_tensorPow_iso χ n
  exact ⟨fun ⟨i⟩ => eq_of_iso (e.symm ≪≫ i ≪≫ (characterOne B G).symm),
    fun h => ⟨e ≪≫ eqToIso (congrArg character h) ≪≫ characterOne B G⟩⟩

/-- The sign character of `ℤˣ` over the rational numbers. -/
abbrev sign : ℤˣ →* Γ(Spec (.of ℚ), ⊤)ˣ :=
  Units.map (Int.castRingHom Γ(Spec (.of ℚ), ⊤))

/-- The even powers of the line bundle of the sign character are trivial, and no others. -/
theorem nonempty_sign_tensorPow_iso_iff (n : ℕ) :
    Nonempty ((character sign).tensorPow n ≅ StackModule.unit (torsors (Spec (.of ℚ)) ℤˣ)) ↔
      Even n := by
  have h1 : (-1 : Γ(Spec (.of ℚ), ⊤)) ≠ 1 := fun h => by
    have h2 : (-1 : ℚ) = 1 := by simpa using congrArg (Scheme.ΓSpecIso (.of ℚ)).hom h
    norm_num at h2
  refine (nonempty_character_tensorPow_iso_unit_iff sign n).trans ⟨fun h => ?_, fun h => ?_⟩
  · refine (neg_one_pow_eq_one_iff_even h1).1 ?_
    simpa using congrArg (fun χ : ℤˣ →* Γ(Spec (.of ℚ), ⊤)ˣ => (χ (-1) : Γ(Spec (.of ℚ), ⊤))) h
  · ext g
    rcases Int.units_eq_one_or g with rfl | rfl <;> simp [h.neg_one_pow]

end Character

/-- At a point the tensor powers on a stack are the tensor powers of modules on a scheme. -/
theorem nonempty_tensorPow_obj_iso (L : StackModule π) (y : Y) :
    ∀ n, Nonempty ((L.tensorPow n).obj y ≅ Scheme.Modules.tensorPower (L.obj y) n)
  | 0 => ⟨pullbackUnitIso (π.obj y).hom⟩
  | n + 1 =>
    let ⟨e⟩ := nonempty_tensorPow_obj_iso L y n
    ⟨tensorMapIso e (Iso.refl _)⟩

/-- The positive powers of a zero module vanish. -/
theorem isZero_tensorPow_succ (L : StackModule π) (y : Y) (h : IsZero (L.obj y)) (k : ℕ) :
    IsZero ((L.tensorPow (k + 1)).obj y) := by
  have h0 : (𝟙 (L.obj y) : L.obj y ⟶ L.obj y) = 0 := h.eq_of_src _ _
  refine (IsZero.iff_id_eq_zero _).mpr (tensorObj_hom_ext fun U m n => ?_)
  have hn : n = 0 := congrArg (fun φ : L.obj y ⟶ L.obj y => φ.app U n) h0
  rw [hn]
  show tmulLinear ((L.tensorPow k).obj y) (L.obj y) U (m ⊗ₜ 0) = 0
  rw [TensorProduct.tmul_zero, map_zero]

/-- The zeroth power is no zero module over a non-empty point. -/
theorem not_isZero_tensorPow_zero (L : StackModule π) (y : Y) [Nonempty (π.obj y).left] :
    ¬ IsZero ((L.tensorPow 0).obj y) := fun h => by
  have hU : IsZero (structureModule (π.obj y).left) :=
    h.of_iso (pullbackUnitIso (π.obj y).hom).symm
  have : Nonempty (⊤ : (π.obj y).left.Opens) := ⟨⟨Classical.arbitrary _, trivial⟩⟩
  have h1 : (1 : Γ((π.obj y).left, ⊤)) = 0 :=
    congrArg (fun φ : structureModule (π.obj y).left ⟶ structureModule (π.obj y).left =>
      Scheme.Modules.Hom.app φ ⊤ (1 : Γ((π.obj y).left, ⊤))) ((IsZero.iff_id_eq_zero _).mp hU)
  exact one_ne_zero h1

/-- The powers of a line bundle are line bundles. -/
theorem isLineBundle_tensorPow {L : StackModule π} (hL : L.IsLineBundle) (k : ℕ) :
    (L.tensorPow k).IsLineBundle :=
  hL.tensorPow k

end AlgebraicGeometry.StackTensorPowerSanity

end
