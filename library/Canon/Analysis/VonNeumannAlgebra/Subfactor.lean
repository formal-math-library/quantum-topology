import Mathlib.Analysis.LocallyConvex.WeakOperatorTopology
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
/-!
# Endomorphisms of a von Neumann algebra

The normal endomorphisms of a von Neumann algebra form a monoidal category whose morphisms are the
intertwiners and whose tensor product is the composition.  The file defines it and the full
subcategory of the endomorphisms of finite index.
-/

universe u

open Filter Topology CategoryTheory

namespace VonNeumannAlgebra

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An element of the von Neumann algebra, as an operator in the space with the weak operator
topology. -/
def toWOT {M : VonNeumannAlgebra H} (x : M.toStarSubalgebra) : H →WOT[ℂ] H :=
  ContinuousLinearMapWOT.ofCLM (x : H →L[ℂ] H)

/-- A normal endomorphism of the von Neumann algebra `M`: an endomorphism of star-algebras that does
not increase norms and is continuous for the weak operator topology on the unit ball. Equivalently,
the endomorphism preserves the suprema of directed sets of operators
(`VonNeumannAlgebra.isNormalMap_iff_isLUB`). -/
structure NormalEndomorphism (M : VonNeumannAlgebra H) where
  /-- The endomorphism of star-algebras. -/
  toStarAlgHom : M.toStarSubalgebra →⋆ₐ[ℂ] M.toStarSubalgebra
  norm_map_le : ∀ x, ‖(toStarAlgHom x : H →L[ℂ] H)‖ ≤ ‖(x : H →L[ℂ] H)‖
  normal : ∀ x : M.toStarSubalgebra, ‖(x : H →L[ℂ] H)‖ ≤ 1 →
    Tendsto (fun y => toWOT (toStarAlgHom y))
      (comap toWOT (𝓝 (toWOT x)) ⊓ 𝓟 {y | ‖(y : H →L[ℂ] H)‖ ≤ 1}) (𝓝 (toWOT (toStarAlgHom x)))

namespace NormalEndomorphism

variable {M : VonNeumannAlgebra H}

noncomputable instance :
    CoeFun (NormalEndomorphism M) (fun _ => M.toStarSubalgebra → M.toStarSubalgebra) :=
  ⟨fun ρ => ρ.toStarAlgHom⟩

noncomputable instance : Monoid (NormalEndomorphism M) where
  mul ρ σ :=
    ⟨ρ.toStarAlgHom.comp σ.toStarAlgHom, fun x => (ρ.norm_map_le _).trans (σ.norm_map_le x),
      fun x hx => (ρ.normal (σ x) ((σ.norm_map_le x).trans hx)).comp <| tendsto_inf.2
        ⟨tendsto_comap_iff.2 (σ.normal x hx), tendsto_principal.2 <| mem_inf_of_right <|
          mem_principal.2 fun y hy => (σ.norm_map_le y).trans hy⟩⟩
  one := ⟨StarAlgHom.id ℂ _, fun _ => le_rfl, fun _ _ => tendsto_comap.mono_left inf_le_left⟩
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

/-- The intertwiners from `ρ` to `σ`: the elements `t` of `M` with `t ρ(x) = σ(x) t` for all `x`. -/
def intertwiners (ρ σ : NormalEndomorphism M) : Submodule ℂ M.toStarSubalgebra where
  carrier := {t | ∀ x, t * ρ x = σ x * t}
  add_mem' {s t} hs ht x := by rw [add_mul, mul_add, hs x, ht x]
  zero_mem' x := by rw [zero_mul, mul_zero]
  smul_mem' c t ht x := by rw [smul_mul_assoc, mul_smul_comm, ht x]

@[simp] lemma one_apply (x : M.toStarSubalgebra) : (1 : NormalEndomorphism M) x = x := rfl

@[simp] lemma mul_apply (ρ σ : NormalEndomorphism M) (x : M.toStarSubalgebra) :
    (ρ * σ) x = ρ (σ x) := rfl

@[simp] lemma mem_intertwiners {ρ σ : NormalEndomorphism M} {t : M.toStarSubalgebra} :
    t ∈ intertwiners ρ σ ↔ ∀ x, t * ρ x = σ x * t := Iff.rfl

noncomputable instance : Category (NormalEndomorphism M) where
  Hom ρ σ := intertwiners ρ σ
  id ρ := ⟨1, mem_intertwiners.2 fun x => by rw [one_mul, mul_one]⟩
  comp s t := ⟨t.1 * s.1, mem_intertwiners.2 fun x => by
    rw [mul_assoc, mem_intertwiners.1 s.2 x, ← mul_assoc, mem_intertwiners.1 t.2 x, mul_assoc]⟩
  id_comp s := Subtype.ext (mul_one s.1)
  comp_id s := Subtype.ext (one_mul s.1)
  assoc r s t := Subtype.ext (mul_assoc t.1 s.1 r.1).symm

noncomputable instance : MonoidalCategory (NormalEndomorphism M) where
  tensorObj ρ σ := ρ * σ
  whiskerLeft ρ _ _ t := ⟨ρ t.1, mem_intertwiners.2 fun x => by
    rw [mul_apply, mul_apply, ← map_mul ρ.toStarAlgHom, mem_intertwiners.1 t.2 x, map_mul]⟩
  whiskerRight {ρ _} s σ := ⟨s.1, mem_intertwiners.2 fun x => mem_intertwiners.1 s.2 (σ x)⟩
  tensorHom {ρ _ _ _} s t := ⟨s.1 * ρ t.1, mem_intertwiners.2 fun x => by
    rw [mul_apply, mul_apply, mul_assoc, ← map_mul ρ.toStarAlgHom, mem_intertwiners.1 t.2 x,
      map_mul, ← mul_assoc, mem_intertwiners.1 s.2, mul_assoc]⟩
  tensorUnit := 1
  associator ρ σ τ := Iso.refl (ρ * σ * τ)
  leftUnitor ρ := Iso.refl ρ
  rightUnitor ρ := Iso.refl ρ
  tensorHom_def s t := Subtype.ext (mem_intertwiners.1 s.2 t.1)
  id_tensorHom_id ρ _ := Subtype.ext <| by
    change 1 * ρ.toStarAlgHom 1 = 1
    rw [map_one, mul_one]
  tensorHom_comp_tensorHom {ρ _ _ _ _ _} f₁ f₂ g₁ g₂ := Subtype.ext <| by
    change g₁.1 * _ * (f₁.1 * ρ f₂.1) = g₁.1 * f₁.1 * ρ (g₂.1 * f₂.1)
    rw [mul_assoc, ← mul_assoc _ f₁.1, ← mem_intertwiners.1 f₁.2, map_mul, mul_assoc, mul_assoc]
  whiskerLeft_id ρ _ := Subtype.ext (map_one ρ.toStarAlgHom)
  id_whiskerRight _ _ := rfl
  associator_naturality {ρ σ _ _ _ _} f₁ f₂ f₃ := Subtype.ext <| by
    show 1 * (f₁.1 * ρ.toStarAlgHom f₂.1 * ρ.toStarAlgHom (σ.toStarAlgHom f₃.1)) =
      f₁.1 * ρ.toStarAlgHom (f₂.1 * σ.toStarAlgHom f₃.1) * 1
    rw [one_mul, mul_one, map_mul, mul_assoc]
  leftUnitor_naturality f := Subtype.ext <| by
    show 1 * f.1 = f.1 * 1
    rw [one_mul, mul_one]
  rightUnitor_naturality f := Subtype.ext <| by
    show 1 * f.1 = f.1 * 1
    rw [one_mul, mul_one]
  pentagon ρ _ _ _ := Subtype.ext <| by
    show 1 * (1 * (ρ.toStarAlgHom 1 * 1)) = 1 * 1
    rw [map_one, mul_one, mul_one, mul_one]
  triangle ρ _ := Subtype.ext <| by
    show 1 * ρ.toStarAlgHom 1 = 1
    rw [map_one, mul_one]

/-- The endomorphism `ρ` has finite index: it has a conjugate endomorphism `ρbar`, with intertwiners
from the identity to `ρbar ρ` and to `ρ ρbar` that satisfy the conjugate equations. -/
def IsFiniteIndex (ρ : NormalEndomorphism M) : Prop :=
  ∃ (ρbar : NormalEndomorphism M) (R Rbar : M.toStarSubalgebra),
    R ∈ intertwiners 1 (ρbar * ρ) ∧ Rbar ∈ intertwiners 1 (ρ * ρbar) ∧
      star Rbar * ρ R = 1 ∧ star R * ρbar Rbar = 1

variable (M) in
/-- The category of the normal endomorphisms of finite index. -/
abbrev Endf := ObjectProperty.FullSubcategory (IsFiniteIndex (M := M))

end NormalEndomorphism

end VonNeumannAlgebra
