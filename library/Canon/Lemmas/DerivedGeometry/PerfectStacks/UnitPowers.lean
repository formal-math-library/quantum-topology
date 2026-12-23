import Canon.Lemmas.DerivedGeometry.PerfectStacks.PowerAlgebra
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Powers of maps out of the unit

For `γ : 𝟙 ⟶ M` there are the powers `unitPower γ n : 𝟙 ⟶ M^⊗n`.  They are multiplicative in
endomorphisms of the unit, natural in `M`, and invertible when `γ` is; a monoidal functor carries
them to powers.  This is how sections of powers of a line bundle are compared with powers of a
generator.

## Main definitions and results

* `DerivedGeometry.PerfectStacks.unitPower`, `linePowerMap`, `linePowerIso`.
* `DerivedGeometry.PerfectStacks.unitPower_smul`: the powers of a multiple of `γ`.
* `DerivedGeometry.PerfectStacks.exists_eq_smul`: an invertible map out of the unit generates.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe v u v' u'

namespace DerivedGeometry.PerfectStacks

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {M N : C}

/-- The powers of a map out of the unit. -/
def unitPower (γ : 𝟙_ C ⟶ M) : ∀ n, 𝟙_ C ⟶ linePower M n
  | 0 => 𝟙 _
  | n + 1 => (λ_ (𝟙_ C)).inv ≫ (γ ⊗ₘ unitPower γ n)

/-- The powers of a map. -/
def linePowerMap (f : M ⟶ N) : ∀ n, linePower M n ⟶ linePower N n
  | 0 => 𝟙 _
  | n + 1 => f ⊗ₘ linePowerMap f n

/-- The powers of `γ ≫ f`. -/
lemma unitPower_comp (γ : 𝟙_ C ⟶ M) (f : M ⟶ N) :
    ∀ n, unitPower (γ ≫ f) n = unitPower γ n ≫ linePowerMap f n
  | 0 => (Category.id_comp _).symm
  | n + 1 => by
    simp only [unitPower, linePowerMap, unitPower_comp γ f n, tensorHom_comp_tensorHom,
      Category.assoc]

/-- Endomorphisms of the unit multiply in tensor products of maps out of it. -/
lemma unit_tensor_smul (r s : End (𝟙_ C)) (a : 𝟙_ C ⟶ M) (b : 𝟙_ C ⟶ N) :
    (λ_ (𝟙_ C)).inv ≫ ((r ≫ a) ⊗ₘ (s ≫ b)) = r ≫ s ≫ (λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ b) := by
  rw [← tensorHom_comp_tensorHom, tensorHom_def' r s, ← Category.assoc, ← Category.assoc,
    ← leftUnitor_inv_naturality, unitors_inv_equal]
  simp only [Category.assoc]
  rw [← rightUnitor_inv_naturality_assoc]
  have h : r ≫ s = s ≫ r := by
    have := whisker_exchange r s
    rw [← cancel_mono (ρ_ (𝟙_ C)).inv, ← cancel_epi (ρ_ (𝟙_ C)).hom]
    simpa [← unitors_equal, ← unitors_inv_equal] using this.symm
  rw [← Category.assoc r s, h, Category.assoc]

/-- The powers of a multiple. -/
lemma unitPower_smul (r : End (𝟙_ C)) (γ : 𝟙_ C ⟶ M) :
    ∀ n, unitPower ((r : 𝟙_ C ⟶ 𝟙_ C) ≫ γ) n = (show 𝟙_ C ⟶ 𝟙_ C from r ^ n) ≫ unitPower γ n
  | 0 => (Category.id_comp _).symm
  | n + 1 => by
    simp only [unitPower, unitPower_smul r γ n]
    rw [unit_tensor_smul r (r ^ n), pow_succ, End.mul_def, Category.assoc]

/-- The powers of an invertible map are invertible. -/
instance isIso_unitPower (γ : 𝟙_ C ⟶ M) [IsIso γ] : ∀ n, IsIso (unitPower γ n)
  | 0 => inferInstanceAs (IsIso (𝟙 _))
  | n + 1 =>
    have := isIso_unitPower γ n
    inferInstanceAs (IsIso ((λ_ (𝟙_ C)).inv ≫ (γ ⊗ₘ unitPower γ n)))

/-- The powers of an invertible map are invertible. -/
instance isIso_linePowerMap (f : M ⟶ N) [IsIso f] : ∀ n, IsIso (linePowerMap f n)
  | 0 => inferInstanceAs (IsIso (𝟙 _))
  | n + 1 =>
    have := isIso_linePowerMap f n
    inferInstanceAs (IsIso (f ⊗ₘ linePowerMap f n))

/-- An invertible map out of the unit generates the maps out of it. -/
lemma exists_eq_smul (γ x : 𝟙_ C ⟶ M) [IsIso γ] : ∃ r : End (𝟙_ C), x = r ≫ γ :=
  ⟨x ≫ inv γ, by simp⟩

/-- Tensoring with an invertible map out of the unit is injective on maps out of the unit. -/
lemma unit_tensor_injective (u : 𝟙_ C ⟶ N) [IsIso u] {x y : 𝟙_ C ⟶ M}
    (h : (λ_ (𝟙_ C)).inv ≫ (u ⊗ₘ x) = (λ_ (𝟙_ C)).inv ≫ (u ⊗ₘ y)) : x = y := by
  rw [tensorHom_def', tensorHom_def', ← leftUnitor_inv_naturality_assoc,
    ← leftUnitor_inv_naturality_assoc] at h
  exact (cancel_mono ((λ_ M).inv ≫ u ▷ M)).1 h

section Functor

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] (E : C ⥤ D) [E.Monoidal]

/-- A monoidal functor preserves powers. -/
noncomputable def linePowerIso (M : C) : ∀ n, E.obj (linePower M n) ≅ linePower (E.obj M) n
  | 0 => (Functor.Monoidal.εIso E).symm
  | n + 1 => (Functor.Monoidal.μIso E M _).symm ≪≫ whiskerLeftIso _ (linePowerIso M n)

/-- The value of a map out of the unit. -/
abbrev valueAt (x : 𝟙_ C ⟶ M) : 𝟙_ D ⟶ E.obj M := ε E ≫ E.map x

/-- The values of a tensor product of maps out of the unit. -/
lemma valueAt_tensor (a : 𝟙_ C ⟶ M) (b : 𝟙_ C ⟶ N) :
    valueAt E ((λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ b)) ≫ δ E M N =
      (λ_ (𝟙_ D)).inv ≫ (valueAt E a ⊗ₘ valueAt E b) := by
  rw [valueAt, valueAt, valueAt, ← tensorHom_comp_tensorHom, E.map_comp, Category.assoc,
    Category.assoc, ← δ_natural, tensorHom_def, tensorHom_def]
  have h : ε E ≫ E.map (λ_ (𝟙_ C)).inv ≫ δ E (𝟙_ C) (𝟙_ C) =
      (λ_ (𝟙_ D)).inv ≫ ε E ▷ 𝟙_ D ≫ E.obj (𝟙_ C) ◁ ε E := by
    rw [← whisker_exchange, ← leftUnitor_inv_naturality_assoc]
    simp
  rw [reassoc_of% h, Category.assoc]

/-- The values of the powers of a map. -/
lemma map_linePowerMap (f : M ⟶ N) :
    ∀ n, E.map (linePowerMap f n) ≫ (linePowerIso E N n).hom =
      (linePowerIso E M n).hom ≫ linePowerMap (E.map f) n
  | 0 => by simp [linePowerMap, linePowerIso]
  | n + 1 => by
    simp only [linePowerIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      Functor.Monoidal.μIso_inv, linePowerMap]
    rw [← Category.assoc, ← δ_natural, Category.assoc, Category.assoc, tensorHom_def,
      tensorHom_def, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, map_linePowerMap f n,
      MonoidalCategory.whiskerLeft_comp, whisker_exchange_assoc]

/-- The values of the powers of a map out of the unit. -/
lemma valueAt_unitPower (γ : 𝟙_ C ⟶ M) :
    ∀ n, valueAt E (unitPower γ n) ≫ (linePowerIso E M n).hom = unitPower (valueAt E γ) n
  | 0 => by simp [unitPower, valueAt, linePowerIso]
  | n + 1 => by
    simp only [linePowerIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      Functor.Monoidal.μIso_inv, unitPower]
    rw [← Category.assoc, valueAt_tensor, Category.assoc, tensorHom_def, tensorHom_def,
      Category.assoc, ← MonoidalCategory.whiskerLeft_comp, valueAt_unitPower γ n]

end Functor

end DerivedGeometry.PerfectStacks
