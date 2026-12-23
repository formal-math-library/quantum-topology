/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Anyon.MeasurementOnly.Teleportation
import Canon.Lemmas.TensorCat.Measurement.Layout

/-!
# The charge of a pair of anyons in teleportation

Of three anyons `A`, `B`, `C` with charges `a`, `a*`, `a` the charge of `A B` or of `B C` is
measured.  The effect of the outcome `c` is the orthogonal projection on the states in which this
pair comes from an anyon of charge `c`.

## Main definitions

* `Anyon.pairStates`: the states in which a pair has a given charge.

## Main results

* `Anyon.teleportPairProj_eq_iff`: the effect of an outcome is an orthogonal projection.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory
open TensorCat.Measurement (atFirst)

namespace Anyon

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] {a : C} [Simple a] (p : UnitaryDual a)
  {t y : C}

variable (t y) in
/-- **The states in which a pair has the charge `c`**: the superpositions of states that arise from
a state with an anyon of charge `c` in the place of the pair `A B` (at `true`) or `B C`
(at `false`). -/
def pairStates : Bool → SimpleClass C → Submodule ℂ (t ⟶ y ⊗ (a ⊗ (p.dual ⊗ a)))
  | true, c => Submodule.span ℂ {φ | ∃ (g : t ⟶ y ⊗ (c.out ⊗ a)) (f : c.out ⟶ a ⊗ p.dual),
      g ≫ y ◁ (f ▷ a ≫ (α_ a p.dual a).hom) = φ}
  | false, c => Submodule.span ℂ {φ | ∃ (g : t ⟶ y ⊗ (a ⊗ c.out)) (f : c.out ⟶ p.dual ⊗ a),
      g ≫ y ◁ (a ◁ f) = φ}

/-- The projection on the charge `c` of a pair, as an endomorphism of the three anyons. -/
noncomputable def pairProj : Bool → SimpleClass C → (a ⊗ (p.dual ⊗ a) ⟶ a ⊗ (p.dual ⊗ a))
  | true, c => atFirst (chargeProj c (a ⊗ p.dual)) a
  | false, c => a ◁ chargeProj c (p.dual ⊗ a)

/-- The effect of an outcome is composition with its projection. -/
theorem teleportPairProj_apply (b : Bool) (c : SimpleClass C)
    (φ : t ⟶ y ⊗ (a ⊗ (p.dual ⊗ a))) : teleportPairProj p b c φ = φ ≫ y ◁ pairProj p b c := by
  cases b <;> rfl

/-- The projections are idempotent and self-adjoint. -/
theorem pairProj_comp_dagger (b : Bool) (c : SimpleClass C) :
    pairProj p b c ≫ pairProj p b c = pairProj p b c ∧
      dagger (pairProj p b c) = pairProj p b c := by
  cases b
  · rw [pairProj, ← MonoidalCategory.whiskerLeft_comp, chargeProj_comp_self,
      IsUnitaryFusion.dagger_whiskerLeft, dagger_chargeProj]
    exact ⟨rfl, rfl⟩
  · rw [pairProj, TensorCat.Measurement.atFirst_comp, chargeProj_comp_self,
      TensorCat.Measurement.dagger_atFirst, dagger_chargeProj]
    exact ⟨rfl, rfl⟩

/-- The states in which a pair has the charge `c` are those that the outcome `c` does not change. -/
theorem mem_pairStates_iff {b : Bool} {c : SimpleClass C} {φ : t ⟶ y ⊗ (a ⊗ (p.dual ⊗ a))} :
    φ ∈ pairStates p t y b c ↔ φ ≫ y ◁ pairProj p b c = φ := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  constructor
  · intro h
    cases b <;> refine Submodule.span_induction ?_ Limits.zero_comp (fun φ ψ _ _ h h' => ?_)
      (fun z φ _ h => ?_) h
    · rintro _ ⟨g, f, rfl⟩
      rw [pairProj, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
        ← MonoidalCategory.whiskerLeft_comp, comp_chargeProj]
    · rw [Preadditive.add_comp, h, h']
    · rw [Linear.smul_comp, h]
    · rintro _ ⟨g, f, rfl⟩
      rw [pairProj, atFirst, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Category.assoc,
        Iso.hom_inv_id_assoc, ← MonoidalCategory.comp_whiskerRight_assoc, comp_chargeProj]
    · rw [Preadditive.add_comp, h, h']
    · rw [Linear.smul_comp, h]
  · intro h
    rw [← h]
    cases b
    · rw [pairProj, chargeProj_eq_sum, whiskerLeft_sum, whiskerLeft_sum, Preadditive.comp_sum]
      refine Submodule.sum_mem _ fun i _ => Submodule.subset_span
        ⟨φ ≫ y ◁ (a ◁ dagger ((exists_orthonormal_hom c.out (p.dual ⊗ a)).choose i)),
          (exists_orthonormal_hom c.out (p.dual ⊗ a)).choose i, ?_⟩
      rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp]
    · rw [pairProj, atFirst, chargeProj_eq_sum, sum_whiskerRight, Preadditive.sum_comp,
        Preadditive.comp_sum, whiskerLeft_sum, Preadditive.comp_sum]
      refine Submodule.sum_mem _ fun i _ => Submodule.subset_span
        ⟨φ ≫ y ◁ ((α_ a p.dual a).inv ≫
          dagger ((exists_orthonormal_hom c.out (a ⊗ p.dual)).choose i) ▷ a),
          (exists_orthonormal_hom c.out (a ⊗ p.dual)).choose i, ?_⟩
      rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Category.assoc,
        MonoidalCategory.comp_whiskerRight_assoc]

/-- **The effect of an outcome is the orthogonal projection on the states in which the pair has
this charge.** -/
theorem teleportPairProj_eq_iff [Simple t] {b : Bool} {c : SimpleClass C}
    {φ χ : t ⟶ y ⊗ (a ⊗ (p.dual ⊗ a))} : teleportPairProj p b c φ = χ ↔
      χ ∈ pairStates p t y b c ∧ ∀ ξ ∈ pairStates p t y b c, stateInner ξ (φ - χ) = 0 := by
  obtain ⟨h1, h2⟩ := pairProj_comp_dagger p b c
  have hadj : ∀ φ ξ : t ⟶ y ⊗ (a ⊗ (p.dual ⊗ a)), ξ ≫ y ◁ pairProj p b c = ξ →
      stateInner ξ φ = stateInner ξ (φ ≫ y ◁ pairProj p b c) := fun φ ξ hξ => by
    rw [stateInner, stateInner, daggerInner_comp_left, IsUnitaryFusion.dagger_whiskerLeft, h2, hξ]
  have hP : ∀ φ : t ⟶ y ⊗ (a ⊗ (p.dual ⊗ a)),
      (φ ≫ y ◁ pairProj p b c) ≫ y ◁ pairProj p b c = φ ≫ y ◁ pairProj p b c := fun φ => by
    rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, h1]
  rw [teleportPairProj_apply]
  constructor
  · rintro rfl
    refine ⟨(mem_pairStates_iff p).2 (hP φ), fun ξ hξ => ?_⟩
    rw [hadj _ ξ ((mem_pairStates_iff p).1 hξ), Preadditive.sub_comp, hP, sub_self]
    exact daggerInner_zero_left ξ
  · rintro ⟨hχ, h⟩
    have hχ' := (mem_pairStates_iff p).1 hχ
    have h3 : (φ - χ) ≫ y ◁ pairProj p b c = φ ≫ y ◁ pairProj p b c - χ := by
      rw [Preadditive.sub_comp, hχ']
    have h4 := h _ ((mem_pairStates_iff p).2 (hP (φ - χ)))
    rw [hadj _ _ (hP _)] at h4
    have h5 := (daggerInner_self_eq_zero_iff _).1 h4
    rw [h3] at h5
    exact sub_eq_zero.1 h5

end Anyon
