/-
Taking left duals turns a short exact sequence into a left exact one.
-/
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Left duals and exact sequences

In a monoidal category a morphism `g : Z ⟶ ᘁX` into a left dual is the same thing as the
morphism `X ◁ g ≫ ε : X ⊗ Z ⟶ 𝟙`, and composing `g` with the dual `ᘁf` of `f : X ⟶ Y`
corresponds to composing with `f ▷ Z`. Hence, in an abelian monoidal category in which
tensoring on the right with any object is right exact, the contravariant functor `X ↦ ᘁX` is
left exact: for a short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` of objects with left duals,
`ᘁX₃ ⟶ ᘁX₂` is a monomorphism and a kernel of `ᘁX₂ ⟶ ᘁX₁`.

## Main results

* `CategoryTheory.whiskerLeft_comp_evaluation_injective`,
  `CategoryTheory.whiskerLeft_tensorLeftHomEquiv_comp_evaluation`: the bijection between
  morphisms `Z ⟶ ᘁX` and morphisms `X ⊗ Z ⟶ 𝟙`.
* `CategoryTheory.mono_leftAdjointMate`: the left dual of `f` is a monomorphism when every
  `f ▷ Z` is an epimorphism.
* `CategoryTheory.ShortComplex.ShortExact.exact_leftAdjointMate`: the left duals of a short
  exact sequence form a left exact sequence.
-/

namespace CategoryTheory

open Limits MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A morphism `g : Z ⟶ ᘁX` into a left dual is determined by the morphism
`X ◁ g ≫ ε : X ⊗ Z ⟶ 𝟙`. -/
theorem whiskerLeft_comp_evaluation_injective (X Z : C) [HasLeftDual X] {g g' : Z ⟶ ᘁX}
    (h : X ◁ g ≫ ε_ (ᘁX) X = X ◁ g' ≫ ε_ (ᘁX) X) : g = g' := by
  have h' := congrArg (tensorLeftHomEquiv Z (ᘁX) X (𝟙_ C)) h
  rw [tensorLeftHomEquiv_whiskerLeft_comp_evaluation,
    tensorLeftHomEquiv_whiskerLeft_comp_evaluation] at h'
  exact (cancel_mono (ρ_ _).inv).mp h'

/-- Every morphism `h : X ⊗ Z ⟶ 𝟙` is `X ◁ g ≫ ε` for the morphism `g : Z ⟶ ᘁX` that
corresponds to it under the adjunction between tensoring with `X` and with `ᘁX`. -/
theorem whiskerLeft_tensorLeftHomEquiv_comp_evaluation {X Z : C} [HasLeftDual X]
    (h : X ⊗ Z ⟶ 𝟙_ C) :
    X ◁ (tensorLeftHomEquiv Z (ᘁX) X (𝟙_ C) h ≫ (ρ_ _).hom) ≫ ε_ (ᘁX) X = h := by
  apply (tensorLeftHomEquiv Z (ᘁX) X (𝟙_ C)).injective
  rw [tensorLeftHomEquiv_whiskerLeft_comp_evaluation, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- Under the bijection between morphisms `Z ⟶ ᘁY` and morphisms `Y ⊗ Z ⟶ 𝟙`, composing
with the left dual of `f : X ⟶ Y` is composing with `f ▷ Z`. -/
theorem whiskerLeft_comp_leftAdjointMate_comp_evaluation {X Y Z : C} [HasLeftDual X]
    [HasLeftDual Y] (f : X ⟶ Y) (g : Z ⟶ ᘁY) :
    X ◁ (g ≫ ᘁf) ≫ ε_ (ᘁX) X = f ▷ Z ≫ Y ◁ g ≫ ε_ (ᘁY) Y := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, leftAdjointMate_comp_evaluation,
    whisker_exchange_assoc]

/-- The left dual `ᘁf : ᘁY ⟶ ᘁX` of a morphism `f : X ⟶ Y` is a monomorphism as soon as
tensoring `f` on the right with any object gives an epimorphism. -/
theorem mono_leftAdjointMate {X Y : C} [HasLeftDual X] [HasLeftDual Y] (f : X ⟶ Y)
    (hf : ∀ Z : C, Epi (f ▷ Z)) : Mono (ᘁf) := by
  refine ⟨fun {Z} g g' e => whiskerLeft_comp_evaluation_injective Y Z ?_⟩
  have := hf Z
  rw [← cancel_epi (f ▷ Z), ← whiskerLeft_comp_leftAdjointMate_comp_evaluation,
    ← whiskerLeft_comp_leftAdjointMate_comp_evaluation, e]

variable [Abelian C] [MonoidalPreadditive C]

/-- The left dual of a zero morphism is zero. -/
theorem leftAdjointMate_zero {X Y : C} [HasLeftDual X] [HasLeftDual Y] :
    (ᘁ(0 : X ⟶ Y)) = 0 := by
  simp [leftAdjointMate]

/-- Taking left duals is left exact: in an abelian monoidal category in which tensoring on
the right with any object is right exact, the left duals of a short exact sequence
`0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` form an exact sequence `ᘁX₃ ⟶ ᘁX₂ ⟶ ᘁX₁` whose first morphism is a
monomorphism. -/
theorem ShortComplex.ShortExact.exact_leftAdjointMate {S : ShortComplex C} (hS : S.ShortExact)
    [HasLeftDual S.X₁] [HasLeftDual S.X₂] [HasLeftDual S.X₃]
    (h : ∀ Z : C, PreservesFiniteColimits (tensorRight Z)) :
    (ShortComplex.mk (ᘁS.g) (ᘁS.f)
      (by rw [← comp_leftAdjointMate, S.zero, leftAdjointMate_zero])).Exact ∧ Mono (ᘁS.g) := by
  have key : ∀ Z : C, (S.map (tensorRight Z)).Exact ∧ Epi ((tensorRight Z).map S.g) :=
    fun Z => (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi _).mp (h Z) S hS
  have hmono : Mono (ᘁS.g) := mono_leftAdjointMate S.g fun Z => (key Z).2
  have hex : ∀ {Z : C} (k : Z ⟶ ᘁS.X₂), k ≫ (ᘁS.f) = 0 → ∃ l : Z ⟶ ᘁS.X₃, l ≫ (ᘁS.g) = k := by
    intro Z k hk
    have h0 : S.f ▷ Z ≫ S.X₂ ◁ k ≫ ε_ (ᘁS.X₂) S.X₂ = 0 := by
      rw [← whiskerLeft_comp_leftAdjointMate_comp_evaluation, hk,
        MonoidalPreadditive.whiskerLeft_zero, zero_comp]
    have : Epi (S.map (tensorRight Z)).g := (key Z).2
    obtain ⟨d, hd⟩ : ∃ d : S.X₃ ⊗ Z ⟶ 𝟙_ C, S.g ▷ Z ≫ d = S.X₂ ◁ k ≫ ε_ (ᘁS.X₂) S.X₂ :=
      ⟨(key Z).1.desc _ h0, (key Z).1.g_desc _ h0⟩
    refine ⟨tensorLeftHomEquiv Z (ᘁS.X₃) S.X₃ (𝟙_ C) d ≫ (ρ_ _).hom,
      whiskerLeft_comp_evaluation_injective S.X₂ Z ?_⟩
    rw [whiskerLeft_comp_leftAdjointMate_comp_evaluation,
      whiskerLeft_tensorLeftHomEquiv_comp_evaluation, hd]
  exact ⟨ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι' (ᘁS.g) _
    fun k hk => ⟨(hex k hk).choose, (hex k hk).choose_spec⟩), hmono⟩

end CategoryTheory
