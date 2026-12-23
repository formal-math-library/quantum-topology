/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Pivotal.HaarDecomposition

/-!
# Sliding a morphism from one family of simple objects to another

In a graded category an object `U` of degree `g` moves the simple objects of one component to
those of another.  For a morphism at every member of a family `s` the average over a second
family `r` of its extensions to the `r j ⊗ U`, the members traced on the left with their right
dimensions, is `U` beside the average over `s`.  So averaged weights of a coupon are weights of
one morphism.

## Main definitions

* `Pivotal.rotateOutLeft`, `Pivotal.rotateInLeft`: rotations with the bystander on the right.

## Main results

* `Pivotal.sum_rotateInLeft_comp_rotateOutLeft`: completeness of the rotated decompositions.
* `Pivotal.sum_leftPartialTrace_extension`: the sliding lemma for two families.
-/

open CategoryTheory MonoidalCategory

universe v u

noncomputable section

namespace Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Rotation

variable (X X' Y Y' U : C) [ExactPairing X X'] [ExactPairing X' X] [ExactPairing Y Y']
  [ExactPairing Y' Y]

/-- Rotation of `i : X ⟶ Y ⊗ U` into `Y' ⟶ U ⊗ X'`. -/
def rotateOutLeft : (X ⟶ Y ⊗ U) ≃ (Y' ⟶ U ⊗ X') :=
  (tensorLeftHomEquiv X Y Y' U).symm.trans (tensorRightHomEquiv Y' X X' U)

/-- Rotation of `p : Y ⊗ U ⟶ X` into `U ⊗ X' ⟶ Y'`. -/
def rotateInLeft : (Y ⊗ U ⟶ X) ≃ (U ⊗ X' ⟶ Y') :=
  (tensorLeftHomEquiv U Y' Y X).trans (tensorRightHomEquiv U X' X Y').symm

variable {X X' Y Y' U}

/-- A composite `X ⟶ Y ⊗ U ⟶ X` as a left partial trace. -/
theorem comp_eq_leftPartialTrace (i : X ⟶ Y ⊗ U) (p : Y ⊗ U ⟶ X) :
    i ≫ p = leftPartialTrace Y' Y
      ((tensorLeftHomEquiv X Y Y' U).symm i ≫ tensorLeftHomEquiv U Y' Y X p) := by
  conv_lhs => rw [← (tensorLeftHomEquiv X Y Y' U).apply_symm_apply i,
    ← (tensorLeftHomEquiv U Y' Y X).symm_apply_apply p]
  generalize (tensorLeftHomEquiv X Y Y' U).symm i = iL
  generalize tensorLeftHomEquiv U Y' Y X p = pL
  simp [tensorLeftHomEquiv, leftPartialTrace]

/-- The rotated composite as a right partial trace. -/
theorem rotateOutLeft_comp_rotateInLeft (i : X ⟶ Y ⊗ U) (p : Y ⊗ U ⟶ X) :
    rotateOutLeft X X' Y Y' U i ≫ rotateInLeft X X' Y Y' U p = rightPartialTrace X X'
      ((tensorLeftHomEquiv X Y Y' U).symm i ≫ tensorLeftHomEquiv U Y' Y X p) := by
  simp [rotateOutLeft, rotateInLeft, tensorRightHomEquiv, rightPartialTrace]

/-- The right trace of `i ≫ p` is the left trace of the rotated composite. -/
theorem rightTrace_comp_eq_leftTrace_rotate (i : X ⟶ Y ⊗ U) (p : Y ⊗ U ⟶ X) :
    rightTrace X X' (i ≫ p) =
      leftTrace Y' Y (rotateOutLeft X X' Y Y' U i ≫ rotateInLeft X X' Y Y' U p) := by
  rw [comp_eq_leftPartialTrace (Y' := Y') i p, rotateOutLeft_comp_rotateInLeft,
    rightTrace_leftPartialTrace]

/-- Normal form of the left-hand side of `leftPartialTrace_conj`. -/
theorem leftPartialTrace_conj_aux (iL : Y' ⊗ X ⟶ U) (pL : U ⟶ Y' ⊗ X) {V W : C}
    (b : X ⊗ V ⟶ X ⊗ W) :
    leftPartialTrace Y Y' ((α_ Y U V).inv ≫
        (Y ◁ pL ≫ (α_ Y Y' X).inv ≫ ε_ Y' Y ▷ X ≫ (λ_ X).hom) ▷ V ≫ b ≫
        ((λ_ X).inv ≫ η_ Y Y' ▷ X ≫ (α_ Y Y' X).hom ≫ Y ◁ iL) ▷ W ≫ (α_ Y U W).hom) =
      pL ▷ V ⊗≫ Y' ◁ b ⊗≫ iL ▷ W := by
  dsimp only [leftPartialTrace]
  calc
    _ = 𝟙 _ ⊗≫ (η_ Y' Y ▷ U ≫ (Y' ⊗ Y) ◁ pL) ▷ V ⊗≫ Y' ◁ ε_ Y' Y ▷ (X ⊗ V) ⊗≫ Y' ◁ b ⊗≫
        Y' ◁ η_ Y Y' ▷ (X ⊗ W) ⊗≫ ((Y' ⊗ Y) ◁ iL ≫ ε_ Y Y' ▷ U) ▷ W ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ pL ≫ η_ Y' Y ▷ (Y' ⊗ X)) ▷ V ⊗≫ Y' ◁ ε_ Y' Y ▷ (X ⊗ V) ⊗≫ Y' ◁ b ⊗≫
        Y' ◁ η_ Y Y' ▷ (X ⊗ W) ⊗≫ (ε_ Y Y' ▷ (Y' ⊗ X) ≫ 𝟙_ C ◁ iL) ▷ W ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange (η_ Y' Y) pL, whisker_exchange (ε_ Y Y') iL]
    _ = pL ▷ V ⊗≫ (η_ Y' Y ▷ Y' ⊗≫ Y' ◁ ε_ Y' Y) ▷ (X ⊗ V) ⊗≫ Y' ◁ b ⊗≫
        (Y' ◁ η_ Y Y' ⊗≫ ε_ Y Y' ▷ Y') ▷ (X ⊗ W) ⊗≫ iL ▷ W := by
      monoidal
    _ = _ := by
      rw [ExactPairing.coevaluation_evaluation'', ExactPairing.evaluation_coevaluation'']
      monoidal

/-- The left partial trace over `Y` of a morphism at `X` read at `Y ⊗ U` closes its `X` strand
around the rotated composite. -/
theorem leftPartialTrace_conj (i : X ⟶ Y ⊗ U) (p : Y ⊗ U ⟶ X) {V W : C} (b : X ⊗ V ⟶ X ⊗ W) :
    leftPartialTrace Y Y' ((α_ Y U V).inv ≫ p ▷ V ≫ b ≫ i ▷ W ≫ (α_ Y U W).hom) =
      𝟙 _ ⊗≫ U ◁ η_ X' X ▷ V ⊗≫ (U ⊗ X') ◁ b ⊗≫
        (rotateInLeft X X' Y Y' U p ≫ rotateOutLeft X X' Y Y' U i) ▷ (X ⊗ W) ⊗≫
        U ◁ ε_ X X' ▷ W ⊗≫ 𝟙 _ := by
  have hi := (tensorLeftHomEquiv X Y Y' U).apply_symm_apply i
  have hp := (tensorLeftHomEquiv U Y' Y X).symm_apply_apply p
  generalize (tensorLeftHomEquiv X Y Y' U).symm i = iL at hi
  generalize tensorLeftHomEquiv U Y' Y X p = pL at hp
  subst hi hp
  simp only [rotateOutLeft, rotateInLeft, Equiv.trans_apply, Equiv.symm_apply_apply,
    Equiv.apply_symm_apply]
  dsimp only [tensorLeftHomEquiv, tensorRightHomEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  rw [leftPartialTrace_conj_aux]
  symm
  calc
    _ = 𝟙 _ ⊗≫ U ◁ η_ X' X ▷ V ⊗≫
        ((U ⊗ X') ◁ b ≫ (pL ▷ X' ≫ (α_ Y' X X').hom ≫ Y' ◁ ε_ X' X ≫ (ρ_ Y').hom) ▷ (X ⊗ W)) ⊗≫
        ((ρ_ Y').inv ≫ Y' ◁ η_ X X' ≫ (α_ Y' X X').inv ≫ iL ▷ X') ▷ (X ⊗ W) ⊗≫
        U ◁ ε_ X X' ▷ W ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ U ◁ η_ X' X ▷ V ⊗≫
        ((pL ▷ X' ≫ (α_ Y' X X').hom ≫ Y' ◁ ε_ X' X ≫ (ρ_ Y').hom) ▷ (X ⊗ V) ≫ Y' ◁ b) ⊗≫
        ((ρ_ Y').inv ≫ Y' ◁ η_ X X' ≫ (α_ Y' X X').inv ≫ iL ▷ X') ▷ (X ⊗ W) ⊗≫
        U ◁ ε_ X X' ▷ W ⊗≫ 𝟙 _ := by
      rw [whisker_exchange _ b]
    _ = 𝟙 _ ⊗≫ (U ◁ η_ X' X ≫ pL ▷ (X' ⊗ X)) ▷ V ⊗≫ Y' ◁ ε_ X' X ▷ (X ⊗ V) ⊗≫ Y' ◁ b ⊗≫
        Y' ◁ η_ X X' ▷ (X ⊗ W) ⊗≫ (iL ▷ (X' ⊗ X) ≫ U ◁ ε_ X X') ▷ W ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (pL ▷ 𝟙_ C ≫ (Y' ⊗ X) ◁ η_ X' X) ▷ V ⊗≫ Y' ◁ ε_ X' X ▷ (X ⊗ V) ⊗≫ Y' ◁ b ⊗≫
        Y' ◁ η_ X X' ▷ (X ⊗ W) ⊗≫ ((Y' ⊗ X) ◁ ε_ X X' ≫ iL ▷ 𝟙_ C) ▷ W ⊗≫ 𝟙 _ := by
      rw [whisker_exchange pL (η_ X' X), ← whisker_exchange iL (ε_ X X')]
    _ = pL ▷ V ⊗≫ Y' ◁ (X ◁ η_ X' X ⊗≫ ε_ X' X ▷ X) ▷ V ⊗≫ Y' ◁ b ⊗≫
        Y' ◁ (η_ X X' ▷ X ⊗≫ X ◁ ε_ X X') ▷ W ⊗≫ iL ▷ W := by
      monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'', ExactPairing.coevaluation_evaluation'']
      monoidal

end Rotation

section Sliding

variable {k : Type*} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- `rotateOutLeft` commutes with finite linear combinations. -/
theorem rotateOutLeft_sum_smul {X X' Y Y' U : C} [ExactPairing X X'] [ExactPairing Y Y']
    {J : Type*} (t : Finset J) (c : J → k)
    (f : J → (X ⟶ Y ⊗ U)) :
    rotateOutLeft X X' Y Y' U (∑ a ∈ t, c a • f a) =
      ∑ a ∈ t, c a • rotateOutLeft X X' Y Y' U (f a) := by
  simp [rotateOutLeft, tensorLeftHomEquiv, tensorRightHomEquiv, Preadditive.sum_comp,
    Preadditive.comp_sum, sum_whiskerRight, whiskerLeft_sum]

variable {ι κ : Type*} (s s' : ι → C) (r r' : κ → C) [∀ i, ExactPairing (s i) (s' i)]
  [∀ i, ExactPairing (s' i) (s i)] [∀ j, ExactPairing (r j) (r' j)]
  [∀ j, ExactPairing (r' j) (r j)] (hunit : (𝟙 (𝟙_ C) : 𝟙_ C ⟶ 𝟙_ C) ≠ 0)
  (d : ι → k) (hd : ∀ i, rightTrace (s i) (s' i) (𝟙 _) = d i • 𝟙 _)
  (e : κ → k) (he : ∀ j, rightTrace (r j) (r' j) (𝟙 _) = e j • 𝟙 _)
  (hd0 : ∀ i, d i ≠ 0) (he0 : ∀ j, e j ≠ 0)
  (hend : ∀ i (f : s i ⟶ s i), ∃ c : k, f = c • 𝟙 _)
  (horth : ∀ i i', i ≠ i' → ∀ f : s i ⟶ s i', f = 0)
  (hend' : ∀ j (f : r' j ⟶ r' j), ∃ c : k, f = c • 𝟙 _)
  (horth' : ∀ j j', j ≠ j' → ∀ f : r' j ⟶ r' j', f = 0)
  [Fintype ι] [Fintype κ] (U : C) {A : κ → ι → Type*} [∀ j i, Fintype (A j i)]
  (inc : ∀ j i, A j i → (s i ⟶ r j ⊗ U)) (prj : ∀ j i, A j i → (r j ⊗ U ⟶ s i))
  (htot : ∀ j, ∑ i, ∑ a, prj j i a ≫ inc j i a = 𝟙 _)
  {B : ι → κ → Type*} [∀ i j, Fintype (B i j)]
  (inc' : ∀ i j, B i j → (r' j ⟶ U ⊗ s' i)) (prj' : ∀ i j, B i j → (U ⊗ s' i ⟶ r' j))
  (htot' : ∀ i, ∑ j, ∑ b, prj' i j b ≫ inc' i j b = 𝟙 _)

include hunit hd he hd0 he0 hend horth hend' horth' htot htot' in
/-- **Completeness of the rotated decompositions** of the `r j ⊗ U` over `s`, weighted by the
ratios of right dimensions. -/
theorem sum_rotateInLeft_comp_rotateOutLeft (i : ι) :
    ∑ j, ∑ a : A j i, (e j / d i) •
        (rotateInLeft (s i) (s' i) (r j) (r' j) U (prj j i a) ≫
          rotateOutLeft (s i) (s' i) (r j) (r' j) U (inc j i a)) = 𝟙 (U ⊗ s' i) := by
  set P : U ⊗ s' i ⟶ U ⊗ s' i := ∑ j, ∑ a : A j i, (e j / d i) •
        (rotateInLeft (s i) (s' i) (r j) (r' j) U (prj j i a) ≫
          rotateOutLeft (s i) (s' i) (r j) (r' j) U (inc j i a)) with hP
  have key : ∀ (j₀ : κ) (f : r' j₀ ⟶ U ⊗ s' i), f ≫ P = f := by
    intro j₀ f
    obtain ⟨f₀, rfl⟩ := (rotateOutLeft (s i) (s' i) (r j₀) (r' j₀) U).surjective f
    choose lam hlam using fun a : A j₀ i => hend i (f₀ ≫ prj j₀ i a)
    have hf₀ : f₀ = ∑ a, lam a • inc j₀ i a := by
      calc f₀ = f₀ ≫ ∑ i', ∑ a, prj j₀ i' a ≫ inc j₀ i' a := by rw [htot, Category.comp_id]
        _ = ∑ i', ∑ a, (f₀ ≫ prj j₀ i' a) ≫ inc j₀ i' a := by
          simp [Preadditive.comp_sum]
        _ = ∑ a : A j₀ i, (f₀ ≫ prj j₀ i a) ≫ inc j₀ i a := by
          refine Finset.sum_eq_single i (fun i' _ hne => ?_) (fun h => absurd (Finset.mem_univ _) h)
          refine Finset.sum_eq_zero fun a _ => ?_
          rw [horth i i' (Ne.symm hne) (f₀ ≫ prj j₀ i' a), Limits.zero_comp]
        _ = _ := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [hlam a, Linear.smul_comp, Category.id_comp]
    calc rotateOutLeft (s i) (s' i) (r j₀) (r' j₀) U f₀ ≫ P
        = ∑ j, ∑ a : A j i, (e j / d i) •
            ((rotateOutLeft (s i) (s' i) (r j₀) (r' j₀) U f₀ ≫
              rotateInLeft (s i) (s' i) (r j) (r' j) U (prj j i a)) ≫
              rotateOutLeft (s i) (s' i) (r j) (r' j) U (inc j i a)) := by
          simp [hP, Preadditive.comp_sum]
      _ = ∑ a : A j₀ i, (e j₀ / d i) •
            ((rotateOutLeft (s i) (s' i) (r j₀) (r' j₀) U f₀ ≫
              rotateInLeft (s i) (s' i) (r j₀) (r' j₀) U (prj j₀ i a)) ≫
              rotateOutLeft (s i) (s' i) (r j₀) (r' j₀) U (inc j₀ i a)) := by
          refine Finset.sum_eq_single j₀ (fun j _ hne => ?_) (fun h => absurd (Finset.mem_univ _) h)
          refine Finset.sum_eq_zero fun a _ => ?_
          rw [horth' j₀ j (Ne.symm hne) (_ ≫ _), Limits.zero_comp, smul_zero]
      _ = ∑ a : A j₀ i, lam a • rotateOutLeft (s i) (s' i) (r j₀) (r' j₀) U (inc j₀ i a) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          obtain ⟨c, hc⟩ := hend' j₀ (rotateOutLeft (s i) (s' i) (r j₀) (r' j₀) U f₀ ≫
              rotateInLeft (s i) (s' i) (r j₀) (r' j₀) U (prj j₀ i a))
          have hcd : c * e j₀ = lam a * d i := by
            have h := rightTrace_comp_eq_leftTrace_rotate (X' := s' i) (Y' := r' j₀) f₀
              (prj j₀ i a)
            have h2 : leftTrace (r' j₀) (r j₀) (𝟙 _) = rightTrace (r j₀) (r' j₀) (𝟙 _) := by
              simp [rightTrace, leftTrace]
            rw [hlam a, hc, rightTrace_smul, leftTrace_smul, hd i, h2, he j₀, smul_smul,
              smul_smul] at h
            by_contra hne
            apply hunit
            rw [← inv_smul_smul₀ (sub_ne_zero.2 hne) (𝟙 (𝟙_ C) : 𝟙_ C ⟶ 𝟙_ C), sub_smul, h,
              sub_self, smul_zero]
          rw [hc, Linear.smul_comp, Category.id_comp, smul_smul]
          congr 1
          have hi := hd0 i
          have hj := he0 j₀
          field_simp
          linear_combination hcd
      _ = rotateOutLeft (s i) (s' i) (r j₀) (r' j₀) U f₀ := by
          rw [← rotateOutLeft_sum_smul, ← hf₀]
  calc P = (∑ j, ∑ b, prj' i j b ≫ inc' i j b) ≫ P := by rw [htot' i, Category.id_comp]
    _ = ∑ j, ∑ b, prj' i j b ≫ inc' i j b ≫ P := by
      simp [Preadditive.sum_comp]
    _ = ∑ j, ∑ b, prj' i j b ≫ inc' i j b := by
      simp only [key]
    _ = 𝟙 _ := htot' i

include hunit hd he hd0 he0 hend horth hend' horth' htot htot' in
/-- **The sliding lemma for two families**: for any morphisms `M i` at the members of `s`, the
sum over `r` of the left partial traces of their extensions to the `r j ⊗ U`, weighted by the
right dimensions, is `U` beside the weighted sum of the left partial traces of the `M i`. -/
theorem sum_leftPartialTrace_extension (V : C) {V' : C} (M : ∀ i, s i ⊗ V ⟶ s i ⊗ V') :
    ∑ j, e j • leftPartialTrace (r j) (r' j) ((α_ (r j) U V).inv ≫
        (∑ i, ∑ a : A j i, prj j i a ▷ V ≫ M i ≫ inc j i a ▷ V') ≫ (α_ (r j) U V').hom) =
      U ◁ ∑ i, d i • leftPartialTrace (s i) (s' i) (M i) := by
  -- the strand of `M i` closed around an endomorphism of `U ⊗ s' i`
  let Φ : ∀ i, (U ⊗ s' i ⟶ U ⊗ s' i) →ₗ[k] (U ⊗ V ⟶ U ⊗ V') := fun i =>
    { toFun := fun φ => 𝟙 _ ⊗≫ U ◁ η_ (s' i) (s i) ▷ V ⊗≫ (U ⊗ s' i) ◁ M i ⊗≫
        φ ▷ (s i ⊗ V') ⊗≫ U ◁ ε_ (s i) (s' i) ▷ V' ⊗≫ 𝟙 _
      map_add' := fun φ ψ => by simp [monoidalComp]
      map_smul' := fun c φ => by simp [monoidalComp] }
  have hΦone : ∀ i, Φ i (𝟙 _) = U ◁ leftPartialTrace (s i) (s' i) (M i) := by
    intro i
    dsimp only [Φ, leftPartialTrace, LinearMap.coe_mk, AddHom.coe_mk]
    monoidal
  have h1 : ∀ j, leftPartialTrace (r j) (r' j) ((α_ (r j) U V).inv ≫
        (∑ i, ∑ a : A j i, prj j i a ▷ V ≫ M i ≫ inc j i a ▷ V') ≫ (α_ (r j) U V').hom) =
      ∑ i, ∑ a : A j i, Φ i (rotateInLeft (s i) (s' i) (r j) (r' j) U (prj j i a) ≫
        rotateOutLeft (s i) (s' i) (r j) (r' j) U (inc j i a)) := by
    intro j
    simp only [Preadditive.comp_sum, Preadditive.sum_comp, leftPartialTrace_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
    have h := leftPartialTrace_conj (X' := s' i) (Y' := r' j) (inc j i a) (prj j i a) (M i)
    simpa [Φ] using h
  simp only [h1, Finset.smul_sum]
  rw [Finset.sum_comm, whiskerLeft_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MonoidalLinear.whiskerLeft_smul, ← hΦone i,
    ← sum_rotateInLeft_comp_rotateOutLeft s s' r r' hunit d hd e he hd0 he0 hend horth hend'
      horth' U inc prj htot inc' prj' htot' i]
  simp only [map_sum, map_smul, Finset.smul_sum, smul_smul, mul_div_cancel₀ _ (hd0 i)]

end Sliding

end Pivotal

end
