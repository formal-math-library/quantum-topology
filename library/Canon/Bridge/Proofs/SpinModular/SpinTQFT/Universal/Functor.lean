import Canon.Other.Proofs.Lemmas.TQFT.BHMV.UniversalTensor
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The universal construction on a monoidal category

A function `τ` on the endomorphisms of the unit object gives to each object the formal
combinations of the morphisms from the unit, modulo those that pair to zero with all morphisms back
to it.  This is a lax monoidal functor to vector spaces.

## Main definitions

* `Canon.SpinTQFT.Space τ X`, with `Space.vector`, `Space.map` and `Space.join`.

## Main results

* `Canon.SpinTQFT.Space.injective_lift_join`
* `Canon.SpinTQFT.Space.map_join`, `map_associator_join`, `map_leftUnitor_join`,
  `map_rightUnitor_join`, `map_braiding_join`
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace Canon.SpinTQFT

universe w v u

variable {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞]
  {k : Type w} [Field k] (τ : (𝟙_ 𝒞 ⟶ 𝟙_ 𝒞) → k)

/-- The space of an object: the combinations of morphisms from the unit modulo those that pair to
zero with every morphism to the unit. -/
abbrev Space (X : 𝒞) : Type (max w v) :=
  universalSpace fun (y : X ⟶ 𝟙_ 𝒞) (x : 𝟙_ 𝒞 ⟶ X) => τ (x ≫ y)

namespace Space

variable {τ} {X Y Z X' Y' : 𝒞}

variable (τ) in
/-- The vector of a morphism from the unit. -/
def vector (x : 𝟙_ 𝒞 ⟶ X) : Space τ X :=
  universalSpace.vector _ x

/-- The value of vectors on a test. -/
def evaluate (y : X ⟶ 𝟙_ 𝒞) : Space τ X →ₗ[k] k :=
  universalSpace.evaluate y

/-- Two linear maps that agree on vectors are equal. -/
theorem hom_ext {W : Type*} [AddCommGroup W]
    [Module k W] {f g : Space τ X →ₗ[k] W} (h : ∀ x, f (vector τ x) = g (vector τ x)) : f = g :=
  LinearMap.ext_on_range universalSpace.span_vector h

@[simp]
theorem evaluate_vector (y : X ⟶ 𝟙_ 𝒞) (x : 𝟙_ 𝒞 ⟶ X) :
    evaluate y (vector τ x) = τ (x ≫ y) :=
  universalSpace.evaluate_vector y x

/-- Vectors with equal values on all tests are equal. -/
theorem ext_evaluate {v w : Space τ X} (h : ∀ y, evaluate y v = evaluate y w) : v = w :=
  universalSpace.ext_evaluate h

/-- The linear map of a morphism. -/
def map (f : X ⟶ Y) : Space τ X →ₗ[k] Space τ Y :=
  universalSpace.map (· ≫ f) fun y => ⟨f ≫ y, fun x => by rw [Category.assoc]⟩

@[simp]
theorem map_vector (f : X ⟶ Y) (x : 𝟙_ 𝒞 ⟶ X) : map f (vector τ x) = vector τ (x ≫ f) :=
  universalSpace.map_vector _ _ x

@[simp]
theorem map_id (X : 𝒞) : map (τ := τ) (𝟙 X) = LinearMap.id :=
  hom_ext fun x => by simp

theorem map_comp (f : X ⟶ Y) (g : Y ⟶ Z) : map (τ := τ) (f ≫ g) = map g ∘ₗ map f :=
  hom_ext fun x => by simp [Category.assoc]

theorem map_map (f : X ⟶ Y) (g : Y ⟶ Z) (v : Space τ X) : map g (map f v) = map (f ≫ g) v := by
  rw [map_comp]
  rfl

theorem evaluate_map (f : X ⟶ Y) (y : Y ⟶ 𝟙_ 𝒞) (v : Space τ X) :
    evaluate y (map f v) = evaluate (f ≫ y) v := by
  have h : evaluate (τ := τ) y ∘ₗ map f = evaluate (f ≫ y) :=
    hom_ext fun x => by simp [Category.assoc]
  exact LinearMap.congr_fun h v

/-- An isomorphism gives an isomorphism of spaces. -/
def mapEquiv (e : X ≅ Y) : Space τ X ≃ₗ[k] Space τ Y :=
  LinearEquiv.ofLinearMap (map e.hom) (map e.inv) (by rw [← map_comp, e.inv_hom_id, map_id])
    (by rw [← map_comp, e.hom_inv_id, map_id])

@[simp]
theorem mapEquiv_apply (e : X ≅ Y) (v : Space τ X) : mapEquiv e v = map e.hom v := rfl

/-- Two morphisms from the unit side by side. -/
def side (x : 𝟙_ 𝒞 ⟶ X) (y : 𝟙_ 𝒞 ⟶ Y) : 𝟙_ 𝒞 ⟶ X ⊗ Y :=
  (λ_ (𝟙_ 𝒞)).inv ≫ (x ⊗ₘ y)

theorem side_eq_left (x : 𝟙_ 𝒞 ⟶ X) (y : 𝟙_ 𝒞 ⟶ Y) :
    side x y = y ≫ (λ_ Y).inv ≫ x ▷ Y := by
  rw [side, tensorHom_def', leftUnitor_inv_naturality_assoc]

theorem side_eq_right (x : 𝟙_ 𝒞 ⟶ X) (y : 𝟙_ 𝒞 ⟶ Y) :
    side x y = x ≫ (ρ_ X).inv ≫ X ◁ y := by
  rw [side, tensorHom_def, unitors_inv_equal, rightUnitor_inv_naturality_assoc]

@[reassoc]
theorem side_comp_tensorHom (x : 𝟙_ 𝒞 ⟶ X) (y : 𝟙_ 𝒞 ⟶ Y) (f : X ⟶ X') (g : Y ⟶ Y') :
    side x y ≫ (f ⊗ₘ g) = side (x ≫ f) (y ≫ g) := by
  rw [side, side, Category.assoc, tensorHom_comp_tensorHom]

private theorem exists_join (X Y : 𝒞) : ∃ F : Space τ X →ₗ[k] Space τ Y →ₗ[k] Space τ (X ⊗ Y),
    ∀ x y, F (vector τ x) (vector τ y) = vector τ (side x y) := by
  classical
  let g : (𝟙_ 𝒞 ⟶ X) → Space τ Y →ₗ[k] Space τ (X ⊗ Y) := fun x => map ((λ_ Y).inv ≫ x ▷ Y)
  have hg : ∀ x y, g x (vector τ y) = map ((ρ_ X).inv ≫ X ◁ y) (vector τ x) := fun x y => by
    rw [map_vector, map_vector, ← side_eq_left, ← side_eq_right]
  let G := Finsupp.linearCombination k g
  have hG : ∀ (z : (𝟙_ 𝒞 ⟶ X) →₀ k) y,
      G z (vector τ y) = map ((ρ_ X).inv ≫ X ◁ y) (Submodule.Quotient.mk z) := fun z y => by
    induction z using Finsupp.induction_linear with
    | zero => rw [map_zero, LinearMap.zero_apply, Submodule.Quotient.mk_zero, map_zero]
    | add z z' h h' => rw [map_add, LinearMap.add_apply, h, h', Submodule.Quotient.mk_add, map_add]
    | single x r =>
      rw [Finsupp.linearCombination_single, LinearMap.smul_apply, hg, ← mul_one r,
        ← Finsupp.smul_single', Submodule.Quotient.mk_smul, map_smul, mul_one]
      rfl
  refine ⟨Submodule.liftQ _ G fun z hz => hom_ext fun y => ?_, fun x y => ?_⟩
  · rw [hG, (Submodule.Quotient.mk_eq_zero _).2 hz, map_zero, LinearMap.zero_apply]
  · refine (hG (Finsupp.single x 1) y).trans ?_
    exact (map_vector _ x).trans (by rw [side_eq_right])

/-- The product of vectors: morphisms from the unit side by side. -/
def join : Space τ X →ₗ[k] Space τ Y →ₗ[k] Space τ (X ⊗ Y) :=
  (exists_join X Y).choose

@[simp]
theorem join_vector (x : 𝟙_ 𝒞 ⟶ X) (y : 𝟙_ 𝒞 ⟶ Y) :
    join (vector τ x) (vector τ y) = vector τ (side x y) :=
  (exists_join X Y).choose_spec x y

/-- Products are natural. -/
theorem map_join (f : X ⟶ X') (g : Y ⟶ Y') (v : Space τ X) (w : Space τ Y) :
    map (f ⊗ₘ g) (join v w) = join (map f v) (map g w) := by
  have h : (join (τ := τ)).compr₂ (map (f ⊗ₘ g)) = join.compl₁₂ (map f) (map g) :=
    hom_ext fun x => hom_ext fun y => by simp [side_comp_tensorHom]
  exact LinearMap.congr_fun (LinearMap.congr_fun h v) w

theorem map_whiskerRight_join (f : X ⟶ X') (v : Space τ X) (w : Space τ Y) :
    map (f ▷ Y) (join v w) = join (map f v) w := by
  rw [← tensorHom_id, map_join, map_id, LinearMap.id_apply]

theorem map_whiskerLeft_join (g : Y ⟶ Y') (v : Space τ X) (w : Space τ Y) :
    map (X ◁ g) (join v w) = join v (map g w) := by
  rw [← id_tensorHom, map_join, map_id, LinearMap.id_apply]

/-- Products are associative. -/
theorem map_associator_join (u : Space τ X) (v : Space τ Y) (w : Space τ Z) :
    map (α_ X Y Z).hom (join (join u v) w) = join u (join v w) := by
  have h : ∀ x y z, map (α_ X Y Z).hom (join (join (vector τ x) (vector τ y)) (vector τ z)) =
      join (vector τ x) (join (vector τ y) (vector τ z)) := fun x y z => by
    simp only [join_vector, map_vector]
    congr 1
    simp only [side, tensorHom_def]
    monoidal
  induction u using Submodule.Quotient.induction_on with | _ u => ?_
  induction v using Submodule.Quotient.induction_on with | _ v => ?_
  induction w using Submodule.Quotient.induction_on with | _ w => ?_
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [Submodule.Quotient.mk_add, map_add, LinearMap.add_apply, ha, hb]
  | single x r =>
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [Submodule.Quotient.mk_add, map_add, LinearMap.add_apply, ha, hb]
  | single y s =>
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [Submodule.Quotient.mk_add, map_add, ha, hb]
  | single z t =>
    simp only [← Finsupp.smul_single_one x r, ← Finsupp.smul_single_one y s,
      ← Finsupp.smul_single_one z t, Submodule.Quotient.mk_smul, map_smul, LinearMap.smul_apply]
    exact congrArg _ (congrArg _ (congrArg _ (h x y z)))

section Unit

variable (hmul : ∀ f g : 𝟙_ 𝒞 ⟶ 𝟙_ 𝒞, τ (f ≫ g) = τ f * τ g) (hone : τ (𝟙 _) = 1)

include hmul in
/-- Pairs of tests separate, so the product is injective on the tensor product. -/
theorem injective_lift_join :
    Function.Injective (TensorProduct.lift (join (τ := τ) (X := X) (Y := Y))) := by
  refine (injective_iff_map_eq_zero _).2 fun t ht => universalSpace.tensor_eq_zero fun u w => ?_
  have key : evaluate ((u ⊗ₘ w) ≫ (λ_ (𝟙_ 𝒞)).hom) ∘ₗ TensorProduct.lift join =
      (TensorProduct.lid k k).toLinearMap ∘ₗ
        TensorProduct.map (evaluate (τ := τ) u) (evaluate w) := by
    refine TensorProduct.ext (hom_ext fun x => hom_ext fun y => ?_)
    simp only [LinearMap.compr₂ₛₗ_apply, TensorProduct.mk_apply, LinearMap.comp_apply,
      TensorProduct.lift.tmul, join_vector, evaluate_vector, LinearEquiv.coe_coe,
      TensorProduct.map_tmul, TensorProduct.lid_tmul, smul_eq_mul, ← hmul]
    rw [side_comp_tensorHom_assoc, side, tensorHom_def]
    congr 1
    monoidal
  have h := LinearMap.congr_fun key t
  rw [LinearMap.comp_apply, ht, map_zero] at h
  exact h.symm

include hmul hone in
/-- The space of the unit is the line. -/
theorem bijective_evaluate_id : Function.Bijective (evaluate (τ := τ) (𝟙 (𝟙_ 𝒞))) := by
  refine ⟨fun v w h => ext_evaluate fun y => ?_, fun c => ⟨c • vector τ (𝟙 _), by simp [hone]⟩⟩
  have hy : evaluate (τ := τ) y = τ y • evaluate (𝟙 _) :=
    hom_ext fun x => by simp [hmul, mul_comm]
  rw [hy, LinearMap.smul_apply, LinearMap.smul_apply, h]

include hmul hone in
/-- The space of the unit as the scalars. -/
def unitEquiv : Space τ (𝟙_ 𝒞) ≃ₗ[k] k :=
  LinearEquiv.ofBijective _ (bijective_evaluate_id hmul hone)

/-- The value of a closed morphism. -/
@[simp]
theorem unitEquiv_vector (f : 𝟙_ 𝒞 ⟶ 𝟙_ 𝒞) : unitEquiv hmul hone (vector τ f) = τ f := by
  simp [unitEquiv]

theorem unitEquiv_symm_one : (unitEquiv hmul hone).symm 1 = vector τ (𝟙 _) :=
  (unitEquiv hmul hone).symm_apply_eq.2 (by rw [unitEquiv_vector, hone])

include hmul hone in
/-- The unit is a left unit for products. -/
theorem map_leftUnitor_join (v : Space τ (𝟙_ 𝒞)) (w : Space τ X) :
    map (λ_ X).hom (join v w) = unitEquiv hmul hone v • w := by
  have hv : v = unitEquiv hmul hone v • vector τ (𝟙 _) :=
    (unitEquiv hmul hone).injective (by simp [hone])
  conv_lhs => rw [hv, map_smul, LinearMap.smul_apply, map_smul]
  refine congrArg (_ • ·) ?_
  have h : map (λ_ X).hom ∘ₗ join (vector τ (𝟙 (𝟙_ 𝒞))) = LinearMap.id :=
    hom_ext fun x => by simp [side_eq_left]
  exact LinearMap.congr_fun h w

include hmul hone in
/-- The unit is a right unit for products. -/
theorem map_rightUnitor_join (w : Space τ X) (v : Space τ (𝟙_ 𝒞)) :
    map (ρ_ X).hom (join w v) = unitEquiv hmul hone v • w := by
  have hv : v = unitEquiv hmul hone v • vector τ (𝟙 _) :=
    (unitEquiv hmul hone).injective (by simp [hone])
  conv_lhs => rw [hv, map_smul, map_smul]
  refine congrArg (_ • ·) ?_
  have h : map (ρ_ X).hom ∘ₗ join.flip (vector τ (𝟙 (𝟙_ 𝒞))) = LinearMap.id :=
    hom_ext fun x => by simp [side_eq_right]
  exact LinearMap.congr_fun h w

end Unit

/-- Products are commutative along the braiding. -/
theorem map_braiding_join [BraidedCategory 𝒞] (v : Space τ X) (w : Space τ Y) :
    map (β_ X Y).hom (join v w) = join w v := by
  have h : (join (τ := τ)).compr₂ (map (β_ X Y).hom) = (join (X := Y) (Y := X)).flip :=
    hom_ext fun x => hom_ext fun y => by
      simp only [LinearMap.compr₂_apply, LinearMap.flip_apply, join_vector, map_vector, side,
        Category.assoc, BraidedCategory.braiding_naturality]
      rw [← Category.assoc, leftUnitor_inv_braiding, unitors_inv_equal]
  exact LinearMap.congr_fun (LinearMap.congr_fun h v) w

end Space

end Canon.SpinTQFT

end
