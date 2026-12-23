import Canon.AlgebraicGeometry.IndCoh.ConvolutionDuality
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Types.Basic

universe u v₂ u₂

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite

namespace AlgebraicGeometry.QCohConvolutionDualitySanity

attribute [local simp] types_tensorObj_def types_tensorUnit_def

/-- Subsets pushed forward by images, a model of `QCoh_*` on `Type`. -/
abbrev setPush : Type u ⥤ Type u where
  obj S := Set S
  map f := ↾fun A => f '' A

/-- Subsets pulled back by preimages, a model of `QCoh^*` on `Type`. -/
abbrev setPull : (Type u)ᵒᵖ ⥤ Type u where
  obj S := Set S.unop
  map f := ↾fun A => f.unop ⁻¹' A

/-- `setPush` is lax monoidal by the product of subsets. -/
instance : setPush.{u}.LaxMonoidal where
  ε := ↾fun _ => Set.univ
  μ X Y := ↾fun p : Set X × Set Y => (p.1 ×ˢ p.2 : Set (X × Y))
  μ_natural_left _ _ := by ext ⟨A, B⟩ ⟨x, y⟩; aesop
  μ_natural_right _ _ := by ext ⟨A, B⟩ ⟨x, y⟩; aesop
  associativity _ _ _ := by ext ⟨⟨A, B⟩, C⟩ ⟨x, y, z⟩; aesop
  left_unitality _ := by ext ⟨_, A⟩ x; aesop
  right_unitality _ := by ext ⟨A, _⟩ x; aesop

/-- `setPull` is lax monoidal by the product of subsets. -/
instance : setPull.{u}.LaxMonoidal where
  ε := ↾fun _ => Set.univ
  μ X Y := ↾fun p : Set X.unop × Set Y.unop => (p.1 ×ˢ p.2 : Set (X.unop × Y.unop))
  μ_natural_left _ _ := by ext ⟨A, B⟩ ⟨x, y⟩; aesop
  μ_natural_right _ _ := by ext ⟨A, B⟩ ⟨x, y⟩; aesop
  associativity _ _ _ := by ext ⟨⟨A, B⟩, C⟩ ⟨x, y, z⟩; aesop
  left_unitality _ := by ext ⟨_, A⟩ x; aesop
  right_unitality _ := by ext ⟨A, _⟩ x; aesop

/-- `setPull` is lax braided: the preimage of `B ×ˢ A` under the swap is `A ×ˢ B`. -/
instance : setPull.{u}.LaxBraided where
  braided _ _ := by ext ⟨A, B⟩ ⟨y, x⟩; exact and_comm

/-- The subset model of `QCoh` on `Type`. -/
def setQCoh : QCohPushPull (Type u) (Type u) where
  push := setPush
  pull := setPull
  pull_obj _ := rfl
  ε_pull := rfl
  μ_pull _ _ := rfl

/-- A monoid as a monoid object of `Type`. -/
abbrev monObjOfMonoid (M : Type u) [Monoid M] : MonObj M where
  one := ↾fun _ => 1
  mul := ↾fun p => p.1 * p.2
  one_mul := by cat_disch
  mul_one := by cat_disch
  mul_assoc := by
    ext ⟨⟨x, y⟩, z⟩
    simp only [types_tensorObj_def, TypeCat.Fun.toFun_apply, comp_apply, TypeCat.hom_ofHom,
      whiskerRight_apply, TypeCat.Fun.coe_mk, _root_.mul_assoc, associator_hom_apply,
      whiskerLeft_apply]

attribute [local instance] monObjOfMonoid

variable (G : Type u) [Monoid G]

/-- In the subset model, the convolution of the point subsets `{a}`, `{b}` of a monoid is
`{a * b}` (`δ_a ⋆ δ_b = δ_{ab}`).
Catalogue: rt-def-qcoh-conv-qcoh-ptw. -/
theorem convolution_mul_singleton (a b : G) :
    MonObj.mul (X := (setQCoh.convolution G).X) (({a} : Set G), ({b} : Set G)) =
      ({a * b} : Set G) := by
  change (fun p : G × G => p.1 * p.2) '' (({a} : Set G) ×ˢ ({b} : Set G)) = {a * b}
  simp only [Set.singleton_prod_singleton, Set.image_singleton]

/-- In the subset model, the unit of `QCoh(G)_conv` is `{1}` (`e_* k = δ_1`).
Catalogue: rt-def-qcoh-conv-qcoh-ptw. -/
theorem convolution_one :
    MonObj.one (X := (setQCoh.convolution G).X) PUnit.unit = ({1} : Set G) := by
  change (fun _ : PUnit => (1 : G)) '' Set.univ = {1}
  simp only [Set.image_univ, Set.range_const]

/-- In the subset model, the pointwise product of subsets `A`, `B` of `S` is `A ∩ B`
(`Δ^*(A ⊠ B)`).
Catalogue: rt-def-qcoh-conv-qcoh-ptw. -/
theorem pointwise_mul (S : Type u) (A B : Set S) :
    MonObj.mul (X := (setQCoh.pointwise S).X) (A, B) = A ∩ B :=
  Set.ext fun _ => Iff.rfl

/-- In the subset model, the unit of `QCoh(S)_ptw` is all of `S` (`O_S = p^* k`).
Catalogue: rt-def-qcoh-conv-qcoh-ptw. -/
theorem pointwise_one (S : Type u) :
    MonObj.one (X := (setQCoh.pointwise S).X) PUnit.unit = (Set.univ : Set S) :=
  Set.ext fun _ => Iff.rfl

end AlgebraicGeometry.QCohConvolutionDualitySanity

namespace AlgebraicGeometry.QCohPushPull

/-- Agreement: `QCoh(G)_conv` and `QCoh(G)_ptw` are monoidal structures on the same `QCoh(G)`.
Catalogue: rt-def-qcoh-conv-qcoh-ptw. -/
theorem convolution_X_eq_pointwise_X {C : Type u} [Category.{v₂} C] [CartesianMonoidalCategory C]
    [BraidedCategory C] {𝒟 : Type u₂} [Category.{v₂} 𝒟] [MonoidalCategory 𝒟] [BraidedCategory 𝒟]
    (Q : QCohPushPull C 𝒟) (G : C) [MonObj G] : (Q.convolution G).X = (Q.pointwise G).X :=
  (Q.pull_obj G).symm

/-- Characterisation: for every `QCoh` datum, `QCoh(S)_ptw` is commutative,
`Δ^*(F ⊠ F') ≅ Δ^*(F' ⊠ F)` compatibly with the braiding of the target category `𝒟`.
Catalogue: rt-def-qcoh-conv-qcoh-ptw. -/
theorem pointwise_mul_comm {C : Type u} [Category.{v₂} C] [CartesianMonoidalCategory C]
    [BraidedCategory C] {𝒟 : Type u₂} [Category.{v₂} 𝒟] [MonoidalCategory 𝒟] [BraidedCategory 𝒟]
    (Q : QCohPushPull C 𝒟) (S : C) :
    (β_ (Q.pointwise S).X (Q.pointwise S).X).hom ≫ MonObj.mul = MonObj.mul :=
  IsCommMonObj.mul_comm _

end AlgebraicGeometry.QCohPushPull

namespace CategoryTheory.MonObj.FrobeniusSelfDuality

variable {𝒟 : Type u₂} [Category.{v₂} 𝒟] [MonoidalCategory 𝒟] {A : 𝒟} [MonObj A]
  (R : FrobeniusSelfDuality A)

/-- Characterisation: the self-duality counit on `𝟙_A ⊠ a` is `Hom_A(𝟙_A, a)`,
`ε(𝟙_A, -) = 𝟙_A^R`.
Catalogue: rt-def-two-canonical-self-dualities-l-r-rigid-monoidal-category-l-r. -/
theorem counitPairing_one :
    (λ_ A).inv ≫ MonObj.one ▷ A ≫ MonObj.counitPairing A R.counit = R.counit := by
  simp only [MonObj.counitPairing, one_mul_assoc, Iso.inv_hom_id_assoc]

/-- Non-instance: a self-duality with `𝟙_A^R = 0` exists only on a zero `A`.
Catalogue: rt-def-two-canonical-self-dualities-l-r-rigid-monoidal-category-l-r. -/
theorem isZero_of_counit_eq_zero [Preadditive 𝒟] [MonoidalPreadditive 𝒟] (h : R.counit = 0) :
    Limits.IsZero A := by
  have e := R.evaluation_coevaluation
  simp only [MonObj.counitPairing, h, Limits.comp_zero, MonoidalPreadditive.whiskerLeft_zero]
    at e
  rw [Limits.IsZero.iff_id_eq_zero]
  have hid : 𝟙 A = (λ_ A).inv ≫ ((λ_ A).hom ≫ (ρ_ A).inv) ≫ (ρ_ A).hom := by
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hid, ← e]
  simp only [Limits.zero_comp, Limits.comp_zero]

/-- `f : A ⟶ A` is recovered from `(f ⊗ id)(u)` by the zig-zag. -/
lemma whisker_unit_eq (f : A ⟶ A) :
    (R.unit ≫ f ▷ A) ▷ A ≫ (α_ A A A).hom ≫ A ◁ MonObj.counitPairing A R.counit =
      (λ_ A).hom ≫ f ≫ (ρ_ A).inv := by
  rw [comp_whiskerRight, Category.assoc, associator_naturality_left_assoc, ← whisker_exchange,
    reassoc_of% R.evaluation_coevaluation]
  simp only [MonoidalCategory.whiskerRight_id, Iso.inv_hom_id_assoc]

/-- `f ↦ (f ⊗ id)(u)` is injective. -/
lemma eq_of_unit (f g : A ⟶ A) (h : R.unit ≫ f ▷ A = R.unit ≫ g ▷ A) : f = g := by
  have hf := R.whisker_unit_eq f
  rw [h, R.whisker_unit_eq g] at hf
  simpa only [Iso.cancel_iso_inv_right_assoc, Iso.cancel_iso_hom_left] using hf.symm

/-- `Σ c(u₁) u₂ = 𝟙_A`, the zig-zag at the unit of `A`. -/
lemma unit_counit_whiskerRight :
    R.unit ≫ R.counit ▷ A = MonObj.one ≫ (λ_ A).inv := by
  have h := (ρ_ (𝟙_ 𝒟)).inv ≫= MonObj.one ▷ 𝟙_ 𝒟 ≫= R.coevaluation_evaluation
  simp only [MonObj.counitPairing, comp_whiskerRight] at h
  rw [← whisker_exchange_assoc, associator_inv_naturality_left_assoc,
    ← comp_whiskerRight_assoc, MonObj.one_mul] at h
  calc R.unit ≫ R.counit ▷ A =
      (ρ_ _).inv ≫ 𝟙_ 𝒟 ◁ R.unit ≫ (α_ _ _ _).inv ≫ (λ_ A).hom ▷ A ≫ R.counit ▷ A := by
        monoidal
    _ = _ := by rw [h]; monoidal

/-- Characterisation: `ψ^r` carries the unit of `A` to the unit of `A^∨` dual to the Frobenius
counit `c` (the statement about units; the multiplicative part is treated separately).
Catalogue: rt-def-two-canonical-self-dualities-l-r-rigid-monoidal-category-l-r. -/
theorem one_psiRight {D : 𝒟} (p : ExactPairing A D) :
    MonObj.one ≫ (R.psiRight p).hom = R.dualOne p := by
  let : HasRightDual A := ⟨D⟩
  have hm := coevaluation_comp_rightAdjointMate (X := A) (Y := 𝟙_ 𝒟) R.counit
  have hr : R.unit ≫ A ◁ (R.psiRight p).hom = η_ A D := by
    have h := @coevaluation_comp_rightAdjointMate _ _ _ A A { rightDual := D }
      { rightDual := A, exact := R.toExactPairing } (𝟙 A)
    simp only [MonoidalCategory.id_whiskerRight, Category.comp_id] at h
    exact h
  change (ρ_ _).inv ≫ 𝟙_ 𝒟 ◁ R.dualOne p = η_ A D ≫ R.counit ▷ D at hm
  rw [← hr, Category.assoc, whisker_exchange, reassoc_of% R.unit_counit_whiskerRight,
    id_whiskerLeft, id_whiskerLeft, ← unitors_inv_equal, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id_assoc] at hm
  rw [← cancel_mono (λ_ D).inv, Category.assoc, ← hm]

variable [SymmetricCategory 𝒟] {D : 𝒟} (p : ExactPairing A D)

omit [SymmetricCategory 𝒟] in
/-- Characterisation: `(id ⊗ ψ^r)(mult^R(𝟙_A))` is the unit of the duality `A ⊗ A^∨`.
Catalogue: rt-def-two-canonical-self-dualities-l-r-rigid-monoidal-category-l-r. -/
theorem unit_psiRight : R.unit ≫ A ◁ (R.psiRight p).hom = η_ A D := by
  have h := @coevaluation_comp_rightAdjointMate _ _ _ A A { rightDual := D }
    { rightDual := A, exact := R.toExactPairing } (𝟙 A)
  simp only [MonoidalCategory.id_whiskerRight, Category.comp_id] at h
  exact h

/-- Characterisation: `(ψ^l ⊗ id)(mult^R(𝟙_A))` is the unit of the duality `A^∨ ⊗ A` (the unit
of `A ⊗ A^∨` braided).
Catalogue: rt-def-two-canonical-self-dualities-l-r-rigid-monoidal-category-l-r. -/
theorem unit_psiLeft : R.unit ≫ (R.psiLeft p).hom ▷ A = η_ A D ≫ (β_ D A).inv := by
  have h := @coevaluation_comp_leftAdjointMate _ _ _ A A
    { leftDual := D, exact := BraidedCategory.exactPairing_swap A D }
    { leftDual := A, exact := R.toExactPairing } (𝟙 A)
  simp only [MonoidalCategory.whiskerLeft_id, Category.comp_id] at h
  exact h

/-- Characterisation: `ψ^{l→r}` is determined without `A^∨`: `(ψ^{l→r} ⊗ id)(u) = σ(u)` for
`u = mult^R(𝟙_A)` and `σ` the braiding.
Catalogue: rt-def-two-canonical-self-dualities-l-r-rigid-monoidal-category-l-r. -/
theorem unit_psiLeftRight :
    R.unit ≫ (R.psiLeftRight p).hom ▷ A ≫ (β_ A A).hom = R.unit := by
  have hl := R.unit_psiLeft p
  have hr := R.unit_psiRight p
  rw [← cancel_mono (A ◁ (R.psiRight p).hom), Category.assoc, Category.assoc,
    ← BraidedCategory.braiding_naturality_left, hr]
  simp only [psiLeftRight, Iso.trans_hom, Iso.symm_hom, comp_whiskerRight, Category.assoc,
    inv_hom_whiskerRight_assoc]
  rw [reassoc_of% hl]
  simp only [Iso.inv_hom_id, Category.comp_id]

/-- For a symmetric unit, `σ(u) = u` (a symmetric Frobenius algebra), `ψ^l = ψ^r` and
`ψ^{l→r}` is the identity.
Catalogue: rt-def-two-canonical-self-dualities-l-r-rigid-monoidal-category-l-r. -/
theorem psiLeftRight_eq_refl_of_symm (hs : R.unit ≫ (β_ A A).hom = R.unit) :
    R.psiLeftRight p = Iso.refl A := by
  ext
  apply R.eq_of_unit
  rw [← cancel_mono (β_ A A).hom]
  simp only [Category.assoc, R.unit_psiLeftRight p, Iso.refl_hom,
    MonoidalCategory.id_whiskerRight, Category.id_comp, hs]

end CategoryTheory.MonObj.FrobeniusSelfDuality

namespace CategoryTheory.MonObj.FrobeniusSelfDuality

variable {𝒟 : Type u₂} [Category.{v₂} 𝒟] [MonoidalCategory 𝒟] {X : 𝒟} [HasRightDual X]
  [MonObj Xᘁ] (R : FrobeniusSelfDuality Xᘁ)

/-- Characterisation: `QCoh(G)_convL` is a monoidal structure on `QCoh(G)` itself, not on its
dual.
Catalogue: rt-def-qcoh-convl. -/
theorem leftDualMon_X : R.leftDualMon.X = X := rfl

/-- Characterisation: `ψ^l : QCoh(G)^∨ ≅ QCoh(G)_convL` is monoidal.
Catalogue: rt-def-qcoh-convl. -/
theorem isMonHom_leftDualIso :
    IsMonHom (M := Xᘁ) (N := R.leftDualMon.X)
      (leftDualIso R.toExactPairing (inferInstance : ExactPairing X Xᘁ)).hom :=
  isMonHom_ofIso _

/-- Characterisation: the unit of `QCoh(G)_convL` is `ψ^l(𝟙_{QCoh(G)^∨})`, and `ψ^l` is the
identification for which `(ψ^l ⊗ id)(mult^R(𝟙))` is the unit of `QCoh(G) ⊗ QCoh(G)^∨`.
Catalogue: rt-def-qcoh-convl. -/
theorem leftDualMon_one :
    MonObj.one (X := R.leftDualMon.X) =
        MonObj.one ≫ (leftDualIso R.toExactPairing (inferInstance : ExactPairing X Xᘁ)).hom ∧
      R.unit ≫ (leftDualIso R.toExactPairing (inferInstance : ExactPairing X Xᘁ)).hom ▷ Xᘁ =
        η_ X Xᘁ := by
  refine ⟨rfl, ?_⟩
  have h := @coevaluation_comp_leftAdjointMate _ _ _ Xᘁ Xᘁ { leftDual := X }
    { leftDual := Xᘁ, exact := R.toExactPairing } (𝟙 Xᘁ)
  simp only [MonoidalCategory.whiskerLeft_id, Category.comp_id] at h
  exact h

omit [HasRightDual X] [MonObj Xᘁ] in
/-- Degenerate: when `X` is dualised by the self-duality `R` of the monoid `A` itself, the
transport is the identity: `leftDualMon` has the product and unit of `A`.
Catalogue: rt-def-qcoh-convl. -/
theorem leftDualMon_self {A : 𝒟} [MonObj A] (R : FrobeniusSelfDuality A) :
    letI : HasRightDual A := @HasRightDual.mk _ _ _ A A R.toExactPairing
    MonObj.mul (X := R.leftDualMon.X) = MonObj.mul (X := A) ∧
      MonObj.one (X := R.leftDualMon.X) = MonObj.one (X := A) := by
  let : HasRightDual A := @HasRightDual.mk _ _ _ A A R.toExactPairing
  have e : leftDualIso R.toExactPairing (inferInstance : ExactPairing A Aᘁ) = Iso.refl A :=
    leftDualIso_id _
  have eh : (leftDualIso R.toExactPairing (inferInstance : ExactPairing A Aᘁ)).hom = 𝟙 A := by
    rw [e]; rfl
  have ei : (leftDualIso R.toExactPairing (inferInstance : ExactPairing A Aᘁ)).inv = 𝟙 A := by
    rw [e]; rfl
  constructor
  · change @MonObj.mul _ _ _ A
      (MonObj.ofIso (leftDualIso R.toExactPairing (inferInstance : ExactPairing A Aᘁ))) = _
    rw [MonObj.ofIso_mul, eh, ei]
    simp only [tensorHom_id, id_whiskerRight, Category.comp_id, Category.id_comp]
  · change @MonObj.one _ _ _ A
      (MonObj.ofIso (leftDualIso R.toExactPairing (inferInstance : ExactPairing A Aᘁ))) = _
    rw [MonObj.ofIso_one, eh]
    simp only [Category.comp_id]

end CategoryTheory.MonObj.FrobeniusSelfDuality

namespace AlgebraicGeometry.QCohConvolutionDualitySanity

open CategoryTheory.MonObj

/-- The Frobenius self-duality `(r⁻¹ λ⁻¹, r)` of the unit monoid `ℚ` of `ModuleCat ℚ`,
pairing `(a, b) ↦ r a b`. -/
noncomputable def ratUnitSelfDuality (r : ℚ) (hr : r ≠ 0) :
    FrobeniusSelfDuality (𝟙_ (ModuleCat.{0} ℚ)) where
  unit := r⁻¹ • (λ_ _).inv
  counit := r • 𝟙 _
  coevaluation_evaluation := by
    simp only [counitPairing, Linear.comp_smul, MonoidalLinear.whiskerLeft_smul,
      MonoidalLinear.smul_whiskerRight, Linear.smul_comp, smul_smul, mul_inv_cancel₀ hr,
      one_smul, Category.comp_id, MonObj.mul]
    monoidal_coherence
  evaluation_coevaluation := by
    simp only [counitPairing, Linear.comp_smul, MonoidalLinear.whiskerLeft_smul,
      MonoidalLinear.smul_whiskerRight, Linear.smul_comp, smul_smul, mul_inv_cancel₀ hr,
      one_smul, Category.comp_id, MonObj.mul]
    monoidal_coherence

/-- The unit monoid `ℚ` seen as the monoid `ℚᘁ` (the right dual of the unit is the
unit). -/
noncomputable abbrev ratUnitDualMonObj : MonObj (𝟙_ (ModuleCat.{0} ℚ))ᘁ :=
  inferInstanceAs (MonObj (𝟙_ (ModuleCat.{0} ℚ)))

attribute [local instance] ratUnitDualMonObj

/-- On `X = ℚ` (the unit of `ModuleCat ℚ`, dualised by the standard pairing) with the
self-duality `(½ λ⁻¹, 2)` on `Xᘁ = ℚ`, `ψ^l` is multiplication by `2`, so the unit of the
transported monoid `leftDualMon` is `2`, not `1`: the transport depends on the chosen datum.
Catalogue: rt-def-qcoh-convl. -/
theorem leftDualMon_one_ratUnit :
    (MonObj.one (X := (ratUnitSelfDuality 2 two_ne_zero).leftDualMon
      (X := 𝟙_ (ModuleCat.{0} ℚ)).X)).hom (1 : ℚ) = (2 : ℚ) := by
  obtain ⟨h1, h2⟩ := (ratUnitSelfDuality 2 two_ne_zero).leftDualMon_one (X := 𝟙_ (ModuleCat.{0} ℚ))
  set ψ := (leftDualIso (ratUnitSelfDuality 2 two_ne_zero).toExactPairing
    (inferInstance : ExactPairing (𝟙_ (ModuleCat.{0} ℚ)) (𝟙_ (ModuleCat.{0} ℚ))ᘁ)).hom
  have hψ : ψ = (2 : ℚ) • 𝟙 _ := by
    change ((2 : ℚ)⁻¹ • (λ_ _).inv) ≫ ψ ▷ _ = (ρ_ _).inv at h2
    rw [whiskerRight_id, Linear.smul_comp, ← unitors_equal, Iso.inv_hom_id_assoc] at h2
    have h3 := congrArg (fun f => (2 : ℚ) • (f ≫ (ρ_ _).hom)) h2
    simp only [Linear.smul_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id, smul_smul]
      at h3
    norm_num at h3
    exact h3
  rw [h1, hψ]
  change (2 : ℚ) • (ModuleCat.Hom.hom (𝟙 (𝟙_ (ModuleCat.{0} ℚ))) (1 : ℚ)) = (2 : ℚ)
  simp only [ModuleCat.hom_id, LinearMap.id_coe, id_eq, smul_eq_mul, _root_.mul_one]

/-- On the unit `ℚ` of `ModuleCat ℚ`, dualised by the standard pairing, with the
self-duality `(r⁻¹ λ⁻¹, r)`, `ψ^r` is multiplication by `r`: `(id ⊗ ψ^r)(r⁻¹ · 1 ⊗ 1) = 1 ⊗ 1`.
Catalogue: rt-def-two-canonical-self-dualities-l-r-rigid-monoidal-category-l-r. -/
theorem psiRight_ratUnit (r : ℚ) (hr : r ≠ 0) :
    ((ratUnitSelfDuality r hr).psiRight
        (inferInstance : ExactPairing (𝟙_ (ModuleCat.{0} ℚ)) (𝟙_ (ModuleCat.{0} ℚ)))).hom =
      r • 𝟙 _ := by
  set ψ := ((ratUnitSelfDuality r hr).psiRight
    (inferInstance : ExactPairing (𝟙_ (ModuleCat.{0} ℚ)) (𝟙_ (ModuleCat.{0} ℚ)))).hom
  have h := (ratUnitSelfDuality r hr).unit_psiRight
    (inferInstance : ExactPairing (𝟙_ (ModuleCat.{0} ℚ)) (𝟙_ (ModuleCat.{0} ℚ)))
  change (r⁻¹ • (λ_ _).inv) ≫ _ ◁ ψ = (ρ_ _).inv at h
  rw [id_whiskerLeft, Linear.smul_comp, Iso.inv_hom_id_assoc, ← unitors_inv_equal] at h
  have h2 := congrArg (fun f => r • (f ≫ (λ_ _).hom)) h
  simp only [Linear.smul_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id, smul_smul,
    mul_inv_cancel₀ hr, one_smul] at h2
  exact h2

end AlgebraicGeometry.QCohConvolutionDualitySanity
