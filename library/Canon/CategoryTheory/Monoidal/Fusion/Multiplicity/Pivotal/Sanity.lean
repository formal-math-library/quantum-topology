import Canon.CategoryTheory.Monoidal.Fusion.Multiplicity.Pivotal
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Mathlib.CategoryTheory.Preadditive.Schur

namespace CategoryTheory.MonoidalCategory

universe w v u

namespace MultiplicityPivotalPlumbing

open BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Maps into the first component of an exact pairing are determined by their transposes. -/
theorem pairing_hom_ext {X Y Z : C} (p : ExactPairing X Y) {g h : Z ⟶ X}
    (w : Y ◁ g ≫ ε_ X Y = Y ◁ h ≫ ε_ X Y) : g = h := by
  let _ : HasLeftDual Y := ⟨X⟩
  have hg := tensorLeftHomEquiv_whiskerLeft_comp_evaluation (Z := Y) g
  have hh := tensorLeftHomEquiv_whiskerLeft_comp_evaluation (Z := Y) h
  have := hg.symm.trans ((congrArg _ w).trans hh)
  exact (cancel_mono _).1 this

/-- The transpose of the inverse of the comparison of two left duals. -/
theorem leftDualIso_inv_spec {X₁ X₂ Y : C} (p₁ : ExactPairing X₁ Y) (p₂ : ExactPairing X₂ Y) :
    Y ◁ (leftDualIso p₁ p₂).inv ≫ @ExactPairing.evaluation C _ _ X₁ Y p₁ =
      @ExactPairing.evaluation C _ _ X₂ Y p₂ := by
  have := @leftAdjointMate_comp_evaluation C _ _ Y Y ⟨X₁⟩ ⟨X₂⟩ (𝟙 Y)
  rw [id_whiskerRight, Category.id_comp] at this
  exact this

/-- The transpose of the comparison of two left duals. -/
theorem leftDualIso_hom_spec {X₁ X₂ Y : C} (p₁ : ExactPairing X₁ Y) (p₂ : ExactPairing X₂ Y) :
    Y ◁ (leftDualIso p₁ p₂).hom ≫ @ExactPairing.evaluation C _ _ X₂ Y p₂ =
      @ExactPairing.evaluation C _ _ X₁ Y p₁ := by
  have := @leftAdjointMate_comp_evaluation C _ _ Y Y ⟨X₂⟩ ⟨X₁⟩ (𝟙 Y)
  rw [id_whiskerRight, Category.id_comp] at this
  exact this

section Symmetric

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- A braiding identity in a symmetric category (for `key`). -/
theorem key_aux {P Q S : C} (h : P ⊗ S ⟶ 𝟙_ C) :
    (𝟙 _ ⊗≫ P ◁ (β_ Q S).hom ⊗≫ h ▷ Q ⊗≫ 𝟙 _ : (P ⊗ Q) ⊗ S ⟶ Q) =
      (β_ P Q).hom ▷ S ⊗≫ Q ◁ h ⊗≫ 𝟙 _ := by
  have e1 : h ▷ Q = (β_ (P ⊗ S) Q).hom ≫ Q ◁ h ≫ (β_ (𝟙_ C) Q).inv := by
    rw [← braiding_naturality_left_assoc, Iso.hom_inv_id, Category.comp_id]
  calc _ = 𝟙 _ ⊗≫ P ◁ ((β_ Q S).hom ≫ (β_ S Q).hom) ⊗≫ (β_ P Q).hom ▷ S ⊗≫ Q ◁ h ⊗≫
        (β_ (𝟙_ C) Q).inv ⊗≫ 𝟙 _ := by
          rw [e1, braiding_tensor_left_hom]; monoidal
    _ = _ := by
      rw [SymmetricCategory.symmetry, braiding_inv_tensorUnit_left]; monoidal

/-- The braiding of two pairs of strands past two evaluations. -/
theorem key {P Q R S : C} (eS : S ⊗ P ⟶ 𝟙_ C) (eR : R ⊗ Q ⟶ 𝟙_ C) :
    (β_ (P ⊗ Q) (R ⊗ S)).hom ≫ (𝟙 _ ⊗≫ R ◁ (eS ▷ Q) ⊗≫ eR) =
      𝟙 _ ⊗≫ P ◁ (((β_ Q R).hom ≫ eR) ▷ S) ⊗≫ ((β_ P S).hom ≫ eS) := by
  calc _ = 𝟙 _ ⊗≫ P ◁ (β_ Q R).hom ▷ S ⊗≫
        ((P ⊗ R) ◁ (β_ Q S).hom ≫ (β_ P R).hom ▷ (S ⊗ Q)) ⊗≫ R ◁ (β_ P S).hom ▷ Q ⊗≫
          R ◁ eS ▷ Q ⊗≫ eR := by
          rw [braiding_tensor_left_hom, braiding_tensor_right_hom, braiding_tensor_right_hom]
          monoidal
    _ = 𝟙 _ ⊗≫ P ◁ (β_ Q R).hom ▷ S ⊗≫
        ((β_ P R).hom ▷ (Q ⊗ S) ≫ (R ⊗ P) ◁ (β_ Q S).hom) ⊗≫ R ◁ (β_ P S).hom ▷ Q ⊗≫
          R ◁ eS ▷ Q ⊗≫ eR := by rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ P ◁ (β_ Q R).hom ▷ S ⊗≫ (β_ P R).hom ▷ (Q ⊗ S) ⊗≫
          R ◁ (𝟙 _ ⊗≫ P ◁ (β_ Q S).hom ⊗≫ ((β_ P S).hom ≫ eS) ▷ Q ⊗≫ 𝟙 _ :
            (P ⊗ Q) ⊗ S ⟶ Q) ⊗≫
          eR := by monoidal
    _ = 𝟙 _ ⊗≫ P ◁ (β_ Q R).hom ▷ S ⊗≫ (β_ P R).hom ▷ (Q ⊗ S) ⊗≫
          R ◁ ((β_ P Q).hom ▷ S ⊗≫ Q ◁ ((β_ P S).hom ≫ eS) ⊗≫ 𝟙 _ : (P ⊗ Q) ⊗ S ⟶ Q) ⊗≫
          eR := by
          rw [key_aux]
    _ = 𝟙 _ ⊗≫ P ◁ (β_ Q R).hom ▷ S ⊗≫ (β_ P R).hom ▷ (Q ⊗ S) ⊗≫ R ◁ (β_ P Q).hom ▷ S ⊗≫
          ((R ⊗ Q) ◁ ((β_ P S).hom ≫ eS) ≫ eR ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ P ◁ (β_ Q R).hom ▷ S ⊗≫ (β_ P R).hom ▷ (Q ⊗ S) ⊗≫ R ◁ (β_ P Q).hom ▷ S ⊗≫
          (eR ▷ (P ⊗ S) ≫ 𝟙_ C ◁ ((β_ P S).hom ≫ eS)) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ P ◁ (β_ Q R).hom ▷ S ⊗≫ (((β_ P (R ⊗ Q)).hom ≫ eR ▷ P) ▷ S) ⊗≫
          ((β_ P S).hom ≫ eS) := by rw [braiding_tensor_right_hom]; monoidal
    _ = 𝟙 _ ⊗≫ P ◁ (β_ Q R).hom ▷ S ⊗≫ ((P ◁ eR ≫ (β_ P (𝟙_ C)).hom) ▷ S) ⊗≫
          ((β_ P S).hom ≫ eS) := by rw [braiding_naturality_right]
    _ = _ := by rw [braiding_tensorUnit_right]; monoidal

variable [LeftRigidCategory C]

/-- A family `i_A : A ⟶ ᘁᘁA` whose transpose is the braided evaluation is natural. -/
theorem pivot_naturality_of_spec (i : ∀ A : C, A ⟶ (ᘁ(ᘁA) : C))
    (hi : ∀ A : C, (ᘁA) ◁ i A ≫ ε_ (ᘁ(ᘁA)) (ᘁA) = (β_ (ᘁA) A).hom ≫ ε_ (ᘁA) A)
    {A B : C} (f : A ⟶ B) : f ≫ i B = i A ≫ leftAdjointMate (leftAdjointMate f) := by
  apply pairing_hom_ext (inferInstance : ExactPairing (ᘁ(ᘁB)) (ᘁB))
  rw [whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc, hi,
    leftAdjointMate_comp_evaluation, whisker_exchange_assoc, hi,
    BraidedCategory.braiding_naturality_left_assoc, leftAdjointMate_comp_evaluation,
    BraidedCategory.braiding_naturality_right_assoc]

/-- A family `i_A : A ⟶ ᘁᘁA` whose transpose is the braided evaluation is monoidal. -/
theorem pivot_tensor_of_spec (i : ∀ A : C, A ⟶ (ᘁ(ᘁA) : C))
    (hi : ∀ A : C, (ᘁA) ◁ i A ≫ ε_ (ᘁ(ᘁA)) (ᘁA) = (β_ (ᘁA) A).hom ≫ ε_ (ᘁA) A) (A B : C) :
    i (A ⊗ B) = (i A ⊗ₘ i B) ≫ (leftDualTensorIso (ᘁB) (ᘁA)).inv ≫
      leftAdjointMate (leftDualTensorIso A B).hom := by
  apply pairing_hom_ext (inferInstance : ExactPairing (ᘁ(ᘁ(A ⊗ B))) (ᘁ(A ⊗ B)))
  have hL := leftDualIso_hom_spec (inferInstance : ExactPairing (ᘁ(A ⊗ B)) (A ⊗ B))
    (ExactPairing.tensor (X₁ := (ᘁB : C)) (Y₁ := B) (X₂ := (ᘁA : C)) (Y₂ := A))
  have hD := leftDualIso_inv_spec
    (inferInstance : ExactPairing (ᘁ((ᘁB : C) ⊗ (ᘁA : C)) : C) ((ᘁB : C) ⊗ (ᘁA : C)))
    (ExactPairing.tensor (X₁ := (ᘁ(ᘁA) : C)) (Y₁ := (ᘁA : C)) (X₂ := (ᘁ(ᘁB) : C))
      (Y₂ := (ᘁB : C)))
  rw [ExactPairing.tensor_evaluation] at hL hD
  simp only [whiskerLeft_comp, Category.assoc]
  rw [hi, leftAdjointMate_comp_evaluation, whisker_exchange_assoc,
    whisker_exchange_assoc]
  erw [hD]
  rw [← hL, ← braiding_naturality_left_assoc, key]
  congr 1
  rw [← hi A, ← hi B, MonoidalCategory.tensorHom_def]
  symm
  calc _ = 𝟙 _ ⊗≫ (ᘁB : C) ◁ ((ᘁA : C) ◁ i A) ▷ B ⊗≫
        (ᘁB : C) ◁ (((ᘁA : C) ⊗ (ᘁ(ᘁA) : C)) ◁ i B ≫
          ε_ (ᘁ(ᘁA) : C) (ᘁA : C) ▷ (ᘁ(ᘁB) : C)) ⊗≫ ε_ (ᘁ(ᘁB) : C) (ᘁB : C) := by
        monoidal
    _ = 𝟙 _ ⊗≫ (ᘁB : C) ◁ ((ᘁA : C) ◁ i A) ▷ B ⊗≫
        (ᘁB : C) ◁ (ε_ (ᘁ(ᘁA) : C) (ᘁA : C) ▷ B ≫ 𝟙_ C ◁ i B) ⊗≫
          ε_ (ᘁ(ᘁB) : C) (ᘁB : C) := by rw [whisker_exchange]
    _ = _ := by monoidal

end Symmetric

section Auxiliary

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- On `⟨B⟩`, `z(φ) = p⁻¹ ∘ (coev_{ᘁB} followed by ev_B ∘ (φ ⊗ 1))`: the double mate of `φ`. -/
theorem multiplicityRotation_nil (B : C) [HasLeftDual B] [HasLeftDual (ᘁB : C)]
    (p : B ≅ (ᘁ(ᘁB : C) : C)) (φ : 𝟙_ C ⟶ B) :
    rotateMultiplicity k [] B p φ = η_ (ᘁ(ᘁB : C) : C) (ᘁB : C) ≫
      (ᘁ(ᘁB : C) : C) ◁ ((λ_ (ᘁB : C)).inv ≫ φ ▷ (ᘁB : C) ≫ ε_ (ᘁB : C) B) ≫
      (ρ_ _).hom ≫ p.inv := by
  show η_ (ᘁ(ᘁB : C) : C) (ᘁB : C) ≫ (ᘁ(ᘁB : C) : C) ◁ ((λ_ (ᘁB : C)).inv ≫
      (φ ≫ (λ_ B).inv) ▷ (ᘁB : C) ≫ (α_ (𝟙_ C) B (ᘁB : C)).hom ≫ 𝟙_ C ◁ ε_ (ᘁB : C) B ≫
      (ρ_ (𝟙_ C)).hom) ≫ p.inv ▷ 𝟙_ C ≫ (ρ_ B).hom = _
  monoidal

/-- `z : ⟨V₁, …, Vₙ, B⟩ → ⟨B, V₁, …, Vₙ⟩` is bijective for every isomorphism `p : B ≅ ᘁᘁB`: it
is post-composition with `p⁻¹`, composed with the two adjunction bijections of the exact pairings
`(ᘁB, B)` and `(ᘁᘁB, ᘁB)` (the zigzag identities). -/
theorem multiplicityRotation_bijective (l : List C) (B : C) [HasLeftDual B]
    [HasLeftDual (ᘁB : C)] (p : B ≅ (ᘁ(ᘁB : C) : C)) :
    Function.Bijective (rotateMultiplicity k l B p) := by
  have post {X Y Z : C} (e : Y ≅ Z) : Function.Bijective (fun x : X ⟶ Y => x ≫ e.hom) :=
    ⟨fun _ _ h => by simpa using congrArg (· ≫ e.inv) h, fun y => ⟨y ≫ e.inv, by simp⟩⟩
  have core (L M : C) (e : B ⊗ L ≅ M) : Function.Bijective (fun ψ : 𝟙_ C ⟶ L ⊗ B =>
      η_ (ᘁ(ᘁB : C) : C) (ᘁB : C) ≫ (ᘁ(ᘁB : C) : C) ◁ ((λ_ (ᘁB : C)).inv ≫ ψ ▷ (ᘁB : C) ≫
        (α_ L B (ᘁB : C)).hom ≫ L ◁ ε_ (ᘁB : C) B ≫ (ρ_ L).hom) ≫ p.inv ▷ L ≫ e.hom) := by
    have h : (fun ψ : 𝟙_ C ⟶ L ⊗ B =>
        η_ (ᘁ(ᘁB : C) : C) (ᘁB : C) ≫ (ᘁ(ᘁB : C) : C) ◁ ((λ_ (ᘁB : C)).inv ≫ ψ ▷ (ᘁB : C) ≫
          (α_ L B (ᘁB : C)).hom ≫ L ◁ ε_ (ᘁB : C) B ≫ (ρ_ L).hom) ≫ p.inv ▷ L ≫ e.hom) =
        (Iso.refl _).homCongr (whiskerRightIso p.symm L ≪≫ e) ∘
        tensorLeftHomEquiv (𝟙_ C) (ᘁ(ᘁB : C) : C) (ᘁB : C) L ∘
        (λ_ (ᘁB : C) ≪≫ (ρ_ (ᘁB : C)).symm).homCongr (Iso.refl L) ∘
        (tensorRightHomEquiv (𝟙_ C) (ᘁB : C) B L).symm := by
      funext ψ
      simp only [Function.comp_apply, Iso.homCongr_apply, tensorRightHomEquiv,
        tensorLeftHomEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Iso.trans_hom, Iso.trans_inv,
        Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerRightIso_hom]
      monoidal
    rw [h]
    exact (Equiv.bijective _).comp <| (Equiv.bijective _).comp <|
      (Equiv.bijective _).comp (Equiv.bijective _)
  exact (core (tensorList l) _ (tensorListAppendIso [B] l).symm).comp
    (post (tensorListAppendIso l [B]))

/-- Two families of dual bases for `homPairing k p`, over any two finite index types, give the
same sum `∑_α D(φ_α, φ^α)`: the coefficients of `φ'^j` in `{φ^i}` are those of `φ_i` in `{φ'_j}`,
both read off the pairing (if `𝟙 = 0` in `End(𝟙)`, every `Hom(A, B)` is zero). -/
theorem homDualBases_sum_independent {A B : C} [HasLeftDual A] [HasLeftDual B]
    [HasLeftDual (ᘁA : C)] (p : A ≅ (ᘁ(ᘁA : C) : C)) {ι ι' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] (d : HomDualBases k (B := B) p ι)
    (d' : HomDualBases k (B := B) p ι') {M : Type*} [AddCommMonoid M] [Module k M]
    (D : (A ⟶ B) →ₗ[k] ((ᘁA : C) ⟶ (ᘁB : C)) →ₗ[k] M) :
    HomDualBases.sum k d D = HomDualBases.sum k d' D := by
  show ∑ i, D (d.basis i) (d.dualBasis i) = ∑ j, D (d'.basis j) (d'.dualBasis j)
  by_cases h : 𝟙 (𝟙_ C) = 0
  · have hz : ∀ x : A ⟶ B, x = 0 := fun x => by
      have e : 𝟙 A = (λ_ A).inv ≫ 𝟙 (𝟙_ C) ▷ A ≫ (λ_ A).hom := by simp
      rw [← Category.id_comp x, e, h, MonoidalPreadditive.zero_whiskerRight]
      simp
    simp only [hz (d.basis _), hz (d'.basis _), map_zero, LinearMap.zero_apply,
      Finset.sum_const_zero]
  · have hc : ∀ i j, d.dualBasis.repr (d'.dualBasis j) i = d'.basis.repr (d.basis i) j := by
      intro i j
      apply smul_left_injective k h
      have e1 : homPairing k p (d.basis i) (d'.dualBasis j) =
          d'.basis.repr (d.basis i) j • 𝟙 (𝟙_ C) := by
        conv_lhs => rw [← d'.basis.sum_repr (d.basis i)]
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, d'.pairing_eq,
          smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      have e2 : homPairing k p (d.basis i) (d'.dualBasis j) =
          d.dualBasis.repr (d'.dualBasis j) i • 𝟙 (𝟙_ C) := by
        conv_lhs => rw [← d.dualBasis.sum_repr (d'.dualBasis j)]
        simp only [map_sum, map_smul, d.pairing_eq, smul_ite, smul_zero, Finset.sum_ite_eq,
          Finset.mem_univ, if_true]
      exact e2.symm.trans e1
    calc ∑ i, D (d.basis i) (d.dualBasis i)
        = ∑ i, D (∑ j, d'.basis.repr (d.basis i) j • d'.basis j) (d.dualBasis i) := by
          simp only [Module.Basis.sum_repr]
      _ = ∑ j, D (d'.basis j) (∑ i, d.dualBasis.repr (d'.dualBasis j) i • d.dualBasis i) := by
          simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hc]
          exact Finset.sum_comm
      _ = ∑ j, D (d'.basis j) (d'.dualBasis j) := by
          simp only [Module.Basis.sum_repr]

end Auxiliary

section Linear

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [SymmetricCategory C]
  [LeftRigidCategory C]

/-- On `⟨B⟩`, the rotation for an isomorphism `p` whose transpose is the braided evaluation is the
identity. -/
theorem multiplicityRotation_nil_of_spec (B : C) (p : B ≅ (ᘁ(ᘁB : C) : C))
    (hp : (ᘁB) ◁ p.hom ≫ ε_ (ᘁ(ᘁB)) (ᘁB) = (β_ (ᘁB) B).hom ≫ ε_ (ᘁB) B) (φ : 𝟙_ C ⟶ B) :
    rotateMultiplicity k [] B p φ = φ := by
  refine (multiplicityRotation_nil k B p φ).trans ((cancel_mono p.hom).1 ?_)
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply pairing_hom_ext (inferInstance : ExactPairing (ᘁ(ᘁB)) (ᘁB))
  conv_rhs => rw [whiskerLeft_comp, Category.assoc, hp, braiding_naturality_right_assoc,
    braiding_tensorUnit_right]
  calc _ = (ᘁB : C) ◁ η_ (ᘁ(ᘁB : C) : C) (ᘁB : C) ⊗≫
        ((((ᘁB : C) ⊗ (ᘁ(ᘁB : C) : C)) ◁ ((λ_ (ᘁB : C)).inv ≫ φ ▷ (ᘁB : C) ≫ ε_ (ᘁB : C) B)) ≫
          ε_ (ᘁ(ᘁB : C) : C) (ᘁB : C) ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
        simp only [whiskerLeft_comp, Category.assoc]
        monoidal
    _ = (ᘁB : C) ◁ η_ (ᘁ(ᘁB : C) : C) (ᘁB : C) ⊗≫
        (ε_ (ᘁ(ᘁB : C) : C) (ᘁB : C) ▷ (ᘁB : C) ≫
          𝟙_ C ◁ ((λ_ (ᘁB : C)).inv ≫ φ ▷ (ᘁB : C) ≫ ε_ (ᘁB : C) B)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = ((ᘁB : C) ◁ η_ (ᘁ(ᘁB : C) : C) (ᘁB : C) ⊗≫ ε_ (ᘁ(ᘁB : C) : C) (ᘁB : C) ▷ (ᘁB : C)) ⊗≫
          ((λ_ (ᘁB : C)).inv ≫ φ ▷ (ᘁB : C) ≫ ε_ (ᘁB : C) B) := by
        monoidal
    _ = _ := by
      rw [ExactPairing.coevaluation_evaluation'']
      monoidal

end Linear

section VecRat

attribute [local instance] BraidedCategory.leftRigidCategoryOfRightRigidCategory

/-- The underlying linear map of a morphism `ℚ ⟶ ℚ²`. -/
abbrev homFun (φ : FGModuleCat.of ℚ ℚ ⟶ FGModuleCat.of ℚ (Fin 2 → ℚ)) :
    ℚ →ₗ[ℚ] (Fin 2 → ℚ) := φ.hom.hom

/-- The underlying linear map of a morphism `ℚ* ⟶ (ℚ²)*`. -/
noncomputable abbrev dualHomFun
    (ψ : (ᘁ(FGModuleCat.of ℚ ℚ) : FGModuleCat.{0} ℚ) ⟶
      (ᘁ(FGModuleCat.of ℚ (Fin 2 → ℚ)) : FGModuleCat.{0} ℚ)) :
    Module.Dual ℚ ℚ →ₗ[ℚ] Module.Dual ℚ (Fin 2 → ℚ) := ψ.hom.hom

/-- The pairing `(1.6)` at the canonical isomorphism `ℚ ≅ ℚ**` of `φ : ℚ ⟶ ℚ²` with a
`ψ : ℚ* ⟶ (ℚ²)*` that sends `g` to `g(1) · w`, as a scalar: `w(φ(1))`. -/
theorem homPairing_evalIso_unit_apply_one
    (φ : FGModuleCat.of ℚ ℚ ⟶ FGModuleCat.of ℚ (Fin 2 → ℚ))
    (ψ : (ᘁ(FGModuleCat.of ℚ ℚ) : FGModuleCat.{0} ℚ) ⟶
      (ᘁ(FGModuleCat.of ℚ (Fin 2 → ℚ)) : FGModuleCat.{0} ℚ))
    (w : Module.Dual ℚ (Fin 2 → ℚ)) (hψ : ∀ g : Module.Dual ℚ ℚ, dualHomFun ψ g = g 1 • w) :
    (homPairing ℚ (Module.evalEquiv ℚ (FGModuleCat.of ℚ ℚ)).toFGModuleCatIso φ ψ).hom.hom
      (1 : ℚ) = w (homFun φ 1) := by
  have kernel : ∀ (g : Module.Dual ℚ (Module.Dual ℚ ℚ)) (f : Module.Dual ℚ ℚ),
      dualHomFun ψ f (homFun φ ((Module.evalEquiv ℚ ℚ).symm g)) = g f * w (homFun φ 1) := by
    intro g f
    have hx : homFun φ ((Module.evalEquiv ℚ ℚ).symm g) =
        (Module.evalEquiv ℚ ℚ).symm g • homFun φ 1 := by
      rw [← map_smul, smul_eq_mul, mul_one]
    have hf : f 1 * (Module.evalEquiv ℚ ℚ).symm g = g f := by
      rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one,
        Module.apply_evalEquiv_symm_apply]
    rw [hψ, hx, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, hf]
  show contractLeft ℚ (Fin 2 → ℚ) ((TensorProduct.comm ℚ (Fin 2 → ℚ) (Module.Dual ℚ (Fin 2 → ℚ)))
      (TensorProduct.map (homFun φ) (dualHomFun ψ)
        ((Module.evalEquiv ℚ ℚ).symm.toLinearMap.rTensor (Module.Dual ℚ ℚ)
          ((TensorProduct.comm ℚ (Module.Dual ℚ (Module.Dual ℚ ℚ)) (Module.Dual ℚ ℚ)).symm
            (coevaluation ℚ (Module.Dual ℚ ℚ) 1))))) = _
  rw [coevaluation_apply_one]
  simp only [map_sum, TensorProduct.comm_symm_tmul, LinearMap.rTensor_tmul, LinearEquiv.coe_coe,
    TensorProduct.map_tmul, TensorProduct.comm_tmul, contractLeft_apply, kernel,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same, one_mul,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Module.finrank_eq_card_basis (Module.Basis.ofVectorSpace ℚ (Module.Dual ℚ ℚ)),
    Subspace.dual_finrank_eq, Module.finrank_self, Nat.cast_one, one_mul]

/-- `Hom(ℚ, ℚ²) ≅ ℚ²`: a morphism `ℚ ⟶ ℚ²` is its value at `1`. -/
noncomputable def homToFun :
    (FGModuleCat.of ℚ ℚ ⟶ FGModuleCat.of ℚ (Fin 2 → ℚ)) ≃ₗ[ℚ] (Fin 2 → ℚ) where
  toFun φ := homFun φ 1
  invFun v := FGModuleCat.ofHom (LinearMap.toSpanSingleton ℚ (Fin 2 → ℚ) v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv φ := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext_ring
    show (1 : ℚ) • homFun φ 1 = homFun φ 1
    exact one_smul ℚ _
  right_inv v := by
    show (1 : ℚ) • v = v
    exact one_smul ℚ v

/-- `Hom(ℚ*, (ℚ²)*) ≅ (ℚ²)*`: a morphism `ℚ* ⟶ (ℚ²)*` is determined by the functional it assigns
to `1* = id`. -/
noncomputable def dualHomToFun :
    ((ᘁ(FGModuleCat.of ℚ ℚ) : FGModuleCat.{0} ℚ) ⟶
      (ᘁ(FGModuleCat.of ℚ (Fin 2 → ℚ)) : FGModuleCat.{0} ℚ)) ≃ₗ[ℚ]
      Module.Dual ℚ (Fin 2 → ℚ) where
  toFun ψ := dualHomFun ψ LinearMap.id
  invFun w := FGModuleCat.ofHom ((LinearMap.ringLmapEquivSelf ℚ ℚ ℚ).toLinearMap.smulRight w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv ψ := by
    apply FGModuleCat.hom_ext
    refine LinearMap.ext fun (g : Module.Dual ℚ ℚ) => ?_
    have hg : g = g 1 • (LinearMap.id : ℚ →ₗ[ℚ] ℚ) := LinearMap.ext_ring (by simp)
    show g 1 • dualHomFun ψ LinearMap.id = dualHomFun ψ g
    conv_rhs => rw [hg, map_smul]
  right_inv w := by
    show (1 : ℚ) • w = w
    exact one_smul ℚ w

/-- The coordinate basis `φ_i : 1 ↦ e_i` of `Hom(ℚ, ℚ²)`. -/
noncomputable def basisPlane :
    Module.Basis (Fin 2) ℚ (FGModuleCat.of ℚ ℚ ⟶ FGModuleCat.of ℚ (Fin 2 → ℚ)) :=
  (Pi.basisFun ℚ (Fin 2)).map homToFun.symm

/-- The dual basis `φ^j : g ↦ g(1) · e_j^*` of `Hom(ℚ*, (ℚ²)*)`. -/
noncomputable def dualBasisPlane :
    Module.Basis (Fin 2) ℚ
      ((ᘁ(FGModuleCat.of ℚ ℚ) : FGModuleCat.{0} ℚ) ⟶
        (ᘁ(FGModuleCat.of ℚ (Fin 2 → ℚ)) : FGModuleCat.{0} ℚ)) :=
  ((Pi.basisFun ℚ (Fin 2)).dualBasis).map dualHomToFun.symm

theorem basisPlane_apply_one (i : Fin 2) : homFun (basisPlane i) 1 = Pi.single i 1 := by
  show (1 : ℚ) • Pi.basisFun ℚ (Fin 2) i = Pi.single i 1
  rw [one_smul, Pi.basisFun_apply]

theorem dualBasisPlane_apply (j : Fin 2) (g : Module.Dual ℚ ℚ) :
    dualHomFun (dualBasisPlane j) g = g 1 • LinearMap.proj j := by
  show g 1 • (Pi.basisFun ℚ (Fin 2)).dualBasis j = g 1 • LinearMap.proj j
  congr 1
  refine (Pi.basisFun ℚ (Fin 2)).ext fun i => ?_
  rw [Module.Basis.dualBasis_apply_self, Pi.basisFun_apply, LinearMap.proj_apply,
    Pi.single_apply]
  rcases eq_or_ne i j with h | h
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]

end VecRat

/-- In `FGModuleCat ℚ` with the braided left duals, the transpose of `v ↦ (f ↦ f v)` is the
braided evaluation. -/
theorem evalIso_spec (X : FGModuleCat.{0} ℚ) :
    letI : LeftRigidCategory (FGModuleCat.{0} ℚ) :=
      BraidedCategory.leftRigidCategoryOfRightRigidCategory
    (ᘁX) ◁ (Module.evalEquiv ℚ X).toFGModuleCatIso.hom ≫ ε_ (ᘁ(ᘁX)) (ᘁX) =
      (β_ (ᘁX) X).hom ≫ ε_ (ᘁX) X := by
  apply FGModuleCat.hom_ext
  apply TensorProduct.ext'
  intro φ x
  rfl

/-- The pivotal structure of `Vec_ℚ` (left duals through the braiding): the canonical
isomorphism `V ≅ V**`, `v ↦ (f ↦ f v)`. -/
@[instance_reducible]
noncomputable def pivotalEval :
    letI : LeftRigidCategory (FGModuleCat.{0} ℚ) :=
      BraidedCategory.leftRigidCategoryOfRightRigidCategory
    PivotalCategory (FGModuleCat.{0} ℚ) :=
  letI : LeftRigidCategory (FGModuleCat.{0} ℚ) :=
    BraidedCategory.leftRigidCategoryOfRightRigidCategory
  { pivot := fun X => (Module.evalEquiv ℚ X).toFGModuleCatIso
    pivot_naturality := fun f => pivot_naturality_of_spec _ evalIso_spec f
    pivot_tensor := fun A B => pivot_tensor_of_spec _ evalIso_spec A B }

end MultiplicityPivotalPlumbing

section VecRatPivotal

attribute [local instance] BraidedCategory.leftRigidCategoryOfRightRigidCategory

attribute [local instance] MultiplicityPivotalPlumbing.pivotalEval

/-- Dual bases for the pairing of the pivotal structure `V ≅ V**` of `Vec_ℚ` at the line `A = ℚ`
(the unit up to the name of the object), `B = ℚ²`: the coordinate basis `φ_i : 1 ↦ e_i` of
`Hom(ℚ, ℚ²)` and `φ^j : g ↦ g(1) · e_j^*` of `Hom(ℚ*, (ℚ²)*)`, with `(φ_i, φ^j) = δ_{ij}`
(rank two). -/
noncomputable def vecRatPivotalHomDualBases :
    pivotalHomDualBases ℚ (A := FGModuleCat.of ℚ ℚ) (B := FGModuleCat.of ℚ (Fin 2 → ℚ))
      (Fin 2) where
  basis := MultiplicityPivotalPlumbing.basisPlane
  dualBasis := MultiplicityPivotalPlumbing.dualBasisPlane
  pairing_eq i j := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext_ring
    refine (MultiplicityPivotalPlumbing.homPairing_evalIso_unit_apply_one _ _ _
      (MultiplicityPivotalPlumbing.dualBasisPlane_apply j)).trans ?_
    rw [MultiplicityPivotalPlumbing.basisPlane_apply_one, LinearMap.proj_apply, Pi.single_apply]
    rcases eq_or_ne i j with h | h
    · rw [if_pos h.symm, if_pos h]
      rfl
    · rw [if_neg (Ne.symm h), if_neg h]
      rfl

end VecRatPivotal

section PivotalTied

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The summation convention `(1.8)` does not depend on the choice of dual bases: two families
of dual bases for the pairing of the pivotal structure, over any two finite index types, give
the same sum `∑_α D(φ_α, φ^α)` for every `k`-bilinear `D`. -/
theorem pivotalHomDualBases.pivotalSum_independent [LeftRigidCategory C] [PivotalCategory C]
    {A B : C} {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    (d : pivotalHomDualBases k (A := A) (B := B) ι)
    (d' : pivotalHomDualBases k (A := A) (B := B) ι')
    {M : Type*} [AddCommMonoid M] [Module k M]
    (D : (A ⟶ B) →ₗ[k] ((ᘁA : C) ⟶ (ᘁB : C)) →ₗ[k] M) :
    d.pivotalSum k D = d'.pivotalSum k D := by
  unfold pivotalHomDualBases.pivotalSum
  rw [MultiplicityPivotalPlumbing.homDualBases_sum_independent k _ d d' D]

end PivotalTied

/-- Closed row: in `Vec_ℚ`, with the braided left duals and the pivotal structure `V ≅ V**`, the
coordinate basis `φ_i : 1 ↦ e_i` of `Hom(ℚ, ℚ²)` and `φ^i : g ↦ g(1) · e_i^*` of
`Hom(ℚ*, (ℚ²)*)` are dual bases for the pairing of the pivotal structure: `(φ_i, φ^i) = +1`. -/
theorem pivotalHomDualBases_vecRat_plane :
    letI : LeftRigidCategory (FGModuleCat.{0} ℚ) :=
      BraidedCategory.leftRigidCategoryOfRightRigidCategory
    ∃ P : PivotalCategory (FGModuleCat.{0} ℚ),
      (∀ X : FGModuleCat.{0} ℚ, P.pivot X = (Module.evalEquiv ℚ X).toFGModuleCatIso) ∧
        letI := P
        ∃ d : pivotalHomDualBases ℚ (A := FGModuleCat.of ℚ ℚ)
            (B := FGModuleCat.of ℚ (Fin 2 → ℚ)) (Fin 2),
          ∀ i : Fin 2, (d.basis i).hom.hom (1 : ℚ) = (Pi.single i 1 : Fin 2 → ℚ) ∧
            ∀ g : Module.Dual ℚ ℚ, (d.dualBasis i).hom.hom g =
              g 1 • (LinearMap.proj i : (Fin 2 → ℚ) →ₗ[ℚ] ℚ) := by
  let _ : LeftRigidCategory (FGModuleCat.{0} ℚ) :=
    BraidedCategory.leftRigidCategoryOfRightRigidCategory
  exact ⟨MultiplicityPivotalPlumbing.pivotalEval, fun _ => rfl, vecRatPivotalHomDualBases,
    fun i => ⟨MultiplicityPivotalPlumbing.basisPlane_apply_one i,
      MultiplicityPivotalPlumbing.dualBasisPlane_apply i⟩⟩

end CategoryTheory.MonoidalCategory
