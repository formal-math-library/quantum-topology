/-
Hamiltonian reductions read from reductions by products of invariants.
-/
import Canon.CategoryTheory.Monoidal.AlgebraObject.HamiltonianReduction
import Canon.Other.Proofs.Category.HamiltonianReduction
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Module.Equiv.Opposite
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono

/-!
# Hamiltonian reductions

A linear bijection from endomorphisms to invariants of a relative tensor product, which turns
composites into products of invariants, makes the opposite of the endomorphisms a Hamiltonian
reduction, in which the first factor acts first.  Hamiltonian reductions are carried along
isomorphisms of the algebras.

* `FactorizationHomology.Bridge.isInvariantAlgebra_of_products`
* `FactorizationHomology.Bridge.isInvariantAlgebra_end_of_iso`
* `FactorizationHomology.Bridge.isInvariantAlgebra_of_iso`
-/

universe w v u

open CategoryTheory Limits MonoidalCategory MonObj

noncomputable section

namespace FactorizationHomology.Bridge

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [HasCoequalizers A] [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorRight X)] {R B C : Mon A}

section Products

variable [Preadditive A] [Linear k A]

/-- A linear bijection from a category's endomorphisms which turns composites into products of
invariants makes their opposite the Hamiltonian reduction. -/
theorem isInvariantAlgebra_of_products {φ : R ⟶ B} {ψ : R ⟶ C} {E : Type*} [Semiring E]
    [Algebra k E] (e : E ≃ₗ[k] (𝟙_ A ⟶ (Canon.reductionBimodule φ ψ).X))
    (he : ∀ f g h, Canon.IsReductionProduct φ ψ (e f) (e g) h ↔ h = e (f * g)) :
    Bimod.IsInvariantAlgebra k Eᵐᵒᵖ φ ψ :=
  ⟨(MulOpposite.opLinearEquiv k).symm.trans e, fun a b h => he b.unop a.unop h⟩

/-- Isomorphic objects of a linear category have the same reductions as endomorphisms. -/
theorem isInvariantAlgebra_end_of_iso {φ : R ⟶ B} {ψ : R ⟶ C} {D : Type*} [Category D]
    [Preadditive D] [Linear k D] {X Y : D} (i : X ≅ Y)
    (h : Bimod.IsInvariantAlgebra k (End X)ᵐᵒᵖ φ ψ) :
    Bimod.IsInvariantAlgebra k (End Y)ᵐᵒᵖ φ ψ := by
  obtain ⟨e, he⟩ := h
  refine isInvariantAlgebra_of_products
    ((Linear.homCongr k i.symm i.symm).trans ((MulOpposite.opLinearEquiv k).trans e))
    fun f g h => (he (.op _) (.op _) h).trans ?_
  simp only [LinearEquiv.trans_apply, ← MulOpposite.op_mul,
    End.mul_def]
  rw [show Linear.homCongr k i.symm i.symm (g ≫ f) =
    Linear.homCongr k i.symm i.symm g ≫ Linear.homCongr k i.symm i.symm f by
      simp [Linear.homCongr_apply]]
  exact Iff.rfl

end Products

section Quotient

variable (φ : R ⟶ B) (ψ : R ⟶ C)

/-- The projection to a relative tensor product. -/
def relTensorπ : B.X ⊗ C.X ⟶ (Bimod.relTensor φ ψ).X :=
  coequalizer.π _ _

theorem relTensorπ_condition :
    (B.X ◁ φ.hom ≫ μ) ▷ C.X ≫ relTensorπ φ ψ =
      (α_ _ _ _).hom ≫ B.X ◁ (ψ.hom ▷ C.X ≫ μ) ≫ relTensorπ φ ψ :=
  (coequalizer.condition _ _).trans (Category.assoc _ _ _)

instance : Epi (relTensorπ φ ψ) :=
  ⟨fun _ _ w => coequalizer.hom_ext w⟩

theorem relTensorOne_eq :
    Bimod.relTensorOne φ ψ = (λ_ (𝟙_ A)).inv ≫ (η[B.X] ⊗ₘ η[C.X]) ≫ relTensorπ φ ψ :=
  rfl

theorem whiskerLeft_π_actLeft :
    B.X ◁ relTensorπ φ ψ ≫ (Bimod.relTensor φ ψ).actLeft =
      (α_ _ _ _).inv ≫ μ ▷ C.X ≫ relTensorπ φ ψ :=
  Bimod.TensorBimod.whiskerLeft_π_actLeft _ _

theorem π_whiskerRight_actRight :
    relTensorπ φ ψ ▷ C.X ≫ (Bimod.relTensor φ ψ).actRight =
      (α_ _ _ _).hom ≫ B.X ◁ μ ≫ relTensorπ φ ψ :=
  Bimod.TensorBimod.π_tensor_id_actRight _ _

end Quotient

section Map

variable {B' C' : Mon A} {φ : R ⟶ B} {ψ : R ⟶ C} {φ' : R ⟶ B'} {ψ' : R ⟶ C'} (b : B ⟶ B')
  (c : C ⟶ C') (hb : φ ≫ b = φ') (hc : ψ ≫ c = ψ')

/-- The map of relative tensor products of maps of algebras under the algebra. -/
def relTensorMap : (Bimod.relTensor φ ψ).X ⟶ (Bimod.relTensor φ' ψ').X :=
  coequalizer.desc ((b.hom ⊗ₘ c.hom) ≫ relTensorπ φ' ψ') (by
    subst hb hc
    change (B.X ◁ φ.hom ≫ μ) ▷ C.X ≫ _ = ((α_ _ _ _).hom ≫ B.X ◁ (ψ.hom ▷ C.X ≫ μ)) ≫ _
    have h₁ : (B.X ◁ φ.hom ≫ μ) ▷ C.X ≫ (b.hom ⊗ₘ c.hom) =
        ((b.hom ▷ R.X) ⊗ₘ c.hom) ≫ (B'.X ◁ (φ ≫ b).hom ≫ μ) ▷ C'.X := by
      simp only [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom,
        tensorHom_comp_tensorHom_assoc, Category.assoc, IsMonHom.mul_hom, Mon.comp_hom',
        Category.id_comp, Category.comp_id]
    have h₂ : ((α_ _ _ _).hom ≫ B.X ◁ (ψ.hom ▷ C.X ≫ μ)) ≫ (b.hom ⊗ₘ c.hom) =
        ((b.hom ▷ R.X) ⊗ₘ c.hom) ≫ (α_ _ _ _).hom ≫ B'.X ◁ ((ψ ≫ c).hom ▷ C'.X ≫ μ) := by
      simp only [← tensorHom_id, ← id_tensorHom, Category.assoc, associator_naturality_assoc,
        tensorHom_comp_tensorHom, tensorHom_comp_tensorHom_assoc, IsMonHom.mul_hom, Mon.comp_hom',
        Category.id_comp, Category.comp_id]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
    refine Eq.trans ?_ ((congrArg (· ≫ _) h₂.symm).trans (Category.assoc _ _ _))
    simp only [Category.assoc, relTensorπ_condition])

theorem π_relTensorMap :
    relTensorπ φ ψ ≫ relTensorMap b c hb hc = (b.hom ⊗ₘ c.hom) ≫ relTensorπ φ' ψ' :=
  coequalizer.π_desc _ _

theorem relTensorOne_relTensorMap :
    Bimod.relTensorOne φ ψ ≫ relTensorMap b c hb hc = Bimod.relTensorOne φ' ψ' := by
  rw [relTensorOne_eq, relTensorOne_eq, Category.assoc, Category.assoc, π_relTensorMap,
    tensorHom_comp_tensorHom_assoc, IsMonHom.one_hom, IsMonHom.one_hom]

theorem actLeft_relTensorMap :
    (Bimod.relTensor φ ψ).actLeft ≫ relTensorMap b c hb hc =
      (b.hom ⊗ₘ relTensorMap b c hb hc) ≫ (Bimod.relTensor φ' ψ').actLeft := by
  refine (cancel_epi ((tensorLeft B.X).map (relTensorπ φ ψ))).1 ?_
  change B.X ◁ relTensorπ φ ψ ≫ _ = B.X ◁ relTensorπ φ ψ ≫ _
  rw [reassoc_of% whiskerLeft_π_actLeft φ ψ, π_relTensorMap, ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, Category.id_comp, π_relTensorMap,
    show b.hom ⊗ₘ ((b.hom ⊗ₘ c.hom) ≫ relTensorπ φ' ψ') =
      (b.hom ⊗ₘ (b.hom ⊗ₘ c.hom)) ≫ B'.X ◁ relTensorπ φ' ψ' by
        rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id],
    Category.assoc, whiskerLeft_π_actLeft,
    ← tensorHom_id, tensorHom_comp_tensorHom_assoc, IsMonHom.mul_hom, Category.id_comp]
  simp only [← tensorHom_id, associator_inv_naturality_assoc, tensorHom_comp_tensorHom_assoc,
    Category.comp_id]

theorem actRight_relTensorMap :
    (Bimod.relTensor φ ψ).actRight ≫ relTensorMap b c hb hc =
      (relTensorMap b c hb hc ⊗ₘ c.hom) ≫ (Bimod.relTensor φ' ψ').actRight := by
  refine (cancel_epi ((tensorRight C.X).map (relTensorπ φ ψ))).1 ?_
  change relTensorπ φ ψ ▷ C.X ≫ _ = relTensorπ φ ψ ▷ C.X ≫ _
  rw [reassoc_of% π_whiskerRight_actRight φ ψ, π_relTensorMap, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, Category.id_comp, π_relTensorMap,
    show ((b.hom ⊗ₘ c.hom) ≫ relTensorπ φ' ψ') ⊗ₘ c.hom =
      ((b.hom ⊗ₘ c.hom) ⊗ₘ c.hom) ≫ relTensorπ φ' ψ' ▷ C'.X by
        rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id],
    Category.assoc, π_whiskerRight_actRight,
    ← id_tensorHom, tensorHom_comp_tensorHom_assoc, IsMonHom.mul_hom, Category.id_comp]
  simp only [← id_tensorHom, associator_naturality_assoc, tensorHom_comp_tensorHom_assoc,
    Category.comp_id]

end Map

section Iso

variable {B' C' : Mon A} {φ : R ⟶ B} {ψ : R ⟶ C} {φ' : R ⟶ B'} {ψ' : R ⟶ C'} (b : B ≅ B')
  (c : C ≅ C') (hb : φ ≫ b.hom = φ') (hc : ψ ≫ c.hom = ψ')

/-- The isomorphism of relative tensor products of isomorphic algebras. -/
def relTensorIso : (Bimod.relTensor φ ψ).X ≅ (Bimod.relTensor φ' ψ').X where
  hom := relTensorMap b.hom c.hom hb hc
  inv := relTensorMap b.inv c.inv ((Iso.comp_inv_eq b).2 hb.symm) ((Iso.comp_inv_eq c).2 hc.symm)
  hom_inv_id := (cancel_epi (relTensorπ φ ψ)).1 (by
    rw [← Category.assoc, π_relTensorMap, Category.assoc, π_relTensorMap,
      tensorHom_comp_tensorHom_assoc, ← Mon.comp_hom', ← Mon.comp_hom', b.hom_inv_id, c.hom_inv_id]
    simp)
  inv_hom_id := (cancel_epi (relTensorπ φ' ψ')).1 (by
    rw [← Category.assoc, π_relTensorMap, Category.assoc, π_relTensorMap,
      tensorHom_comp_tensorHom_assoc, ← Mon.comp_hom', ← Mon.comp_hom', b.inv_hom_id, c.inv_hom_id]
    simp)

/-- Endomorphisms of one relative tensor product give those of an isomorphic one. -/
def endRelTensor (e : Bimod.relTensor φ ψ ⟶ Bimod.relTensor φ ψ) :
    Bimod.relTensor φ' ψ' ⟶ Bimod.relTensor φ' ψ' where
  hom := (relTensorIso b c hb hc).inv ≫ e.hom ≫ (relTensorIso b c hb hc).hom
  left_act_hom := by
    simp only [relTensorIso, ← Category.assoc, actLeft_relTensorMap]
    simp only [Category.assoc]
    rw [reassoc_of% e.left_act_hom, actLeft_relTensorMap, ← id_tensorHom, ← id_tensorHom,
      tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, Category.comp_id,
      ← Mon.comp_hom', b.inv_hom_id, Category.assoc]
    rfl
  right_act_hom := by
    simp only [relTensorIso, ← Category.assoc, actRight_relTensorMap]
    simp only [Category.assoc]
    rw [reassoc_of% e.right_act_hom, actRight_relTensorMap, ← tensorHom_id, ← tensorHom_id,
      tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, Category.comp_id,
      ← Mon.comp_hom', c.inv_hom_id, Category.assoc]
    rfl

theorem isInvariantProduct_map {f g h : 𝟙_ A ⟶ (Bimod.relTensor φ ψ).X}
    (H : Bimod.IsInvariantProduct φ ψ f g h) :
    Bimod.IsInvariantProduct φ' ψ' (f ≫ (relTensorIso b c hb hc).hom)
      (g ≫ (relTensorIso b c hb hc).hom) (h ≫ (relTensorIso b c hb hc).hom) := by
  obtain ⟨e, h₁, h₂⟩ := H
  refine ⟨endRelTensor b c hb hc e, ?_, ?_⟩
  · rw [← relTensorOne_relTensorMap b.hom c.hom hb hc]
    change (Bimod.relTensorOne φ ψ ≫ (relTensorIso b c hb hc).hom) ≫
      (relTensorIso b c hb hc).inv ≫ e.hom ≫ (relTensorIso b c hb hc).hom = _
    rw [Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% h₁]
  · simp only [endRelTensor, Category.assoc, Iso.hom_inv_id_assoc]
    rw [reassoc_of% h₂]

variable [Preadditive A] [Linear k A]

include b c hb hc in
/-- Hamiltonian reductions are carried along isomorphisms of the algebras. -/
theorem isInvariantAlgebra_of_iso {E : Type*} [Semiring E] [Algebra k E]
    (h : Bimod.IsInvariantAlgebra k E φ ψ) : Bimod.IsInvariantAlgebra k E φ' ψ' := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.trans (Linear.homCongr k (Iso.refl _) (relTensorIso b c hb hc)), fun x y z => ?_⟩
  have hb' : φ' ≫ b.symm.hom = φ := (Iso.comp_inv_eq b).2 hb.symm
  have hc' : ψ' ≫ c.symm.hom = ψ := (Iso.comp_inv_eq c).2 hc.symm
  simp only [LinearEquiv.trans_apply, Linear.homCongr_apply, Iso.refl_inv, Category.id_comp]
  refine ⟨fun H => ?_, ?_⟩
  · have H' := isInvariantProduct_map b.symm c.symm hb' hc' H
    have e₁ : ∀ f : 𝟙_ A ⟶ (Bimod.relTensor φ ψ).X, (f ≫ (relTensorIso b c hb hc).hom) ≫
        (relTensorIso b.symm c.symm hb' hc').hom = f := fun f => by
      rw [Category.assoc]
      exact (congrArg (f ≫ ·) (relTensorIso b c hb hc).hom_inv_id).trans (Category.comp_id f)
    rw [e₁, e₁, he] at H'
    rw [← H', Category.assoc]
    exact ((congrArg (z ≫ ·) (relTensorIso b c hb hc).inv_hom_id).trans (Category.comp_id z)).symm
  · rintro rfl
    exact isInvariantProduct_map b c hb hc ((he x y _).2 rfl)

end Iso

end FactorizationHomology.Bridge
