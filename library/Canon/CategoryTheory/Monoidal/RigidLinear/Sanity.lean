import Canon.CategoryTheory.Monoidal.RigidLinear
import Canon.TensorCat.Basic
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RepresentationTheory.FDRep

/-!
# Tests for `CategoryTheory.IsRigidTensorCategory`

Finite-dimensional vector spaces and finite-dimensional representations of a group are tensor
categories; the category of all vector spaces is not, because an infinite-dimensional space has
no dual. The zigzag identities and the bilinearity of the tensor product are read off, and the
notion is compared with the multitensor categories of `Canon.TensorCat.Basic`, which are the
locally finite tensor categories.
-/

namespace CategoryTheory.IsRigidTensorCategory.Sanity

open CategoryTheory MonoidalCategory TensorProduct

universe w v u

section General

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C]

/-- A rigid monoidal structure with bilinear tensor product makes a tensor category. -/
theorem of_rigidCategory [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] :
    IsRigidTensorCategory k C :=
  { exists_exactPairing := fun X => ⟨⟨Xᘁ, ⟨inferInstance⟩⟩, ⟨ᘁX, ⟨inferInstance⟩⟩⟩ }

/-- A tensor category admits a rigid structure: right and left duals can be chosen for all
objects. -/
theorem nonempty_rigidCategory [h : IsRigidTensorCategory k C] : Nonempty (RigidCategory C) := by
  classical
  exact ⟨{ rightDual := fun X =>
             { rightDual := (h.exists_exactPairing X).1.choose
               exact := (h.exists_exactPairing X).1.choose_spec.some }
           leftDual := fun X =>
             { leftDual := (h.exists_exactPairing X).2.choose
               exact := (h.exists_exactPairing X).2.choose_spec.some } }⟩

/-- The dual `Y` of `X` on the first side, with its coevaluation `η : 𝟙 ⟶ X ⊗ Y`, its evaluation
`ε : Y ⊗ X ⟶ 𝟙` and the two zigzag identities, associators and unitors written out. -/
theorem exists_zigzag [h : IsRigidTensorCategory k C] (X : C) :
    ∃ (Y : C) (η : 𝟙_ C ⟶ X ⊗ Y) (ε : Y ⊗ X ⟶ 𝟙_ C),
      η ▷ X ≫ (α_ X Y X).hom ≫ X ◁ ε = (λ_ X).hom ≫ (ρ_ X).inv ∧
        Y ◁ η ≫ (α_ Y X Y).inv ≫ ε ▷ Y = (ρ_ Y).hom ≫ (λ_ Y).inv := by
  obtain ⟨⟨Y, ⟨p⟩⟩, _⟩ := h.exists_exactPairing X
  exact ⟨Y, p.coevaluation', p.evaluation', p.evaluation_coevaluation',
    p.coevaluation_evaluation'⟩

/-- The dual `Y` of `X` on the other side, with `η : 𝟙 ⟶ Y ⊗ X`, `ε : X ⊗ Y ⟶ 𝟙` and the
mirror-image zigzag identities. -/
theorem exists_zigzag_mirror [h : IsRigidTensorCategory k C] (X : C) :
    ∃ (Y : C) (η : 𝟙_ C ⟶ Y ⊗ X) (ε : X ⊗ Y ⟶ 𝟙_ C),
      X ◁ η ≫ (α_ X Y X).inv ≫ ε ▷ X = (ρ_ X).hom ≫ (λ_ X).inv ∧
        η ▷ Y ≫ (α_ Y X Y).hom ≫ Y ◁ ε = (λ_ Y).hom ≫ (ρ_ Y).inv := by
  obtain ⟨_, ⟨Y, ⟨p⟩⟩⟩ := h.exists_exactPairing X
  exact ⟨Y, p.coevaluation', p.evaluation', p.coevaluation_evaluation',
    p.evaluation_coevaluation'⟩

/-- In a tensor category the tensor product of morphisms is `k`-bilinear. -/
theorem tensorHom_bilinear [IsRigidTensorCategory k C] {X₁ Y₁ X₂ Y₂ : C} (a : k)
    (f f' : X₁ ⟶ Y₁) (g g' : X₂ ⟶ Y₂) :
    (f + f') ⊗ₘ g = f ⊗ₘ g + f' ⊗ₘ g ∧ f ⊗ₘ (g + g') = f ⊗ₘ g + f ⊗ₘ g' ∧
      (a • f) ⊗ₘ g = a • (f ⊗ₘ g) ∧ f ⊗ₘ (a • g) = a • (f ⊗ₘ g) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [tensorHom_def]
  · simp [tensorHom_def]
  · simp [tensorHom_def]
  · simp [tensorHom_def]

/-- The multitensor categories of `Canon.TensorCat.Basic` are the tensor categories that are
locally finite. -/
theorem isMultitensor_iff :
    TensorCat.IsMultitensor k C ↔ TensorCat.IsLocallyFinite k C ∧ IsRigidTensorCategory k C := by
  constructor
  · intro h
    obtain ⟨r⟩ := h.rigid
    have := h.monoidalPreadditiveB
    have := h.monoidalLinear
    exact ⟨h.toIsLocallyFinite, of_rigidCategory k C⟩
  · rintro ⟨h1, h2⟩
    exact { h1 with
      rigid := nonempty_rigidCategory k C
      monoidalPreadditiveB := h2.toMonoidalPreadditive
      monoidalLinear := h2.toMonoidalLinear }

end General

section Examples

variable (k : Type u) [Field k]

/-- Finite-dimensional vector spaces over `k` form a tensor category. -/
theorem fgModuleCat : IsRigidTensorCategory k (FGModuleCat.{u} k) :=
  haveI : RigidCategory (FGModuleCat.{u} k) := BraidedCategory.rigidCategoryOfRightRigidCategory
  of_rigidCategory k _

/-- Finite-dimensional representations of a group `G` over `k` form a tensor category. -/
theorem fdRep (G : Type u) [Group G] : IsRigidTensorCategory k (FDRep k G) :=
  haveI : RigidCategory (FDRep k G) := BraidedCategory.rigidCategoryOfRightRigidCategory
  of_rigidCategory k _

end Examples

variable {k : Type u} [Field k]

/-- Linear algebra behind rigidity: if `c : k → X ⊗ Y` and `e : Y ⊗ X → k` satisfy the zigzag
identity on `X`, then `X` is spanned by the first legs of the tensor `c 1`, so it is
finite-dimensional. -/
theorem finite_of_zigzag {X Y : Type u} [AddCommGroup X] [Module k X] [AddCommGroup Y]
    [Module k Y] (c : k →ₗ[k] X ⊗[k] Y) (e : Y ⊗[k] X →ₗ[k] k)
    (h : e.lTensor X ∘ₗ (TensorProduct.assoc k X Y X).toLinearMap ∘ₗ c.rTensor X =
      (TensorProduct.rid k X).symm.toLinearMap ∘ₗ (TensorProduct.lid k X).toLinearMap) :
    Module.Finite k X := by
  have key : ∀ t : X ⊗[k] Y, ∃ S : Submodule k X, S.FG ∧
      ∀ x : X, TensorProduct.rid k X
        (e.lTensor X (TensorProduct.assoc k X Y X (t ⊗ₜ[k] x))) ∈ S := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero =>
      refine ⟨⊥, Submodule.fg_bot, fun x => ?_⟩
      rw [zero_tmul, map_zero, map_zero, map_zero]
      exact Submodule.zero_mem _
    | tmul v w =>
      refine ⟨Submodule.span k {v}, Submodule.fg_span_singleton v, fun x => ?_⟩
      rw [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
    | add s t hs ht =>
      obtain ⟨S, hS, hS'⟩ := hs
      obtain ⟨T, hT, hT'⟩ := ht
      refine ⟨S ⊔ T, hS.sup hT, fun x => ?_⟩
      rw [add_tmul, map_add, map_add, map_add]
      exact Submodule.add_mem_sup (hS' x) (hT' x)
  obtain ⟨S, hS, hS'⟩ := key (c 1)
  have htop : S = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have h2 := congrArg (fun f => TensorProduct.rid k X (f ((1 : k) ⊗ₜ[k] x))) h
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      LinearMap.rTensor_tmul, TensorProduct.lid_tmul, one_smul] at h2
    rw [← h2]
    exact hS' x
  exact Module.Finite.of_fg_top (htop ▸ hS)

/-- A vector space with an exact pairing in the category of all vector spaces is
finite-dimensional. -/
theorem finite_of_exactPairing (X Y : ModuleCat.{u} k) [ExactPairing X Y] :
    Module.Finite k X := by
  have h := congrArg ModuleCat.Hom.hom (ExactPairing.evaluation_coevaluation X Y)
  simp only [ModuleCat.hom_comp, ModuleCat.hom_whiskerRight,
    ModuleCat.hom_hom_associator, ModuleCat.hom_whiskerLeft,
    ModuleCat.hom_hom_leftUnitor,
    ModuleCat.hom_inv_rightUnitor] at h
  exact finite_of_zigzag (η_ X Y).hom (ε_ X Y).hom h

/-- The category of all vector spaces over `k`, with its usual tensor product, is not a tensor
category: the space of finitely supported sequences has no dual. -/
theorem not_moduleCat : ¬ IsRigidTensorCategory k (ModuleCat.{u} k) := by
  intro h
  obtain ⟨⟨Y, ⟨hY⟩⟩, _⟩ := h.exists_exactPairing (ModuleCat.of k (ℕ →₀ k))
  have hfin : Module.Finite k (ℕ →₀ k) := finite_of_exactPairing (ModuleCat.of k (ℕ →₀ k)) Y
  rcases Module.finite_finsupp_self_iff.1 hfin with h1 | h1
  · exact not_subsingleton k h1
  · exact not_finite ℕ

end CategoryTheory.IsRigidTensorCategory.Sanity
