/-
Finitely supported families of finite-dimensional vector spaces as comodules of a monoid algebra.
-/
import Canon.LanglandsStatement.GradedVec
import Canon.Lemmas.Comodule.GradedEquivalence
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.GradedObject
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.LinearAlgebra.DirectSum.Finite

/-!
# Graded vector spaces as representations of a diagonalisable group

For an additive commutative monoid `X`, a family of finite-dimensional vector spaces indexed by
`X`, almost all zero, is a comodule over `k[X]` on its direct sum, the degree `χ` being the
weight `χ`.  This is an equivalence of categories.

## Main definitions

* `FDComod.ofFamily`: the functor to comodules over `k[X]`.

## Main results

* `FDComod.ofFamily.isEquivalence`: it is an equivalence.
-/

open CategoryTheory DirectSum
open LanglandsStatement (IsFiniteFamily)
open scoped TensorProduct

attribute [local instance] Classical.propDecidable

universe u

noncomputable section

namespace FDComod

variable {k : Type u} [Field k] {X : Type u}

/-- A finitely supported family of finite-dimensional spaces has a finite-dimensional sum. -/
theorem _root_.LanglandsStatement.IsFiniteFamily.finite_directSum {A : GradedObject X (ModuleCat.{u} k)}
    (h : IsFiniteFamily (k := k) (Λ := X) A) : Module.Finite k (⨁ χ, A χ) := by
  classical
  have := h.1
  refine ⟨?_⟩
  suffices htop : (⊤ : Submodule k (⨁ χ, A χ)) =
      ⨆ χ ∈ h.2.toFinset, LinearMap.range (lof k X (fun χ => A χ) χ) by
    rw [htop]
    exact Submodule.fg_biSup _ _ fun χ _ => Module.Finite.iff_fg.1 inferInstance
  refine le_antisymm (fun v _ => ?_) le_top
  induction v using DirectSum.induction_on with
  | zero => exact zero_mem _
  | add v w hv hw => exact add_mem (hv trivial) (hw trivial)
  | of χ a =>
    by_cases hχ : χ ∈ h.2.toFinset
    · exact Submodule.mem_iSup_of_mem χ (Submodule.mem_iSup_of_mem hχ ⟨a, rfl⟩)
    · have : Subsingleton (A χ) := not_nontrivial_iff_subsingleton.1 fun hn =>
        hχ (h.2.mem_toFinset.2 hn)
      rw [Subsingleton.elim a 0, map_zero]
      exact zero_mem _

variable [AddCommMonoid X]

/-- The coaction on the direct sum of a family: the one of a graded vector space. -/
abbrev familyCoact (A : GradedObject X (ModuleCat.{u} k)) :
    (⨁ χ, A χ) →ₗ[k] (⨁ χ, A χ) ⊗[k] AddMonoidAlgebra k X :=
  Comod.gradedCoact fun χ => A χ

omit [AddCommMonoid X] in
/-- The coaction on a vector of degree `χ`. -/
@[simp]
theorem familyCoact_lof (A : GradedObject X (ModuleCat.{u} k)) (χ : X) (a : A χ) :
    familyCoact A (lof k X (fun χ => A χ) χ a) =
      lof k X (fun χ => A χ) χ a ⊗ₜ[k] AddMonoidAlgebra.single χ 1 :=
  Comod.gradedCoact_lof (fun χ => A χ) χ a

/-- The comodule of a finitely supported family. -/
def familyObj (A : (IsFiniteFamily (k := k) (Λ := X)).FullSubcategory) :
    FDComod k (AddMonoidAlgebra k X) :=
  haveI := A.property.finite_directSum
  { carrier := ⨁ χ, A.obj χ
    coact := familyCoact A.obj
    coassoc := linearMap_ext k fun χ => LinearMap.ext fun a => by simp
    counit := linearMap_ext k fun χ => LinearMap.ext fun a => by simp }

/-- The linear map of direct sums of a map of families. -/
def familyMap {A B : GradedObject X (ModuleCat.{u} k)} (f : A ⟶ B) :
    (⨁ χ, A χ) →ₗ[k] ⨁ χ, B χ :=
  toModule k X _ fun χ => lof k X (fun χ => B χ) χ ∘ₗ (f χ).hom

omit [AddCommMonoid X] in
/-- A map of families on a vector of degree `χ`. -/
@[simp]
theorem familyMap_lof {A B : GradedObject X (ModuleCat.{u} k)} (f : A ⟶ B) (χ : X) (a : A χ) :
    familyMap f (lof k X (fun χ => A χ) χ a) = lof k X (fun χ => B χ) χ (f χ a) := by
  simp [familyMap]

omit [AddCommMonoid X] in
/-- The identity of a family gives the identity of the sum. -/
@[simp]
theorem familyMap_id (A : GradedObject X (ModuleCat.{u} k)) :
    familyMap (𝟙 A) = LinearMap.id :=
  linearMap_ext k fun χ => LinearMap.ext fun a => familyMap_lof (𝟙 A) χ a

variable (k X)

/-- The comodule over `k[X]` of a finitely supported family of finite-dimensional spaces. -/
def ofFamily : (IsFiniteFamily (k := k) (Λ := X)).FullSubcategory ⥤ FDComod k (AddMonoidAlgebra k X) where
  obj := familyObj
  map f := FDComod.ofHom (familyMap f.hom) <| linearMap_ext k fun χ => LinearMap.ext fun a => by
    show familyCoact _ (familyMap f.hom (lof k X _ χ a)) =
      (familyMap f.hom).rTensor _ (familyCoact _ (lof k X _ χ a))
    simp
  map_id A := hom_ext (familyMap_id A.obj)
  map_comp f g := hom_ext <| linearMap_ext k fun χ => LinearMap.ext fun a => by
    show familyMap _ (lof k X _ χ a) = familyMap g.hom (familyMap f.hom (lof k X _ χ a))
    rw [familyMap_lof, familyMap_lof, familyMap_lof]
    rfl

variable {k X}

/-- The coefficient at `χ` of a linear combination of characters. -/
def coefficientForm (χ : X) : AddMonoidAlgebra k X →ₗ[k] k :=
  Finsupp.lapply χ ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap

omit [AddCommMonoid X] in
/-- The coefficient of `χ` picks the degree `χ` out of the coaction of a family. -/
theorem rid_coefficientForm_familyCoact (A : GradedObject X (ModuleCat.{u} k)) (χ : X)
    (v : ⨁ χ, A χ) :
    TensorProduct.rid k _ ((coefficientForm χ).lTensor _ (familyCoact A v)) =
      lof k X (fun χ => A χ) χ (component k X (fun χ => A χ) χ v) := by
  induction v using DirectSum.induction_on with
  | zero => simp
  | add v w hv hw => simp only [map_add, hv, hw]
  | of ψ a =>
    rw [← lof_eq_of k, familyCoact_lof, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
    by_cases h : ψ = χ
    · subst h
      simp [coefficientForm, component.lof_self]
    · simp [coefficientForm, h, component.of, Ne.symm h]

omit [AddCommMonoid X] in
/-- The component of a map of families. -/
theorem component_familyMap_lof {A B : GradedObject X (ModuleCat.{u} k)} (f : A ⟶ B) (χ : X)
    (a : A χ) :
    component k X (fun χ => B χ) χ (familyMap f (lof k X (fun χ => A χ) χ a)) = f χ a := by
  rw [familyMap_lof, component.lof_self]

instance : (ofFamily k X).Faithful where
  map_injective {A B} f g h := by
    refine ObjectProperty.hom_ext _ (funext fun χ => ModuleCat.hom_ext (LinearMap.ext fun a => ?_))
    have h' : familyMap f.hom = familyMap g.hom := congrArg Hom.toLinearMap h
    exact (component_familyMap_lof f.hom χ a).symm.trans
      ((congrArg (fun φ => component k X (fun χ => B.obj χ) χ (φ (lof k X _ χ a))) h').trans
        (component_familyMap_lof g.hom χ a))

instance : (ofFamily k X).Full where
  map_surjective {A B} φ := by
    let ψ : (⨁ χ, A.obj χ) →ₗ[k] ⨁ χ, B.obj χ := Hom.toLinearMap φ
    refine ⟨ObjectProperty.homMk fun χ => ModuleCat.ofHom (component k X (fun χ => B.obj χ) χ ∘ₗ
      (ψ ∘ₗ lof k X (fun χ => A.obj χ) χ)),
      hom_ext <| linearMap_ext k fun χ => LinearMap.ext fun a => ?_⟩
    show familyMap _ (lof k X _ χ a) = ψ (lof k X _ χ a)
    have hc : ψ (TensorProduct.rid k _ ((coefficientForm χ).lTensor _
        (familyCoact A.obj (lof k X _ χ a)))) = TensorProduct.rid k _
        ((coefficientForm χ).lTensor _ (familyCoact B.obj (ψ (lof k X _ χ a)))) :=
      LinearMap.congr_fun (act_comm (coefficientForm χ) φ) (lof k X _ χ a)
    rw [rid_coefficientForm_familyCoact, rid_coefficientForm_familyCoact, component.lof_self] at hc
    exact (familyMap_lof _ χ a).trans hc.symm

variable (M : FDComod k (AddMonoidAlgebra k X))

/-- The weight spaces of a comodule over `k[X]` form a finitely supported family. -/
theorem isFiniteFamily_weightSpace :
    IsFiniteFamily (k := k) (Λ := X) fun χ =>
      ModuleCat.of k (weightSpace (BialgHom.id k (AddMonoidAlgebra k X)) M χ) :=
  ⟨fun χ => inferInstanceAs
      (Module.Finite k (weightSpace (BialgHom.id k (AddMonoidAlgebra k X)) M χ)),
    (finite_setOf_weightSpace_ne_bot (BialgHom.id k (AddMonoidAlgebra k X)) M).subset
      fun _ h => Submodule.nontrivial_iff_ne_bot.1 h⟩

/-- The weight spaces of a comodule over `k[X]`. -/
def weightObj : (IsFiniteFamily (k := k) (Λ := X)).FullSubcategory :=
  ⟨_, isFiniteFamily_weightSpace M⟩

/-- A comodule over `k[X]` is the sum of its weight spaces. -/
def weightSumEquiv :
    (⨁ χ, (weightObj M).obj χ) ≃ₗ[k] M :=
  LinearEquiv.ofBijective (DirectSum.coeLinearMap _)
    (isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_weightSpace _ M)
      (iSup_weightSpace _ M))

/-- On a weight space the coaction multiplies by the character. -/
theorem coact_weightSumEquiv (χ : X)
    (v : weightSpace (BialgHom.id k (AddMonoidAlgebra k X)) M χ) :
    M.coact (v : M) = (v : M) ⊗ₜ[k] AddMonoidAlgebra.single χ 1 := by
  have h := mem_weightSpace.1 v.2
  rwa [show ((BialgHom.id k (AddMonoidAlgebra k X)).toCoalgHom.toLinearMap.lTensor M) =
    LinearMap.id from LinearMap.lTensor_id M _] at h

/-- The sum map on a weight vector. -/
theorem weightSumEquiv_lof (χ : X) (w : weightSpace (BialgHom.id k (AddMonoidAlgebra k X)) M χ) :
    weightSumEquiv M (lof k X (fun χ => (weightObj M).obj χ) χ w) = (w : M) := by
  show DirectSum.coeLinearMap _ (DirectSum.of _ χ w) = (w : M)
  exact coeLinearMap_of _ χ w

/-- The coaction on the sum map at a weight vector. -/
theorem coact_weightSumEquiv_lof (χ : X) (w : (weightObj M).obj χ) :
    M.coact (weightSumEquiv M (lof k X (fun χ => (weightObj M).obj χ) χ w)) =
      weightSumEquiv M (lof k X (fun χ => (weightObj M).obj χ) χ w) ⊗ₜ[k]
        AddMonoidAlgebra.single χ 1 := by
  rw [weightSumEquiv_lof M χ w]
  exact coact_weightSumEquiv M χ w

instance : (ofFamily k X).EssSurj where
  mem_essImage M := by
    have hcomm : ∀ v, M.coact (weightSumEquiv M v) =
        (weightSumEquiv M).toLinearMap.rTensor _ (familyCoact (weightObj M).obj v) := by
      intro v
      refine LinearMap.congr_fun (linearMap_ext k (ψ := M.coact ∘ₗ (weightSumEquiv M).toLinearMap)
        (ψ' := (weightSumEquiv M).toLinearMap.rTensor _ ∘ₗ familyCoact (weightObj M).obj)
        fun χ => LinearMap.ext fun w => ?_) v
      show M.coact (weightSumEquiv M (lof k X _ χ w)) =
        (weightSumEquiv M).toLinearMap.rTensor _ (familyCoact _ (lof k X _ χ w))
      rw [familyCoact_lof, LinearMap.rTensor_tmul]
      exact coact_weightSumEquiv_lof M χ w
    have hcomm' : ∀ v, familyCoact (weightObj M).obj v =
        (weightSumEquiv M).symm.toLinearMap.rTensor _ (M.coact (weightSumEquiv M v)) := fun v => by
      rw [hcomm, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
      simp
    exact ⟨weightObj M, ⟨{
      hom := FDComod.ofHom (weightSumEquiv M).toLinearMap (LinearMap.ext hcomm)
      inv := FDComod.ofHom (weightSumEquiv M).symm.toLinearMap (LinearMap.ext fun m => by
        obtain ⟨v, rfl⟩ := (weightSumEquiv M).surjective m
        show familyCoact _ ((weightSumEquiv M).symm (weightSumEquiv M v)) = _
        rw [LinearEquiv.symm_apply_apply]
        exact hcomm' v)
      hom_inv_id := hom_ext (LinearMap.ext (weightSumEquiv M).symm_apply_apply)
      inv_hom_id := hom_ext (LinearMap.ext (weightSumEquiv M).apply_symm_apply) }⟩⟩

variable (k X) in
/-- Graded vector spaces of finite dimension are the representations of the diagonalisable
group with character monoid `X`. -/
theorem ofFamily.isEquivalence : (ofFamily k X).IsEquivalence where

end FDComod
