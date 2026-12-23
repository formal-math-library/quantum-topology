/-
Module categories with a trace are the right modules of symmetric Frobenius algebras.
-/
import Canon.Lemmas.DefectTQFT.Walls.Generator
import Canon.Lemmas.DefectTQFT.Walls.TraceForm
import Canon.Lemmas.Ostrik.SeparableAlgebra
import Canon.TensorCat.ModuleEquivalent

/-!
# Module categories with a trace

* `DefectTQFT.Walls.exists_separableAlgebra_isModuleEquivalent`: every finite semisimple module
  category over a fusion category is the category of right modules of a separable algebra.
* `DefectTQFT.Walls.exists_frobenius_isModuleEquivalent`: with a module trace, over a spherical
  fusion category, the algebra is Δ-separable symmetric Frobenius.
-/

universe w v u v₂ u₂

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction MonObj
open TensorCat (InternalHom ModuleTrace IsGeneratedBy)

attribute [local instance 2000] RightRigidCategory.rightDual

namespace DefectTQFT.Walls

attribute [local instance] endMonObj

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  [TensorCat.ActionLinear k C M] [TensorCat.IsFiniteAbelian k M] [TensorCat.IsSemisimple M]

section Equivalence

variable [TensorCat.IsFusion k C]

/-- The internal endomorphisms of a generator are separable and have the module category as
their category of right modules. -/
theorem isModuleEquivalent_endObj {m : M} (ih : ∀ n : M, InternalHom C m n)
    (hgen : ∀ n : M, IsGeneratedBy C m n) :
    TensorCat.IsSeparableAlgebra (endObj ih) ∧
      TensorCat.IsModuleEquivalent k C M (TensorCat.RightMod (endObj ih)) := by
  have hgen' : ∀ n : M, ∃ (X : C) (i : n ⟶ X ⊙ₗ m) (r : X ⊙ₗ m ⟶ n), i ≫ r = 𝟙 n := fun n => by
    obtain ⟨X, ⟨r⟩⟩ := hgen n
    exact ⟨X, r.i, r.r, r.retract⟩
  obtain ⟨rig⟩ := TensorCat.IsMultitensor.rigid (k := k) (C := C)
  have hiso : ∀ (X : C) (n : M), IsIso (TensorCat.Ostrik.tau ih X n) :=
    fun X n => TensorCat.Ostrik.isIso_tau ih X (Xᘁ) n
  have hsep := TensorCat.Ostrik.isSeparableAlgebra_endMon_of_charZero k ih hgen'
  have : IsIdempotentComplete M := SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite k
  have hadd := TensorCat.Ostrik.toRightModule_additive k ih
  exact ⟨hsep, TensorCat.Ostrik.toRightModule ih,
    TensorCat.Ostrik.toRightModuleLeftLinear ih hiso, hadd,
    TensorCat.Ostrik.toRightModule_linear k ih,
    TensorCat.Ostrik.toRightModule_isEquivalence ih (fun X => hiso X m) hgen' hsep⟩

/-- Every finite semisimple module category over a fusion category in characteristic zero is
equivalent to the right modules of a separable algebra. -/
theorem exists_separableAlgebra_isModuleEquivalent :
    ∃ (X : C) (_ : MonObj X), TensorCat.IsSeparableAlgebra X ∧
      TensorCat.IsModuleEquivalent k C M (TensorCat.RightMod X) := by
  obtain ⟨rig⟩ := TensorCat.IsMultitensor.rigid (k := k) (C := C)
  have : HasFiniteBiproducts C := TensorCat.IsLocallyFinite.hasFiniteBiproducts k C
  obtain ⟨m, ⟨G⟩⟩ := exists_generator k C M
  have ih : ∀ n : M, InternalHom C m n := fun n => (TensorCat.nonempty_internalHom k m n).some
  exact ⟨endObj ih, endMonObj ih, isModuleEquivalent_endObj k ih G.generates⟩

end Equivalence

variable [RightRigidCategory C] [PivotalCategoryB C] [TensorCat.IsSphericalFusion k C]

omit [CharZero k] [MonoidalPreadditive C] [MonoidalLinear k C] [Preadditive C] [Linear k C]
  [TensorCat.IsFiniteAbelian k M] [TensorCat.IsSemisimple M] [TensorCat.ActionLinear k C M]
  [TensorCat.IsSphericalFusion k C] [IsAlgClosed k] in
/-- A module trace does not vanish on a split simple object. -/
theorem tr_incl_proj_ne_zero [TensorCat.IsLocallyFinite k M] [IsAlgClosed k]
    (Θ : ModuleTrace k C M) {S m : M} [Simple S] (i : S ⟶ m) (p : m ⟶ S) (h : i ≫ p = 𝟙 S) :
    Θ.tr m (p ≫ i) ≠ 0 := by
  rw [Θ.tr_comm, h]
  intro h0
  have hfin : ∀ X Y : M, Module.Finite k (X ⟶ Y) := TensorCat.IsLocallyFinite.finite_hom
  have : HasKernels M := TensorCat.IsLocallyFinite.hasKernels k M
  refine id_nonzero S (Θ.nondegenerate _ fun g => ?_)
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k g
  rw [Category.id_comp, ← hc, map_smul, h0, smul_zero]

/-- In a module category with a trace over a spherical fusion category, the internal endomorphisms
of a generator with central projections carry a Δ-separable symmetric Frobenius structure. -/
theorem exists_frobeniusObj_endObj (Θ : ModuleTrace k C M) {m : M}
    (ih : ∀ n : M, InternalHom C m n) (G : GeneratorData C m) :
    ∃ F : FrobeniusObj (endObj ih), F.toMonObj = endMonObj ih ∧
      @TensorCat.IsDeltaSeparableSymmetric _ _ _ _ _ (endObj ih) F := by
  classical
  obtain ⟨T⟩ := exists_traceForm ih k Θ
  obtain ⟨c, hc⟩ := T.exists_copairing
  have hsep := (isModuleEquivalent_endObj k ih G.generates).1
  let p : G.J → (m ⟶ m) := fun j => G.proj j ≫ G.incl j
  let e : G.J → (𝟙_ C ⟶ endObj ih) := fun j => elementOf ih (p j)
  obtain ⟨q, hq⟩ := G.exists_eq_sum k (endoOf ih (c ≫ μ[endObj ih]))
  have hpp : ∀ i j : G.J, p i ≫ p j = if i = j then p j else 0 := fun i j => by
    split_ifs with h
    · subst h
      simp [p, reassoc_of% (G.incl_proj i)]
    · have h0 : G.incl i ≫ G.proj j = 0 := by
        rw [← cancel_epi (actionUnitIso (C := C) (G.summand i)).hom, comp_zero]
        exact G.orthogonal i j (𝟙_ C) _ h
      simp [p, reassoc_of% h0]
  have hq0 : ∀ j, q j ≠ 0 := fun j hj => by
    have hzero : (c ≫ μ[endObj ih]) ≫ leftMul (e j) = 0 := by
      apply endoOf_injective ih
      rw [endoOf_comp_leftMul, endoOf_elementOf, hq, Preadditive.sum_comp]
      have h0 : endoOf ih (0 : 𝟙_ C ⟶ endObj ih) = 0 := by
        have h := TensorCat.ActionLinear.smul_actionHomLeft (k := k) (0 : k)
          (0 : 𝟙_ C ⟶ endObj ih) m
        rw [zero_smul, zero_smul] at h
        simp [endoOf, h]
      rw [h0]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Linear.smul_comp]
      change q i • (p i ≫ p j) = 0
      rw [hpp]
      split_ifs with h
      · rw [h, hj, zero_smul]
      · rw [smul_zero]
    have hcent : IsCentralElement (e j) := isCentralElement_of_natural ih _ fun X f => by
      rw [endoOf_elementOf]
      exact G.natural k j X f
    have h := hc.comp_form_eq_zero_of_window T.symmetric hsep hcent hzero
    rw [T.comp_form, endoOf_elementOf] at h
    have := G.simple j
    refine tr_incl_proj_ne_zero k Θ (G.incl j) (G.proj j) (G.incl_proj j)
      (smul_unit_injective (C := C) k ?_)
    simpa [p] using h
  let z : 𝟙_ C ⟶ endObj ih := elementOf ih (∑ j, (q j)⁻¹ • p j)
  have hz : IsCentralElement z := isCentralElement_of_natural ih z fun X f => by
    rw [endoOf_elementOf]
    let L : (m ⟶ m) →ₗ[k] (X ⊙ₗ m ⟶ X ⊙ₗ m) :=
      { toFun := fun g => X ⊴ₗ g
        map_add' := fun g g' => TensorCat.ActionLinear.actionHomRight_add (k := k) X g g'
        map_smul' := fun r g => TensorCat.ActionLinear.actionHomRight_smul r X g }
    change L (∑ j, (q j)⁻¹ • p j) ≫ f = _
    rw [map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, Linear.smul_comp, Linear.comp_smul]
    exact congrArg _ (G.natural k j X f)
  have hqz : (c ≫ μ[endObj ih]) ≫ leftMul z = η[endObj ih] := by
    apply endoOf_injective ih
    rw [endoOf_comp_leftMul, endoOf_elementOf, endoOf_one, hq, Preadditive.sum_comp, ← G.total]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Preadditive.comp_sum, Finset.sum_eq_single i]
    · change (q i • p i) ≫ ((q i)⁻¹ • p i) = p i
      rw [Linear.smul_comp, Linear.comp_smul, hpp, if_pos rfl, smul_smul,
        mul_inv_cancel₀ (hq0 i), one_smul]
    · intro b _ hb
      change (q i • p i) ≫ ((q b)⁻¹ • p b) = 0
      rw [Linear.smul_comp, Linear.comp_smul, hpp, if_neg (Ne.symm hb)]
      simp
    · exact fun h => absurd (Finset.mem_univ i) h
  exact exists_deltaSeparableSymmetric_of_form k hc T.symmetric hz hqz

/-- A finite semisimple module category with a module trace over a spherical fusion category is
equivalent to the right modules of a Δ-separable symmetric Frobenius algebra. -/
theorem exists_frobenius_isModuleEquivalent (Θ : ModuleTrace k C M) :
    ∃ (X : C) (_ : FrobeniusObj X), TensorCat.IsDeltaSeparableSymmetric X ∧
      TensorCat.IsModuleEquivalent k C M (TensorCat.RightMod X) := by
  have : HasFiniteBiproducts C := TensorCat.IsLocallyFinite.hasFiniteBiproducts k C
  obtain ⟨m, ⟨G⟩⟩ := exists_generator k C M
  have ih : ∀ n : M, InternalHom C m n := fun n => (TensorCat.nonempty_internalHom k m n).some
  obtain ⟨F, hF, hds⟩ := exists_frobeniusObj_endObj k Θ ih G
  refine ⟨endObj ih, F, hds, ?_⟩
  rw [hF]
  exact (isModuleEquivalent_endObj k ih G.generates).2

end DefectTQFT.Walls
