import Canon.Lemmas.AGS.ModuliEndomorphisms
import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv

/-!
# Projections onto the moduli algebra

When a loop algebra acts faithfully on `W` and the boundary monodromy by the double braiding,
every projection of the invariant elements onto the endomorphisms of a space reads, in some
identification of the space with the maps `𝟙 ⟶ W`, as composition with the operators.  Hence an
endomorphism of the loop algebra that is conjugation by an automorphism of `W` acts on the
moduli algebra by conjugation, with an implementer unique up to a scalar.

## Main results

* `DefectTQFT.exists_moduliCoordinates`: the identification.
* `DefectTQFT.moduliProjection_comp_endomorphism`: the conjugation.
-/

open CategoryTheory MonoidalCategory CategoryTheory.BraidedCategory TensorCat _root_.AGS
open scoped MonObj

universe w v u v'

namespace DefectTQFT

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsFusion k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [Fintype (TensorCat.SimpleClass C)]
  {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsModular k θ) {A W : C} [MonObj A] {act : A ⊗ W ⟶ W}
  (hmul : μ[A] ▷ W ≫ act = (α_ A A W).hom ≫ A ◁ act ≫ act) (hfaith : IsFaithfulAction act)
  (M : Monodromy A) (hM : ∀ V : C, matrixOperator act (M V) = (β_ V W).hom ≫ (β_ W V).hom)
  {𝕍 : Type v'} [AddCommGroup 𝕍] [Module k 𝕍]

include hM

omit [IsAlgClosed k] [IsFusion k C] [MonObj A] in
/-- The operator of the flatness projection is the loop projection. -/
theorem invariantOperator_traceProjection :
    invariantOperator act (traceProjection k θ M) = loopProjection k θ W := by
  let T : (𝟙_ C ⟶ A) →ₗ[k] (W ⟶ W) :=
    IsLinearMap.mk' _ (isLinearMap_invariantOperator act)
  have hTc : ∀ a : C, T (quantumTrace θ M a) = loopAround θ a W :=
    fun a => invariantOperator_quantumTrace θ act M a (hM a)
  change T (traceProjection k θ M) = loopProjection k θ W
  simp only [traceProjection, loopProjection, finsum_eq_sum_of_fintype, map_smul, map_sum, hTc]

include hθ hmul hfaith

/-- **The coordinates of a projection onto the moduli algebra.** -/
theorem exists_moduliCoordinates (π : (𝟙_ C ⟶ A) →ₗ[k] Module.End k 𝕍)
    (hsurj : Function.Surjective π) (hπ : ∀ x y, π (invariantMul x y) = π x * π y)
    (hker : ∀ x, π x = 0 ↔ invariantMul (traceProjection k θ M) x = 0) :
    ∃ ψ : (𝟙_ C ⟶ W) ≃ₗ[k] 𝕍, ∀ x v, π x (ψ v) = ψ (v ≫ invariantOperator act x) := by
  obtain ⟨hnat, -, -, hfix, n, p, q, hpq⟩ := exists_loopProjection hθ W
  let T : (𝟙_ C ⟶ A) →ₗ[k] (W ⟶ W) :=
    IsLinearMap.mk' _ (isLinearMap_invariantOperator act)
  have hT : Function.Bijective T := hfaith.bijective_invariantOperator
  have hTm : ∀ x y, T (invariantMul x y) = T y ≫ T x :=
    invariantOperator_invariantMul act hmul
  let E : (𝟙_ C ⟶ A) →ₗ[k] Module.End k (𝟙_ C ⟶ W) :=
    { toFun := fun x => Linear.rightComp k (𝟙_ C) (T x)
      map_add' := fun x y => by ext f; simp
      map_smul' := fun c x => by ext f; simp }
  have hE : ∀ x v, E x v = v ≫ T x := fun _ _ => rfl
  have hEm : ∀ x y, E (invariantMul x y) = E x * E y := fun x y =>
    LinearMap.ext fun v => by simp [hE, hTm]
  have hEsurj : Function.Surjective E := fun L => by
    obtain ⟨x, hx⟩ := hT.2 (∑ i, p i ≫ L (q i))
    refine ⟨x, LinearMap.ext fun f => ?_⟩
    choose c hc using fun i => (exists_smul_id_eq (IsTensor.unit_end (k := k) (C := C))
      (f ≫ p i)).imp fun _ h => h.symm
    have hf : f = ∑ i, c i • q i := by
      conv_lhs => rw [← hfix f, hpq, Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Category.assoc, hc i, Linear.smul_comp, Category.id_comp]
    rw [hE, hx, Preadditive.comp_sum]
    conv_rhs => rw [hf, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Category.assoc, hc i, Linear.smul_comp, Category.id_comp, map_smul]
  have hTP : T (traceProjection k θ M) = loopProjection k θ W :=
    invariantOperator_traceProjection M hM
  have hEker : ∀ x, E x = 0 ↔ π x = 0 := fun x => by
    rw [hker x, ← hT.1.eq_iff, hTm, map_zero, hTP, hnat]
    refine ⟨fun h => ?_, fun h => LinearMap.ext fun v => ?_⟩
    · rw [hpq, Preadditive.sum_comp]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hq : q i ≫ T x = 0 := LinearMap.congr_fun h (q i)
      rw [Category.assoc, hq, Limits.comp_zero]
    · rw [hE, ← hfix v, Category.assoc, h, Limits.comp_zero, LinearMap.zero_apply]
  let sec : Module.End k (𝟙_ C ⟶ W) → (𝟙_ C ⟶ A) := Function.surjInv hEsurj
  have hsec : ∀ x, π (sec (E x)) = π x := fun x => by
    have h := (hEker (sec (E x) - x)).1 (by
      rw [map_sub, Function.surjInv_eq hEsurj, sub_self])
    rwa [map_sub, sub_eq_zero] at h
  let σ : Module.End k (𝟙_ C ⟶ W) →ₙ+* Module.End k 𝕍 :=
    { toFun := fun L => π (sec L)
      map_zero' := by rw [← map_zero E, hsec, map_zero]
      map_add' := fun L L' => by
        obtain ⟨x, rfl⟩ := hEsurj L
        obtain ⟨y, rfl⟩ := hEsurj L'
        rw [← map_add E, hsec, hsec, hsec, map_add]
      map_mul' := fun L L' => by
        obtain ⟨x, rfl⟩ := hEsurj L
        obtain ⟨y, rfl⟩ := hEsurj L'
        rw [← hEm, hsec, hsec, hsec, hπ] }
  have hσ : ∀ x, σ (E x) = π x := hsec
  have hσbij : Function.Bijective σ := by
    refine ⟨(injective_iff_map_eq_zero σ).2 fun L hL => ?_, fun Y => ?_⟩
    · obtain ⟨x, rfl⟩ := hEsurj L
      exact (hEker x).2 ((hσ x).symm.trans hL)
    · obtain ⟨x, rfl⟩ := hsurj Y
      exact ⟨E x, hσ x⟩
  have hone : σ 1 = 1 := by
    obtain ⟨L, hL⟩ := hσbij.2 1
    calc σ 1 = σ 1 * σ L := by rw [hL, mul_one]
      _ = 1 := by rw [← map_mul, one_mul, hL]
  let τ : Module.End k (𝟙_ C ⟶ W) ≃ₐ[k] Module.End k 𝕍 :=
    AlgEquiv.ofBijective
      { toFun := σ
        map_one' := hone
        map_mul' := map_mul σ
        map_zero' := map_zero σ
        map_add' := map_add σ
        commutes' := fun r => by
          obtain ⟨x, hx⟩ := hEsurj 1
          have h : σ (E (r • x)) = r • σ (E x) := by rw [hσ, hσ, map_smul]
          rw [map_smul, hx, hone] at h
          simpa [Algebra.algebraMap_eq_smul_one] using h }
      hσbij
  obtain ⟨ψ, hψ⟩ := AlgEquiv.eq_linearEquivConjAlgEquiv τ
  refine ⟨ψ, fun x v => ?_⟩
  have h : π x = ψ.conjAlgEquiv k (E x) := (hσ x).symm.trans (DFunLike.congr_fun hψ (E x))
  rw [h]
  simp [LinearEquiv.conjAlgEquiv_apply, hE]
  rfl

omit hθ hmul hfaith hM [IsAlgClosed k] [IsFusion k C] [MonObj A] [BraidedCategory C]
  [RightRigidCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [Fintype (TensorCat.SimpleClass C)] in
/-- **An endomorphism that is conjugation on the module is conjugation on the moduli algebra.** -/
theorem moduliProjection_comp_endomorphism {ψ : (𝟙_ C ⟶ W) ≃ₗ[k] 𝕍}
    {π : (𝟙_ C ⟶ A) →ₗ[k] Module.End k 𝕍}
    (hψ : ∀ x v, π x (ψ v) = ψ (v ≫ invariantOperator act x)) (K : Aut W) {f : A ⟶ A}
    (hf : ∀ x : 𝟙_ C ⟶ A, invariantOperator act (x ≫ f) =
      K.inv ≫ invariantOperator act x ≫ K.hom) (x : 𝟙_ C ⟶ A) :
    π (x ≫ f) = (ψ.symm ≪≫ₗ Linear.homCongr k (Iso.refl _) (show W ≅ W from K) ≪≫ₗ ψ).conj
      (π x) := by
  refine LinearMap.ext fun u => ?_
  obtain ⟨v, rfl⟩ := ψ.surjective u
  simp only [LinearEquiv.conj_apply, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm,
    LinearEquiv.symm_apply_apply, hψ, hf]
  simp [Linear.homCongr]
  rfl

end DefectTQFT
