import Canon.Lemmas.ComplementaryLemmas.KoszulDuality.DualQuasiIso
import Canon.Lemmas.ComplementaryLemmas.KoszulDuality.RestrictQuasiIso

/-!
# Homotopies and exact sequences under Koszul duality

The restriction of DG modules to a point and Koszul duality are tensor products with free modules.
So they take homotopic maps to homotopic maps and short exact sequences to short exact sequences.
-/

universe u v w w' w''

open TensorProduct AlgebraicGeometry.QuasiSmooth

namespace ComplementaryLemmas.KoszulDuality

section Restrict

variable {k : Type u} [CommRing k] {σ τ : Type v} [Fintype σ] [Fintype τ]
  {f : τ → MvPolynomial σ k} (P : RelativePointRestriction f) {M : Type w} [AddCommGroup M]
  [Module k M] [Module (MvPolynomial σ k) M] [IsScalarTower k (MvPolynomial σ k) M]
  {A : KoszulModule (Fintype.linearCombination (MvPolynomial σ k) f) M} {M' : Type w'}
  [AddCommGroup M'] [Module k M'] [Module (MvPolynomial σ k) M']
  [IsScalarTower k (MvPolynomial σ k) M']
  {A' : KoszulModule (Fintype.linearCombination (MvPolynomial σ k) f) M'}

/-- The homotopy that a homotopy `h` of DG modules gives on the restrictions to a point. -/
noncomputable def restrictHomotopy (h : M →ₗ[MvPolynomial σ k] M') :
    ExteriorAlgebra k (σ → k) ⊗[k] M →ₗ[k] ExteriorAlgebra k (σ → k) ⊗[k] M' :=
  TensorProduct.map CliffordAlgebra.involute.toLinearMap (h.restrictScalars k)

variable {h : M →ₗ[MvPolynomial σ k] M'}

omit [Fintype σ] in
/-- The homotopy on a pure tensor. -/
theorem restrictHomotopy_tmul (s : ExteriorAlgebra k (σ → k)) (m : M) :
    restrictHomotopy h (s ⊗ₜ m) = CliffordAlgebra.involute s ⊗ₜ h m :=
  rfl

/-- The homotopy on the restrictions has degree `-1`. -/
theorem restrictHomotopy_grade (hh : ∀ n, (A.grade n).map h ≤ A'.grade (n - 1)) (n : ℤ) :
    ((A.restrict P).grade n).map (restrictHomotopy h) ≤ (A'.restrict P).grade (n - 1) := by
  rw [Submodule.map_le_iff_le_comap, KoszulModule.restrict, Submodule.span_le]
  rintro _ ⟨p, s, m, hs, hm, rfl⟩
  refine Submodule.subset_span ⟨p, _, _, involute_mem hs, ?_, rfl⟩
  rw [sub_right_comm]
  exact hh _ (Submodule.mem_map_of_mem hm)

/-- The homotopy on the restrictions anticommutes with the action. -/
theorem restrictHomotopy_act
    (hh : ∀ w, A'.act (ExteriorAlgebra.ι _ w) ∘ₗ h = -(h ∘ₗ A.act (ExteriorAlgebra.ι _ w)))
    (w : τ → k) : (A'.restrict P).act (ExteriorAlgebra.ι _ w) ∘ₗ restrictHomotopy h =
      -(restrictHomotopy h ∘ₗ (A.restrict P).act (ExteriorAlgebra.ι _ w)) := by
  refine TensorProduct.ext' fun s m => ?_
  have h₁ (v : τ → MvPolynomial σ k) : A'.act (ExteriorAlgebra.ι _ v) (h m) =
    -h (A.act (ExteriorAlgebra.ι _ v) m) := LinearMap.congr_fun (hh v) m
  simp only [KoszulModule.restrict, ExteriorAlgebra.lift_ι_apply, LinearMap.comp_apply,
    LinearMap.neg_apply, restrictHomotopy_tmul, KoszulModule.restrictAct_tmul, map_sub, map_sum,
    map_smul, h₁, contractLeft_involute, CliffordAlgebra.involute_involute, tmul_neg, neg_tmul,
    Finset.sum_neg_distrib]
  abel

/-- **Restriction to a point respects homotopies.** -/
theorem restrictMap_sub_restrictMap {φ ψ : A.Hom A'}
    (hh : φ.toLinearMap - ψ.toLinearMap = A'.d ∘ₗ h + h ∘ₗ A.d) :
    (KoszulModule.restrictMap P φ).toLinearMap - (KoszulModule.restrictMap P ψ).toLinearMap =
      (A'.restrict P).d ∘ₗ restrictHomotopy h + restrictHomotopy h ∘ₗ (A.restrict P).d := by
  refine TensorProduct.ext' fun s m => ?_
  have h₁ : φ.toLinearMap m - ψ.toLinearMap m = A'.d (h m) + h (A.d m) := LinearMap.congr_fun hh m
  have h₂ (i : σ) : CliffordAlgebra.involute (ExteriorAlgebra.ι k (Pi.basisFun k σ i) * s) =
      -(ExteriorAlgebra.ι k (Pi.basisFun k σ i) * CliffordAlgebra.involute s) := by
    rw [map_mul, ExteriorAlgebra.ι, CliffordAlgebra.involute_ι, neg_mul]
  simp only [KoszulModule.restrict, LinearMap.comp_apply, LinearMap.add_apply,
    restrictHomotopy_tmul, KoszulModule.restrictD_tmul, map_add, map_sum, map_smul, h₂,
    CliffordAlgebra.involute_involute, neg_tmul, Finset.sum_neg_distrib]
  have h₃ (φ : A.Hom A') : (KoszulModule.restrictMap P φ).toLinearMap (s ⊗ₜ m) =
    s ⊗ₜ φ.toLinearMap m := rfl
  rw [LinearMap.sub_apply, h₃, h₃, ← tmul_sub, h₁, tmul_add]
  abel

variable {M'' : Type w''} [AddCommGroup M''] [Module k M''] [Module (MvPolynomial σ k) M'']
  [IsScalarTower k (MvPolynomial σ k) M'']
  {A'' : KoszulModule (Fintype.linearCombination (MvPolynomial σ k) f) M''}

/-- **Restriction to a point is exact.** -/
theorem exact_restrictMap {φ : A.Hom A'} {ψ : A'.Hom A''}
    (h : Function.Exact φ.toLinearMap ψ.toLinearMap) : Function.Exact
      (KoszulModule.restrictMap P φ).toLinearMap (KoszulModule.restrictMap P ψ).toLinearMap :=
  have := free_exteriorAlgebra k σ
  Module.Flat.lTensor_exact (f := φ.toLinearMap.restrictScalars k)
    (g := ψ.toLinearMap.restrictScalars k) _ h

/-- Restriction to a point respects injective maps. -/
theorem injective_restrictMap {φ : A.Hom A'} (h : Function.Injective φ.toLinearMap) :
    Function.Injective (KoszulModule.restrictMap P φ).toLinearMap :=
  have := free_exteriorAlgebra k σ
  Module.Flat.lTensor_preserves_injective_linearMap (φ.toLinearMap.restrictScalars k) h

/-- Restriction to a point respects surjective maps. -/
theorem surjective_restrictMap {φ : A.Hom A'} (h : Function.Surjective φ.toLinearMap) :
    Function.Surjective (KoszulModule.restrictMap P φ).toLinearMap :=
  LinearMap.lTensor_surjective (g := φ.toLinearMap.restrictScalars k) _ h

end Restrict

section Dual

variable {R : Type u} {W : Type v} [CommRing R] [AddCommGroup W] [Module R W] {κ : Type*}
  [Fintype κ] (b : Module.Basis κ R W) {M : Type w} [AddCommGroup M] [Module R M]
  {A : ExteriorAlgebra.DGModule R W M} {M' : Type w'} [AddCommGroup M'] [Module R M']
  {A' : ExteriorAlgebra.DGModule R W M'}

/-- The homotopy that a homotopy `h` of DG modules gives on the Koszul duals. -/
noncomputable def dualHomotopy (W : Type v) [AddCommGroup W] [Module R W] (h : M →ₗ[R] M') :
    SymmetricAlgebra R (Module.Dual R W) ⊗[R] M →ₗ[SymmetricAlgebra R (Module.Dual R W)]
      SymmetricAlgebra R (Module.Dual R W) ⊗[R] M' :=
  AlgebraTensorModule.map LinearMap.id h

variable {h : M →ₗ[R] M'}

/-- The homotopy on the Koszul duals has degree `-1`. -/
theorem dualHomotopy_grade (hh : ∀ n, (A.grade n).map h ≤ A'.grade (n - 1)) (n : ℤ) :
    ((A.koszulDual b).grade n).map ((dualHomotopy W h).restrictScalars R) ≤
      (A'.koszulDual b).grade (n - 1) := by
  rw [Submodule.map_le_iff_le_comap, ExteriorAlgebra.DGModule.koszulDual, Submodule.span_le]
  rintro _ ⟨p, s, m, hs, hm, rfl⟩
  refine Submodule.subset_span ⟨p, _, _, hs, ?_, rfl⟩
  rw [sub_right_comm]
  exact hh _ (Submodule.mem_map_of_mem hm)

/-- **Koszul duality respects homotopies.** -/
theorem koszulDualMap_sub_koszulDualMap {φ ψ : A.Hom A'}
    (h₁ : ∀ w, A'.act (ExteriorAlgebra.ι _ w) ∘ₗ h = -(h ∘ₗ A.act (ExteriorAlgebra.ι _ w)))
    (h₂ : φ.toLinearMap - ψ.toLinearMap = A'.d ∘ₗ h + h ∘ₗ A.d) :
    (ExteriorAlgebra.DGModule.koszulDualMap b φ).toLinearMap -
      (ExteriorAlgebra.DGModule.koszulDualMap b ψ).toLinearMap =
      (A'.koszulDual b).d ∘ₗ dualHomotopy W h + dualHomotopy W h ∘ₗ (A.koszulDual b).d := by
  refine AlgebraTensorModule.ext fun s m => ?_
  have h₃ (w : W) : A'.act (ExteriorAlgebra.ι _ w) (h m) = -h (A.act (ExteriorAlgebra.ι _ w) m) :=
    LinearMap.congr_fun (h₁ w) m
  have h₄ : φ.toLinearMap m - ψ.toLinearMap m = A'.d (h m) + h (A.d m) := LinearMap.congr_fun h₂ m
  simp only [ExteriorAlgebra.DGModule.koszulDual, ExteriorAlgebra.DGModule.koszulDualMap,
    dualHomotopy, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply,
    LinearMap.sum_apply, AlgebraTensorModule.map_tmul, LinearMap.id_apply, LinearMap.mul_apply',
    map_add, map_sum, h₃, tmul_neg, Finset.sum_neg_distrib]
  rw [← tmul_sub, h₄, tmul_add]
  abel

variable {M'' : Type w''} [AddCommGroup M''] [Module R M''] {A'' : ExteriorAlgebra.DGModule R W M''}

/-- **Koszul duality is exact.** -/
theorem exact_koszulDualMap {φ : A.Hom A'} {ψ : A'.Hom A''}
    (h : Function.Exact φ.toLinearMap ψ.toLinearMap) :
    Function.Exact (ExteriorAlgebra.DGModule.koszulDualMap b φ).toLinearMap
      (ExteriorAlgebra.DGModule.koszulDualMap b ψ).toLinearMap := by
  classical
  have : Module.Free R (Module.Dual R W) := .of_basis b.dualBasis
  exact Module.Flat.lTensor_exact _ h

/-- Koszul duality respects injective maps. -/
theorem injective_koszulDualMap {φ : A.Hom A'} (h : Function.Injective φ.toLinearMap) :
    Function.Injective (ExteriorAlgebra.DGModule.koszulDualMap b φ).toLinearMap := by
  classical
  have : Module.Free R (Module.Dual R W) := .of_basis b.dualBasis
  exact Module.Flat.lTensor_preserves_injective_linearMap _ h

/-- Koszul duality respects surjective maps. -/
theorem surjective_koszulDualMap {φ : A.Hom A'} (h : Function.Surjective φ.toLinearMap) :
    Function.Surjective (ExteriorAlgebra.DGModule.koszulDualMap b φ).toLinearMap :=
  LinearMap.lTensor_surjective _ h

end Dual

end ComplementaryLemmas.KoszulDuality
