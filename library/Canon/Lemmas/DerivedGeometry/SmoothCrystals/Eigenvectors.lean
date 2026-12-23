import Canon.Lemmas.DerivedGeometry.SmoothCrystals.StableSubmodules
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Eigenvectors of operators on modules over differential operators

A module over the differential operators of an algebra is spanned by eigenvectors of an operator
`E` if an inverse image has generators that are killed by an operator which extends `E`, and if the
larger algebra has a basis of eigenvectors.

## Main results

* `TensorProduct.closure_eigenvectors`
* `DerivedGeometry.SmoothCrystals.closure_eigenvectors`
-/

noncomputable section

universe u

open CategoryTheory TensorProduct

/-- **Eigenvectors span a module** if after a base change with a basis of eigenvectors the module
has generators of weight zero. -/
theorem TensorProduct.closure_eigenvectors {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] (b : Module.Basis ℤ R S) {E : M →+ M}
    {Θ : S ⊗[R] M →+ S ⊗[R] M} (hΘ : ∀ n y, Θ (b n ⊗ₜ y) = b n ⊗ₜ (n • y + E y))
    {G : Set (S ⊗[R] M)} (hG : Submodule.span S G = ⊤) (hG0 : ∀ x ∈ G, Θ x = 0)
    (hR : ∀ r : R, ∀ x ∈ AddSubgroup.closure {x | ∃ μ : ℤ, E x = μ • x},
      r • x ∈ AddSubgroup.closure {x | ∃ μ : ℤ, E x = μ • x}) :
    AddSubgroup.closure {x | ∃ μ : ℤ, E x = μ • x} = ⊤ := by
  set C := AddSubgroup.closure {x | ∃ μ : ℤ, E x = μ • x}
  let Φ : S ⊗[R] M ≃ₗ[R] ℤ →₀ M := equivFinsuppOfBasisLeft b
  have h1 (s : S) (y : M) (n : ℤ) : Φ (s ⊗ₜ y) n = b.repr s n • y :=
    equivFinsuppOfBasisLeft_apply_tmul_apply b s y n
  have h2 (f : ℤ →₀ M) : Φ.symm f = f.sum fun n y => b n ⊗ₜ y :=
    equivFinsuppOfBasisLeft_symm_apply b f
  have h3 (f : ℤ →₀ M) (n : ℤ) : Φ (Θ (Φ.symm f)) n = n • f n + E (f n) := by
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp [hf, hg]; abel
    | single m y =>
      rw [h2, Finsupp.sum_single_index (by simp), hΘ, h1, b.repr_self]
      obtain rfl | h := eq_or_ne m n
      · simp
      · simp [Finsupp.single_eq_of_ne h.symm]
  have h4 (x : S ⊗[R] M) (n : ℤ) : Φ x n ∈ C := by
    have hx : x ∈ Submodule.span S G := hG ▸ trivial
    induction hx using Submodule.span_induction generalizing n with
    | mem x hx =>
      refine AddSubgroup.subset_closure ⟨-n, ?_⟩
      have h5 := h3 (Φ x) n
      rw [Φ.symm_apply_apply, hG0 x hx, map_zero] at h5
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_right h5.symm
    | zero => simp
    | add x y _ _ hx hy => simpa using add_mem (hx n) (hy n)
    | smul s x _ hx =>
      rw [← Φ.symm_apply_apply x, h2, Finsupp.smul_sum, map_finsuppSum, Finsupp.sum_apply]
      refine sum_mem fun m _ => ?_
      change Φ (s • b m ⊗ₜ Φ x m) n ∈ C
      rw [smul_tmul', h1]
      exact hR _ _ (hx m)
  refine (AddSubgroup.eq_top_iff' _).2 fun y => ?_
  have h5 := h4 (b 0 ⊗ₜ y) 0
  rwa [h1, b.repr_self, Finsupp.single_eq_same, one_smul] at h5

namespace DerivedGeometry.SmoothCrystals

attribute [local instance] functionsModule

variable {k R S : Type u} [Field k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  [Algebra R S] [IsScalarTower k R S] [Algebra.Smooth k R]

omit [Algebra R S] [IsScalarTower k R S] [Algebra.Smooth k R] in
/-- An operator `θ` with `θ (b * s) = b * (n • s + θ s)` acts in this way on modules. -/
theorem smul_smul_of_forall {M : ModuleCat.{u} (differentialOperators k S)}
    {θ : differentialOperators k S} {b : S} {n : ℤ} (hb : ∀ s, θ.1 (b * s) = b * (n • s + θ.1 s))
    (x : M) : θ • b • x = b • (n • x + θ • x) := by
  have h : θ * mulOperator b = mulOperator b * ((n : differentialOperators k S) + θ) :=
    Subtype.ext (LinearMap.ext fun s => by
      refine (hb s).trans ?_
      simp)
  have h1 := mul_smul θ (mulOperator b) x
  rw [h, mul_smul, add_smul, Int.cast_smul_eq_zsmul] at h1
  exact h1.symm

/-- **Eigenvectors of an operator** span a module if an inverse image of the module has generators
that are killed by an extension of the operator. -/
theorem closure_eigenvectors {M : ModuleCat.{u} (differentialOperators k R)}
    {M' : ModuleCat.{u} (differentialOperators k S)} (e : (inverseImage k R S).obj M ≅ M')
    (b : Module.Basis ℤ R S) {θ : differentialOperators k S} {E : differentialOperators k R}
    (hθ : ∀ r, θ.1 (algebraMap R S r) = algebraMap R S (E.1 r))
    (hb : ∀ (n : ℤ) (s : S), θ.1 (b n * s) = b n * (n • s + θ.1 s))
    {g : M → M'} (hg : Submodule.span S (Set.range g) = ⊤) (hg0 : ∀ x, θ • g x = 0)
    (hE : AddSubgroup.closure {r : R | ∃ m : ℤ, ∀ r', E.1 (r * r') = r * (m • r' + E.1 r')} = ⊤) :
    AddSubgroup.closure {x : M | ∃ μ : ℤ, E • x = μ • x} = ⊤ := by
  let e₁ : (inverseImage k R S).obj M ≃ₗ[S] M' :=
    { e.toLinearEquiv with map_smul' := fun s y => e.hom.hom.map_smul (mulOperator s) y }
  let e' : M' ≃ₗ[S] S ⊗[R] M := e₁.symm.trans (inverseImageFunctions M)
  refine TensorProduct.closure_eigenvectors (E := DistribSMul.toAddMonoidHom M E) b
    (Θ := (toTensor M).comp (DistribSMul.toAddMonoidHom ((inverseImage k R S).obj M) θ))
    (G := e' '' Set.range g) (fun n y => ?_) ?_ ?_ fun r x hx => ?_
  · have h1 : θ • (mulOperator (b n) : differentialOperators k S) • inverseImageUnit S M y =
        (mulOperator (b n) : differentialOperators k S) • inverseImageUnit S M (n • y + E • y) := by
      rw [map_add, map_zsmul, ← smul_inverseImageUnit M hθ]
      exact smul_smul_of_forall (M := (inverseImage k R S).obj M) (hb n) _
    rw [mulOperator_smul_inverseImageUnit, mulOperator_smul_inverseImageUnit] at h1
    exact congrArg (toTensor M) h1
  · rw [← LinearEquiv.coe_toLinearMap, Submodule.span_image, hg, Submodule.map_top,
      LinearEquiv.range]
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    have h1 := e.inv.hom.map_smul θ (g x)
    rw [hg0, map_zero] at h1
    exact congrArg (toTensor M) h1.symm
  · have hr : r ∈ AddSubgroup.closure
        {r : R | ∃ m : ℤ, ∀ r', E.1 (r * r') = r * (m • r' + E.1 r')} := hE ▸ trivial
    induction hr using AddSubgroup.closure_induction with
    | zero => exact (zero_smul R x).symm ▸ zero_mem _
    | add r r' _ _ h h' => exact (add_smul r r' x).symm ▸ add_mem h h'
    | neg r _ h => exact (neg_smul r x).symm ▸ neg_mem h
    | mem r hr =>
      obtain ⟨m, hm⟩ := hr
      induction hx using AddSubgroup.closure_induction with
      | zero => exact (smul_zero r (A := M)).symm ▸ zero_mem _
      | add x y _ _ h h' => exact (smul_add r x y).symm ▸ add_mem h h'
      | neg x _ h => exact (smul_neg r x).symm ▸ neg_mem h
      | mem x hx =>
        obtain ⟨μ, hμ : E • x = μ • x⟩ := hx
        refine AddSubgroup.subset_closure ⟨m + μ, ?_⟩
        refine (smul_smul_of_forall hm x).trans ?_
        rw [hμ, ← add_smul, smul_comm]

end DerivedGeometry.SmoothCrystals

end
