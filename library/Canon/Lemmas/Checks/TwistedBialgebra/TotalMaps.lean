/-
Isomorphisms of twisted bialgebras by their total structure maps.
-/
import Canon.Algebra.TwistedBialgebraIso

/-!
# Isomorphisms of twisted bialgebras

The source sums the products `K m ⊗ K n → K (m + n)` and the coproducts `K (m + n) → K m ⊗ K n` over
all degrees, and asks for an isomorphism of the sum `⨁ n, K n` with these two maps onto a twisted
bialgebra: khovanov-qi-approach-categorification-some, p. 56.  This is the definition of the
library, which reads the structure maps degree by degree.

## Main definitions

* `Checks.TwistedBialgebra.totalMul`, `Checks.TwistedBialgebra.totalComul`: the sums over all
  degrees.

## Main result

* `Checks.TwistedBialgebra.isTwistedBialgebraIso_iff`
-/

open scoped TensorProduct DirectSum

noncomputable section

namespace Checks.TwistedBialgebra

variable {R : Type*} [CommRing R] {Γ : Type*} [DecidableEq Γ] [AddCommMonoid Γ] {K : Γ → Type*}
  [∀ n, AddCommGroup (K n)] [∀ n, Module R (K n)]

/-- The multiplication of `⨁ n, K n`, the sum of the products in all degrees. -/
def totalMul (mul : ∀ m n, K m →ₗ[R] K n →ₗ[R] K (m + n)) :
    (⨁ n, K n) →ₗ[R] (⨁ n, K n) →ₗ[R] ⨁ n, K n :=
  DirectSum.toModule R Γ _ fun m => LinearMap.flip <| DirectSum.toModule R Γ _ fun n =>
    ((mul m n).compr₂ (DirectSum.lof R Γ K (m + n))).flip

/-- On elements of the degrees `m` and `n` the total multiplication is the product of
these degrees. -/
theorem totalMul_lof (mul : ∀ m n, K m →ₗ[R] K n →ₗ[R] K (m + n)) {m n : Γ} (x : K m) (y : K n) :
    totalMul mul (DirectSum.lof R Γ K m x) (DirectSum.lof R Γ K n y) =
      DirectSum.lof R Γ K (m + n) (mul m n x y) := by
  simp [totalMul]

variable [Finset.HasAntidiagonal Γ]

/-- The comultiplication of `⨁ n, K n`, the sum of the coproducts in all degrees. -/
def totalComul (comul : ∀ m n, K (m + n) →ₗ[R] K m ⊗[R] K n) :
    (⨁ n, K n) →ₗ[R] (⨁ n, K n) ⊗[R] (⨁ n, K n) :=
  DirectSum.toModule R Γ _ fun k => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
    TensorProduct.map (DirectSum.lof R Γ K p.1) (DirectSum.lof R Γ K p.2) ∘ₗ comul p.1 p.2 ∘ₗ
      DirectSum.component R Γ K (p.1 + p.2) ∘ₗ DirectSum.lof R Γ K k

/-- On elements of degree `k` the total comultiplication is the sum of the coproducts over all pairs
of degrees with the sum `k`. -/
theorem totalComul_lof (comul : ∀ m n, K (m + n) →ₗ[R] K m ⊗[R] K n) {k : Γ} (x : K k) :
    totalComul comul (DirectSum.lof R Γ K k x) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, TensorProduct.map (DirectSum.lof R Γ K p.1)
        (DirectSum.lof R Γ K p.2) (comul p.1 p.2
          (DirectSum.component R Γ K (p.1 + p.2) (DirectSum.lof R Γ K k x))) := by
  rw [totalComul, DirectSum.toModule_lof, LinearMap.sum_apply]
  rfl

omit [AddCommMonoid Γ] [Finset.HasAntidiagonal Γ] in
/-- The component of degree `m` of an element of another degree is zero. -/
theorem component_comp_lof {m n : Γ} (h : n ≠ m) :
    DirectSum.component R Γ K m ∘ₗ DirectSum.lof R Γ K n = 0 :=
  LinearMap.ext fun x => by
    rw [LinearMap.comp_apply, DirectSum.component.of, dif_neg h, LinearMap.zero_apply]

omit [AddCommMonoid Γ] [Finset.HasAntidiagonal Γ] in
/-- The component of degree `m` of an element of degree `m` is that element. -/
theorem component_comp_lof_self (m : Γ) :
    DirectSum.component R Γ K m ∘ₗ DirectSum.lof R Γ K m = LinearMap.id :=
  LinearMap.ext fun x => DirectSum.component.lof_self R m x

/-- The component of bidegree `(m, n)` of the total comultiplication is the coproduct of
these degrees. -/
theorem component_totalComul (comul : ∀ m n, K (m + n) →ₗ[R] K m ⊗[R] K n) (m n : Γ) :
    TensorProduct.map (DirectSum.component R Γ K m) (DirectSum.component R Γ K n) ∘ₗ
      totalComul comul = comul m n ∘ₗ DirectSum.component R Γ K (m + n) := by
  refine DirectSum.linearMap_ext R fun k => LinearMap.ext fun x => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, totalComul_lof, map_sum,
    Finset.sum_eq_single (m, n)]
  · rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, component_comp_lof_self,
      component_comp_lof_self, TensorProduct.map_id]
    rfl
  · rintro ⟨i, j⟩ - hij
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
    by_cases hi : i = m
    · rw [component_comp_lof (m := n) fun hj => hij (Prod.ext hi hj), TensorProduct.map_zero_right,
        LinearMap.zero_apply]
    · rw [component_comp_lof hi, TensorProduct.map_zero_left, LinearMap.zero_apply]
  · intro h
    rw [DirectSum.component.of,
      dif_neg fun e => h (Finset.HasAntidiagonal.mem_antidiagonal.2 e.symm), map_zero, map_zero,
      map_zero]

omit [Finset.HasAntidiagonal Γ] in
/-- The projection of the algebra to its part of degree `m` corresponds to that of the
direct sum. -/
theorem map_lof_component {B : Type*} [Ring B] [Algebra R B] {ℬ : Γ → Submodule R B}
    [GradedAlgebra ℬ] {Φ : (⨁ n, K n) ≃ₗ[R] B} (h : ∀ n x, Φ (DirectSum.lof R Γ K n x) ∈ ℬ n)
    (m : Γ) : Φ.toLinearMap ∘ₗ DirectSum.lof R Γ K m ∘ₗ DirectSum.component R Γ K m ∘ₗ
      Φ.symm.toLinearMap = GradedAlgebra.proj ℬ m := by
  suffices e : Φ.toLinearMap ∘ₗ DirectSum.lof R Γ K m ∘ₗ DirectSum.component R Γ K m =
      GradedAlgebra.proj ℬ m ∘ₗ Φ.toLinearMap from
    LinearMap.ext fun y => (LinearMap.congr_fun e (Φ.symm y)).trans (by simp)
  refine DirectSum.linearMap_ext R fun n => LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, GradedAlgebra.proj_apply]
  rcases eq_or_ne n m with rfl | hn
  · rw [DirectSum.decompose_of_mem_same ℬ (h n x), DirectSum.component.lof_self]
  · rw [DirectSum.decompose_of_mem_ne ℬ (h n x) hn, DirectSum.component.of, dif_neg hn, map_zero,
      map_zero]

/-- **Isomorphisms of twisted bialgebras, as in the source**: isomorphisms of the graded modules
that carry the total multiplication and comultiplication to those of the target. -/
theorem isTwistedBialgebraIso_iff {q : Rˣ} {b : Γ →+ Γ →+ ℤ} {B : Type*} [Ring B] [Algebra R B]
    {ℬ : Γ → Submodule R B} [GradedAlgebra ℬ] {Δ : B →ₗ[R] B ⊗[R] B} {one : K 0}
    {mul : ∀ m n, K m →ₗ[R] K n →ₗ[R] K (m + n)} {comul : ∀ m n, K (m + n) →ₗ[R] K m ⊗[R] K n}
    {Φ : (⨁ n, K n) ≃ₗ[R] B} :
    IsTwistedBialgebraIso q b ℬ Δ one mul comul Φ ↔ IsTwistedBialgebra q b ℬ Δ ∧
      (∀ n x, Φ (DirectSum.lof R Γ K n x) ∈ ℬ n) ∧ Φ (DirectSum.lof R Γ K 0 one) = 1 ∧
      (∀ x y, Φ (totalMul mul x y) = Φ x * Φ y) ∧
      ∀ x, Δ (Φ x) = TensorProduct.congr Φ Φ (totalComul comul x) := by
  constructor
  · refine fun h => ⟨h.isTwistedBialgebra, h.map_mem, h.map_one, fun x y => ?_, fun x => ?_⟩
    · have e : (totalMul mul).compr₂ Φ.toLinearMap =
          (LinearMap.mul R B).compl₁₂ Φ.toLinearMap Φ.toLinearMap := by
        refine DirectSum.linearMap_ext R fun m => LinearMap.ext fun x =>
          DirectSum.linearMap_ext R fun n => LinearMap.ext fun y => ?_
        exact (congrArg Φ (totalMul_lof mul x y)).trans (h.map_mul m n x y)
      exact LinearMap.congr_fun₂ e x y
    · suffices e : Δ ∘ₗ Φ.toLinearMap =
          (TensorProduct.congr Φ Φ).toLinearMap ∘ₗ totalComul comul from LinearMap.congr_fun e x
      refine DirectSum.linearMap_ext R fun k => LinearMap.ext fun x => ?_
      have hp : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal k,
          TensorProduct.congr Φ Φ (TensorProduct.map (DirectSum.lof R Γ K p.1)
            (DirectSum.lof R Γ K p.2) (comul p.1 p.2
              (DirectSum.component R Γ K (p.1 + p.2) (DirectSum.lof R Γ K k x)))) =
          TensorProduct.map (GradedAlgebra.proj ℬ p.1) (GradedAlgebra.proj ℬ p.2)
            (Δ (Φ (DirectSum.lof R Γ K k x))) := fun p hp => by
        obtain rfl := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
        rw [DirectSum.component.lof_self, ← h.map_comul, ← map_lof_component h.map_mem p.1,
          ← map_lof_component h.map_mem p.2, TensorProduct.map_comp Φ.toLinearMap,
          TensorProduct.map_comp (DirectSum.lof R Γ K p.1)]
        rfl
      have hs : (⨆ i : {i : Γ × Γ // i.1 + i.2 = k},
          LinearMap.range (TensorProduct.map (ℬ i.1.1).subtype (ℬ i.1.2).subtype)) ≤
          LinearMap.eqLocus (∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
            TensorProduct.map (GradedAlgebra.proj ℬ p.1) (GradedAlgebra.proj ℬ p.2))
            LinearMap.id := by
        refine iSup_le fun ⟨⟨μ, ν⟩, hμν⟩ => ?_
        rintro _ ⟨w, rfl⟩
        refine LinearMap.congr_fun (?_ : _ ∘ₗ TensorProduct.map _ _ = TensorProduct.map _ _) w
        refine TensorProduct.ext' fun y z => ?_
        rw [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.sum_apply,
          Finset.sum_eq_single (μ, ν)]
        · simp [DirectSum.decompose_coe]
        · rintro ⟨i, j⟩ - hij
          rw [TensorProduct.map_tmul]
          by_cases hi : μ = i
          · have hj : ν ≠ j := fun e => hij (by rw [hi, e])
            exact (congrArg _ (DirectSum.decompose_of_mem_ne ℬ z.2 hj)).trans
              (TensorProduct.tmul_zero ..)
          · exact (congrArg (· ⊗ₜ[R] _) (DirectSum.decompose_of_mem_ne ℬ y.2 hi)).trans
              (TensorProduct.zero_tmul ..)
        · exact fun h => absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 hμν) h
      have h1 := hs (h.isTwistedBialgebra.comul_mem k _ (h.map_mem k x))
      refine h1.symm.trans ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, totalComul_lof, map_sum,
        LinearMap.sum_apply]
      exact (Finset.sum_congr rfl hp).symm
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2, h3, fun m n x y => ?_, fun m n x => ?_⟩
    · rw [← totalMul_lof, h4]
    · rw [h5, TensorProduct.map_comp, LinearMap.comp_apply]
      refine (congrArg _ ((TensorProduct.congr Φ Φ).symm_apply_apply _)).trans ?_
      rw [← LinearMap.comp_apply, component_totalComul, LinearMap.comp_apply,
        DirectSum.component.lof_self]

end Checks.TwistedBialgebra

end
