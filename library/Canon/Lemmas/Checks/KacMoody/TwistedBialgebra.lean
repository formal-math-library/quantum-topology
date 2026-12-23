/-
The twisted product of a tensor square, and twisted bialgebras, in Khovanov and Lauda's words.
-/
import Canon.Algebra.TwistedTensorSquare
import Mathlib.Data.Finsupp.Order
import Mathlib.RingTheory.Coalgebra.Basic

/-!
# Twisted bialgebras are coalgebras with an algebra map to the twisted square

Khovanov and Lauda twist the multiplication of the tensor square of an `ℕ[I]`-graded algebra by a
rule on homogeneous elements, and call the algebra a twisted bialgebra when it is a coalgebra whose
comultiplication is a homomorphism of algebras for this product.

## Main results

* `Checks.TwistedBialgebra.eq_mul_iff`: `TwistedBialgebra.mul` is the only bilinear product with
  their rule.
* `Checks.TwistedBialgebra.isTwistedBialgebra_iff`: for an algebra graded by `ℕ[I]` whose part of
  degree `0` is the ground ring, `IsTwistedBialgebra` asks for a graded coalgebra in Mathlib's sense
  whose comultiplication is a homomorphism of algebras to the twisted tensor square.
-/

open TensorProduct

namespace Checks.TwistedBialgebra

variable {R : Type*} [CommRing R] (q : Rˣ) {B : Type*} [Ring B] [Algebra R B]

section Product

variable {Γ : Type*} [DecidableEq Γ] [AddCommMonoid Γ] (b : Γ →+ Γ →+ ℤ) (ℬ : Γ → Submodule R B)
  [GradedAlgebra ℬ]

/-- The twisted product of the tensor square is the only bilinear map with the rule of the source on
tensors of homogeneous elements. -/
theorem eq_mul_iff (m : B ⊗[R] B →ₗ[R] B ⊗[R] B →ₗ[R] B ⊗[R] B) :
    m = TwistedBialgebra.mul q b ℬ ↔
      ∀ {μ₁ μ₂ ν₁ ν₂ : Γ} {x₁ x₂ y₁ y₂ : B}, x₁ ∈ ℬ μ₁ → x₂ ∈ ℬ μ₂ → y₁ ∈ ℬ ν₁ → y₂ ∈ ℬ ν₂ →
        m (x₁ ⊗ₜ x₂) (y₁ ⊗ₜ y₂) = ((q ^ (-b μ₂ ν₁) : Rˣ) : R) • ((x₁ * y₁) ⊗ₜ (x₂ * y₂)) := by
  refine ⟨?_, fun h => LinearMap.ext₂ fun s t => ?_⟩
  · rintro rfl _ _ _ _ _ _ _ _ _ h₂ h₁ _
    exact TwistedBialgebra.mul_tmul_of_mem q b ℬ _ _ h₂ h₁
  induction s using TwistedBialgebra.induction_of_mem ℬ with
  | h0 => simp
  | hadd s s' hs hs' => rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hs, hs']
  | hmem μ₁ μ₂ x₁ x₂ hx₁ hx₂ =>
    induction t using TwistedBialgebra.induction_of_mem ℬ with
    | h0 => simp
    | hadd t t' ht ht' => rw [map_add, map_add, ht, ht']
    | hmem ν₁ ν₂ y₁ y₂ hy₁ hy₂ =>
      rw [h hx₁ hx₂ hy₁ hy₂, TwistedBialgebra.mul_tmul_of_mem q b ℬ _ _ hx₂ hy₁]

end Product

section Connected

variable {I : Type*} [DecidableEq I] (b : (I →₀ ℕ) →+ (I →₀ ℕ) →+ ℤ)
  (ℬ : (I →₀ ℕ) → Submodule R B) [GradedAlgebra ℬ] {Δ : B →ₗ[R] B ⊗[R] B}

/-- In a graded coalgebra over `ℕ[I]` the counit vanishes in nonzero degrees. -/
theorem counit_eq_zero (hΔ : ∀ (ν : I →₀ ℕ) (x : B), x ∈ ℬ ν → Δ x ∈
      ⨆ p : {p : (I →₀ ℕ) × (I →₀ ℕ) // p.1 + p.2 = ν},
        LinearMap.range (TensorProduct.map (ℬ p.1.1).subtype (ℬ p.1.2).subtype))
    {ε : B →ₗ[R] R} (hl : ε.rTensor B ∘ₗ Δ = TensorProduct.mk R R B 1)
    (hr : ε.lTensor B ∘ₗ Δ = (TensorProduct.mk R B R).flip 1) {ν : I →₀ ℕ} (hν : ν ≠ 0) {x : B}
    (hx : x ∈ ℬ ν) : ε x = 0 := by
  have h0 : ∀ {μ μ' : I →₀ ℕ}, μ + μ' = ν → ∀ {a b : B}, a ∈ ℬ μ → b ∈ ℬ μ' →
      ε (GradedAlgebra.proj ℬ 0 a) • b = ε a • GradedAlgebra.proj ℬ ν b := by
    intro μ μ' h a b ha hb
    rw [GradedAlgebra.proj_apply, GradedAlgebra.proj_apply]
    by_cases hμ : μ = 0
    · obtain rfl : μ' = ν := by rw [← h, hμ, zero_add]
      rw [hμ] at ha
      rw [DirectSum.decompose_of_mem_same ℬ ha, DirectSum.decompose_of_mem_same ℬ hb]
    · have hμ' : μ' ≠ ν := fun h' => hμ (by simpa [h'] using h)
      rw [DirectSum.decompose_of_mem_ne ℬ ha hμ, DirectSum.decompose_of_mem_ne ℬ hb hμ', map_zero,
        zero_smul, smul_zero]
  have h1 : ∀ t ∈ ⨆ p : {p : (I →₀ ℕ) × (I →₀ ℕ) // p.1 + p.2 = ν},
        LinearMap.range (TensorProduct.map (ℬ p.1.1).subtype (ℬ p.1.2).subtype),
      TensorProduct.lid R B ((ε ∘ₗ GradedAlgebra.proj ℬ 0).rTensor B t) =
        GradedAlgebra.proj ℬ ν (TensorProduct.lid R B (ε.rTensor B t)) := by
    intro t ht
    induction ht using Submodule.iSup_induction' with
    | zero => simp
    | add s t _ _ hs ht => simp only [map_add, hs, ht]
    | mem p t ht =>
      obtain ⟨t, rfl⟩ := ht
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add s t hs ht => simp only [map_add, hs, ht]
      | tmul a b =>
        simp only [map_tmul, Submodule.subtype_apply, LinearMap.rTensor_tmul, lid_tmul, map_smul,
          LinearMap.comp_apply, h0 p.2 a.2 b.2]
  have h2 : ∀ (ε₀ : B →ₗ[R] R) (t : B ⊗[R] B), ε (TensorProduct.lid R B (ε₀.rTensor B t)) =
      ε₀ (TensorProduct.rid R B (ε.lTensor B t)) := by
    intro ε₀ t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul a b => simp [mul_comm]
  have h3 := h2 (ε ∘ₗ GradedAlgebra.proj ℬ 0) (Δ x)
  rw [h1 _ (hΔ ν x hx), ← LinearMap.comp_apply (ε.rTensor B) Δ x, hl,
    ← LinearMap.comp_apply (ε.lTensor B) Δ x, hr] at h3
  simpa [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_same ℬ hx,
    DirectSum.decompose_of_mem_ne ℬ hx hν] using h3

/-- **Twisted bialgebras as in the source.**  Let `B` be graded by `ℕ[I]` with the ground ring as
its part of degree `0`.  A comultiplication makes `B` a twisted bialgebra exactly when it is the
comultiplication of a coalgebra, respects the degrees, and is a homomorphism of algebras into the
tensor square with the twisted product. -/
theorem isTwistedBialgebra_iff (hinj : Function.Injective (algebraMap R B))
    (h0 : ∀ x ∈ ℬ 0, ∃ r, algebraMap R B r = x) :
    IsTwistedBialgebra q b ℬ Δ ↔
      (∃ c : Coalgebra R B, c.comul = Δ) ∧
      (∀ (ν : I →₀ ℕ) (x : B), x ∈ ℬ ν → Δ x ∈
        ⨆ p : {p : (I →₀ ℕ) × (I →₀ ℕ) // p.1 + p.2 = ν},
          LinearMap.range (TensorProduct.map (ℬ p.1.1).subtype (ℬ p.1.2).subtype)) ∧
      ∃ f : B →ₐ[R] TwistedBialgebra.TensorSquare q b ℬ,
        ∀ x, f x = TwistedBialgebra.TensorSquare.of q b ℬ (Δ x) := by
  constructor
  · rintro ⟨h1, h2, h3, h4, ε, -, hl, hr⟩
    let c : Coalgebra R B :=
      { comul := Δ
        counit := ε.toLinearMap
        coassoc := h1
        rTensor_counit_comp_comul := hl
        lTensor_counit_comp_comul := hr }
    exact ⟨⟨c, rfl⟩, h2,
      AlgHom.ofLinearMap ((TwistedBialgebra.TensorSquare.of q b ℬ).toLinearMap ∘ₗ Δ)
        (congrArg (TwistedBialgebra.TensorSquare.of q b ℬ) h3)
        fun x y => congrArg (TwistedBialgebra.TensorSquare.of q b ℬ) (h4 x y), fun _ => rfl⟩
  · rintro ⟨⟨c, rfl⟩, hΔ, f, hf⟩
    have h1 : c.comul 1 = 1 ⊗ₜ[R] 1 :=
      (TwistedBialgebra.TensorSquare.of q b ℬ).injective ((hf 1).symm.trans (map_one f))
    have hl := c.rTensor_counit_comp_comul
    have hr := c.lTensor_counit_comp_comul
    have hε : ∀ {ν : I →₀ ℕ} {x : B}, ν ≠ 0 → x ∈ ℬ ν → c.counit x = 0 := fun hν hx =>
      counit_eq_zero ℬ hΔ hl hr hν hx
    have hε1 : c.counit 1 = 1 := by
      have h := congrArg (TensorProduct.lid R B) (LinearMap.congr_fun hl 1)
      rw [LinearMap.comp_apply, h1] at h
      refine hinj ?_
      simpa [Algebra.algebraMap_eq_smul_one] using h
    refine ⟨c.coassoc, hΔ, h1, fun x y => (TwistedBialgebra.TensorSquare.of q b ℬ).injective ?_,
      AlgHom.ofLinearMap c.counit hε1 fun x y => ?_, fun ν x hν hx => hε hν hx, hl, hr⟩
    · rw [← hf, map_mul, hf, hf]
      rfl
    · induction x using DirectSum.Decomposition.inductionOn ℬ with
      | zero => simp
      | add x x' hx hx' => rw [add_mul, map_add, map_add, hx, hx', add_mul]
      | @homogeneous μ x =>
        by_cases hμ : μ = 0
        · obtain ⟨r, hr⟩ := h0 x (hμ ▸ x.2)
          rw [← hr, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul, map_smul,
            hε1, smul_eq_mul, smul_eq_mul, mul_one]
        · rw [hε hμ x.2, zero_mul]
          induction y using DirectSum.Decomposition.inductionOn ℬ with
          | zero => simp
          | add y y' hy hy' => rw [mul_add, map_add, hy, hy', add_zero]
          | @homogeneous ν y =>
            exact hε (fun h => hμ (add_eq_zero.1 h).1) (SetLike.mul_mem_graded x.2 y.2)

end Connected

end Checks.TwistedBialgebra
