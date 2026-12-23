import Canon.RingTheory.Almost.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Idempotents

/-!
# Almost isomorphisms of modules

Let `I` be an ideal of `A` with `I² = I`. A linear map of `A`-modules whose kernel and cokernel are
killed by `I` has, for every `ε ∈ I`, an inverse up to `ε`. So tensor products keep such maps, and
being flat, finitely generated or finitely presented up to `I` does not change along them.
-/

open TensorProduct

namespace ComplementaryLemmas.Almost

variable {A : Type*} [CommRing A] {I : Ideal A} {M N : Type*} [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module A N]

/-- A linear map with kernel and cokernel killed by the idempotent ideal `I` has, for every element
`ε` of `I`, an inverse up to `ε`. -/
theorem exists_almostInverse (hI : IsIdempotentElem I) (f : M →ₗ[A] N)
    (hker : ∀ x, f x = 0 → ∀ ε ∈ I, ε • x = 0) (hcoker : ∀ y, ∀ ε ∈ I, ∃ x, f x = ε • y)
    {ε : A} (hε : ε ∈ I) :
    ∃ g : N →ₗ[A] M, f ∘ₗ g = ε • LinearMap.id ∧ g ∘ₗ f = ε • LinearMap.id := by
  rw [← hI.eq] at hε
  induction hε using Submodule.mul_induction_on' with
  | mem_mul_mem ε hε δ hδ =>
    choose x hx using fun y => hcoker y ε hε
    have key : ∀ y z, f z = ε • y → δ • x y = δ • z := fun y z hz => by
      rw [← sub_eq_zero, ← smul_sub]
      exact hker _ (by rw [map_sub, hx, hz, sub_self]) δ hδ
    refine ⟨{ toFun := fun y => δ • x y, map_add' := fun y z => ?_, map_smul' := fun c y => ?_ },
      ?_, ?_⟩
    · rw [key (y + z) (x y + x z) (by rw [map_add, hx, hx, smul_add]), smul_add]
    · rw [key (c • y) (c • x y) (by rw [map_smul, hx, smul_comm]), smul_comm, RingHom.id_apply]
    · ext y
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, map_smul, hx,
        LinearMap.smul_apply, LinearMap.id_apply]
      rw [smul_smul, mul_comm]
    · ext y
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
        LinearMap.id_apply]
      rw [key (f y) (ε • y) (map_smul f ε y), smul_smul, mul_comm]
  | add x hx y hy hx' hy' =>
    obtain ⟨g, h1, h2⟩ := hx'
    obtain ⟨g', h1', h2'⟩ := hy'
    exact ⟨g + g', by rw [LinearMap.comp_add, h1, h1', add_smul],
      by rw [LinearMap.add_comp, h2, h2', add_smul]⟩

/-- Tensoring keeps linear maps with kernel and cokernel killed by `I`. -/
theorem almostIso_map (hI : IsIdempotentElem I) {M' N' : Type*} [AddCommGroup M'] [Module A M']
    [AddCommGroup N'] [Module A N'] (f : M →ₗ[A] N) (f' : M' →ₗ[A] N')
    (hker : ∀ x, f x = 0 → ∀ ε ∈ I, ε • x = 0) (hcoker : ∀ y, ∀ ε ∈ I, ∃ x, f x = ε • y)
    (hker' : ∀ x, f' x = 0 → ∀ ε ∈ I, ε • x = 0) (hcoker' : ∀ y, ∀ ε ∈ I, ∃ x, f' x = ε • y) :
    (∀ x, TensorProduct.map f f' x = 0 → ∀ ε ∈ I, ε • x = 0) ∧
      ∀ y, ∀ ε ∈ I, ∃ x, TensorProduct.map f f' x = ε • y := by
  have H : ∀ ε ∈ I, ∃ g : N ⊗[A] N' →ₗ[A] M ⊗[A] M',
      TensorProduct.map f f' ∘ₗ g = ε • LinearMap.id ∧
        g ∘ₗ TensorProduct.map f f' = ε • LinearMap.id := fun ε hε => by
    rw [← hI.eq] at hε
    induction hε using Submodule.mul_induction_on' with
    | mem_mul_mem ε hε δ hδ =>
      obtain ⟨g, h1, h2⟩ := exists_almostInverse hI f hker hcoker hε
      obtain ⟨g', h1', h2'⟩ := exists_almostInverse hI f' hker' hcoker' hδ
      exact ⟨TensorProduct.map g g', by
        rw [← TensorProduct.map_comp, h1, h1', TensorProduct.map_smul_left,
          TensorProduct.map_smul_right, TensorProduct.map_id, smul_smul],
        by
        rw [← TensorProduct.map_comp, h2, h2', TensorProduct.map_smul_left,
          TensorProduct.map_smul_right, TensorProduct.map_id, smul_smul]⟩
    | add x hx y hy hx' hy' =>
      obtain ⟨g, h1, h2⟩ := hx'
      obtain ⟨g', h1', h2'⟩ := hy'
      exact ⟨g + g', by rw [LinearMap.comp_add, h1, h1', add_smul],
        by rw [LinearMap.add_comp, h2, h2', add_smul]⟩
  refine ⟨fun x hx ε hε => ?_, fun y ε hε => ?_⟩
  · obtain ⟨g, -, h⟩ := H ε hε
    rw [← LinearMap.id_apply (R := A) x, ← LinearMap.smul_apply, ← h, LinearMap.comp_apply, hx,
      map_zero]
  · obtain ⟨g, h, -⟩ := H ε hε
    exact ⟨g y, LinearMap.congr_fun h y⟩

end ComplementaryLemmas.Almost
