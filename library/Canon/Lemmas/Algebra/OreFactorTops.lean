/-
Ore factors from distinct top exponents in a twisted polynomial algebra.
-/
import Canon.Lemmas.Algebra.DomainEnvelope
import Mathlib.RingTheory.TensorProduct.Free

/-!
# Ore factors from top exponents

A finitely generated algebra over `R` with a spanning family that is sent, by a semilinear ring
homomorphism into an algebra over `K` with a twisted basis on a lattice, to elements with
pairwise distinct top exponents is free and is an Ore factor over `K`.

## Main statements

* `Algebra.linearIndependent_of_repr_top`: elements with distinct top exponents are independent.
* `Algebra.IsOreFactor.of_repr_top`.
-/

open scoped TensorProduct

universe u v

namespace Algebra

/-- Elements with pairwise distinct top exponents in a basis are linearly independent. -/
theorem linearIndependent_of_repr_top {K P Λ ι : Type*} [Field K] [AddCommGroup P] [Module K P]
    [PartialOrder Λ] (e : Module.Basis Λ K P) {p : ι → P} {x : ι → Λ}
    (hx : Function.Injective x) (hne : ∀ i, e.repr (p i) (x i) ≠ 0)
    (hle : ∀ i y, e.repr (p i) y ≠ 0 → y ≤ x i) : LinearIndependent K p := by
  classical
  refine linearIndependent_iff'.2 fun s g hg i hi => by_contra fun h0 => ?_
  obtain ⟨m, hm, hmax⟩ := (s.filter fun j => g j ≠ 0).exists_maximalFor x
    ⟨i, Finset.mem_filter.2 ⟨hi, h0⟩⟩
  obtain ⟨hms, hgm⟩ := Finset.mem_filter.1 hm
  have h := DFunLike.congr_fun (congrArg e.repr hg) (x m)
  rw [map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single m] at h
  · rw [map_smul, Finsupp.smul_apply, smul_eq_mul, map_zero, Finsupp.zero_apply] at h
    exact mul_ne_zero hgm (hne m) h
  · intro j hj hjm
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    by_contra h'
    have hxj := hle j _ (right_ne_zero_of_mul h')
    exact hjm (hx (le_antisymm
      (hmax (Finset.mem_filter.2 ⟨hj, left_ne_zero_of_mul h'⟩) hxj) hxj))
  · exact fun h' => absurd hms h'

/-- **An Ore factor from top exponents.** -/
theorem IsOreFactor.of_repr_top {R K : Type u} [CommRing R] [Field K] [Algebra R K]
    (hRK : Function.Injective (algebraMap R K)) {A : Type v} [Ring A] [Algebra R A]
    (hA : FiniteType R A) {P : Type u} [Ring P] [Algebra K P] {Λ : Type} [AddCommGroup Λ]
    [UniqueSums Λ] [PartialOrder Λ] (e : Module.Basis Λ K P) (c : Λ → Λ → K)
    (hc : ∀ u v, e u * e v = c u v • e (u + v)) (hc0 : ∀ u v, c u v ≠ 0)
    {n : Type*} [Fintype n] (f : Λ →+ n → ℤ) (hf : Function.Injective f) (Ψ : A →+* P)
    (hΨ : ∀ (r : R) a, Ψ (r • a) = algebraMap R K r • Ψ a) {ι : Type*} (b : ι → A)
    (hspan : Submodule.span R (Set.range b) = ⊤) (x : ι → Λ) (hx : Function.Injective x)
    (hne : ∀ i, e.repr (Ψ (b i)) (x i) ≠ 0)
    (hle : ∀ i y, e.repr (Ψ (b i)) y ≠ 0 → y ≤ x i) : IsOreFactor R K A := by
  classical
  let _ : Algebra R P := ((algebraMap K P).comp (algebraMap R K)).toAlgebra' fun r p =>
    Algebra.commutes (algebraMap R K r) p
  have : IsScalarTower R K P := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let Φ : A →ₐ[R] P :=
    { Ψ with
      commutes' := fun r => by
        change Ψ (algebraMap R A r) = algebraMap K P (algebraMap R K r)
        rw [Algebra.algebraMap_eq_smul_one, hΨ, map_one, ← Algebra.algebraMap_eq_smul_one] }
  have hind : LinearIndependent K fun i => Φ (b i) := linearIndependent_of_repr_top e hx hne hle
  have hindR : LinearIndependent R b := by
    refine linearIndependent_iff'.2 fun s g hg i hi => hRK ?_
    rw [map_zero]
    refine linearIndependent_iff'.1 hind s (fun j => algebraMap R K (g j)) ?_ i hi
    rw [← map_zero Φ, ← hg, map_sum]
    exact Finset.sum_congr rfl fun j _ => (hΨ (g j) (b j)).symm
  let bA : Module.Basis ι R A := Module.Basis.mk hindR hspan.ge
  have hbA : ∀ i, bA i = b i := fun i => Module.Basis.mk_apply hindR hspan.ge i
  have := Module.Free.of_basis bA
  let F : K ⊗[R] A →ₐ[K] P := Algebra.TensorProduct.lift (Algebra.ofId K P) Φ
    fun k a => Algebra.commutes k (Φ a)
  have hF : Function.Injective F := by
    let bK := Algebra.TensorProduct.basis K bA
    have hb : (fun i => F (bK i)) = fun i => Φ (b i) := funext fun i => by
      simp only [bK, Algebra.TensorProduct.basis_apply, hbA]
      exact (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans (by simp)
    refine (injective_iff_map_eq_zero F).2 fun z hz => ?_
    have h1 : Finsupp.linearCombination K (fun i => Φ (b i)) (bK.repr z) = 0 := by
      rw [← hb, ← hz]
      conv_rhs => rw [← bK.linearCombination_repr z]
      exact (Finsupp.apply_linearCombination K F.toLinearMap bK (bK.repr z)).symm
    refine bK.repr.map_eq_zero_iff.1 (linearIndependent_iff.1 hind _ h1)
  exact
    { flat := inferInstance
      finiteType := hA
      envelope := HasDomainEnvelope.of_twistedBasis e c hc hc0
        (HasWeightedGrowth.of_twistedBasis e c hc f hf) F hF }

end Algebra
