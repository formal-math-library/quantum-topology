import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Spectrum.Prime.Module
import Mathlib.RingTheory.Support

/-!
# The locus of non-vanishing sections in a family

For a map `d : C⁰ → C¹` of modules, `C⁰` finite and `C¹` finite projective, the set of primes at
which the fibre of `d` is injective is open. Applied to a perfect complex computing the cohomology
of a family of line bundles on a proper variety this says that the locus with a non-zero section is
closed, hence (applied to the family and its inverse) that the locus where the family is trivial is
closed, which is the seesaw theorem on points; so `K(L)` is closed.

## Main results

* `Ideal.ResidueField.exists_smul_eq_one_tmul`: clearing denominators in a fibre.
* `LinearMap.isOpen_setOf_injective_baseChange_residueField`: openness.
-/

open TensorProduct

universe u v w

variable {R : Type u} [CommRing R]

/-- Every element of the fibre of a module at `p` is, up to an element outside `p`, the image of an
element of the module. -/
theorem Ideal.ResidueField.exists_smul_eq_one_tmul {M : Type v} [AddCommGroup M] [Module R M]
    (p : Ideal R) [p.IsPrime] (y : p.ResidueField ⊗[R] M) :
    ∃ (s : R) (x : M), s ∉ p ∧ s • y = 1 ⊗ₜ x := by
  induction y using TensorProduct.induction_on with
  | zero => exact ⟨1, 0, p.primeCompl.one_mem, by simp⟩
  | tmul a x =>
    obtain ⟨b, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := R ⧸ p) a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
    have hs' : s ∉ p := fun h => nonZeroDivisors.ne_zero hs (Ideal.Quotient.eq_zero_iff_mem.2 h)
    refine ⟨s, b • x, hs', ?_⟩
    rw [TensorProduct.smul_tmul', Algebra.smul_def]
    have h0 : (algebraMap (R ⧸ p) p.ResidueField) (Ideal.Quotient.mk p s) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs
    rw [show algebraMap R p.ResidueField s =
        algebraMap (R ⧸ p) p.ResidueField (Ideal.Quotient.mk p s) from
          IsScalarTower.algebraMap_apply R (R ⧸ p) p.ResidueField s,
      mul_div_cancel₀ _ h0, TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def,
      mul_one]
    rw [IsScalarTower.algebraMap_apply R (R ⧸ p) p.ResidueField b]
    rfl
  | add y y' hy hy' =>
    obtain ⟨s, x, hs, e⟩ := hy
    obtain ⟨s', x', hs', e'⟩ := hy'
    refine ⟨s * s', s' • x + s • x', p.primeCompl.mul_mem hs hs', ?_⟩
    rw [smul_add, TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul, ← e,
      ← e', smul_smul, smul_smul, mul_comm s']

namespace LinearMap

variable {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M] {N : Type w}
  [AddCommGroup N] [Module R N] [Module.Finite R N] [Module.Projective R N]

/-- The primes at which the fibre of a map into a finite projective module is injective form an
open set. -/
theorem isOpen_setOf_injective_baseChange_residueField (d : M →ₗ[R] N) :
    IsOpen {p : PrimeSpectrum R |
      Function.Injective (d.baseChange p.asIdeal.ResidueField)} := by
  classical
  refine isOpen_iff_forall_mem_open.2 fun p hp => ?_
  obtain ⟨g, hg⟩ := (d.baseChange p.asIdeal.ResidueField).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hp)
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' R N
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property π LinearMap.id hπ
  choose s x hs hsx using fun i : Fin n =>
    Ideal.ResidueField.exists_smul_eq_one_tmul p.asIdeal (g (1 ⊗ₜ π (Pi.single i 1)))
  -- an endomorphism of `M` which at `p` is multiplication by `∏ s`
  let G : (Fin n → R) →ₗ[R] M :=
    Fintype.linearCombination R fun i => (∏ j ∈ Finset.univ.erase i, s j) • x i
  have hG : ∀ v : Fin n → R, (1 : p.asIdeal.ResidueField) ⊗ₜ[R] G v =
      (∏ i, s i) • g (1 ⊗ₜ π v) := by
    intro v
    conv_rhs => rw [← (Pi.basisFun R (Fin n)).sum_repr v, map_sum, TensorProduct.tmul_sum, map_sum,
      Finset.smul_sum]
    rw [Fintype.linearCombination_apply, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.basisFun_repr, Pi.basisFun_apply, map_smul, TensorProduct.tmul_smul,
      TensorProduct.tmul_smul, TensorProduct.tmul_smul, ← hsx,
      LinearMap.map_smul_of_tower, smul_smul (∏ j ∈ _, s j), mul_comm,
      Finset.mul_prod_erase _ _ (Finset.mem_univ i), smul_comm (v i)]
  let f : M →ₗ[R] M := G ∘ₗ σ ∘ₗ d
  have hf : ∀ y, f.baseChange p.asIdeal.ResidueField y = (∏ i, s i) • y := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a m =>
      have h1 : g (1 ⊗ₜ d m) = 1 ⊗ₜ m := by
        rw [← LinearMap.baseChange_tmul]
        exact LinearMap.congr_fun hg _
      have h2 : π (σ (d m)) = d m := LinearMap.congr_fun hσ _
      calc f.baseChange p.asIdeal.ResidueField (a ⊗ₜ m)
          = a • ((1 : p.asIdeal.ResidueField) ⊗ₜ[R] G (σ (d m))) := by
            rw [LinearMap.baseChange_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
            rfl
        _ = _ := by
            rw [hG, h2, h1, smul_comm, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    | add y y' hy hy' => rw [map_add, hy, hy', smul_add]
  have hexact : ∀ q : PrimeSpectrum R, q ∈ Module.support R (M ⧸ LinearMap.range f) ↔
      ¬Function.Surjective (f.baseChange q.asIdeal.ResidueField) := by
    intro q
    rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct]
    have hex : Function.Exact (f.baseChange q.asIdeal.ResidueField)
        ((LinearMap.range f).mkQ.baseChange q.asIdeal.ResidueField) := by
      simpa [LinearMap.baseChange_eq_ltensor] using
        lTensor_exact q.asIdeal.ResidueField (LinearMap.exact_map_mkQ_range f)
          (LinearMap.range f).mkQ_surjective
    have hsurj : Function.Surjective ((LinearMap.range f).mkQ.baseChange q.asIdeal.ResidueField) :=
      by simpa [LinearMap.baseChange_eq_ltensor] using
        LinearMap.lTensor_surjective q.asIdeal.ResidueField (LinearMap.range f).mkQ_surjective
    rw [← not_subsingleton_iff_nontrivial, not_iff_not]
    refine ⟨fun h y => (hex y).1 (Subsingleton.elim _ _), fun h => ⟨fun a b => ?_⟩⟩
    obtain ⟨a, rfl⟩ := hsurj a
    obtain ⟨b, rfl⟩ := hsurj b
    rw [(hex a).2 (h a), (hex b).2 (h b)]
  refine ⟨(Module.support R (M ⧸ LinearMap.range f))ᶜ, fun q hq => ?_,
    isOpen_compl_iff.2 Module.isClosed_support, ?_⟩
  · rw [Set.mem_compl_iff, hexact, not_not] at hq
    have hinj : Function.Injective (f.baseChange q.asIdeal.ResidueField) :=
      LinearMap.injective_iff_surjective.2 hq
    rw [LinearMap.baseChange_comp] at hinj
    exact Function.Injective.of_comp (f := (G ∘ₗ σ).baseChange q.asIdeal.ResidueField) (by
      rw [← LinearMap.coe_comp, ← LinearMap.baseChange_comp]
      simpa [f, LinearMap.baseChange_comp, LinearMap.comp_assoc] using hinj)
  · rw [Set.mem_compl_iff, hexact, not_not]
    have hP : (∏ i, s i) ∉ p.asIdeal := p.asIdeal.primeCompl.prod_mem fun i _ => hs i
    have h0 : algebraMap R p.asIdeal.ResidueField (∏ i, s i) ≠ 0 := fun h =>
      hP (Ideal.algebraMap_residueField_eq_zero.1 h)
    exact fun y => ⟨(algebraMap R p.asIdeal.ResidueField (∏ i, s i))⁻¹ • y, by
      rw [hf, ← algebraMap_smul p.asIdeal.ResidueField (∏ i, s i), smul_smul,
        mul_inv_cancel₀ h0, one_smul]⟩

end LinearMap
