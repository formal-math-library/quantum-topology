import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Tower
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Coordinates in which a hypersurface is finite over a hyperplane

After a linear change of coordinates, a nonzero polynomial in several variables over an infinite
field is monic in the first variable, up to a constant. So every proper closed subset of an affine
space lies in a hypersurface that is finite over an affine space of one dimension less.

## Main results

* `EtaleDuality.exists_monic_of_isClosed`.
-/

open Polynomial

namespace EtaleDuality

/-- The coefficient in the largest possible degree of a product of powers of linear polynomials. -/
theorem coeff_prod_pow {ι B : Type*} [CommRing B] {a : ι → B[X]} (h : ∀ i, (a i).natDegree ≤ 1)
    (s : Finset ι) (d : ι → ℕ) : (∏ i ∈ s, a i ^ d i).natDegree ≤ ∑ i ∈ s, d i ∧
      (∏ i ∈ s, a i ^ d i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (a i).coeff 1 ^ d i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h₁ : (a i ^ d i).natDegree ≤ d i :=
      (natDegree_pow_le_of_le _ (h i)).trans_eq (mul_one _)
    have h₂ := coeff_pow_of_natDegree_le (m := d i) (h i)
    rw [mul_one] at h₂
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    exact ⟨natDegree_mul_le_of_le h₁ ih.1,
      by rw [coeff_mul_add_eq_of_natDegree_le h₁ ih.1, h₂, ih.2]⟩

variable {F : Type*} [Field F]

/-- If linear polynomials are substituted for the variables of a homogeneous polynomial, the
coefficient in the largest possible degree is the value at their coefficients. -/
theorem coeff_aeval_of_isHomogeneous {ι B : Type*} [Fintype ι] [CommRing B] [Algebra F B]
    {a : ι → B[X]} (h : ∀ i, (a i).natDegree ≤ 1) {f : MvPolynomial ι F} {n : ℕ}
    (hf : f.IsHomogeneous n) : (MvPolynomial.aeval a f).natDegree ≤ n ∧
      (MvPolynomial.aeval a f).coeff n = MvPolynomial.aeval (fun i ↦ (a i).coeff 1) f := by
  have hd {d : ι →₀ ℕ} (hd : d ∈ f.support) : ∑ i, d i = n := by
    rw [← hf (MvPolynomial.mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum_fintype] <;>
      simp
  rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq',
    MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq',
    finsetSum_coeff]
  refine ⟨natDegree_sum_le_of_forall_le _ _ fun d hs ↦ ?_, Finset.sum_congr rfl fun d hs ↦ ?_⟩
  · exact (natDegree_C_mul_le _ _).trans ((coeff_prod_pow h _ _).1.trans_eq (hd hs))
  · rw [← (coeff_prod_pow h _ _).2, hd hs]
    exact coeff_C_mul _

/-- A linear change of coordinates makes a polynomial monic in the first variable, up to a constant.
-/
theorem exists_monic_of_ne_zero [Infinite F] {d : ℕ} {f : MvPolynomial (Fin (d + 1)) F}
    (hf : f ≠ 0) : ∃ (e : MvPolynomial (Fin (d + 1)) F ≃ₐ[F] (MvPolynomial (Fin d) F)[X]) (c : F),
      (e (c • f)).Monic := by
  set n := f.totalDegree
  set g := f.homogeneousComponent n
  have hg : g ≠ 0 := by
    obtain ⟨s, hs, h⟩ := Finset.exists_mem_eq_sup f.support (MvPolynomial.support_nonempty.2 hf)
      fun s ↦ s.sum fun _ e ↦ e
    refine fun h₀ ↦ MvPolynomial.mem_support_iff.1 hs ?_
    have := f.coeff_homogeneousComponent n s
    rwa [if_pos (show s.degree = n from h.symm), show f.homogeneousComponent n = 0 from h₀,
      MvPolynomial.coeff_zero, eq_comm] at this
  obtain ⟨x, hx⟩ : ∃ x, MvPolynomial.eval x (g * .X 0) ≠ 0 := by
    by_contra! h
    exact mul_ne_zero hg (MvPolynomial.X_ne_zero 0)
      (MvPolynomial.funext fun x ↦ by rw [h, map_zero])
  rw [map_mul, MvPolynomial.eval_X] at hx
  have hx₀ := right_ne_zero_of_mul hx
  let u : Fin (d + 1) → MvPolynomial (Fin (d + 1)) F := Fin.cases (x 0 • .X 0) fun i ↦
    .X i.succ + x i.succ • .X 0
  let v : Fin (d + 1) → MvPolynomial (Fin (d + 1)) F := Fin.cases ((x 0)⁻¹ • .X 0) fun i ↦
    .X i.succ - (x i.succ * (x 0)⁻¹) • .X 0
  let φ : MvPolynomial (Fin (d + 1)) F ≃ₐ[F] MvPolynomial (Fin (d + 1)) F :=
    .ofAlgHom (MvPolynomial.aeval u) (MvPolynomial.aeval v)
      (MvPolynomial.algHom_ext fun i ↦ by
        cases i using Fin.cases <;> simp [u, v, smul_smul, hx₀])
      (MvPolynomial.algHom_ext fun i ↦ by
        cases i using Fin.cases <;> simp [u, v, smul_smul, hx₀])
  let a (i : Fin (d + 1)) := MvPolynomial.finSuccEquiv F d (u i)
  have ha (i : Fin (d + 1)) : (a i).natDegree ≤ 1 ∧ (a i).coeff 1 = .C (x i) := by
    cases i using Fin.cases with
    | zero =>
      have : a 0 = x 0 • X := by simp [a, u, MvPolynomial.finSuccEquiv_X_zero]
      rw [this, coeff_smul, coeff_X_one, MvPolynomial.smul_eq_C_mul, mul_one]
      exact ⟨(natDegree_smul_le _ _).trans natDegree_X_le, rfl⟩
    | succ i =>
      have : a i.succ = C (.X i) + x i.succ • X := by
        simp [a, u, MvPolynomial.finSuccEquiv_X_zero, MvPolynomial.finSuccEquiv_X_succ]
      rw [this, coeff_add, coeff_smul, coeff_X_one, coeff_C_succ, MvPolynomial.smul_eq_C_mul,
        mul_one, zero_add]
      exact ⟨natDegree_add_le_of_degree_le (by simp)
        ((natDegree_smul_le _ _).trans natDegree_X_le), rfl⟩
  have hφ (p : MvPolynomial (Fin (d + 1)) F) :
      MvPolynomial.finSuccEquiv F d (φ p) = MvPolynomial.aeval a p :=
    MvPolynomial.comp_aeval_apply u (MvPolynomial.finSuccEquiv F d).toAlgHom p
  have hk (k : ℕ) := coeff_aeval_of_isHomogeneous (fun i ↦ (ha i).1)
    (f.homogeneousComponent_isHomogeneous k)
  refine ⟨φ.trans (MvPolynomial.finSuccEquiv F d), (MvPolynomial.eval x g)⁻¹,
    monic_of_natDegree_le_of_coeff_eq_one n ?_ ?_⟩ <;>
    rw [map_smul, AlgEquiv.trans_apply, hφ, ← MvPolynomial.sum_homogeneousComponent f, map_sum]
  · exact (natDegree_smul_le _ _).trans (natDegree_sum_le_of_forall_le _ _ fun k hkn ↦
      (hk k).1.trans (Finset.mem_range_succ_iff.1 hkn))
  · have : MvPolynomial.aeval (fun i ↦ (.C (x i) : MvPolynomial (Fin d) F)) g =
        algebraMap F _ (MvPolynomial.eval x g) := MvPolynomial.aeval_algebraMap_apply _ x g
    rw [Finset.sum_range_succ, coeff_smul, coeff_add, finsetSum_coeff,
      Finset.sum_eq_zero fun k hkn ↦
        coeff_eq_zero_of_natDegree_lt ((hk k).1.trans_lt (Finset.mem_range.1 hkn)), zero_add,
      (hk n).2, funext fun i ↦ (ha i).2, this, Algebra.smul_def, ← map_mul,
      inv_mul_cancel₀ (left_ne_zero_of_mul hx), map_one]

/-- In suitable coordinates, a proper closed subset of an affine space lies in the zero set of a
monic polynomial in the first coordinate. -/
theorem exists_monic_of_isClosed [Infinite F] {d : ℕ}
    {T : Set (PrimeSpectrum (MvPolynomial (Fin (d + 1)) F))} (hT : IsClosed T) (h : T ≠ .univ) :
    ∃ (e : MvPolynomial (Fin (d + 1)) F ≃ₐ[F] (MvPolynomial (Fin d) F)[X])
      (p : (MvPolynomial (Fin d) F)[X]), p.Monic ∧ T ⊆ PrimeSpectrum.zeroLocus {e.symm p} := by
  obtain ⟨I, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal T).1 hT
  obtain ⟨f, hf, hf₀⟩ : ∃ f ∈ I, f ≠ 0 := by
    by_contra! hI
    exact h (Set.eq_univ_of_forall fun x f hf ↦ hI f hf ▸ x.asIdeal.zero_mem)
  obtain ⟨e, c, he⟩ := exists_monic_of_ne_zero hf₀
  refine ⟨e, _, he, PrimeSpectrum.zeroLocus_anti_mono ?_⟩
  rw [e.symm_apply_apply, Set.singleton_subset_iff]
  exact I.smul_of_tower_mem c hf

end EtaleDuality
