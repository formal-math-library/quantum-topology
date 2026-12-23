/-
Integral lattices under rational metabolisers.
-/
import Canon.Lemmas.AlgebraicConcordance.Metabolic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Algebra.Module.ZMod
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Rational and integral metabolisers

A rational metaboliser of an integer matrix meets the lattice in a saturated submodule of half
the rank on which the matrix vanishes.  Reduced modulo a prime, a basis of it stays independent.

## Main results

* `AlgConc.Witness.exists_isotropic_mod_prime`: the reduction modulo a prime.

This file contains lemmas and the auxiliary `AlgConc.Witness.castVec` only.
-/

open Module Matrix

namespace AlgConc.Witness

variable {ι : Type*} [Fintype ι]

/-- The coordinatewise cast of integer vectors to rational ones, as a linear map. -/
def castVec (ι : Type*) : (ι → ℤ) →ₗ[ℤ] (ι → ℚ) where
  toFun x i := (x i : ℚ)
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp

/-- The rational form of an integer matrix on integer vectors. -/
theorem toBilin'_castVec [DecidableEq ι] (V : Matrix ι ι ℤ) (x y : ι → ℤ) :
    Matrix.toBilin' (V.map (Int.cast : ℤ → ℚ)) (castVec ι x) (castVec ι y) =
      ((x ⬝ᵥ V *ᵥ y : ℤ) : ℚ) := by
  simp [Matrix.toBilin'_apply', dotProduct, mulVec, castVec]

/-- A rational subspace meets the lattice in a saturated submodule of the same rank. -/
theorem exists_saturated_submodule (L : Submodule ℚ (ι → ℚ)) :
    ∃ M : Submodule ℤ (ι → ℤ), finrank ℤ M = finrank ℚ L ∧ (∀ x ∈ M, castVec ι x ∈ L) ∧
      ∀ (c : ℤ) (x : ι → ℤ), c ≠ 0 → c • x ∈ M → x ∈ M := by
  set M : Submodule ℤ (ι → ℤ) := (L.restrictScalars ℤ).comap (castVec ι) with hM
  refine ⟨M, ?_, fun x hx => hx, fun c x hc h => ?_⟩
  · obtain ⟨n, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ ι) M
    have hbL : ∀ i, castVec ι (b i : ι → ℤ) ∈ L := fun i => (b i).2
    have hind : LinearIndependent ℚ fun i => castVec ι (b i : ι → ℤ) := by
      have h : LinearIndependent ℤ fun i => (b i : ι → ℤ) :=
        b.linearIndependent.map' M.subtype M.ker_subtype
      exact linearIndependent_algebraMap_comp_iff (R := ℤ) (S := ℚ).2 h
    have hspan : Submodule.span ℚ (Set.range fun i => castVec ι (b i : ι → ℤ)) = L := by
      refine le_antisymm (Submodule.span_le.2 ?_) fun v hv => ?_
      · rintro _ ⟨i, rfl⟩
        exact hbL i
      · obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) v
        choose x hx using hd
        have hd0 : ((d : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero d.2)
        have hxv : castVec ι x = ((d : ℤ) : ℚ) • v := by
          ext i
          simpa [castVec, Algebra.smul_def] using hx i
        have hxM : x ∈ M := by
          show castVec ι x ∈ L
          rw [hxv]
          exact L.smul_mem _ hv
        have hrepr := congrArg (fun m : M => castVec ι (m : ι → ℤ)) (b.sum_repr ⟨x, hxM⟩)
        simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_zsmul] at hrepr
        rw [hxv] at hrepr
        have hv' : v = ((d : ℤ) : ℚ)⁻¹ • ((d : ℤ) : ℚ) • v := by
          rw [inv_smul_smul₀ hd0]
        rw [hv', ← hrepr, Finset.smul_sum]
        refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
        rw [← Int.cast_smul_eq_zsmul ℚ]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    rw [finrank_eq_card_basis b, ← hspan, finrank_span_eq_card hind]
  · show castVec ι x ∈ L
    have h' : castVec ι (c • x) ∈ L := h
    rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℚ] at h'
    have := L.smul_mem ((c : ℚ)⁻¹) h'
    rwa [inv_smul_smul₀ (Int.cast_ne_zero.2 hc)] at this

variable [DecidableEq ι]

/-- An integer matrix with a rational metaboliser vanishes on a saturated submodule of half the
rank. -/
theorem exists_saturated_metaboliser {V : Matrix ι ι ℤ}
    (h : HasMetaboliser (Matrix.toBilin' (V.map (Int.cast : ℤ → ℚ)))) :
    ∃ M : Submodule ℤ (ι → ℤ), 2 * finrank ℤ M = Fintype.card ι ∧
      (∀ x ∈ M, ∀ y ∈ M, x ⬝ᵥ V *ᵥ y = 0) ∧
      ∀ (c : ℤ) (x : ι → ℤ), c ≠ 0 → c • x ∈ M → x ∈ M := by
  obtain ⟨L, hL, hd⟩ := h
  obtain ⟨M, hM, hML, hsat⟩ := exists_saturated_submodule L
  refine ⟨M, ?_, fun x hx y hy => ?_, hsat⟩
  · rw [hM, hd, finrank_fintype_fun_eq_card]
  · have := hL _ (hML x hx) _ (hML y hy)
    rw [toBilin'_castVec] at this
    exact_mod_cast this

/-- **Reduction modulo a prime.**  A rational metaboliser of an integer matrix gives a subspace
of half the dimension over `ℤ/q` made of reductions of integer vectors on which the matrix
vanishes. -/
theorem exists_isotropic_mod_prime {V : Matrix ι ι ℤ}
    (h : HasMetaboliser (Matrix.toBilin' (V.map (Int.cast : ℤ → ℚ)))) (q : ℕ) [Fact q.Prime] :
    ∃ W : Submodule (ZMod q) (ι → ZMod q), 2 * finrank (ZMod q) W = Fintype.card ι ∧
      (∀ u ∈ W, ∃ x : ι → ℤ, (∀ i, (x i : ZMod q) = u i) ∧ x ⬝ᵥ V *ᵥ x = 0) ∧
      ∀ u ∈ W, ∀ v ∈ W, u ⬝ᵥ V.map (Int.cast : ℤ → ZMod q) *ᵥ v = 0 := by
  obtain ⟨M, hd, hiso, hsat⟩ := exists_saturated_metaboliser h
  obtain ⟨n, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ ι) M
  set r : Fin n → ι → ZMod q := fun k i => ((b k : ι → ℤ) i : ZMod q) with hr
  have hlift : ∀ u ∈ Submodule.span (ZMod q) (Set.range r), ∃ x ∈ M,
      ∀ i, ((x : ι → ℤ) i : ZMod q) = u i := by
    intro u hu
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hu
    refine ⟨∑ k, ((c k).val : ℤ) • (b k : ι → ℤ),
      M.sum_mem fun k _ => M.smul_mem _ (b k).2, fun i => ?_⟩
    simp [r, Finset.sum_apply, -ZMod.natCast_val, ZMod.natCast_zmod_val]
  refine ⟨Submodule.span (ZMod q) (Set.range r), ?_, fun u hu => ?_, fun u hu v hv => ?_⟩
  · rw [finrank_span_eq_card, ← finrank_eq_card_basis b, hd]
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    set x : ι → ℤ := ∑ j, ((c j).val : ℤ) • (b j : ι → ℤ)
    have hxq : ∀ i, (q : ℤ) ∣ x i := fun i => by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have := congrFun hc i
      simpa [x, r, Finset.sum_apply, -ZMod.natCast_val, ZMod.natCast_zmod_val] using this
    choose z hz using hxq
    have hxz : (q : ℤ) • z = x := funext fun i => (hz i).symm
    have hq : (q : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
    have hzM : z ∈ M := hsat q z hq (hxz ▸ M.sum_mem fun j _ => M.smul_mem _ (b j).2)
    have hM : ∑ j, ((c j).val : ℤ) • b j = (q : ℤ) • ⟨z, hzM⟩ := Subtype.ext (by
      simpa [x] using hxz.symm)
    have hk := congrArg (fun m => b.repr m k) hM
    simp only [map_zsmul, b.repr_sum_self, Finsupp.smul_apply, smul_eq_mul] at hk
    have := congrArg (Int.cast : ℤ → ZMod q) hk
    simpa using this
  · obtain ⟨x, hxM, hx⟩ := hlift u hu
    exact ⟨x, hx, hiso x hxM x hxM⟩
  · obtain ⟨x, hxM, hx⟩ := hlift u hu
    obtain ⟨y, hyM, hy⟩ := hlift v hv
    have h0 := congrArg (Int.cast : ℤ → ZMod q) (hiso x hxM y hyM)
    simpa [dotProduct, mulVec, hx, hy] using h0

end AlgConc.Witness
