/-
Bigraded complexes over a polynomial ring in one variable as bigraded modules with a differential.
-/
import Canon.Lemmas.FurtherNotions.BigradedHomotopy
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Bigraded complexes of free modules

A bigraded complex over `F[v]`, `F` the field with two elements, is a bigraded module over `F[v]`
with a differential of bidegree `(-1, 0)`.  The complexes whose module has a finite homogeneous
basis are those given by the bidegrees of the basis and the matrix of the differential.

## Main results

* `BorderedKnot.BigradedVComplex.isComplex_iff_differential`: the matrix is that of a complex when
  the differential squares to zero and has bidegree `(-1, 0)`.
* `BorderedKnot.BigradedVComplex.exists_equiv_of_basis`: every bigraded complex with a finite
  homogeneous basis is given by such a matrix.
-/

namespace BorderedKnot.BigradedVComplex

open Polynomial FurtherNotions

set_option maxSynthPendingDepth 3

variable {w : ℚ}

/-- The data are those of a complex exactly if the differential on the free module squares to zero
and lowers the Maslov grading by one, keeping the Alexander grading. -/
theorem isComplex_iff_differential (C : BigradedVComplex w) :
    C.IsComplex ↔ C.differential ∘ₗ C.differential = 0 ∧
      ∀ d s z, C.IsHomogeneous d s z → C.IsHomogeneous (d - 1) s (C.differential z) := by
  classical
  refine and_congr ?_ ?_
  · rw [show C.differential ∘ₗ C.differential = linearMap (C.matrix * C.matrix) from
      LinearMap.ext fun v => (linearMap_mul C.matrix C.matrix v).symm]
    refine ⟨fun h => ?_, fun h g k => ?_⟩
    · rw [show C.matrix * C.matrix = 0 from Matrix.ext h]
      exact LinearMap.ext fun v => Finsupp.ext fun k => by simp [linearMap_apply]
    · have := congr($h (Finsupp.single g 1) k)
      rwa [bigradedMap_single] at this
  · have h := hasMaslovDegree_matrix_iff (C := C) (C' := C) (e := -1) (P := C.matrix)
    exact h.symm

/-- **Every bigraded complex with a finite homogeneous basis is given by its matrix.**  Let `M` be a
module over `F[v]` that is the direct sum of pieces `M (d, s)`, where `v` maps `M (d, s)` to
`M (d, s + w)`, with a finite basis of homogeneous elements, and let `D` be a differential of
bidegree `(-1, 0)`. -/
theorem exists_equiv_of_basis {M ι : Type} [AddCommGroup M] [Module (ZMod 2)[X] M] [Fintype ι]
    (piece : ℤ × ℚ → AddSubgroup M) (hM : DirectSum.IsInternal piece)
    (hX : ∀ d s, ∀ m ∈ piece (d, s), (X : (ZMod 2)[X]) • m ∈ piece (d, s + w))
    (b : Module.Basis ι (ZMod 2)[X] M) (μ : ι → ℤ) (α : ι → ℚ) (hb : ∀ i, b i ∈ piece (μ i, α i))
    (D : M →ₗ[(ZMod 2)[X]] M) (hD : D ∘ₗ D = 0)
    (hDp : ∀ d s, ∀ m ∈ piece (d, s), D m ∈ piece (d - 1, s)) :
    ∃ (C : BigradedVComplex w) (e : (C.Gen →₀ (ZMod 2)[X]) ≃ₗ[(ZMod 2)[X]] M), C.IsComplex ∧
      (∀ z, e (C.differential z) = D (e z)) ∧
      ∀ d s z, C.IsHomogeneous d s z ↔ e z ∈ piece (d, s) := by
  classical
  let C : BigradedVComplex w := ⟨ι, inferInstance, μ, α, fun i j => b.repr (D (b i)) j⟩
  let e : (C.Gen →₀ (ZMod 2)[X]) ≃ₗ[(ZMod 2)[X]] M := b.repr.symm
  have he (z : C.Gen →₀ (ZMod 2)[X]) : e z = ∑ i : ι, z i • b i := by
    rw [← b.sum_repr (e z)]
    exact Finset.sum_congr rfl fun i _ => by rw [b.repr.apply_symm_apply]
  have hpow (i : ι) (n : ℕ) (c : ZMod 2) : (monomial n c : (ZMod 2)[X]) • b i ∈
      piece (μ i, α i + n * w) := by
    induction n with
    | zero =>
      rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) c with rfl | rfl
      · rw [monomial_zero_right, zero_smul]
        exact zero_mem _
      · simpa using hb i
    | succ n ih =>
      have := hX _ _ _ ih
      rw [smul_smul, X_mul_monomial] at this
      convert this using 3
      push_cast
      ring
  have hterm (z : C.Gen →₀ (ZMod 2)[X]) (i : ι) : z i • b i =
      ∑ n ∈ (z i).support, (monomial n ((z i).coeff n) : (ZMod 2)[X]) • b i := by
    rw [← Finset.sum_smul, ← (z i).as_sum_support]
  have hdiff (z : C.Gen →₀ (ZMod 2)[X]) : e (C.differential z) = D (e z) := by
    refine LinearMap.congr_fun (f := e.toLinearMap ∘ₗ C.differential) (g := D ∘ₗ e.toLinearMap)
      (Finsupp.lhom_ext' fun i => LinearMap.ext_ring ?_) z
    change e (C.differential (Finsupp.single i 1)) = D (e (Finsupp.single i 1))
    rw [he, differential_eq_linearMap, show e (Finsupp.single i 1) = b i from
      b.repr_symm_single_one i, ← b.sum_repr (D (b i))]
    exact Finset.sum_congr rfl fun j _ => by rw [bigradedMap_single]; rfl
  have hhom (d : ℤ) (s : ℚ) (z : C.Gen →₀ (ZMod 2)[X]) (hz : C.IsHomogeneous d s z) :
      e z ∈ piece (d, s) := by
    rw [he]
    refine sum_mem fun i _ => ?_
    rw [hterm]
    refine sum_mem fun n hn => ?_
    obtain ⟨h1, h2⟩ := hz i n (mem_support_iff.1 hn)
    rw [← h1, ← h2]
    exact hpow i n _
  have hiff (d : ℤ) (s : ℚ) (z : C.Gen →₀ (ZMod 2)[X]) :
      C.IsHomogeneous d s z ↔ e z ∈ piece (d, s) := by
    refine ⟨hhom d s z, fun hz i n hn => ?_⟩
    by_contra hne
    let P (i : ι) (n : ℕ) : Prop := μ i = d ∧ α i + n * w = s
    let q (i : ι) : (ZMod 2)[X] := ∑ n ∈ (z i).support with ¬ P i n, monomial n ((z i).coeff n)
    have hq : ∑ i, q i • b i ∈ ⨆ p ≠ (d, s), piece p := by
      refine sum_mem fun i _ => ?_
      rw [Finset.sum_smul]
      refine sum_mem fun n hn => ?_
      refine AddSubgroup.mem_iSup_of_mem (μ i, α i + n * w)
        (AddSubgroup.mem_iSup_of_mem (fun h => (Finset.mem_filter.1 hn).2 ?_) (hpow i n _))
      exact Prod.ext_iff.1 h
    have hq' : ∑ i, q i • b i ∈ piece (d, s) := by
      have h1 : ∑ i, q i • b i = e z - ∑ i, ∑ n ∈ (z i).support with P i n,
          (monomial n ((z i).coeff n) : (ZMod 2)[X]) • b i := by
        rw [he, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => eq_sub_of_add_eq' ?_
        rw [Finset.sum_smul, hterm, Finset.sum_filter_add_sum_filter_not]
      rw [h1]
      refine sub_mem hz (sum_mem fun i _ => sum_mem fun n hn => ?_)
      obtain ⟨h2, h3⟩ := (Finset.mem_filter.1 hn).2
      rw [← h2, ← h3]
      exact hpow i n _
    have h0 : q i = 0 := Fintype.linearIndependent_iff.1 b.linearIndependent q
      ((AddSubgroup.disjoint_def.1 (hM.addSubgroup_iSupIndep (d, s))) hq' hq) i
    have h1 := congrArg (fun r => coeff r n) h0
    simp only [q, finsetSum_coeff, coeff_monomial, coeff_zero] at h1
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_filter.2 ⟨mem_support_iff.2 hn, hne⟩)] at h1
    exact hn h1
  refine ⟨C, e, (isComplex_iff_differential C).2 ⟨?_, ?_⟩, hdiff, hiff⟩
  · refine LinearMap.ext fun z => e.injective ?_
    rw [LinearMap.comp_apply, hdiff, hdiff, ← LinearMap.comp_apply, hD]
    simp
  · intro d s z hz
    rw [hiff, hdiff]
    exact hDp d s _ ((hiff d s z).1 hz)

end BorderedKnot.BigradedVComplex
