import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.DFinsupp

/-!
# Contractions by an Euler operator

Let `d` be a differential and `s` an operator of opposite degree on a module over a ring
containing the rational numbers, and let `L = d s + s d`. If the module is spanned by vectors of
integral weight, on which `L` is multiplication by a natural number, then every cycle is a
cycle of weight zero plus a boundary. The same holds inside every submodule stable under `d`
and `s`, and this is what makes restriction to faces compatible with the contraction. Polynomial
forms on a simplex with the contraction to a vertex, and symmetric algebras on contractible
complexes, are the two examples in view.

* `DerivedGeometry.EulerContraction.exists_weightZero_add_boundary`: the decomposition of a cycle.
-/

namespace DerivedGeometry

namespace EulerContraction

variable {k M : Type*} [CommRing k] [Algebra ℚ k] [AddCommGroup M] [Module k M]

/-- A nonzero integer is cancellable as a scalar over an algebra over the rationals. -/
lemma mem_of_intCast_smul_mem (K : Submodule k M) {z : ℤ} (hz : z ≠ 0) {x : M}
    (h : (z : k) • x ∈ K) : x ∈ K := by
  have e : algebraMap ℚ k (z : ℚ)⁻¹ * (z : k) = 1 := by
    rw [← map_intCast (algebraMap ℚ k) z, ← map_mul,
      inv_mul_cancel₀ (Int.cast_ne_zero.2 hz), map_one]
  simpa [smul_smul, e] using K.smul_mem (algebraMap ℚ k (z : ℚ)⁻¹) h

/-- Weight vectors whose sum lies in a stable submodule lie in it. -/
lemma component_mem (L : M →ₗ[k] M) (K : Submodule k M) (hK : ∀ x ∈ K, L x ∈ K)
    (S : Finset ℕ) (v : ℕ → M) (hv : ∀ n ∈ S, L (v n) = (n : k) • v n)
    (hsum : ∑ n ∈ S, v n ∈ K) : ∀ n ∈ S, v n ∈ K := by
  classical
  induction S using Finset.induction_on generalizing v with
  | empty => simp
  | @insert m S hm ih =>
    have key : ∀ n ∈ S, v n ∈ K := by
      have h₁ : ∑ n ∈ S, (((n : ℤ) - (m : ℤ) : ℤ) : k) • v n ∈ K := by
        have h := K.sub_mem (hK _ hsum) (K.smul_mem (m : k) hsum)
        have e : ∑ n ∈ S, (((n : ℤ) - (m : ℤ) : ℤ) : k) • v n =
            L (∑ n ∈ insert m S, v n) - (m : k) • ∑ n ∈ insert m S, v n := by
          rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.sum_insert hm,
            hv m (Finset.mem_insert_self m S), sub_self, zero_add]
          refine Finset.sum_congr rfl fun n hn => ?_
          rw [hv n (Finset.mem_insert_of_mem hn), Int.cast_sub, sub_smul, Int.cast_natCast,
            Int.cast_natCast]
        rwa [e]
      intro n hn
      refine mem_of_intCast_smul_mem K (sub_ne_zero.2 (Nat.cast_injective.ne
        fun e : n = m => hm (e ▸ hn))) (ih _ (fun l hl => ?_) h₁ n hn)
      rw [map_smul, hv l (Finset.mem_insert_of_mem hl), smul_comm]
    intro n hn
    rcases Finset.mem_insert.1 hn with rfl | hn'
    · rw [Finset.sum_insert hm] at hsum
      simpa using K.sub_mem hsum (K.sum_mem key)
    · exact key n hn'

variable (d s : M →ₗ[k] M)

/-- The operator `d s + s d`. -/
def euler : M →ₗ[k] M := d ∘ₗ s + s ∘ₗ d

omit [Algebra ℚ k] in
lemma euler_apply (x : M) : euler d s x = d (s x) + s (d x) := rfl

/-- The vectors of weight `n`. -/
def weightSpace (n : ℕ) : Submodule k M :=
  LinearMap.ker (euler d s - (n : k) • LinearMap.id)

omit [Algebra ℚ k] in
lemma mem_weightSpace {n : ℕ} {x : M} :
    x ∈ weightSpace d s n ↔ euler d s x = (n : k) • x := by
  simp [weightSpace, sub_eq_zero]

variable {d s}

/-- If `M` is spanned by weight vectors, every cycle of a submodule stable under `d` and `s` is
the sum of a cycle of weight zero and a boundary of an element of that submodule. -/
theorem exists_weightZero_add_boundary (hd : ∀ x, d (d x) = 0)
    (hspan : ⨆ n, weightSpace d s n = ⊤) (K : Submodule k M)
    (hKd : ∀ x ∈ K, d x ∈ K) (hKs : ∀ x ∈ K, s x ∈ K) {x : M} (hx : x ∈ K) (hdx : d x = 0) :
    ∃ x₀ y : M, x₀ ∈ K ∧ x₀ ∈ weightSpace d s 0 ∧ d x₀ = 0 ∧ y ∈ K ∧ x = x₀ + d y := by
  classical
  obtain ⟨f, hf, hfx⟩ :=
    (Submodule.mem_iSup_iff_exists_finsupp _ x).1 (hspan ▸ Submodule.mem_top)
  have hv : ∀ n, euler d s (f n) = (n : k) • f n := fun n => (mem_weightSpace d s).1 (hf n)
  have hKL : ∀ z ∈ K, euler d s z ∈ K := fun z hz =>
    K.add_mem (hKd _ (hKs _ hz)) (hKs _ (hKd _ hz))
  have hsum : ∑ n ∈ insert 0 f.support, f n = x := by
    rw [Finset.sum_insert_of_eq_zero_if_notMem fun h => Finsupp.notMem_support_iff.1 h, ← hfx]
    rfl
  have hfK : ∀ n ∈ insert 0 f.support, f n ∈ K :=
    component_mem (euler d s) K hKL _ f (fun n _ => hv n) (by rwa [hsum])
  have hdf : ∀ n ∈ insert 0 f.support, d (f n) = 0 := by
    intro n hn
    have h := component_mem (euler d s) ⊥ (fun z hz => by simp [(Submodule.mem_bot k).1 hz])
      _ (fun n => d (f n)) (fun m _ => ?_) (by rw [← map_sum, hsum, hdx]; exact zero_mem _) n hn
    · exact (Submodule.mem_bot k).1 h
    · rw [← map_smul, ← hv m, euler_apply, euler_apply, hd, map_add, hd]
      simp
  refine ⟨f 0, ∑ n ∈ f.support.erase 0, algebraMap ℚ k (n : ℚ)⁻¹ • s (f n),
    hfK 0 (Finset.mem_insert_self _ _), hf 0, hdf 0 (Finset.mem_insert_self _ _),
    K.sum_mem fun n hn => K.smul_mem _ (hKs _ (hfK n
      (Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hn)))), ?_⟩
  have hterm : ∀ n ∈ f.support.erase 0,
      d (algebraMap ℚ k (n : ℚ)⁻¹ • s (f n)) = f n := by
    intro n hn
    obtain ⟨hn₀, hn₁⟩ := Finset.mem_erase.1 hn
    have h : d (s (f n)) = (n : k) • f n := by
      have := hv n
      rwa [euler_apply, hdf n (Finset.mem_insert_of_mem hn₁), map_zero, add_zero] at this
    rw [map_smul, h, smul_smul, ← map_natCast (algebraMap ℚ k) n, ← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn₀), map_one, one_smul]
  rw [map_sum, Finset.sum_congr rfl hterm, ← hsum,
    ← Finset.add_sum_erase _ _ (Finset.mem_insert_self 0 f.support), Finset.erase_insert_eq_erase]

end EulerContraction

end DerivedGeometry
