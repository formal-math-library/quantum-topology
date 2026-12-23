/-
The value and the pole of a geometric series at infinity, and poles of a multiple.
-/
import Canon.Analysis.RationalSeries
import Mathlib.Algebra.Field.GeomSum

/-!
# The value and the pole of a geometric series at infinity

The series `∑ r, a ^ r v u^(-r-1)` has the value `v / (u - a)` and, for `v ≠ 0`, the pole `a`.
A nonzero multiple of a series has the poles of the series.
-/

namespace RationalSeries

open Polynomial LinearRecurrence

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The value of the series of `v / (u - a)` away from `a`. -/
theorem value_pow_smul (a : ℂ) (v : V) {u : ℂ} (h : u ≠ a) :
    value (fun r : ℕ => a ^ r • v) u = (u - a)⁻¹ • v := by
  have hs : ∀ g : ℂ[X], starProd g (fun r : ℕ => a ^ r • v) = g.eval a • v := fun g => by
    rw [starProd, eval_eq_sum, Polynomial.sum, Polynomial.sum, Finset.sum_smul]
    simp only [smul_smul]
  have hgen : IsGeneratingPoly (X - C a) fun r : ℕ => a ^ r • v := fun i => by
    rw [hs]
    simp
  have hex : ∃ g : ℂ[X], IsGeneratingPoly g (fun r : ℕ => a ^ r • v) ∧ g.eval u ≠ 0 :=
    ⟨_, hgen, by simpa [sub_eq_zero] using h⟩
  rw [value, dif_pos hex]
  obtain ⟨hg, hg0⟩ := hex.choose_spec
  generalize hex.choose = g at hg hg0 ⊢
  have hv : g.eval a • v = 0 := by
    rw [← hs, ← one_mul g, ← pow_zero (X : ℂ[X])]
    exact hg 0
  have hn : (u - a) • numerator (fun r : ℕ => a ^ r • v) g u = g.eval u • v := by
    rw [← sub_zero (g.eval u • v), ← hv, ← sub_smul, eval_eq_sum, eval_eq_sum, numerator,
      Polynomial.sum, Polynomial.sum, Polynomial.sum, ← Finset.sum_sub_distrib, Finset.sum_smul,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [smul_smul, ← Finset.sum_smul]
    congr 1
    have hg2 := geom_sum₂_mul a u n
    have he : ∑ r ∈ Finset.range n, u ^ (n - 1 - r) * a ^ r =
        ∑ r ∈ Finset.range n, a ^ r * u ^ (n - 1 - r) :=
      Finset.sum_congr rfl fun r _ => mul_comm _ _
    rw [he]
    linear_combination (-g.coeff n) * hg2
  rw [inv_smul_eq_iff₀ hg0, smul_comm, eq_inv_smul_iff₀ (sub_ne_zero.2 h)]
  exact hn

/-- The series of `v / (u - a)` has the one pole `a`. -/
theorem poles_pow_smul (a : ℂ) {v : V} (hv : v ≠ 0) :
    poles (fun r : ℕ => a ^ r • v) = {a} := by
  have hs : ∀ g : ℂ[X], starProd g (fun r : ℕ => a ^ r • v) = g.eval a • v := fun g => by
    rw [starProd, eval_eq_sum, Polynomial.sum, Polynomial.sum, Finset.sum_smul]
    simp only [smul_smul]
  ext b
  refine ⟨fun hb => ?_, ?_⟩
  · have h := hb (X - C a) fun i => by rw [hs]; simp
    simpa [sub_eq_zero] using h
  · rintro rfl g hg
    have h := hg 0
    rw [pow_zero, one_mul, hs] at h
    exact (smul_eq_zero.1 h).resolve_right hv

/-- A nonzero multiple of a series has the same poles. -/
theorem poles_const_smul {k : ℂ} (hk : k ≠ 0) (c : ℕ → V) :
    poles (fun r => k • c r) = poles c := by
  have hs : ∀ g : ℂ[X], starProd g (fun r => k • c r) = k • starProd g c := fun g => by
    simp only [starProd, Polynomial.sum, Finset.smul_sum, smul_comm k]
  have h : ∀ g : ℂ[X], IsGeneratingPoly g (fun r => k • c r) ↔ IsGeneratingPoly g c := fun g => by
    simp only [IsGeneratingPoly, hs, smul_eq_zero, hk, false_or]
  ext a
  simp only [poles, Set.mem_ofPred_eq, h]

/-- The zero series has no pole. -/
theorem poles_zero : poles (fun _ : ℕ => (0 : V)) = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun a ha => by
    simpa using ha 1 fun i => by simp [starProd, Polynomial.sum]

end RationalSeries
