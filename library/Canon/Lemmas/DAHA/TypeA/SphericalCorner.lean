/-
The spherical double affine Hecke algebra as a corner of the whole algebra.
-/
import Canon.Lemmas.FurtherTheorems.RefinedTorusKnots.Symmetrizer

/-!
# The spherical algebra as a corner

The spherical algebra is defined without the symmetrizer of the finite Hecke algebra, which needs
division.  Where the symmetrizer `e` exists, the spherical algebra is `e H e`.

## Main results

* `DAHA.TypeA.exists_sphericalAlgebra_eq_corner`: the spherical algebra as a corner.
-/

open FurtherTheorems.RefinedTorusKnots Finset

/-- The symmetrizer is in every subalgebra with the generators. -/
theorem FurtherTheorems.RefinedTorusKnots.symmetrizer_mem {K A : Type*} [Field K] [Ring A]
    [Algebra K A] (S : Subalgebra K A) (v : K) {T : ℕ → A} {m : ℕ} (h : ∀ i < m, T i ∈ S) :
    symmetrizer v T m ∈ S := by
  induction m with
  | zero => exact one_mem S
  | succ m ih =>
    have h' := ih fun i hi => h i (by omega)
    exact S.smul_mem (add_mem h' (S.smul_mem (mul_mem (mul_mem h' (h m (by omega))) h') _)) _

namespace DAHA.TypeA

/-- **The spherical algebra is `e H e`** for an idempotent `e` of the finite Hecke algebra that each
`T_i` multiplies by `t^(1/2)`, as soon as no `1 + t + ⋯ + t^j` with `j ≤ n` is zero. -/
theorem exists_sphericalAlgebra_eq_corner {K : Type*} [Field K] {n : ℕ} {r v : Kˣ}
    (h0 : ∀ j ≤ n, ∑ i ∈ range (j + 1), ((v : K) ^ 2) ^ i ≠ 0) :
    ∃ e ∈ Algebra.adjoin K (Set.range fun i : Fin n =>
        ((tUnit (i : ℕ) : (Algebra n (r ^ 2) v)ˣ) : Algebra n (r ^ 2) v)),
      e * e = e ∧ (∀ i : Fin n,
        ((tUnit (i : ℕ) : (Algebra n (r ^ 2) v)ˣ) : Algebra n (r ^ 2) v) * e = (v : K) • e ∧
          e * ((tUnit (i : ℕ) : (Algebra n (r ^ 2) v)ˣ) : Algebra n (r ^ 2) v) = (v : K) • e) ∧
        ∀ H, H ∈ sphericalAlgebra n r v ↔ ∃ z, H = e * z * e := by
  set T : ℕ → Algebra n (r ^ 2) v := fun i => (tUnit i : (Algebra n (r ^ 2) v)ˣ).val with hT
  have hq : ∀ i < n, T i * T i = ((v : K) - ((v⁻¹ : Kˣ) : K)) • T i + 1 := fun i hi => by
    have h := (hecke_inv (tUnit_quadratic (n := n) (q := r ^ 2) (e := 1) (v := v) hi)).1
    rw [mul_sub, ← Algebra.commutes, ← Algebra.smul_def, sub_eq_iff_eq_add, add_comm] at h
    exact h
  obtain ⟨hee, he⟩ := symmetrizer_spec hq (fun i hi => congrArg Units.val (rels.braid i hi))
    (fun i j hij hj => Units.ext_iff.1 (rels.far i j hij hj)) le_rfl h0
  obtain ⟨u, hu, h1, -⟩ := exists_spherical_unit (r := r) h0
  have h : symmetrizer (v : K) T n * u = u :=
    symmetrizer_apply (Algebra.lmul K (ScaledAlgebra n (r ^ 2) 1 v)) h0 fun i hi => (hu ⟨i, hi⟩).1
  rw [(h1 _ fun i => he i i.2).2] at h
  refine ⟨symmetrizer (v : K) T n, symmetrizer_mem _ _ fun i hi =>
    Algebra.subset_adjoin ⟨⟨i, hi⟩, rfl⟩, hee, fun i => he i i.2, fun H => ⟨fun hH => ⟨H, ?_⟩, ?_⟩⟩
  · rw [h, (h1 H hH).1, (h1 H hH).2]
  · rintro ⟨z, rfl⟩ i
    exact ⟨by rw [← mul_assoc, ← mul_assoc, (he i i.2).1, smul_mul_assoc, smul_mul_assoc],
      by rw [mul_assoc, (he i i.2).2, mul_smul_comm]⟩

end DAHA.TypeA
