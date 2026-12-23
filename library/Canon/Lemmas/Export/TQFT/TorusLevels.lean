/-
The dimension of the space of the torus at every level, and at parameters of infinite order.
-/
import Canon.Lemmas.Checks.WRT.TorusSpace

/-!
# The space of the torus at every level

Let `K` be a field and `A` a unit such that `A²` has order `p ≥ 3`, as for a primitive `2p`-th root
of unity.  The first `⌊(p - 1) / 2⌋` colours of the core of the solid torus bounded by the Clifford
torus form a basis of its space.  For a parameter that is no root of unity all colours are linearly
independent.

## Main results

* `Export.TorusLevels.linearIndependent_colour`: independent colours.
* `Export.TorusLevels.finrank_eq`: the dimension at a root of unity.
* `Export.TorusLevels.not_finite`: the dimension is infinite at other parameters.
-/

noncomputable section

open scoped Manifold ContDiff
open Polynomial Skein Set WRT Export.CliffordTorus

namespace Export.TorusLevels

variable {K : Type*} [Field K] {A : Kˣ} (s : HeegaardSplitting Surface.torusOrientation 1)
  (hl : s.lower = Clifford.lower) (hb : s.bicollar = Clifford.bicollar)
include hl hb

/-- The colour `n` is not zero unless `A` is a root of unity of order dividing `4 (n + 1)`. -/
theorem colour_ne_zero {n : ℕ} (h : (A : K) ^ (4 * (n + 1)) ≠ 1) : colour s A (n : ℤ) ≠ 0 := by
  have hA4 : (A : K) ^ 4 ≠ 1 := fun h4 => h (by rw [pow_mul, h4, one_pow])
  obtain ⟨ψ, -, hcol, hψ⟩ := Checks.TorusSpace.exists_pairing s hl hb (A := A)
  have hψ0 : ψ (BHMVSpace.ofLink s K A ∅) ≠ 0 := fun h0 => by
    have hspan : Submodule.span K (range (colour s A)) = ⊤ := by
      refine eq_top_of_invariant s hl hb hA4
        (colour_zero s (A := A) ▸ Submodule.subset_span ⟨0, rfl⟩)
        (fun w hw => ?_) fun w hw => ?_
      · refine (Submodule.span_le (p := (Submodule.span K (range (colour s A))).comap _)).2 ?_ hw
        rintro _ ⟨i, rfl⟩
        simp only [SetLike.mem_coe, Submodule.mem_comap]
        rw [meridian_colour s hl hb]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      · refine (Submodule.span_le (p := (Submodule.span K (range (colour s A))).comap _)).2 ?_ hw
        rintro _ ⟨i, rfl⟩
        simp only [SetLike.mem_coe, Submodule.mem_comap]
        rw [longitude_colour]
        exact add_mem (Submodule.subset_span ⟨_, rfl⟩) (Submodule.subset_span ⟨_, rfl⟩)
    have hker : LinearMap.ker ψ = ⊤ := by
      rw [← top_le_iff, ← hspan, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, hcol, h0, smul_zero]
    exact s.mk_mk_empty_ne_zero K A (hψ _ fun x => LinearMap.mem_ker.1 (hker ▸ Submodule.mem_top))
  have hab : (A : K) * ((A⁻¹ : Kˣ) : K) = 1 := Units.mul_inv A
  have hqp : (A : K) * A * (((A⁻¹ : Kˣ) : K) * ((A⁻¹ : Kˣ) : K)) = 1 := by
    linear_combination ((A : K) * ((A⁻¹ : Kˣ) : K) + 1) * hab
  intro h0
  have e := hcol n
  rw [h0, map_zero, eq_comm, smul_eq_zero] at e
  have e1 := sub_mul_eval_S hqp n
  rw [e.resolve_right hψ0, mul_zero, eq_comm, mul_eq_zero] at e1
  have e2 := sub_eq_zero.1 (e1.resolve_left (pow_ne_zero _ (by norm_num)))
  refine h ?_
  have h1 : ((A : K) * A) ^ (n + 1) * ((A : K) * A) ^ (n + 1) = 1 := by
    nth_rewrite 2 [e2]
    rw [← mul_pow, hqp, one_pow]
  rw [← h1]
  ring

/-- The colours below `d` are linearly independent where `A²` has no order up to `2 d`: the
meridian has different eigenvalues on them. -/
theorem linearIndependent_colour {d : ℕ} (h : ∀ m, 0 < m → m ≤ 2 * d → ((A : K) ^ 2) ^ m ≠ 1) :
    LinearIndependent K fun i : Fin d => colour s A (i : ℕ) := by
  have key : ∀ m : ℕ, ((A ^ (2 * ((m : ℤ) + 1)) : Kˣ) : K) = ((A : K) ^ 2) ^ (m + 1) := fun m => by
    rw [show 2 * ((m : ℤ) + 1) = ((2 * (m + 1) : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      Units.val_pow_eq_pow_val, pow_mul]
  have key' : ∀ m : ℕ,
      ((A ^ (-(2 * ((m : ℤ) + 1))) : Kˣ) : K) * ((A : K) ^ 2) ^ (m + 1) = 1 := fun m => by
    rw [← key, ← Units.val_mul, zpow_neg, inv_mul_cancel, Units.val_one]
  have hinj : ∀ i j : ℕ, i < j → j < d →
      ((A : K) ^ 2) ^ (i + 1) ≠ ((A : K) ^ 2) ^ (j + 1) := fun i j hij hj e => by
    refine h (j - i) (by omega) (by omega) ?_
    have h1 : ((A : K) ^ 2) ^ (j + 1) = ((A : K) ^ 2) ^ (i + 1) * ((A : K) ^ 2) ^ (j - i) := by
      rw [← pow_add]
      congr 1
      omega
    rw [h1] at e
    exact (mul_right_eq_self₀.1 e.symm).resolve_right (pow_ne_zero _ (pow_ne_zero _ A.ne_zero))
  refine Module.End.eigenvectors_linearIndependent'
    (skeinOperator s K A (curveClass Surface.torusOrientation K A (torusCurve 0 1)))
    (fun i : Fin d => -(((A ^ (2 * (((i : ℕ) : ℤ) + 1)) : Kˣ) : K) +
      ((A ^ (-(2 * (((i : ℕ) : ℤ) + 1))) : Kˣ) : K))) (fun i j hij => ?_) _
    fun i => ⟨Module.End.mem_eigenspace_iff.2 (meridian_colour s hl hb _),
      colour_ne_zero s hl hb fun e => h (2 * ((i : ℕ) + 1)) (by omega) (by omega) (by
        rw [← e]; ring)⟩
  have hi := i.2
  have hj := j.2
  have h1 := neg_injective hij
  simp only [key] at h1
  have hfac : (((A : K) ^ 2) ^ ((i : ℕ) + 1) - ((A : K) ^ 2) ^ ((j : ℕ) + 1)) *
      (((A : K) ^ 2) ^ ((i : ℕ) + 1 + ((j : ℕ) + 1)) - 1) = 0 := by
    rw [pow_add]
    linear_combination
      ((A : K) ^ 2) ^ ((i : ℕ) + 1) * ((A : K) ^ 2) ^ ((j : ℕ) + 1) * h1 -
        ((A : K) ^ 2) ^ ((j : ℕ) + 1) * key' i + ((A : K) ^ 2) ^ ((i : ℕ) + 1) * key' j
  rcases mul_eq_zero.1 hfac with e | e
  · rcases lt_trichotomy (i : ℕ) j with hlt | heq | hlt
    · exact absurd (sub_eq_zero.1 e) (hinj _ _ hlt hj)
    · exact Fin.ext heq
    · exact absurd (sub_eq_zero.1 e).symm (hinj _ _ hlt hi)
  · exact absurd (sub_eq_zero.1 e) (h _ (by omega) (by omega))

/-- **The dimension of the space of the torus** at a parameter whose square has order `p ≥ 3`. -/
theorem finrank_eq {p : ℕ} (hp : 3 ≤ p) (hA : IsPrimitiveRoot ((A : K) ^ 2) p) :
    Module.finrank K (BHMVSpace s K A) = (p - 1) / 2 := by
  rcases Nat.even_or_odd' p with ⟨r, rfl | rfl⟩
  · have hr : 2 ≤ r := by omega
    have hA' : IsPrimitiveRoot (A : K) (4 * r) := by
      refine ⟨by rw [show 4 * r = 2 * (2 * r) by ring, pow_mul, hA.pow_eq_one], fun l h => ?_⟩
      obtain ⟨k, rfl⟩ := hA.dvd_of_pow_eq_one l (by rw [← pow_mul, mul_comm, pow_mul, h, one_pow])
      obtain ⟨m, hm⟩ := hA.dvd_of_pow_eq_one (r * k) (by rw [← pow_mul, ← mul_assoc, h])
      exact ⟨m, by rw [show 4 * r * m = 2 * (2 * r * m) by ring, ← hm, mul_assoc]⟩
    have hli := linearIndependent_colour s hl hb (A := A) (d := r - 1) fun m h0 hm =>
      hA.pow_ne_one_of_pos_of_lt h0.ne' (by omega)
    have b := Module.Basis.mk hli (span_colour_eq_top s hl hb hr hA').ge
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
    omega
  · exact Checks.TorusSpace.finrank_eq s ⟨r, rfl⟩ hp hA hl hb

/-- At a parameter of infinite order the space of the torus has infinite dimension. -/
theorem not_finite (hA : ∀ m, 0 < m → (A : K) ^ m ≠ 1) : ¬ Module.Finite K (BHMVSpace s K A) :=
  fun _ => by
    have h := (linearIndependent_colour s hl hb (A := A)
      (d := Module.finrank K (BHMVSpace s K A) + 1) fun m h0 _ => by
        rw [← pow_mul]; exact hA _ (by omega)).fintype_card_le_finrank
    rw [Fintype.card_fin] at h
    omega

end Export.TorusLevels

end
