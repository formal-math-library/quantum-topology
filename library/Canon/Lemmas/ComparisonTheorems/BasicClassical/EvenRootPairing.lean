import Canon.Lemmas.LieSuper.Kac.RootLaws
import Mathlib.LinearAlgebra.RootSystem.Finite.Lemmas

/-!
# The even roots as a root pairing

The even roots of a finite-dimensional metrized Lie superalgebra with trivial centre, with respect
to a Cartan subspace, and their coroots form a finite crystallographic reduced root pairing.  In
particular the Cartan integers of two even roots have the same sign, and their product is at most
four.

## Main definitions and results

* `ComparisonTheorems.BasicClassical.evenRootPairing`: the root pairing.
* `ComparisonTheorems.BasicClassical.cartan_mem_of_mem_rootSet`: the possible Cartan integers.
-/

namespace ComparisonTheorems.BasicClassical

open LieSuperalgebraB Module Set

variable {K : Type*} [Field K] [CharZero K] {L : Type*} [AddCommGroup L] [Module K L]
  [FiniteDimensional K L] {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}
  {H : Submodule K L}

/-- The reflection of an even root in an even root is an even root. -/
theorem sub_smul_mem_rootSet (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (hz : ∀ x : L, g.bracket x = 0 → x = 0) {e f : Dual K H} (he : e ∈ g.rootSet H 0)
    {j : ZMod 2} (hf : f ∈ g.rootSet H j) : f - f (coroot B H e) • e ∈ g.rootSet H j := by
  obtain ⟨p, q, hpq, hval⟩ := hH.exists_string h hz he.1 he.2 hf.2
  have h0 := hH.weightForm_self_ne_zero h hz he.1 he.2
  refine ⟨fun h1 ↦ ?_, ?_⟩
  · have h2 := LinearMap.congr_fun h1 (coroot B H e)
    rw [LinearMap.sub_apply, LinearMap.smul_apply, apply_coroot_self h0, LinearMap.zero_apply,
      smul_eq_mul] at h2
    have h3 : f (coroot B H e) = 0 := by linear_combination -h2
    rw [h3, zero_smul, sub_zero] at h1
    exact hf.1 h1
  · rw [hval, show f - ((q : K) - p) • e = f + ((p : ℤ) - q) • e by
      rw [← Int.cast_smul_eq_zsmul K]
      push_cast
      module]
    exact (hpq _).2 ⟨by omega, by omega⟩

/-- The coroot of a reflected root is the reflected coroot. -/
theorem coroot_sub_smul (hH : g.IsCartanSubspace H) (h : g.IsMetrized B) {e f : Dual K H}
    (he : weightForm B H e e ≠ 0) :
    coroot B H (f - f (coroot B H e) • e) = coroot B H f - e (coroot B H f) • coroot B H e := by
  have h1 : coweight B H (f - f (coroot B H e) • e) =
      coweight B H f - f (coroot B H e) • coweight B H e := by
    rw [sub_eq_add_neg, hH.coweight_add h, hH.coweight_neg h, hH.coweight_smul h,
      ← sub_eq_add_neg]
  have h2 : weightForm B H (f - f (coroot B H e) • e) (f - f (coroot B H e) • e) =
      weightForm B H f f := by
    rw [weightForm, h1, apply_coroot]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul, smul_eq_mul]
    change weightForm B H f f - 2 * weightForm B H e f / weightForm B H e e * weightForm B H f e -
      2 * weightForm B H e f / weightForm B H e e * (weightForm B H e f -
        2 * weightForm B H e f / weightForm B H e e * weightForm B H e e) = weightForm B H f f
    rw [hH.weightForm_comm h f e]
    field_simp
    ring
  rw [coroot, h2, h1, smul_sub, apply_coroot, apply_coroot, coroot, coroot, smul_smul, smul_smul,
    hH.weightForm_comm h f e]
  congr 2
  ring

/-- Two linear forms of non-zero length with the same coroot are equal. -/
theorem eq_of_coroot_eq (hH : g.IsCartanSubspace H) (h : g.IsMetrized B) {e f : Dual K H}
    (he : weightForm B H e e ≠ 0) (hf : weightForm B H f f ≠ 0)
    (hef : coroot B H e = coroot B H f) : e = f := by
  have h1 : (2 / weightForm B H e e) • e = (2 / weightForm B H f f) • f := by
    refine sub_eq_zero.1 ((hH.coweight_eq_zero_iff h).1 ?_)
    rw [sub_eq_add_neg, hH.coweight_add h, hH.coweight_neg h, hH.coweight_smul h,
      hH.coweight_smul h, ← sub_eq_add_neg]
    exact sub_eq_zero.2 hef
  have h2 : 2 / weightForm B H e e = 2 / weightForm B H f f := by
    have h3 := LinearMap.congr_fun h1 (coroot B H e)
    rw [LinearMap.smul_apply, LinearMap.smul_apply, apply_coroot_self he, hef,
      apply_coroot_self hf] at h3
    exact mul_right_cancel₀ two_ne_zero h3
  rw [h2] at h1
  exact smul_right_injective _ (div_ne_zero two_ne_zero hf) h1

/-- The **root pairing of the even roots** of a metrized Lie superalgebra with trivial centre. -/
noncomputable def evenRootPairing (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (hz : ∀ x : L, g.bracket x = 0 → x = 0) :
    RootPairing (g.rootSet H 0) K (Dual K H) H :=
  have : Finite (g.rootSet H 0) := finite_rootSet g H 0
  RootPairing.mk' .id (Function.Embedding.subtype _)
    { toFun := fun e ↦ coroot B H e
      inj' := fun e f hef ↦ Subtype.ext (eq_of_coroot_eq hH h
        (hH.weightForm_self_ne_zero h hz e.2.1 e.2.2)
        (hH.weightForm_self_ne_zero h hz f.2.1 f.2.2) hef) }
    (fun e ↦ apply_coroot_self (hH.weightForm_self_ne_zero h hz e.2.1 e.2.2))
    (by
      rintro e - ⟨f, rfl⟩
      exact ⟨⟨_, sub_smul_mem_rootSet hH h hz e.2 f.2⟩, rfl⟩)
    (by
      rintro e - ⟨f, rfl⟩
      exact ⟨⟨_, sub_smul_mem_rootSet hH h hz e.2 f.2⟩,
        coroot_sub_smul hH h (hH.weightForm_self_ne_zero h hz e.2.1 e.2.2)⟩)

/-- **The Cartan integers of two even roots.**  The values of two even roots on each other's coroots
are integers of the same sign, and if both are `2`, respectively `-2`, then the roots are equal,
respectively opposite; otherwise their product is at most `3`. -/
theorem cartan_mem_of_mem_rootSet (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (hz : ∀ x : L, g.bracket x = 0 → x = 0) {e f : Dual K H} (he : e ∈ g.rootSet H 0)
    (hf : f ∈ g.rootSet H 0) (hne : e ≠ f) (hne' : e ≠ -f) :
    ∃ m n : ℤ, e (coroot B H f) = m ∧ f (coroot B H e) = n ∧
      (m, n) ∈ ({(0, 0), (1, 1), (-1, -1), (1, 2), (2, 1), (-1, -2), (-2, -1), (1, 3), (3, 1),
        (-1, -3), (-3, -1)} : Set (ℤ × ℤ)) := by
  have : Finite (g.rootSet H 0) := finite_rootSet g H 0
  let P := evenRootPairing hH h hz
  have h1 : P.IsCrystallographic := ⟨fun i j ↦ by
    obtain ⟨n, hn⟩ := hH.exists_int_apply_coroot h hz j.2.1 j.2.2
      (weightSpace_ne_bot_of_mem_rootSet i.2)
    exact ⟨n, hn.symm⟩⟩
  have h2 : P.IsReduced := by
    refine P.isReduced_iff'.2 fun i j hij hlin ↦ ?_
    obtain ⟨c, hc⟩ : ∃ c : K, c • i.1 = j.1 := by
      by_contra! hcon
      exact hlin ((LinearIndependent.pair_iff' i.2.1).2 hcon)
    have hc0 : c ≠ 0 := fun h0 ↦ j.2.1 (by rw [← hc, h0, zero_smul])
    rcases hH.eq_one_or_eq_neg_one_of_smul h hz i.2.1 i.2.2 hc0 (by
      rw [hc]
      exact j.2.2) with h3 | h3
    · exact absurd (Subtype.ext (by rw [← hc, h3, one_smul])) hij
    · change i.1 = -j.1
      rw [← hc, h3, neg_one_smul K i.1, neg_neg]
  have h3 := P.pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed' ⟨e, he⟩ ⟨f, hf⟩ hne hne'
  exact ⟨_, _, (P.algebraMap_pairingIn ℤ ⟨e, he⟩ ⟨f, hf⟩).symm,
    (P.algebraMap_pairingIn ℤ ⟨f, hf⟩ ⟨e, he⟩).symm, h3⟩

end ComparisonTheorems.BasicClassical
