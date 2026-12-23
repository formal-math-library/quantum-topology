/-
The divisor of a differential on a curve field.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.Duality.Basic

/-!
# The canonical class

The divisor of a nonzero differential has finite support, because the forms regular everywhere are
dual to the first cohomology of the rings; its degree is `2g - 2`, and the first cohomology of a
divisor has the dimension of the sections of the complementary one.

## Main definitions

* `CurveField.formDivisor`.

## Main results

* `CurveField.finrank_H1_divisorLattice`, `CurveField.degree_formDivisor`.
-/

open AlgebraicSet KaehlerDifferential Module

namespace CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsCurveField k K]
  [CharZero k]

open scoped Classical in
/-- The order of a differential at a place; that of `0` is `0`. -/
noncomputable def formOrder (x : Place k K) (η : Ω[K⁄k]) : ℤ :=
  if h : η ≠ 0 then -(exists_smul_mem_regularForms_iff x h).choose else 0

/-- The multiples regular at a place. -/
theorem smul_mem_regularForms_iff (x : Place k K) {η : Ω[K⁄k]} (hη : η ≠ 0) (f : K) :
    f • η ∈ regularForms x ↔ f ∈ ordGE x (-formOrder x η) := by
  rw [formOrder, dif_pos hη, neg_neg]
  exact (exists_smul_mem_regularForms_iff x hη).choose_spec f

/-- Multiplication by a form, as a map to the differentials. -/
theorem toSpanSingleton_mem_dualForms_iff {η : Ω[K⁄k]} (hη : η ≠ 0) (D : Place k K →₀ ℤ) (f : K) :
    LinearMap.toSpanSingleton K Ω[K⁄k] (f • η) ∈ dualForms (divisorLattice D) ↔
      ∀ x, f ∈ ordGE x (D x - formOrder x η) := by
  refine forall_congr' fun x => ⟨fun h => ?_, fun h v hv => ?_⟩
  · obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one x
    have hmem : π ^ (-D x) ∈ divisorLattice D x := Or.inr (by rw [ord_zpow, hπ]; omega)
    have h' := h _ hmem
    rw [LinearMap.toSpanSingleton_apply, smul_smul, smul_mem_regularForms_iff x hη] at h'
    rcases eq_or_ne f 0 with rfl | hf
    · exact zero_mem _
    have := h'.resolve_left (mul_ne_zero (zpow_ne_zero _ hπ0) hf)
    rw [ord_mul x (zpow_ne_zero _ hπ0) hf, ord_zpow, hπ] at this
    exact Or.inr (by omega)
  · rw [LinearMap.toSpanSingleton_apply, smul_smul, smul_mem_regularForms_iff x hη]
    have := mul_mem_ordGE hv h
    rwa [show -D x + (D x - formOrder x η) = -formOrder x η by ring] at this

/-- **A differential has finitely many zeros and poles.** -/
theorem finite_setOf_formOrder_ne_zero (η : Ω[K⁄k]) :
    {x : Place k K | formOrder x η ≠ 0}.Finite := by
  classical
  by_cases hη : η = 0
  · exact Set.finite_empty.subset fun x hx => hx (by rw [formOrder, dif_neg (not_not.2 hη)])
  set B := (finite_setOf_notMem_regularForms η).toFinset
  have hpos : ∀ x ∉ B, 0 ≤ formOrder x η := fun x hx => by
    have h : (1 : K) ∈ ordGE x (-formOrder x η) := by
      rw [← smul_mem_regularForms_iff x hη, one_smul]
      exact not_not.1 fun h => hx ((finite_setOf_notMem_regularForms η).mem_toFinset.2 h)
    simpa [mem_ordGE] using h
  refine (B.finite_toSet.union (s := ↑B) (t := {x | x ∉ B ∧ 0 < formOrder x η}) ?_).subset
    fun x hx => (em (x ∈ B)).imp id fun h => ⟨h, lt_of_le_of_ne (hpos x h) (Ne.symm hx)⟩
  refine Set.not_infinite.1 fun hinf => ?_
  obtain ⟨S, hS, hcard⟩ := hinf.exists_subset_card_eq
    (2 * genus k K + (∑ x ∈ B, formOrder x η).natAbs + 1)
  have hdisj : Disjoint B S := Finset.disjoint_right.2 fun x hx => (hS hx).1
  let D : Place k K →₀ ℤ := Finsupp.onFinset (B ∪ S)
    (fun x => if x ∈ B then formOrder x η else if x ∈ S then 1 else 0) fun x hx => by
      by_contra h; simp only [Finset.mem_union, not_or] at h; simp [h.1, h.2] at hx
  have hD : ∀ x, D x ≤ formOrder x η := fun x => by
    simp only [D, Finsupp.onFinset_apply]
    split_ifs with h1 h2
    · exact le_rfl
    · exact (hS h2).2
    · exact hpos x h1
  have hdeg : degree D = (∑ x ∈ B, formOrder x η) + S.card := by
    rw [degree, Finsupp.sum, Finset.sum_subset (Finsupp.support_onFinset_subset)
      fun x _ hx => Finsupp.notMem_support_iff.1 hx, Finset.sum_union hdisj]
    congr 1
    · exact Finset.sum_congr rfl fun x hx => by simp [hx]
    · rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
      exact Finset.sum_congr rfl fun x hx => by simp [(hS hx).1, hx]
  let T : H0 (divisorLattice D) →ₗ[k] dualForms (divisorLattice (0 : Place k K →₀ ℤ)) :=
    { toFun := fun f => ⟨LinearMap.toSpanSingleton K Ω[K⁄k] (f.1 • η),
        (toSpanSingleton_mem_dualForms_iff hη 0 f.1).2 fun x =>
          (mem_H0.1 f.2 x).imp_right fun h => le_trans (by simp [hD x]) h⟩
      map_add' := fun f g => Subtype.ext (LinearMap.ext_ring (by simp [add_smul]))
      map_smul' := fun c f => Subtype.ext (LinearMap.ext_ring (by simp [smul_assoc])) }
  have hT : Function.Injective T := fun f g h => Subtype.ext (smul_left_injective K hη (by
    simpa [T] using LinearMap.congr_fun (congrArg Subtype.val h) (1 : K)))
  have hL := isLatticeFamily_divisorLattice (0 : Place k K →₀ ℤ)
  have := hL.isFiniteFamily.2
  have := (isLatticeFamily_divisorLattice D).isFiniteFamily.1
  have : Module.Finite k (dualForms (divisorLattice (0 : Place k K →₀ ℤ))) :=
    Module.Finite.equiv (LinearEquiv.ofBijective _ (bijective_dualityPairing hL)).symm
  have hle := LinearMap.finrank_le_finrank_of_injective hT
  rw [finrank_dualForms hL, show divisorLattice (0 : Place k K →₀ ℤ) = regular from
    funext fun x => by simp [divisorLattice, ordGE_zero]] at hle
  have hchi := chi_divisorLattice D
  rw [chi, hdeg, hcard] at hchi
  have hg : finrank k (H1 (regular : Place k K → Submodule k K)) = genus k K := rfl
  omega

/-- The divisor of a differential. -/
noncomputable def formDivisor (η : Ω[K⁄k]) : Place k K →₀ ℤ :=
  Finsupp.ofSupportFinite (fun x => formOrder x η) (finite_setOf_formOrder_ne_zero η)

/-- The coefficients of the divisor of a differential. -/
@[simp]
theorem formDivisor_apply (η : Ω[K⁄k]) (x : Place k K) : formDivisor η x = formOrder x η :=
  rfl

/-- **The first cohomology of a divisor has the dimension of the complementary sections.** -/
theorem finrank_H1_divisorLattice {η : Ω[K⁄k]} (hη : η ≠ 0) (D : Place k K →₀ ℤ) :
    finrank k (H1 (divisorLattice D)) =
      finrank k (H0 (divisorLattice (formDivisor η - D))) := by
  rw [← finrank_dualForms (isLatticeFamily_divisorLattice D)]
  have hmem : ∀ f, f ∈ H0 (divisorLattice (formDivisor η - D)) ↔
      LinearMap.toSpanSingleton K Ω[K⁄k] (f • η) ∈ dualForms (divisorLattice D) := fun f => by
    simp [toSpanSingleton_mem_dualForms_iff hη, mem_H0, divisorLattice]
  let T : H0 (divisorLattice (formDivisor η - D)) →ₗ[k] dualForms (divisorLattice D) :=
    { toFun := fun f => ⟨LinearMap.toSpanSingleton K Ω[K⁄k] (f.1 • η), (hmem f.1).1 f.2⟩
      map_add' := fun f g => Subtype.ext (LinearMap.ext_ring (by simp [add_smul]))
      map_smul' := fun c f => Subtype.ext (LinearMap.ext_ring (by simp [smul_assoc])) }
  refine (LinearEquiv.ofBijective T
    ⟨fun f g h => Subtype.ext (smul_left_injective K hη (by
      simpa [T] using LinearMap.congr_fun (congrArg Subtype.val h) (1 : K))),
    fun φ => ?_⟩).finrank_eq.symm
  obtain ⟨f, hf⟩ := exists_smul_eq_of_ne_zero hη (φ.1 1)
  have hφ : LinearMap.toSpanSingleton K Ω[K⁄k] (f • η) = φ.1 :=
    LinearMap.ext_ring (by simp [hf])
  exact ⟨⟨f, (hmem f).2 (hφ ▸ φ.2)⟩, Subtype.ext hφ⟩

/-- **The canonical degree is `2g - 2`.** -/
theorem degree_formDivisor {η : Ω[K⁄k]} (hη : η ≠ 0) :
    degree (formDivisor η) = 2 * genus k K - 2 := by
  have h0 : divisorLattice (0 : Place k K →₀ ℤ) = regular :=
    funext fun x => by simp [divisorLattice, ordGE_zero]
  have h1 := finrank_H1_divisorLattice hη 0
  have h2 := finrank_H1_divisorLattice hη (formDivisor η)
  rw [sub_zero, h0] at h1
  rw [sub_self, h0, finrank_H0_regular] at h2
  have h3 := chi_divisorLattice (formDivisor η)
  have hg : finrank k (H1 (regular : Place k K → Submodule k K)) = genus k K := rfl
  rw [chi, h2, ← h1] at h3
  omega

end CurveField
