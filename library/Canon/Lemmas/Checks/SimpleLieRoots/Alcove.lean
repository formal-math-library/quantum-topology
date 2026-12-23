/-
The highest short root, the Coxeter number and the Weyl alcove of a simple Lie algebra.
-/
import Canon.Lemmas.Checks.SimpleLieRoots
import Canon.Lemmas.FurtherProofs.LevelVacua.SmallWeights
import Canon.Lemmas.RootSystem.CoxeterNumberBound
import Canon.Lemmas.RootSystem.MarkTwoThree
import Canon.RootSystem.Alcove

/-!
# The Weyl alcove of a simple Lie algebra

Let `L` be a complex simple Lie algebra with a Cartan subalgebra `H` and `( , )` the inner product
on the forms on `H` for which the short roots have square length `2`.  The affine Weyl group at `ℓ`
has the walls `(x + ρ, α) = k ℓ` when the lacing number divides `ℓ`, and `(x + ρ, α^∨) = k ℓ`
otherwise, for the positive roots `α` and the integers `k`.

## Main results

* `IsDatum.eq_highestShortRoot_iff`: the highest short root of the Cartan datum is the short root
  that is a dominant weight.
* `IsDatum.coxeterNumber_eq`: the Coxeter number is `(ρ, φ^∨) + 1` for this root `φ`, with `ρ` half
  the sum of the positive roots.
* `IsDatum.mem_alcove_iff`: the Weyl alcove of the datum is the set of the dominant weights `λ` with
  `(λ + ρ, θ₀) < ℓ`, where `θ₀` is the long dominant root when the lacing number divides `ℓ`, and
  the short one otherwise.
* `IsDatum.mem_alcove_iff_of_dvd`, `IsDatum.mem_alcove_iff_of_not_dvd`: it is the set of the weights
  strictly between the walls with `k = 0` and those with `k = 1`.
-/

noncomputable section

open Module LieAlgebra LieAlgebra.IsKilling QuantumGroup QuantumGroup.CartanDatum
open scoped ComplexOrder

namespace Checks.SimpleLieRoots

variable {I : Type*} [Fintype I] {C : CartanDatum I} {y : I → ℤ} {ℓ : ℕ}

/-- A weight is dominant when its sum with `ρ` has positive inner products with the positive
roots. -/
theorem isDominant_iff_forall_form_pos :
    C.IsDominant y ↔ ∀ β ∈ C.positiveRoots, 0 < C.form β (y + C.rho) := by
  classical
  refine ⟨fun hy β hβ => C.form_pos hβ.2 (ne_zero_of_mem_roots hβ.1) fun i =>
    add_pos_of_nonneg_of_pos (hy i) zero_lt_one, fun hy i => ?_⟩
  have h1 := hy _ ⟨C.single_mem_roots i, Pi.single_nonneg.2 zero_le_one⟩
  rw [C.form_single_left, mul_pos_iff_of_pos_left (by exact_mod_cast C.d_pos i)] at h1
  exact Int.lt_add_one_iff.1 h1

/-- When the lacing number divides `ℓ`, the Weyl alcove at `ℓ` is the set of the dominant weights
`y` with `(y + ρ, θ) < ℓ` for the highest root `θ`. -/
theorem mem_alcove_iff_form_highestRoot (hC : C.IsSimple) (hD : C.lacingNumber ∣ ℓ) :
    y ∈ C.alcove ℓ ↔ C.IsDominant y ∧ C.form C.highestRoot (y + C.rho) < ℓ := by
  classical
  have hθ := hC.1.isGreatest_highestRoot hC.2.1
  have h1 := C.corootPairing_mul_rootNorm hθ.1 (y + C.rho)
  have hpos := hC.1 _ (ne_zero_of_mem_roots hθ.1)
  rw [hC.rootNorm_highestRoot] at h1 hpos
  obtain ⟨n, rfl⟩ := hD
  rw [alcove, if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left n (by omega), alcoveOf,
    Set.mem_ofPred_eq, show C.form C.highestRoot (y + C.rho) =
      C.lacingNumber * C.corootPairing C.highestRoot (y + C.rho) by linarith]
  push_cast
  rw [mul_lt_mul_iff_right₀ (by omega)]
  exact ⟨fun h => h.2.2, fun h => ⟨hC.1, hC.2.1, h⟩⟩

/-- When the lacing number does not divide `ℓ`, the Weyl alcove at `ℓ` is the set of the dominant
weights `y` with `(y + ρ, φ^∨) < ℓ` for the highest short root `φ`. -/
theorem mem_alcove_iff_corootPairing (hC : C.IsSimple) (hD : ¬ C.lacingNumber ∣ ℓ) :
    y ∈ C.alcove ℓ ↔
      C.IsDominant y ∧ C.corootPairing C.highestShortRoot (y + C.rho) < ℓ := by
  rw [alcove, if_neg hD, alcoveOf, Set.mem_ofPred_eq]
  exact ⟨fun h => h.2.2, fun h => ⟨hC.1, hC.2.1, h⟩⟩

namespace IsDatum

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsSimple ℂ L]
  {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra] {b : (rootSystem H).Base}
  {e : I ≃ b.support} {B : (rootSystem H).InvariantForm} (h : IsDatum e B C)
include h

/-- The datum is that of a simple Lie algebra. -/
theorem isSimple : C.IsSimple :=
  ⟨isFiniteType h.cartan, isIndecomposable h.cartan, h.short⟩

/-- A condition on the positive roots in the terms of their coefficients on the simple roots. -/
theorem forall_isPos_iff {P : H.root → Prop} {Q : (I → ℤ) → Prop}
    (hPQ : ∀ α β, (rootSystem H).root α = ∑ i, β i • (rootSystem H).root (e i : H.root) →
      (P α ↔ Q β)) : (∀ α, b.IsPos α → P α) ↔ ∀ β ∈ C.positiveRoots, Q β := by
  obtain ⟨w, hw⟩ := exists_weightHom H e
  refine ⟨fun hP β hβ => ?_, fun hQ α hα => ?_⟩
  · obtain ⟨α, hpos, hα⟩ := (h.mem_positiveRoots_iff β).1 hβ
    exact (hPQ α β hα).1 (hP α hpos)
  · obtain ⟨β, hβ, -⟩ := exists_toWeight_eq_root hw h.cartan α
    have hα' := hβ.symm.trans (weightHom_toWeight hw h.cartan β)
    exact (hPQ α β hα').2 (hQ β ((h.mem_positiveRoots_iff β).2 ⟨α, hα, hα'⟩))

/-- A weight is dominant when its inner products with the simple roots are not negative. -/
theorem isDominant_iff {l : Dual ℂ H}
    (hl : ∀ i, l ((rootSystem H).coroot (e i : H.root)) = y i) :
    C.IsDominant y ↔ ∀ i, 0 ≤ B.form l ((rootSystem H).root (e i : H.root)) := by
  classical
  refine forall_congr' fun i => ?_
  have h1 := h.form_eq (Pi.single i 1) hl
  rw [C.form_single_left, Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj => by
    rw [Pi.single_eq_of_ne hj, zero_smul], Pi.single_eq_same, one_smul] at h1
  rw [h1, Int.cast_nonneg_iff, mul_nonneg_iff_of_pos_left (by exact_mod_cast C.d_pos i)]

/-- The highest short root of the datum is the one short root that is a dominant weight. -/
theorem eq_highestShortRoot_iff {α : H.root} {β : I → ℤ}
    (hα : (rootSystem H).root α = ∑ i, β i • (rootSystem H).root (e i : H.root)) :
    β = C.highestShortRoot ↔
      (∀ γ, B.form ((rootSystem H).root α) ((rootSystem H).root α) ≤
        B.form ((rootSystem H).root γ) ((rootSystem H).root γ)) ∧
      ∀ i, 0 ≤ B.form ((rootSystem H).root α) ((rootSystem H).root (e i : H.root)) := by
  classical
  obtain ⟨w, hw⟩ := exists_weightHom H e
  have hfin := isFiniteType h.cartan
  have hφ := hfin.isGreatest_highestShortRoot (isIndecomposable h.cartan)
  have hshort : (∀ γ, B.form ((rootSystem H).root α) ((rootSystem H).root α) ≤
      B.form ((rootSystem H).root γ) ((rootSystem H).root γ)) ↔ β ∈ C.shortRoots := by
    rw [h.form_root hα]
    refine ⟨fun hle => ⟨(h.mem_roots_iff β).2 ⟨α, hα⟩, fun γ hγ => ?_⟩, fun hβ α' => ?_⟩
    · obtain ⟨α', hα'⟩ := (h.mem_roots_iff γ).1 hγ
      have h1 := hle α'
      rw [h.form_root hα'] at h1
      exact_mod_cast h1
    · obtain ⟨γ, hγ, -⟩ := exists_toWeight_eq_root hw h.cartan α'
      have hα' := hγ.symm.trans (weightHom_toWeight hw h.cartan γ)
      rw [h.form_root hα']
      exact_mod_cast hβ.2 γ ((h.mem_roots_iff γ).2 ⟨α', hα'⟩)
  rw [hshort, ← h.isDominant_iff fun i => by
    rw [hα, ← weightHom_toWeight hw h.cartan]
    exact hw (C.toWeight β) i]
  have hφdom := hfin.toWeight_highestShortRoot_nonneg C (isIndecomposable h.cartan)
  refine ⟨fun hβ => hβ ▸ ⟨hφ.1, hφdom⟩, fun ⟨hβ, hdom⟩ => ?_⟩
  have hnorm := le_antisymm (hβ.2 _ hφ.1.1) (hφ.1.2 _ hβ.1)
  have h1 := C.form_nonneg (sub_nonneg.2 (hφ.2 hβ)) (show 0 ≤ C.toWeight β from hdom)
  rw [form_sub_left] at h1
  have h2 : C.rootNorm (C.highestShortRoot - β) ≤ 0 := by
    rw [rootNorm_sub, ← hnorm]
    unfold rootNorm
    linarith
  by_contra hne
  exact (hfin _ (sub_ne_zero.2 (Ne.symm hne))).not_ge h2

open scoped Classical in
/-- Half the sum of the positive roots has the value `1` at every simple coroot. -/
theorem halfSum_apply_coroot (i : I) :
    ((2⁻¹ : ℂ) • ∑ α : H.root with b.IsPos α, (rootSystem H).root α)
      ((rootSystem H).coroot (e i : H.root)) = C.rho i := by
  obtain ⟨w, hw⟩ := exists_weightHom H e
  have hfin := isFiniteType h.cartan
  rw [← hw, ← sum_positiveRoots_eq hw h.cartan hfin fun l => l, ← map_sum,
    ← finsum_mem_eq_finite_toFinset_sum _ hfin.finite_positiveRoots,
    hfin.finsum_toWeight_positiveRoots, map_nsmul, two_nsmul, ← two_smul ℂ, smul_smul]
  norm_num

open scoped Classical in
/-- The Coxeter number is `ρ(H_φ) + 1`, where `φ` is the short root that is a dominant weight, with
the coroot `H_φ`, and `ρ` is half the sum of the positive roots. -/
theorem coxeterNumber_eq {φ : H.root}
    (hshort : ∀ γ, B.form ((rootSystem H).root φ) ((rootSystem H).root φ) ≤
      B.form ((rootSystem H).root γ) ((rootSystem H).root γ))
    (hdom : ∀ i, 0 ≤ B.form ((rootSystem H).root φ) ((rootSystem H).root (e i : H.root))) :
    (C.coxeterNumber : ℂ) =
      ((2⁻¹ : ℂ) • ∑ α : H.root with b.IsPos α, (rootSystem H).root α) ((rootSystem H).coroot φ) +
        1 := by
  obtain ⟨w, hw⟩ := exists_weightHom H e
  obtain ⟨β, hβ, -⟩ := exists_toWeight_eq_root hw h.cartan φ
  have hφ := hβ.symm.trans (weightHom_toWeight hw h.cartan β)
  obtain rfl := (h.eq_highestShortRoot_iff hφ).2 ⟨hshort, hdom⟩
  have h1 := (isFiniteType h.cartan).one_le_corootPairing_highestShortRoot_rho
    (isIndecomposable h.cartan)
  rw [dual_ext_simpleCoroots e fun i => (h.halfSum_apply_coroot i).trans (hw C.rho i).symm,
    weightHom_coroot hw h.cartan ((h.mem_roots_iff _).2 ⟨φ, hφ⟩) hβ, coxeterNumber]
  have h2 := Int.toNat_of_nonneg (zero_le_one.trans h1)
  push_cast
  rw [← Int.cast_natCast, h2]

variable {l : Dual ℂ H} (hl : ∀ i, l ((rootSystem H).coroot (e i : H.root)) = y i)
include hl

open scoped Classical in
/-- The values of `λ + ρ` at the simple coroots. -/
theorem add_halfSum_apply_coroot (i : I) :
    (l + (2⁻¹ : ℂ) • ∑ α : H.root with b.IsPos α, (rootSystem H).root α)
      ((rootSystem H).coroot (e i : H.root)) = (y + C.rho) i := by
  rw [LinearMap.add_apply, hl, h.halfSum_apply_coroot, Pi.add_apply, Int.cast_add]

open scoped Classical in
/-- The Weyl alcove of the datum at `ℓ` is the set of the dominant weights `λ` whose inner product
`(λ + ρ, θ₀)` is less than `ℓ`.  Here `θ₀` is the root that is a dominant weight and that is long
when the lacing number divides `ℓ`, and short otherwise. -/
theorem mem_alcove_iff {θ₀ : H.root}
    (hlength : ∀ γ, if C.lacingNumber ∣ ℓ then
        B.form ((rootSystem H).root γ) ((rootSystem H).root γ) ≤
          B.form ((rootSystem H).root θ₀) ((rootSystem H).root θ₀)
      else B.form ((rootSystem H).root θ₀) ((rootSystem H).root θ₀) ≤
        B.form ((rootSystem H).root γ) ((rootSystem H).root γ))
    (hdom : ∀ i, 0 ≤ B.form ((rootSystem H).root θ₀) ((rootSystem H).root (e i : H.root))) :
    y ∈ C.alcove ℓ ↔ (∀ i, 0 ≤ B.form l ((rootSystem H).root (e i : H.root))) ∧
      B.form (l + (2⁻¹ : ℂ) • ∑ α : H.root with b.IsPos α, (rootSystem H).root α)
        ((rootSystem H).root θ₀) < ℓ := by
  obtain ⟨w, hw⟩ := exists_weightHom H e
  obtain ⟨β, hβ, -⟩ := exists_toWeight_eq_root hw h.cartan θ₀
  have hθ := hβ.symm.trans (weightHom_toWeight hw h.cartan β)
  have hC := h.isSimple
  rw [← h.isDominant_iff hl, hθ, h.form_eq β (h.add_halfSum_apply_coroot hl), ← Int.cast_natCast,
    Int.cast_lt]
  split_ifs at hlength with hD
  · rw [(h.eq_highestRoot_iff hθ).2 ⟨hlength, hdom⟩, mem_alcove_iff_form_highestRoot hC hD]
  · have h1 := C.corootPairing_mul_rootNorm (hC.1.isGreatest_highestShortRoot hC.2.1).1.1
      (y + C.rho)
    rw [hC.rootNorm_highestShortRoot] at h1
    rw [(h.eq_highestShortRoot_iff hθ).2 ⟨hlength, hdom⟩, mem_alcove_iff_corootPairing hC hD,
      show C.corootPairing C.highestShortRoot (y + C.rho) =
        C.form C.highestShortRoot (y + C.rho) by linarith]

open scoped Classical in
/-- When the lacing number divides `ℓ`, the Weyl alcove is the set of the weights `λ` with
`0 < (λ + ρ, α) < ℓ` for every positive root `α`. -/
theorem mem_alcove_iff_of_dvd (hD : C.lacingNumber ∣ ℓ) :
    y ∈ C.alcove ℓ ↔ ∀ α : H.root, b.IsPos α →
      0 < B.form (l + (2⁻¹ : ℂ) • ∑ α : H.root with b.IsPos α, (rootSystem H).root α)
        ((rootSystem H).root α) ∧
      B.form (l + (2⁻¹ : ℂ) • ∑ α : H.root with b.IsPos α, (rootSystem H).root α)
        ((rootSystem H).root α) < ℓ := by
  have hC := h.isSimple
  have hθ := hC.1.isGreatest_highestRoot hC.2.1
  obtain ⟨i⟩ := hC.2.1.1
  have hθ0 : C.highestRoot ∈ C.positiveRoots :=
    ⟨hθ.1, (Pi.single_nonneg.2 zero_le_one).trans (hθ.2 (C.single_mem_roots i))⟩
  rw [h.forall_isPos_iff (Q := fun β => 0 < C.form β (y + C.rho) ∧ C.form β (y + C.rho) < ℓ)
    fun α β hα => by
      rw [hα, h.form_eq β (h.add_halfSum_apply_coroot hl), ← Int.cast_natCast, Int.cast_lt,
        Int.cast_pos], mem_alcove_iff_form_highestRoot hC hD]
  refine ⟨fun ⟨h1, h2⟩ β hβ => ⟨isDominant_iff_forall_form_pos.1 h1 β hβ,
    (C.form_le_form_of_le (hθ.2 hβ.1) fun i => (h1 i).trans (by simp [rho])).trans_lt h2⟩,
    fun h1 => ⟨isDominant_iff_forall_form_pos.2 fun β hβ => (h1 β hβ).1, (h1 _ hθ0).2⟩⟩

open scoped Classical in
/-- When the lacing number does not divide `ℓ`, the Weyl alcove is the set of the weights `λ` with
`0 < (λ + ρ, α^∨) < ℓ` for every positive root `α`. -/
theorem mem_alcove_iff_of_not_dvd (hD : ¬ C.lacingNumber ∣ ℓ) :
    y ∈ C.alcove ℓ ↔ ∀ α : H.root, b.IsPos α →
      0 < (l + (2⁻¹ : ℂ) • ∑ α : H.root with b.IsPos α, (rootSystem H).root α)
        ((rootSystem H).coroot α) ∧
      (l + (2⁻¹ : ℂ) • ∑ α : H.root with b.IsPos α, (rootSystem H).root α)
        ((rootSystem H).coroot α) < ℓ := by
  classical
  obtain ⟨w, hw⟩ := exists_weightHom H e
  have hC := h.isSimple
  have hφ := hC.1.isGreatest_highestShortRoot hC.2.1
  have hpos : ∀ β ∈ C.roots, (0 < C.corootPairing β (y + C.rho) ↔ 0 < C.form β (y + C.rho)) :=
    fun β hβ => by
      rw [← mul_pos_iff_of_pos_right (hC.1 β (ne_zero_of_mem_roots hβ)),
        C.corootPairing_mul_rootNorm hβ]
      exact mul_pos_iff_of_pos_left two_pos
  rw [h.forall_isPos_iff (Q := fun β =>
      0 < C.corootPairing β (y + C.rho) ∧ C.corootPairing β (y + C.rho) < ℓ)
    fun α β hα => by
      rw [dual_ext_simpleCoroots e fun i => (h.add_halfSum_apply_coroot hl i).trans (hw _ i).symm,
        weightHom_coroot hw h.cartan ((h.mem_roots_iff β).2 ⟨α, hα⟩)
          ((weightHom_toWeight hw h.cartan β).trans hα.symm), ← Int.cast_natCast, Int.cast_lt,
        Int.cast_pos], mem_alcove_iff_corootPairing hC hD]
  refine ⟨fun ⟨h1, h2⟩ β hβ => ⟨(hpos β hβ.1).2 (isDominant_iff_forall_form_pos.1 h1 β hβ),
    (hC.corootPairing_le_highestShortRoot (fun i => (h1 i).trans (by simp [rho])) hβ.1).trans_lt
      h2⟩, fun h1 => ⟨isDominant_iff_forall_form_pos.2 fun β hβ => (hpos β hβ.1).1 (h1 β hβ).1,
    (h1 _ ⟨hφ.1.1, fun i => (hC.1.highestShortRoot_pos C hC.2.1 i).le⟩).2⟩⟩

end IsDatum

end Checks.SimpleLieRoots
