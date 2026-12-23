/-
The Virasoro relations of a free Majorana fermion.
-/
import Canon.Algebra.Vertex.FreeField.Basic
import Canon.Lemmas.ComplementaryLemmas.Majorana.CentralCharge

/-!
# The Virasoro relations of a free Majorana fermion

The states of a sector of a free Majorana fermion are a fermionic Fock space, and its Virasoro modes
are the Virasoro operators of this space.

## Main results

* `ComplementaryLemmas.Majorana.isFock`, `ComplementaryLemmas.Majorana.isVirasoro`
* `ComplementaryLemmas.Majorana.virasoroMode_mode_smul`: the fermion is primary of weight `1/2`.
* `ComplementaryLemmas.Majorana.virasoroMode_mul_sub`: the Virasoro relations with central charge `1/2`.
* `ComplementaryLemmas.Majorana.parity_mul_virasoroMode`: the Virasoro modes keep the parity.
-/

open MajoranaFermion Finset

noncomputable section

namespace ComplementaryLemmas.Majorana

/-- The mode `ψ_{k+t}` of a sector as an operator on its states. -/
def op (s : FermionSector) (k : ℤ) : Module.End ℂ (SectorSpace s) :=
  DistribSMul.toLinearMap ℂ (SectorSpace s) (mode s k)

/-- The quadratic form of the modes, polarised on two of them. -/
theorem polar_modeForm_single (s : FermionSector) (j k : ℤ) :
    QuadraticMap.polar (modeForm s) (Finsupp.single j 1) (Finsupp.single k 1) =
      if j + k + s.shift = 0 then 1 else 0 := by
  have h : ∀ a b : ℤ, modePairing s (Finsupp.single a 1) (Finsupp.single b 1) =
      if a + b + s.shift = 0 then 1 else 0 := fun a b => by
    rw [modePairing, Finsupp.linearCombination_single, one_smul, Finsupp.lapply_apply,
      Finsupp.single_apply]
    exact if_congr (by omega) rfl rfl
  rw [modeForm, FunLike.coe_smul, QuadraticMap.polar_smul,
    LinearMap.BilinMap.polar_toQuadraticMap, h, h, add_comm k j]
  split_ifs <;> norm_num

/-- **The states of a sector form a fermionic Fock space.** -/
theorem isFock (s : FermionSector) : IsFock s.shift (op s) (vacuum s) where
  anticomm j k := by
    have h := CliffordAlgebra.ι_mul_ι_add_swap (Q := modeForm s) (Finsupp.single j 1)
      (Finsupp.single k 1)
    rw [polar_modeForm_single] at h
    refine LinearMap.ext fun v => ?_
    have h1 := congrArg (fun a : ModeAlgebra s => a • v) h
    simp only [add_smul, mul_smul, algebraMap_smul] at h1
    exact h1
  apply_vacuum k hk := by
    change Submodule.Quotient.mk (mode s k • 1) = (0 : SectorSpace s)
    rw [smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span ⟨k, hk, rfl⟩
  eq_top W h0 h := by
    have hι : ∀ (f : ℤ →₀ ℂ), ∀ v ∈ W, CliffordAlgebra.ι (modeForm s) f • v ∈ W := by
      intro f v hv
      induction f using Finsupp.induction_linear with
      | zero => rw [map_zero, zero_smul]; exact zero_mem _
      | add f g hf hg => rw [map_add, add_smul]; exact add_mem hf hg
      | single k c =>
        rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, smul_assoc]
        exact W.smul_mem c (h k v hv)
    have hx : ∀ x : ModeAlgebra s, x • vacuum s ∈ W := by
      intro x
      induction x using CliffordAlgebra.left_induction with
      | algebraMap r => rw [algebraMap_smul]; exact W.smul_mem r h0
      | add x y hx hy => rw [add_smul]; exact add_mem hx hy
      | ι_mul x m hx => rw [mul_smul]; exact hι m _ hx
    refine eq_top_iff.2 fun v _ => ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    have := hx x
    rwa [vacuum, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one] at this

/-- The terms of the Virasoro modes. -/
theorem virasoroTerm_eq (s : FermionSector) (m k : ℤ) :
    virasoroTerm s m k = term s.shift (op s) m k := by
  have h : (((2 * k + s.shift + 1 : ℤ) : ℂ) / 4) = (2 * k + s.shift + 1 : ℂ) / 4 := by
    push_cast
    rfl
  rw [virasoroTerm, term, h]
  congr 1
  refine LinearMap.ext fun v => (sub_smul _ _ v).trans ?_
  rw [algebraMap_smul, mul_smul]
  rfl

/-- **The Virasoro modes are the Virasoro operators of the Fock space.** -/
theorem isVirasoro (s : FermionSector) : IsVirasoro s.shift (op s) (virasoroMode s) := by
  intro m v R h
  have H : ∀ w : SectorSpace s, ∃ R : ℕ, ∀ k : ℤ, R < k.natAbs → virasoroTerm s m k w = 0 := by
    simp only [virasoroTerm_eq]
    exact (isFock s).exists_term_apply_eq_zero m
  have h1 : virasoroMode s m v = virasoroPartialSum s m (H v).choose v +
      ((if m = 0 ∧ s = .ramond then (16⁻¹ : ℂ) else 0) • (1 : Module.End ℂ (SectorSpace s))) v := by
    simp only [virasoroMode, LinearMap.coe_mk, AddHom.coe_mk, dif_pos H]
  have h2 : ∀ R R' : ℕ, R ≤ R' → (∀ k : ℤ, R < k.natAbs → virasoroTerm s m k v = 0) →
      ∑ k ∈ Icc (-(R : ℤ)) R, virasoroTerm s m k v =
        ∑ k ∈ Icc (-(R' : ℤ)) R', virasoroTerm s m k v := fun R R' hR hv =>
    sum_subset (Icc_subset_Icc (by omega) (by omega)) fun k _ hk => hv k (by
      rw [mem_Icc] at hk
      omega)
  have h3 : (if m = 0 ∧ s = .ramond then (16⁻¹ : ℂ) else 0) =
      if m = 0 then vacuumEnergy s.shift else 0 := by
    rw [ite_and, vacuumEnergy]
    cases s <;> rfl
  simp only [← virasoroTerm_eq] at h ⊢
  rw [h1, virasoroPartialSum, LinearMap.sum_apply, h2 _ _ (le_max_left _ R) (H v).choose_spec,
    h2 _ _ (le_max_right (H v).choose R) h, h3]
  rfl

variable {s : FermionSector}

/-- The modes are indexed by the integers or by the half-integers. -/
theorem shift_eq (s : FermionSector) : s.shift = 0 ∨ s.shift = 1 := by
  cases s
  exacts [Or.inr rfl, Or.inl rfl]

/-- **The fermion is primary of weight `1/2`**: `[L_m, ψ_r] = -(m/2 + r) ψ_{m+r}`. -/
theorem virasoroMode_mode_smul (m k : ℤ) (v : SectorSpace s) :
    virasoroMode s m (mode s k • v) - mode s k • virasoroMode s m v =
      -((m / 2 + k + s.shift / 2 : ℂ) • mode s (m + k) • v) :=
  congrArg (fun T => T v) ((isFock s).virasoro_mul_sub (isVirasoro s) m k)

/-- **The Virasoro relations** with central charge `1/2`. -/
theorem virasoroMode_mul_sub (s : FermionSector) (m n : ℤ) :
    virasoroMode s m * virasoroMode s n - virasoroMode s n * virasoroMode s m =
      ((m : ℂ) - n) • virasoroMode s (m + n) +
        (if m + n = 0 then ((m : ℂ) ^ 3 - m) / 24 else 0) • 1 :=
  (isFock s).virasoro_mul_virasoro_sub (isVirasoro s) (shift_eq s) m n

/-- The modes are odd: they anticommute with the parity. -/
theorem parity_mode_smul (k : ℤ) (v : SectorSpace s) :
    parity s (mode s k • v) = -(mode s k • parity s v) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  change (Submodule.Quotient.mk (CliffordAlgebra.involute (mode s k * x)) : SectorSpace s) =
    -Submodule.Quotient.mk (mode s k * CliffordAlgebra.involute x)
  rw [map_mul, mode, CliffordAlgebra.involute_ι, neg_mul, Submodule.Quotient.mk_neg]

/-- **The Virasoro modes keep the parity.** -/
theorem parity_mul_virasoroMode (s : FermionSector) (m : ℤ) :
    parity s * virasoroMode s m = virasoroMode s m * parity s := by
  refine (isFock s).commute_virasoro (isVirasoro s) (fun j k => LinearMap.ext fun v => ?_) m
  change parity s (mode s j • mode s k • v) = mode s j • mode s k • parity s v
  rw [parity_mode_smul, parity_mode_smul, smul_neg, neg_neg]

end ComplementaryLemmas.Majorana
