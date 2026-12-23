/-
Tests for the internal symmetry group.
-/
import Canon.AlgebraicTopology.TQFT.SymmetryType.Stabilization.Sanity
import Canon.AlgebraicTopology.TQFT.SymmetryType.InternalSymmetry
import Canon.Lemmas.SymmetryType.Consequences

/-!
# Tests for the internal symmetry group

The groups `O(n)` and `SO(n)` have no internal symmetries, and the group `{±1}` with the trivial
homomorphism to `O(1)` has only internal symmetries.  The internal symmetry group consists of the
elements that fix every vector of `ℝⁿ`; it is a closed normal subgroup, hence compact; every
Lorentzian real form carries it onto the kernel of the Lorentz group; and it is the same in all
dimensions of a stabilization.
-/

namespace SymmetryType.InternalSanity

open Matrix

/-! ### Examples -/

/-- The symmetry type `O(n)` has no internal symmetries. -/
theorem internalSymmetryGroup_full (n : ℕ) : (SymmetryType.full n).internalSymmetryGroup = ⊥ :=
  MonoidHom.ker_id

/-- The symmetry type `SO(n)` has no internal symmetries. -/
theorem internalSymmetryGroup_special (n : ℕ) :
    (SymmetryType.special n).internalSymmetryGroup = ⊥ :=
  (MonoidHom.ker_eq_bot_iff _).2 (specialOrthogonalGroup.toOrthogonalGroup_injective n)

/-- A symmetry type in dimension `1` on the group `{±1}` all of whose elements are internal
symmetries. -/
theorem exists_internalSymmetryGroup_eq_top :
    ∃ S : SymmetryType 1 ℤˣ, S.internalSymmetryGroup = ⊤ := by
  obtain ⟨S, hS⟩ := DefsSanity.exists_symmetryType_ρ_eq_one
  refine ⟨S, ?_⟩
  rw [internalSymmetryGroup, hS]
  exact MonoidHom.ker_one

/-- The matrix `-1` of `O(1)` is not an internal symmetry. -/
theorem neg_one_notMem_internalSymmetryGroup_full :
    (-1 : orthogonalGroup (Fin 1) ℝ) ∉ (SymmetryType.full 1).internalSymmetryGroup := by
  rw [internalSymmetryGroup_full, Subgroup.mem_bot]
  intro h
  have h1 := congrArg (fun A : orthogonalGroup (Fin 1) ℝ => (A : Matrix (Fin 1) (Fin 1) ℝ) 0 0) h
  change (-1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 at h1
  simp at h1
  norm_num at h1

/-! ### Properties -/

section

variable {n : ℕ} {H : Type} [Group H] [TopologicalSpace H]

/-- The internal symmetries are the elements that act trivially on spacetime: they fix every
vector of `ℝⁿ`. -/
theorem mem_internalSymmetryGroup_iff_mulVec (S : SymmetryType n H) (h : H) :
    h ∈ S.internalSymmetryGroup ↔
      ∀ v : Fin n → ℝ, (S.ρ h : Matrix (Fin n) (Fin n) ℝ) *ᵥ v = v := by
  constructor
  · intro hh v
    have h1 : S.ρ h = 1 := hh
    rw [h1, OneMemClass.coe_one, one_mulVec]
  · intro hh
    have h1 : (S.ρ h : Matrix (Fin n) (Fin n) ℝ) = 1 :=
      mulVec_injective (funext fun v => (hh v).trans (one_mulVec v).symm)
    exact Subtype.ext h1

/-- The internal symmetry group is a normal subgroup. -/
theorem normal_internalSymmetryGroup (S : SymmetryType n H) : S.internalSymmetryGroup.Normal :=
  MonoidHom.normal_ker S.ρ

/-- The internal symmetry group is closed, hence compact. -/
theorem isCompact_internalSymmetryGroup (S : SymmetryType n H) :
    IsClosed (S.internalSymmetryGroup : Set H) ∧ IsCompact (S.internalSymmetryGroup : Set H) := by
  have h : IsClosed (S.internalSymmetryGroup : Set H) :=
    (isClosed_singleton (x := (1 : orthogonalGroup (Fin n) ℝ))).preimage S.continuous_ρ
  have := S.compactSpace
  exact ⟨h, h.isCompact⟩

/-- Two elements act in the same way on spacetime exactly when they differ by an internal
symmetry. -/
theorem ρ_eq_iff_inv_mul_mem (S : SymmetryType n H) (g h : H) :
    S.ρ g = S.ρ h ↔ g⁻¹ * h ∈ S.internalSymmetryGroup := by
  show S.ρ g = S.ρ h ↔ S.ρ (g⁻¹ * h) = 1
  rw [map_mul, map_inv, inv_mul_eq_one]

/-- Every Lorentzian real form carries the internal symmetry group onto the kernel of `ρ(ℂ)` on
its Lorentz group, which is compact. -/
theorem image_incl_internalSymmetryGroup (S : SymmetryType n H) (R : LorentzianRealForm S.ρ) :
    R.incl '' (S.internalSymmetryGroup : Set H) = {g | g ∈ R.lorentzGroup ∧ R.ρC g = 1} ∧
      IsCompact {g | g ∈ R.lorentzGroup ∧ R.ρC g = 1} := by
  refine ⟨?_, R.isCompact_ker⟩
  ext g
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact (R.ρC_eq_one_iff _).2 ⟨k, hk, rfl⟩
  · intro hg
    obtain ⟨k, hk, rfl⟩ := (R.ρC_eq_one_iff g).1 hg
    exact ⟨k, hk, rfl⟩

/-- In a stabilization the internal symmetry group is the same in all dimensions: the
homomorphism `i_m` carries the one of `H_m` onto the one of `H_{m+1}`, when `(H_m, ρ_m)` and
`(H_{m+1}, ρ_{m+1})` are symmetry types. -/
theorem internalSymmetryGroup_succ {S : SymmetryType n H} (T : S.Stabilization) (k : ℕ)
    (h : Nonempty (LorentzianRealForm (T.ρ k)))
    (h' : Nonempty (LorentzianRealForm (T.ρ (k + 1)))) :
    (T.symmetryType (k + 1) h').internalSymmetryGroup =
      (T.symmetryType k h).internalSymmetryGroup.map (T.incl k) := by
  ext g
  rw [Subgroup.mem_map]
  constructor
  · intro hg
    obtain ⟨h, hh, rfl⟩ := (StabilizationSanity.ρ_eq_one_iff_exists_incl T k g).1 hg
    exact ⟨h, hh, rfl⟩
  · rintro ⟨h, hh, rfl⟩
    exact (StabilizationSanity.ρ_eq_one_iff_exists_incl T k _).2 ⟨h, hh, rfl⟩

/-- The identification of the group of a symmetry type with the first group of a stabilization
carries the internal symmetry group onto the kernel of `ρ_n`. -/
theorem internalSymmetryGroup_map_equiv {S : SymmetryType n H} (T : S.Stabilization) :
    S.internalSymmetryGroup.map T.equiv.toMonoidHom = (T.ρ 0).ker := by
  ext g
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact (T.ρ_equiv h).trans hh
  · intro hg
    refine ⟨T.equiv.symm g, ?_, T.equiv.apply_symm_apply g⟩
    have h1 := T.ρ_equiv (T.equiv.symm g)
    rw [T.equiv.apply_symm_apply] at h1
    exact h1.symm.trans hg

end

end SymmetryType.InternalSanity
