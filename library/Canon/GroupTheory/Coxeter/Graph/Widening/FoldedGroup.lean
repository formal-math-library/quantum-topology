import Canon.GroupTheory.Coxeter.Graph
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.SpecificGroups.Dihedral


namespace CoxeterGraphWidening.FoldedGroup

open DihedralGroup
open scoped Pointwise

abbrev u₂ := CoxeterMatrix.infiniteDihedral.toCoxeterSystem

def toD3 : CoxeterMatrix.infiniteDihedral.Group →* DihedralGroup 3 :=
  u₂.lift ⟨![sr 0, sr 1], by
    intro i i'
    fin_cases i <;> fin_cases i' <;> simp [CoxeterMatrix.infiniteDihedral, sr_mul_sr]⟩

theorem toD3_simple (i : Fin 2) : toD3 (u₂.simple i) = ![sr 0, sr 1] i :=
  u₂.lift_apply_simple _ i

abbrev τ₀ : MulAut CoxeterMatrix.infiniteDihedral.Group := MulAut.conj (u₂.simple 0)

theorem τ₀_notMem_diagramAutGroup : τ₀ ∉ u₂.diagramAutGroup := by
  intro h
  rw [CoxeterSystem.diagramAutGroup, MulAction.mem_stabilizer_iff] at h
  have hmem : τ₀ • u₂.simple 1 ∈ Set.range u₂.simple := by
    rw [← h]; exact Set.smul_mem_smul_set ⟨1, rfl⟩
  obtain ⟨j, hj⟩ := hmem
  have h2 := congrArg toD3 hj
  simp only [MulAut.smul_def, MulAut.conj_apply, map_mul, map_inv, toD3_simple] at h2
  fin_cases j <;> revert h2 <;> decide

theorem orbit_zero : ({0} : Set (Fin 2)) =
    {j | ∃ n : ℤ, (τ₀ ^ n) (u₂.simple 0) = u₂.simple j} := by
  ext j
  simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro rfl
    exact ⟨0, by rw [zpow_zero, MulAut.one_apply]⟩
  · rintro ⟨n, hn⟩
    rw [← map_zpow, MulAut.conj_apply, ((Commute.refl (u₂.simple 0)).zpow_left n).eq,
      mul_inv_cancel_right] at hn
    have h2 := congrArg toD3 hn
    simp only [toD3_simple] at h2
    fin_cases j
    · rfl
    · revert h2; decide

theorem finite_parabolicSubgroup_zero : Finite (u₂.parabolicSubgroup {0}) := by
  rw [CoxeterSystem.parabolicSubgroup, Set.image_singleton, ← Subgroup.zpowers_eq_closure]
  have hfo : IsOfFinOrder (u₂.simple 0) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos, by rw [pow_two, u₂.simple_mul_simple_self]⟩
  exact (finite_zpowers.mpr hfo).to_subtype

theorem zero_mem_finiteOrbitParabolics : {0} ∈ u₂.finiteOrbitParabolics τ₀ :=
  ⟨⟨0, orbit_zero⟩, finite_parabolicSubgroup_zero⟩

def I₀ : u₂.finiteOrbitParabolics τ₀ := ⟨{0}, zero_mem_finiteOrbitParabolics⟩

theorem foldedRelations_τ₀ :
    (FreeGroup.of I₀ * FreeGroup.of I₀) ^ (1 : ℕ) ∈ u₂.foldedRelations τ₀ :=
  ⟨I₀, I₀, 1, by simp [CoxeterSystem.foldedEntry], rfl⟩

theorem foldedGenerator_τ₀_sq : u₂.foldedGenerator τ₀ I₀ ^ 2 = 1 := by
  have h1 := PresentedGroup.one_of_mem foldedRelations_τ₀
  rw [pow_one, map_mul] at h1
  rw [pow_two]
  exact h1

theorem foldedGenerator_τ₀_ne_one : u₂.foldedGenerator τ₀ I₀ ≠ 1 := by
  intro h
  have hrel : ∀ r ∈ u₂.foldedRelations τ₀, FreeGroup.lift (fun _ ↦ (-1 : ℤˣ)) r = 1 := by
    rintro _ ⟨J, J', n, -, rfl⟩
    simp only [map_pow, map_mul, FreeGroup.lift_apply_of, mul_neg, mul_one, neg_neg, one_pow]
  have h1 : PresentedGroup.toGroup hrel (PresentedGroup.of I₀) = 1 := by
    rw [show (PresentedGroup.of I₀ : PresentedGroup (u₂.foldedRelations τ₀)) = 1 from h,
      map_one]
  rw [PresentedGroup.toGroup.of] at h1
  exact absurd h1 (by decide)

theorem one_mem_diagramAutGroup : (1 : MulAut CoxeterMatrix.infiniteDihedral.Group) ∈
    u₂.diagramAutGroup :=
  u₂.diagramAutGroup.one_mem

end CoxeterGraphWidening.FoldedGroup
