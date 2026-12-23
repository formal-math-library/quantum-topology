import Canon.GroupTheory.Coxeter.Graph
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.SpecificGroups.Dihedral


namespace CoxeterGraphWidening.FoldedEntry

open DihedralGroup

abbrev u₂ := CoxeterMatrix.infiniteDihedral.toCoxeterSystem

def toDihedral : CoxeterMatrix.infiniteDihedral.Group →* DihedralGroup 0 :=
  u₂.lift ⟨![sr 0, sr 1], by
    intro i i'
    fin_cases i <;> fin_cases i' <;> simp [CoxeterMatrix.infiniteDihedral, sr_mul_sr]⟩

theorem toDihedral_simple (i : Fin 2) : toDihedral (u₂.simple i) = ![sr 0, sr 1] i :=
  u₂.lift_apply_simple _ i

theorem infinite_u₂ : Infinite CoxeterMatrix.infiniteDihedral.Group := by
  refine Infinite.of_injective (fun n : ℤ ↦ (u₂.simple 0 * u₂.simple 1) ^ n) fun m n h ↦ ?_
  have h2 := congrArg toDihedral h
  simp only [map_zpow, map_mul, toDihedral_simple] at h2
  simpa using h2

theorem not_finite_parabolicSubgroup_univ : ¬ Finite (u₂.parabolicSubgroup Set.univ) := by
  rw [CoxeterSystem.parabolicSubgroup, Set.image_univ, u₂.subgroup_closure_range_simple]
  intro hf
  have := infinite_u₂
  have : Finite CoxeterMatrix.infiniteDihedral.Group :=
    Finite.of_equiv _ Subgroup.topEquiv.toEquiv
  exact not_finite CoxeterMatrix.infiniteDihedral.Group

theorem maxEntry_univ : CoxeterMatrix.infiniteDihedral.maxEntry Set.univ Set.univ = ⊤ :=
  top_le_iff.mp (le_iSup₂_of_le 0 (Set.mem_univ _) (le_iSup₂_of_le 1 (Set.mem_univ _)
    (by simp [CoxeterMatrix.entryENat, CoxeterMatrix.infiniteDihedral])))

theorem foldedEntry_univ_zero : u₂.foldedEntry Set.univ {0} = ⊤ := by
  have hU : (Set.univ ∪ {0} : Set (Fin 2)) = Set.univ := Set.univ_union _
  have hne : (Set.univ : Set (Fin 2)) ≠ {0} := by
    intro h
    have := congrArg (fun s : Set (Fin 2) ↦ (1 : Fin 2) ∈ s) h
    simp at this
  simp only [CoxeterSystem.foldedEntry]
  rw [if_neg hne, hU, if_pos not_finite_parabolicSubgroup_univ]

theorem univ_notMem_finiteOrbitParabolics (τ : MulAut CoxeterMatrix.infiniteDihedral.Group) :
    Set.univ ∉ u₂.finiteOrbitParabolics τ :=
  fun h ↦ not_finite_parabolicSubgroup_univ h.2

theorem maxEntry_empty : CoxeterMatrix.infiniteDihedral.maxEntry ∅ {0} = 0 := by
  simp [CoxeterMatrix.maxEntry]

theorem empty_notMem_finiteOrbitParabolics (τ : MulAut CoxeterMatrix.infiniteDihedral.Group) :
    ∅ ∉ u₂.finiteOrbitParabolics τ := by
  rintro ⟨⟨i, hi⟩, -⟩
  have hmem : i ∈ {j | ∃ n : ℤ, (τ ^ n) (u₂.simple i) = u₂.simple j} :=
    ⟨0, by rw [zpow_zero, MulAut.one_apply]⟩
  rw [← hi] at hmem
  exact hmem

theorem orbit_one_zero : ({0} : Set (Fin 2)) =
    {j | ∃ n : ℤ, ((1 : MulAut CoxeterMatrix.infiniteDihedral.Group) ^ n) (u₂.simple 0) =
      u₂.simple j} := by
  ext j
  simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, one_zpow, MulAut.one_apply]
  constructor
  · rintro rfl
    exact ⟨0, rfl⟩
  · rintro ⟨-, hn⟩
    have h2 := congrArg toDihedral hn
    simp only [toDihedral_simple] at h2
    fin_cases j
    · rfl
    · revert h2; decide

theorem finite_parabolicSubgroup_zero : Finite (u₂.parabolicSubgroup {0}) := by
  rw [CoxeterSystem.parabolicSubgroup, Set.image_singleton, ← Subgroup.zpowers_eq_closure]
  have hfo : IsOfFinOrder (u₂.simple 0) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos, by rw [pow_two, u₂.simple_mul_simple_self]⟩
  exact (finite_zpowers.mpr hfo).to_subtype

theorem printed_case : {0} ∈ u₂.finiteOrbitParabolics 1 ∧ u₂.foldedEntry {0} {1} = ⊤ := by
  refine ⟨⟨⟨0, orbit_one_zero⟩, finite_parabolicSubgroup_zero⟩, ?_⟩
  have hU : ({0} ∪ {1} : Set (Fin 2)) = Set.univ := by
    ext i; fin_cases i <;> simp
  have hne : ({0} : Set (Fin 2)) ≠ {1} := by simp
  simp only [CoxeterSystem.foldedEntry]
  rw [if_neg hne, hU, if_pos not_finite_parabolicSubgroup_univ]

end CoxeterGraphWidening.FoldedEntry
