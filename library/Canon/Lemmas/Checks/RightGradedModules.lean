/-
Right modules graded by the integers, and by a group that contains them.
-/
import Canon.GradedModule.Opposite
import Canon.GradedModule.RightByGroup

/-!
# Graded right modules

Webster passes from right modules graded by the integers to right modules graded by the complex
numbers.  The first are the case `Λ = ℤ` of `RightGradedModuleCat 𝒜 Λ`, and nothing passes between
degrees whose difference is not an integer.

## Main results

* `Checks.RightGraded.equivalence`: for `Λ = ℤ` the category is that of the graded left modules over
  the opposite algebra.
* `Checks.RightGraded.exists_isCompl`: the components whose degrees differ from `z` by an integer
  add up to a submodule, and so do the others, which is a complement of it.
-/

universe u w

open CategoryTheory GradedModuleCatB MulOpposite

namespace Checks.RightGraded

variable {k : Type w} [CommRing k] {A : Type u} [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}

section Integers

variable [GradedRing 𝒜]

/-- A right module graded by the integers, as a graded left module over the opposite algebra. -/
def toLeft : RightGradedModuleCat 𝒜 ℤ ⥤ GradedModuleCatB (opGrading 𝒜) where
  obj M :=
    { carrier := M
      deg := M.deg
      isInternal := M.isInternal
      smul_mem := fun {i j _ _} ha hm => add_comm j i ▸ M.smul_mem ha hm }
  map f := ⟨f.1, f.2⟩

/-- A graded left module over the opposite algebra, as a right module graded by the integers. -/
def toRight : GradedModuleCatB (opGrading 𝒜) ⥤ RightGradedModuleCat 𝒜 ℤ where
  obj M :=
    { carrier := M
      deg := M.deg
      isInternal := M.isInternal
      smul_mem := fun {n z _ _} ha hm => add_comm n z ▸ M.smul_mem ha hm }
  map f := ⟨f.1, f.2⟩

/-- **Right modules graded by the integers** are the graded left modules over the opposite algebra:
the two categories have the same objects and morphisms. -/
def equivalence : RightGradedModuleCat 𝒜 ℤ ≌ GradedModuleCatB (opGrading 𝒜) where
  functor := toLeft
  inverse := toRight
  unitIso := Iso.refl _
  counitIso := Iso.refl _

end Integers

section Cosets

variable {Λ : Type*} [AddCommGroupWithOne Λ] [DecidableEq Λ] [GradedRing 𝒜]
  (M : RightGradedModuleCat 𝒜 Λ)

/-- The elements with components in a set of degrees that is stable under adding integers form a
submodule. -/
def part (S : Set Λ) (hS : ∀ z ∈ S, ∀ n : ℤ, z + n ∈ S) : Submodule Aᵐᵒᵖ M where
  toAddSubmonoid := (⨆ z ∈ S, M.deg z : AddSubgroup M).toAddSubmonoid
  smul_mem' a x hx := by
    obtain ⟨a, rfl⟩ := op_surjective a
    induction a using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | add a b ha hb => simpa [add_smul] using add_mem ha hb
    | @homogeneous n a =>
      have h : (⨆ z ∈ S, M.deg z : AddSubgroup M) ≤
          (⨆ z ∈ S, M.deg z : AddSubgroup M).comap (DistribSMul.toAddMonoidHom M (op (a : A))) :=
        iSup₂_le fun z hz y hy =>
          AddSubgroup.mem_comap.2 (le_iSup₂ (f := fun z (_ : z ∈ S) => M.deg z) _ (hS z hz n)
            (M.smul_mem a.2 hy))
      exact h hx

/-- A graded module is the direct sum of the components whose degree differs from `z` by an integer
and of all others, and both sums are submodules. -/
theorem exists_isCompl (z : Λ) : ∃ N N' : Submodule Aᵐᵒᵖ M, IsCompl N N' ∧
    (∀ n : ℤ, M.deg (z + n) ≤ N.toAddSubgroup) ∧
      ∀ w, (∀ n : ℤ, w ≠ z + n) → M.deg w ≤ N'.toAddSubgroup := by
  let S : Set Λ := {w | ∃ n : ℤ, w = z + n}
  have hS : ∀ w ∈ S, ∀ n : ℤ, w + n ∈ S := by
    rintro _ ⟨m, rfl⟩ n
    exact ⟨m + n, by push_cast; abel⟩
  have hS' : ∀ w ∈ Sᶜ, ∀ n : ℤ, w + n ∈ Sᶜ := fun w hw n ⟨m, hm⟩ =>
    hw ⟨m - n, by push_cast; rw [add_sub, ← hm]; abel⟩
  have hle (T : Set Λ) (hT : ∀ w ∈ T, ∀ n : ℤ, w + n ∈ T) (w : Λ) (hw : w ∈ T) :
      M.deg w ≤ (part M T hT).toAddSubgroup :=
    le_iSup₂ (f := fun w (_ : w ∈ T) => M.deg w) w hw
  refine ⟨part M S hS, part M Sᶜ hS', ⟨?_, ?_⟩, fun n => hle S hS _ ⟨n, rfl⟩,
    fun w hw => hle Sᶜ hS' w fun ⟨n, hn⟩ => hw n hn⟩
  · have hker (T : Set Λ) (hT : ∀ w ∈ T, ∀ n : ℤ, w + n ∈ T) {w : Λ} (hw : w ∉ T) {x : M}
        (hx : x ∈ part M T hT) : M.proj w x = 0 :=
      (iSup₂_le fun z hz y hy => M.proj_of_mem_ne hy fun h => hw (h ▸ hz) :
        (⨆ z ∈ T, M.deg z : AddSubgroup M) ≤ (M.proj w).ker) hx
    refine Submodule.disjoint_def.2 fun x hx hx' => ?_
    obtain ⟨s, hs⟩ := M.exists_sum_proj x
    rw [← hs s subset_rfl]
    refine Finset.sum_eq_zero fun w _ => ?_
    by_cases hw : w ∈ S
    · exact hker Sᶜ hS' (fun h => h hw) hx'
    · exact hker S hS hw hx
  · refine codisjoint_iff_le_sup.2 fun x _ => ?_
    obtain ⟨s, hs⟩ := M.exists_sum_proj x
    rw [← hs s subset_rfl]
    refine Submodule.sum_mem _ fun w _ => ?_
    by_cases hw : w ∈ S
    · exact le_sup_left (a := part M S hS) (hle S hS w hw (M.proj_mem w x))
    · exact le_sup_right (b := part M Sᶜ hS') (hle Sᶜ hS' w hw (M.proj_mem w x))

end Cosets

end Checks.RightGraded
