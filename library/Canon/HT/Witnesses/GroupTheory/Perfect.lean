import Canon.GroupTheory.Perfect
import Canon.GroupTheory.Perfect.Sanity
import Mathlib.GroupTheory.SpecificGroups.Dihedral

namespace HT.Witnesses.GroupTheory.Perfect

open PerfectSanity DihedralGroup

/-- `A₅` as a point of `Φ S₅`: a perfect closed subgroup of the discrete group `S₅`, which is
neither trivial nor all of `S₅` (`PerfectSanity.alternatingClosed_ne_bot_ne_top`).
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Notations 4.1 (p. 253).
Catalogue: ht-con-the-space-phig-of-perfect-closed-subgroups. -/
def alternatingFivePerfect : PerfectClosedSubgroup DiscreteS5 where
  toClosedSubgroup := alternatingClosed
  isTopologicallyPerfect := isTopologicallyPerfect_iff_isPerfect.mpr <|
    Group.isPerfect_def.mpr <| commutator_alternatingGroup_eq_top (α := Fin 5) (by simp)

/-- The point `A₅` of `Φ S₅` is a nontrivial proper subgroup. -/
theorem alternatingFivePerfect_ne_bot_ne_top :
    alternatingFivePerfect.toClosedSubgroup.toSubgroup ≠ ⊥ ∧
      alternatingFivePerfect.toClosedSubgroup.toSubgroup ≠ ⊤ :=
  alternatingClosed_ne_bot_ne_top

/-- Membership test for the rotation subgroup `π = ℤ/4` of `D₄`. -/
def isRot : DihedralGroup 4 → Bool
  | r _ => true
  | sr _ => false

/-- Membership test for `σ = {1, r²}`. -/
def isEvenRot : DihedralGroup 4 → Bool
  | r i => i.val % 2 == 0
  | sr _ => false

/-- Membership test for `Γσ = {1, r², s, sr²}`. -/
def isEvenIdx : DihedralGroup 4 → Bool
  | r i => i.val % 2 == 0
  | sr i => i.val % 2 == 0

/-- The rotation subgroup `π = ℤ/4 ⊴ D₄`, the kernel of the extension `D₄ → ℤ/2`. -/
def rotations : Subgroup (DihedralGroup 4) where
  carrier := {x | isRot x = true}
  one_mem' := rfl
  mul_mem' := by
    intro a b
    revert a b
    decide
  inv_mem' := by
    intro a
    revert a
    decide

/-- The subgroup `σ = {1, r²} ≤ π`, invariant under the reflection. -/
def evenRotations : Subgroup (DihedralGroup 4) where
  carrier := {x | isEvenRot x = true}
  one_mem' := rfl
  mul_mem' := by
    intro a b
    revert a b
    decide
  inv_mem' := by
    intro a
    revert a
    decide

/-- The subgroup `Γσ = ℤ/2 ⋉ σ = {1, r², s, sr²}` of `D₄`. -/
def evenIndex : Subgroup (DihedralGroup 4) where
  carrier := {x | isEvenIdx x = true}
  one_mem' := rfl
  mul_mem' := by
    intro a b
    revert a b
    decide
  inv_mem' := by
    intro a
    revert a
    decide

/-- Membership in `π` is the Boolean test `isRot`. -/
theorem mem_rotations (x : DihedralGroup 4) : x ∈ rotations ↔ isRot x = true := Iff.rfl

/-- Membership in `σ` is the Boolean test `isEvenRot`. -/
theorem mem_evenRotations (x : DihedralGroup 4) : x ∈ evenRotations ↔ isEvenRot x = true :=
  Iff.rfl

/-- Membership in `Γσ` is the Boolean test `isEvenIdx`. -/
theorem mem_evenIndex (x : DihedralGroup 4) : x ∈ evenIndex ↔ isEvenIdx x = true := Iff.rfl

/-- `π = ℤ/4` is normal in `D₄`. -/
instance rotations_normal : rotations.Normal :=
  ⟨by
    simp only [mem_rotations]
    decide⟩

/-- The split-case model: in `D₄ = ℤ/4 ⋊ ℤ/2`, `{1, r², s, sr²}` is a `π`-complement of
`σ = {1, r²}` for `π = ℤ/4`.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Remark 6.13.
Catalogue: ht-def-pi-complement-of-a-subgroup-in-a-group-extension. -/
theorem dihedralFour_isExtensionComplement :
    rotations.IsExtensionComplement evenRotations evenIndex where
  inf_eq := by
    ext x
    rw [Subgroup.mem_inf, mem_rotations, mem_evenRotations, mem_evenIndex]
    revert x
    decide
  normal := ⟨by
    rintro ⟨a, ha⟩ h ⟨g, hg⟩
    rw [Subgroup.mem_subgroupOf] at h ⊢
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, mem_evenRotations] at h ⊢
    clear ha hg
    revert a g
    decide⟩
  mul_eq := Set.eq_univ_of_forall fun x => Set.mem_mul.mpr <| by
    cases x with
    | r i => exact ⟨1, evenIndex.one_mem, r i, rfl, one_mul _⟩
    | sr i => exact ⟨sr 0, rfl, r i, rfl, by rw [sr_mul_r, zero_add]⟩

/-- The model is non-degenerate: `σ` is neither trivial nor all of `π`, and `Γσ ≠ D₄`. -/
theorem dihedralFour_nondegenerate :
    evenRotations ≠ ⊥ ∧ evenRotations ≠ rotations ∧ evenIndex ≠ ⊤ := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have : (r 2 : DihedralGroup 4) ∈ evenRotations := rfl
    rw [h, Subgroup.mem_bot] at this
    exact absurd this (by decide)
  · have : (r 1 : DihedralGroup 4) ∈ rotations := rfl
    rw [← h, mem_evenRotations] at this
    exact absurd this (by decide)
  · have : (sr 1 : DihedralGroup 4) ∈ (⊤ : Subgroup _) := Subgroup.mem_top _
    rw [← h, mem_evenIndex] at this
    exact absurd this (by decide)

end HT.Witnesses.GroupTheory.Perfect
