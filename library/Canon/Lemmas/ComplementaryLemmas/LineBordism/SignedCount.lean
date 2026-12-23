/-
The signed count of the points at the ends of a bordism.
-/
import Canon.Lemmas.ComplementaryLemmas.CylinderHeight
import Canon.Bordism.Category
import Canon.Lemmas.ComplementaryLemmas.LineBordism.Collars
import Canon.Lemmas.ComplementaryLemmas.LineBordism.GluedUnique
import Canon.Lemmas.ComplementaryLemmas.LineBordism.Glued
import Canon.Lemmas.ComplementaryLemmas.LineBordism.Uncollared
import Canon.Lemmas.Bordism.SignedCountInvariant

/-!
# The signed count of directed points

## Main definitions

* `ComplementaryLemmas.LineBordism.count Y`: the signed count of the points of an object.

## Main results

* `ComplementaryLemmas.LineBordism.count_dual`: the signed count of the dual.
-/

open Bordism BordismB

noncomputable section

namespace ComplementaryLemmas.LineBordism

/-- The group `SO(1)` has one element. -/
theorem subsingleton_specialOrthogonalGroup :
    Subsingleton (Matrix.specialOrthogonalGroup (Fin 1) ℝ) := ⟨fun A B ↦ by
  have h (C : Matrix.specialOrthogonalGroup (Fin 1) ℝ) : (C : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = 1 :=
    (Matrix.det_fin_one _).symm.trans (Matrix.mem_specialOrthogonalGroup_iff.1 C.2).2
  refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, h, h]⟩

variable {G : Type} [Group G] [TopologicalSpace G] [Subsingleton G]
  {ρ : G →ₜ* Matrix.orthogonalGroup (Fin 1) ℝ} {ι κ : Type}
  {Y₀ : ι → HnObject.{0} ρ} {Y₁ : κ → HnObject.{0} ρ}

attribute [local instance] finite_time

/-- The number of positive points of an object minus that of the negative ones. -/
def count (Y : HnObject.{0} ρ) : ℤ :=
  ∑ᶠ y : Y.time ⁻¹' {0}, (sign Y y : ℤ)

/-- An object with one point counts `1` or `-1`. -/
theorem count_eq_one_or (Y : HnObject.{0} ρ) [Unique (Y.time ⁻¹' {0})] :
    count Y = 1 ∨ count Y = -1 := by
  rw [count, finsum_unique]
  exact (Int.units_eq_one_or _).imp (congrArg Units.val) (congrArg Units.val)

/-- Reversing the arrow of time changes the signed count. -/
theorem count_dual (Y : HnObject.{0} ρ) : count Y.dual = -count Y := by
  refine (finsum_congr fun y : Y.time ⁻¹' {0} ↦ ?_).trans (finsum_neg_distrib _)
  have h : sign Y.dual y = 1 ↔ ¬ sign Y y = 1 := (sign_eq_one_iff (Y := Y.dual)).trans
    ((pointsForward_dual_iff Y y _).trans (not_congr sign_eq_one_iff.symm))
  rcases Int.units_eq_one_or (sign Y y) with h' | h'
  · have h1 : sign Y.dual y = -1 := (Int.units_eq_one_or _).resolve_left fun h1 ↦ h.1 h1 h'
    rw [h']
    exact congrArg Units.val h1
  · have h1 : sign Y.dual y = 1 := h.2 (by rw [h']; decide)
    rw [h']
    exact congrArg Units.val h1

open Classical in
/-- The signs of a family of objects, read off the orientation. -/
theorem finsum_points [Fintype ι] (Y : ι → HnObject.{0} ρ) :
    (∑ᶠ p : (points Y).carrier, if (points Y).orientation.toFun p =
      (Manifold.Orientation.euclidean 0).toFun 0 then (1 : ℤ) else -1) = ∑ a, count (Y a) := by
  have (a : ι) : Fintype ((Y a).time ⁻¹' {0}) := Fintype.ofFinite _
  refine (finsum_congr fun p ↦ ?_).trans ((finsum_eq_sum_of_fintype
    fun p : Σ a, (Y a).time ⁻¹' {0} ↦ (sign (Y p.1) p.2 : ℤ)).trans ?_)
  · rcases Int.units_eq_one_or (sign (Y p.1) p.2) with h | h
    · rw [h]
      exact if_pos (if_pos h)
    · rw [h]
      refine if_neg fun h' ↦ Module.Ray.ne_neg_self _ ((if_neg ?_).symm.trans h').symm
      change ¬ sign (Y p.1) p.2 = 1
      rw [h]
      decide
  · rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun a _ ↦ (finsum_eq_sum_of_fintype _).symm

end ComplementaryLemmas.LineBordism
