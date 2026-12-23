import Canon.Lemmas.ComplementaryLemmas.Endoscopy.ProjectiveTorus
import Mathlib.Algebra.Group.Subgroup.Actions

/-!
# The group `PGL₂(ℂ)` has no outer automorphisms and its points are closed

The outer automorphism group of `PGL₂` is trivial; it acts on `PGL₂(ℂ)` as the trivial group of
automorphisms. The torus of diagonal classes is not central, and a connected set of elements of the
torus that commute with the class of `w` has one element at most.
-/

open Matrix

noncomputable section

namespace ComplementaryLemmas.ProjectiveTorus

/-- The trivial group of automorphisms acts continuously. -/
instance : ContinuousConstSMul (⊥ : Subgroup (MulAut PGL2)) PGL2 :=
  ⟨fun u => by
    rw [show u = 1 from Subsingleton.elim _ _]
    simpa only [one_smul] using continuous_id'⟩

/-- The points of `PGL₂(ℂ)` are closed. -/
instance : T1Space PGL2 := by
  have : IsClosed (Subgroup.center (GL (Fin 2) ℂ) : Set (GL (Fin 2) ℂ)) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  infer_instance

/-- The torus is not central. -/
theorem not_range_torusHom_subset_center :
    ¬ (torusHom.range : Set PGL2) ⊆ Subgroup.center PGL2 := by
  intro h
  have h2 := (torus_fixed_iff (Units.mk0 2 two_ne_zero)).1 fun x _ => by
    rw [Subgroup.mem_center_iff.1 (h ⟨_, rfl⟩) x, mul_inv_cancel_right]
  rcases h2 with h2 | h2
  · exact absurd (congrArg Units.val h2) (by norm_num)
  · exact absurd (congrArg Units.val h2) (by norm_num)

/-- The elements of the torus that commute with the class of `w` are `1` and `κ`. -/
theorem eq_one_or_eq_kappa {z : PGL2} (hz : z ∈ torusHom.range)
    (hw : (QuotientGroup.mk swap : PGL2) * z = z * QuotientGroup.mk swap) : z = 1 ∨ z = kappa := by
  obtain ⟨t, rfl⟩ := hz
  have h (x) (hx : x ∈ Subgroup.centralizer ({kappa} : Set PGL2)) :
      x * torusHom t * x⁻¹ = torusHom t := by
    rw [mul_inv_eq_iff_eq_mul]
    rcases offDiagonal_eq hx with ⟨-, s, rfl⟩ | ⟨-, s, hs⟩
    · rw [← map_mul, ← map_mul, mul_comm]
    · rw [← mul_right_inj (QuotientGroup.mk swap : PGL2), ← mul_assoc, ← mul_assoc, hw,
        mul_assoc _ _ x, ← hs, ← map_mul, ← map_mul, mul_comm]
  rcases (torus_fixed_iff t).1 h with rfl | rfl
  · exact Or.inl (map_one _)
  · exact Or.inr rfl

end ComplementaryLemmas.ProjectiveTorus
