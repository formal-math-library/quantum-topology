/-
No bound on the order is possible in Vassiliev's conjectures.
-/
import Canon.Lemmas.Braid.GammaGroup.Goussarov
import Canon.Lemmas.Knot.SingularLinkMap
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.TrefoilKnotted

/-!
# Vassiliev invariants of bounded order do not detect the unknot

For every `d` there is a nontrivial knot on which every Vassiliev invariant of order at most `d`
takes the same value as on the unknot: the sum of the trefoil and a knot whose class in the
Goussarov group of order `d` is the inverse of that of the trefoil.  So Vassiliev's conjectures need
invariants of all orders.
-/

open scoped Manifold
open Metric

namespace ConjectureProofs.Separation

open Knot Vassiliev

/-- For every `d` there is a nontrivial `d`-trivial knot type. -/
theorem exists_isNTrivial_ne_unknot (d : ℕ) :
    ∃ K : KnotType, IsNTrivial d K ∧ K ≠ KnotType.unknot := by
  obtain ⟨G, _, c, hc⟩ := exists_isGoussarovGroup d
  have h₀ : leftTrefoil.knotType ≠ KnotType.unknot := fun h =>
    not_isotopic_leftTrefoil_unknot (knotType_eq_unknot_iff.1 h)
  obtain ⟨K', hK'⟩ := hc.surjective (c leftTrefoil.knotType)⁻¹
  obtain ⟨K, hK⟩ := KnotType.exists_isConnectedSum leftTrefoil.knotType K'
  refine ⟨K, (hc.apply_eq_iff _ _).1 ?_, hK.ne_unknot_of_left h₀⟩
  have h₁ := hc.map_sum _ _ _ (KnotType.isConnectedSum_unknot_right KnotType.unknot)
  rw [hc.map_sum _ _ _ hK, hK', mul_inv_cancel, left_eq_mul.1 h₁]

/-- **Vassiliev invariants of bounded order do not detect the unknot.**  For every `d` there is a
nontrivial knot in the 3-sphere on which every Vassiliev invariant of order at most `d`, with
values in any abelian group, takes the same value as on the unknot. -/
theorem exists_not_isotopic_unknot_forall_isVassilievOfOrderLE_eq (d : ℕ) :
    ∃ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      ¬ K.IsotopicB unknot.toSphere ∧ ∀ (A : Type) [AddCommGroup A]
        (v : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → A),
        Link.IsVassilievOfOrderLE d v → v K = v unknot.toSphere := by
  obtain ⟨K, hK, hne⟩ := exists_isNTrivial_ne_unknot d
  obtain ⟨k, rfl⟩ := Link.knotType_surjective K
  refine ⟨k.toSphere, fun h => hne (knotType_eq_unknot_iff.2
    (Link.isotopic_of_isotopic_toSphere h)), fun A _ v hv => ?_⟩
  rw [IsNTrivial, ← knotType_unknot] at hK
  exact nEquivalent_knotType_iff.1 hK A _ hv.comp_toSphere

end ConjectureProofs.Separation
