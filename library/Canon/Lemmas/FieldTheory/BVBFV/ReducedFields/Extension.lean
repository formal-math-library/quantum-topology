/-
Extensions of classes of the pieces to a glued manifold that are orthogonal to each other.
-/
import Canon.Lemmas.FieldTheory.BVBFV.ReducedFields.Seam

/-!
# Orthogonal extensions of classes

The classes on `M₁` and on `M₂` that come from a glued manifold `M` extend to `M` in a linear way,
such that the two kinds of extended classes are orthogonal to each other for the BV pairing.

## Main results

* `BVBFV.BoundaryGluing.exists_orthogonal_extensions`
-/

open Function FurtherNotions.BVBFV

set_option maxSynthPendingDepth 3

namespace BVBFV.BoundaryGluing

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)

/-- Every form on a subspace of the classes on the first piece is the pairing with a class. -/
theorem surjective_classPairing_subtype {p q : ℕ} (h : q + p = n + 1)
    (V : Submodule ℝ (P₁.cohomologyA p)) :
    Surjective ((classPairing P₁ p q).flip ∘ₗ V.subtype).flip := fun g => by
  obtain ⟨g', hg⟩ := g.exists_extend
  obtain ⟨y, rfl⟩ := surjective_classPairing P₁ h g'
  exact ⟨y, hg⟩

/-- **Classes on the pieces that come from the glued manifold extend to it**, by linear maps whose
values are orthogonal to each other. -/
theorem exists_orthogonal_extensions :
    ∃ (e : ∀ p, G.unpairedA p →ₗ[ℝ] P.cohomologyA p)
      (f : ∀ q, G.unpairedB q →ₗ[ℝ] P.cohomologyB q),
      (∀ p x, G.restrictA p (e p x) = x) ∧ (∀ q y, G.restrictB q (f q y) = y) ∧
      ∀ p q x y, classPairing P p q (f q y) (e p x) = 0 := by
  choose e he using fun p => ((G.restrictA p).codRestrict (G.unpairedA p) fun x =>
    G.exists_restrictA_eq_iff.1 ⟨x, rfl⟩).exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.2 fun x => (G.exists_restrictA_eq_iff.2 x.2).imp fun _ => Subtype.ext)
  choose f hf using fun q => ((G.restrictB q).codRestrict (G.unpairedB q) fun y =>
    G.exists_restrictB_eq_iff.1 ⟨y, rfl⟩).exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.2 fun y => (G.exists_restrictB_eq_iff.2 y.2).imp fun _ => Subtype.ext)
  have he' : ∀ p x, G.restrictA p (e p x) = x := fun p x =>
    congrArg Subtype.val (LinearMap.congr_fun (he p) x)
  have hf' : ∀ q y, G.restrictB q (f q y) = y := fun q y =>
    congrArg Subtype.val (LinearMap.congr_fun (hf q) y)
  have hφ : ∀ q, ∃ φ : G.unpairedB q →ₗ[ℝ] P₁.cohomologyB q, ∀ p y (x : G.unpairedA p),
      classPairing P₁ p q (φ y) x = classPairing P p q (f q y) (e p x) := fun q => by
    by_cases hq : q ≤ n + 1
    · obtain ⟨φ, hφ⟩ := exists_adjoint (e (n + 1 - q))
        ((classPairing P₁ (n + 1 - q) q).flip ∘ₗ (G.unpairedA (n + 1 - q)).subtype)
        (classPairing P (n + 1 - q) q ∘ₗ f q).flip (surjective_classPairing_subtype (by omega) _)
      refine ⟨φ, fun p y x => ?_⟩
      by_cases hp : p = n + 1 - q
      · subst hp
        exact hφ y x
      · rw [classPairing_eq_zero P₁ (by omega), classPairing_eq_zero P (by omega)]
        rfl
    · refine ⟨0, fun p y x => ?_⟩
      rw [classPairing_eq_zero P₁ (by omega), classPairing_eq_zero P (by omega)]
      rfl
  choose φ hφ using hφ
  refine ⟨e, fun q => f q - G.extendB q ∘ₗ φ q, he', fun q y => ?_, fun p q x y => ?_⟩
  · rw [LinearMap.sub_apply, LinearMap.comp_apply, map_sub, hf', G.restrictB_extendB, sub_zero]
  · rw [LinearMap.sub_apply, LinearMap.comp_apply, map_sub, LinearMap.sub_apply,
      G.classPairing_extendB, he', hφ, sub_self]

end BVBFV.BoundaryGluing
