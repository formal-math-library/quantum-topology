/-
The image of a parametrised knot is the unoriented knot.
-/
import Canon.Lemmas.Knot.OrientedImage

/-!
# The image of a knot

An unoriented knot is a parametrised knot up to diffeomorphisms of the parametrising circle, of
either direction.  It can also be taken to be the image of the parametrisation.  We show that both
descriptions agree: `Knot.Link.carrier` separates parametrised knots exactly up to such changes of
parameter.  A diffeomorphism of the circle `ℝ / 2πℤ` is given by its lift `φ` to the line.

## Main result

* `Checks.LinkImage.carrier_eq_iff_exists_reparam`
-/

open Knot Set
open scoped Manifold ContDiff

namespace Checks.LinkImage

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The lift of a diffeomorphism of the circle meets every point of the circle. -/
theorem exists_eq_add_int_mul {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hper : φ (2 * Real.pi) = φ 0 + 2 * Real.pi ∨ φ (2 * Real.pi) = φ 0 - 2 * Real.pi) (s : ℝ) :
    ∃ (t : ℝ) (k : ℤ), φ t = s + k * (2 * Real.pi) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have key : ∀ a : ℝ, ∃ k : ℤ, s + k * (2 * Real.pi) ∈ Icc a (a + 2 * Real.pi) := fun a => by
    obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico hpi s a
    exact ⟨k, by simpa using Ico_subset_Icc_self hk⟩
  rcases hper with h | h
  · obtain ⟨k, hk⟩ := key (φ 0)
    rw [← h] at hk
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc hpi.le hφ.continuousOn hk
    exact ⟨t, k, ht⟩
  · obtain ⟨k, hk⟩ := key (φ (2 * Real.pi))
    rw [show φ (2 * Real.pi) + 2 * Real.pi = φ 0 by rw [h]; ring] at hk
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc' hpi.le hφ.continuousOn hk
    exact ⟨t, k, ht⟩

/-- **An unoriented knot is the image of an embedding of the circle.**  Two parametrised knots have
the same image exactly when one is the other after a diffeomorphism of the circle. -/
theorem carrier_eq_iff_exists_reparam (K K' : Link 𝓘(ℝ, E) E 1) :
    K.carrier = K'.carrier ↔ ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, deriv φ t ≠ 0) ∧
      ((∀ t, φ (t + 2 * Real.pi) = φ t + 2 * Real.pi) ∨
        ∀ t, φ (t + 2 * Real.pi) = φ t - 2 * Real.pi) ∧
      ∀ t, K' 0 t = K 0 (φ t) := by
  have hc : ∀ L : Link 𝓘(ℝ, E) E 1, L.carrier = range (L 0) := fun L => ciSup_unique
  rw [hc, hc]
  constructor
  · intro h
    have hsub : range (K' 0) ⊆ range (K 0) := h.symm.subset
    obtain ⟨t, c, hval, hc0, hd⟩ := Link.exists_ne_zero_smul_deriv_of_range_subset (K.contDiff 0)
      (K.periodic 0) (K.deriv_ne_zero 0) (fun _ _ h => (K.injective h).2) (K'.contDiff 0) hsub
      (K'.deriv_ne_zero 0 0)
    rcases lt_or_gt_of_ne hc0 with hneg | hpos
    · have hrev : K.reverse 0 = fun t => K 0 (-t) := rfl
      obtain ⟨φ, hφ, hφ', hφp, hφK⟩ := Link.exists_reparam_of_range_subset (K.reverse.contDiff 0)
        (K.reverse.periodic 0) (K.reverse.deriv_ne_zero 0) (fun _ _ h => (K.reverse.injective h).2)
        (K'.contDiff 0) (K'.periodic 0) (K'.deriv_ne_zero 0) (fun _ _ h => (K'.injective h).2)
        (fun x hx => by
          obtain ⟨s, rfl⟩ := hsub hx
          exact ⟨-s, by rw [hrev]; simp⟩)
        ⟨0, -t, by rw [hrev]; simpa using hval, -c, by linarith, by
          rw [hrev, deriv_comp_neg, neg_neg, smul_neg, neg_smul, neg_neg, hd]⟩
      refine ⟨fun t => -φ t, hφ.neg, fun t => ?_, .inr fun t => ?_, fun t => ?_⟩
      · rw [deriv.fun_neg]
        exact neg_ne_zero.2 (hφ' t).ne'
      · simp only [hφp]
        ring
      · rw [hφK, hrev]
    · obtain ⟨φ, hφ, hφ', hφp, hφK⟩ := Link.exists_reparam_of_range_subset (K.contDiff 0)
        (K.periodic 0) (K.deriv_ne_zero 0) (fun _ _ h => (K.injective h).2) (K'.contDiff 0)
        (K'.periodic 0) (K'.deriv_ne_zero 0) (fun _ _ h => (K'.injective h).2) hsub
        ⟨0, t, hval, c, hpos, hd⟩
      exact ⟨φ, hφ, fun t => (hφ' t).ne', .inl hφp, hφK⟩
  · rintro ⟨φ, hφ, -, hper, hφK⟩
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨s, rfl⟩
      obtain ⟨t, k, ht⟩ := exists_eq_add_int_mul hφ.continuous
        (hper.imp (fun h => by simpa using h 0) fun h => by simpa using h 0) s
      exact ⟨t, by rw [hφK, ht]; exact (K.periodic 0).int_mul k s⟩
    · rintro _ ⟨t, rfl⟩
      exact ⟨φ t, (hφK t).symm⟩

end Checks.LinkImage
