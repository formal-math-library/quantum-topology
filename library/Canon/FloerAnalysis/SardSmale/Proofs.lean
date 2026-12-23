/-
The proof of the Sard–Smale theorem.
-/
import Canon.FloerAnalysis.SardSmale.Statements
import Canon.Lemmas.FloerAnalysis.SS.CriticalValues
import Canon.Lemmas.FloerAnalysis.SS.RegularLevel
import Canon.Lemmas.FloerAnalysis.SS.Residual
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Proof of the Sard–Smale theorem
-/

open Set Module Topology Filter
open scoped Manifold ContDiff

namespace FloerAnalysis

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [TopologicalSpace.SeparableSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [TopologicalSpace.SeparableSpace Y]

/-- **Sard–Smale theorem.**  The regular values on `U` contain a dense `G_δ`, and their levels are
submanifolds.

Route: Smale's proof.  Near each point the map is `(u, v) ↦ (u, h (u, v))` by the inverse function
theorem (`exists_fredholm_normalForm`); the Morse–Sard theorem in finite dimensions on each slice
(`MorseSard.addHaar_image_not_surjective_fderiv_eq_zero`) makes the image of the nearby critical
points closed without interior (`exists_nhds_critical_values`); Baire and a countable cover give
the `G_δ` (`exists_dense_sInter_subset_compl_image`).  The level is straightened by the same
inverse function theorem (`exists_levelChart_of_isFredholm`).  Departure: Morse–Sard is proved
by Morse's covering lemma in Moreira's form. -/
theorem sard_smale_proved {U : Set X} (hU : IsOpen U) {f : X → Y} {r : ℕ∞} {n : ℤ}
    (hf : ContDiffOn ℝ r f U) (hr : 1 ≤ r) (hrn : (n.toNat : ℕ∞) < r)
    (hfred : ∀ x ∈ U, (fderiv ℝ f x).IsFredholm ∧ (fderiv ℝ f x).toLinearMap.index = n) :
    (∃ G : Set Y, IsGδ G ∧ Dense G ∧
        ∀ y ∈ G, Manifold.IsRegularValueOn 𝓘(ℝ, X) 𝓘(ℝ, Y) f y U) ∧
      ∀ y : Y, Manifold.IsRegularValueOn 𝓘(ℝ, X) 𝓘(ℝ, Y) f y U →
        (∀ m : ℕ, (m : ℤ) = n → IsBanachSubmanifold r (EuclideanSpace ℝ (Fin m))
          (U ∩ f ⁻¹' {y})) ∧
        (n < 0 → U ∩ f ⁻¹' {y} = ∅) := by
  have hr0 : (r : WithTop ℕ∞) ≠ 0 := by
    simpa using (one_pos.trans_le hr).ne'
  have hreg : ∀ y : Y, Manifold.IsRegularValueOn 𝓘(ℝ, X) 𝓘(ℝ, Y) f y U ↔
      ∀ x ∈ U, f x = y → Function.Surjective (fderiv ℝ f x) := by
    intro y
    refine ⟨fun h x hx hxy => by simpa only [mfderiv_eq_fderiv] using! (h x hx hxy).2,
      fun h x hx hxy => ⟨?_, by simpa only [mfderiv_eq_fderiv] using! h x hx hxy⟩⟩
    exact ((hf.differentiableOn hr0).differentiableAt (hU.mem_nhds hx)).mdifferentiableAt
  refine ⟨?_, fun y hy => ?_⟩
  · obtain ⟨k, hk1, hkn, hkr⟩ := exists_nat_order_of_index_lt hrn
    have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
    obtain ⟨S, hSc, hSo, hSd, hSsub⟩ := exists_dense_sInter_subset_compl_image (f := f) (U := U)
      (C := {x | ¬ Function.Surjective (fderiv ℝ f x)}) fun a ha => by
        obtain ⟨N, hN, -, hcl, hint⟩ := exists_nhds_critical_values hU hk1
          (hf.of_le (by exact_mod_cast hkr)) ha (hfred a ha).1 ((hfred a ha).2.trans_lt hkn)
        exact ⟨N, hN, hcl, hint⟩
    exact ⟨⋂₀ S, ⟨S, hSo, hSc, rfl⟩, hSd, fun y hy => (hreg y).2 fun x hx hxy =>
      by_contra fun hns => hSsub hy ⟨x, ⟨hx, hns⟩, hxy⟩⟩
  · refine ⟨fun m hm x ⟨hx, hxy⟩ => ?_,
      fun hn => regularLevel_eq_empty_of_index_neg hn (fun x hx => (hfred x hx).2) ((hreg y).1 hy)⟩
    have hxy' : f x = y := hxy
    obtain ⟨K, Φ, hKf, hKdim, -, hxΦ, hΦU, -, hΦ, hΦs, -, hΦim⟩ :=
      exists_levelChart_of_isFredholm hr0 hU hf hx (hfred x hx).1 (hfred x hx).2
        ((hreg y).1 hy x hx hxy')
    refine ⟨Φ, K, hxΦ, .of_finiteDimensional K, ⟨ContinuousLinearEquiv.ofFinrankEq
      (by rw [finrank_euclideanSpace_fin]; exact_mod_cast hKdim.trans hm.symm)⟩, hΦ, hΦs, ?_⟩
    rw [← inter_assoc, inter_eq_left.2 hΦU, ← hxy']
    exact hΦim

end FloerAnalysis
