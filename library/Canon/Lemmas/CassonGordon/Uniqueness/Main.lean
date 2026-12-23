/-
Uniqueness of the Casson–Gordon signature invariants.
-/
import Canon.Lemmas.CassonGordon.Uniqueness.CommonSurgery
import Canon.Lemmas.CassonGordon.Uniqueness.GluedSignature
import Canon.Lemmas.CassonGordon.Uniqueness.RootsDense

/-!
# Uniqueness of the Casson–Gordon signature invariants

For a cyclic branched cover of prime power order the signature invariant of a character does not
depend on the number of copies of the surgery, on the bounding manifold, on the extension of the
character or on the basis of the twisted cohomology.

## Main results

* `Knot.IsCassonGordonSignature.unique`.
-/

open scoped Manifold ContDiff
open Metric CategoryTheory AlgebraicTopology

noncomputable section

namespace Knot

/-- **The signature invariant is unique.** -/
theorem IsCassonGordonSignature.unique {n m : ℕ} (hn : IsPrimePow n) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {o : Manifold.Orientation (𝓡 3) M} {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hc : IsSmoothCyclicBranchedCover n K o p)
    {χ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of M) →+ ZMod m}
    {ζ₀ : Circle} {σ σ' : ℚ} (hσ : IsCassonGordonSignature K o p χ ζ₀ σ)
    (hσ' : IsCassonGordonSignature K o p χ ζ₀ σ') : σ = σ' := by
  obtain ⟨W, _, _, _, oW, r, z, a, k, A, sW, hP, hA, hsW, hd⟩ := hσ
  obtain ⟨W', _, _, _, oW', r', z', a', k', A', sW', hP', hA', hsW', hd'⟩ := hσ'
  obtain ⟨-, hr, _, _, -⟩ := id hP
  obtain ⟨-, hr', _, _, -⟩ := id hP'
  obtain ⟨N, _, _, _, _, _, g, g', zN, b, b', hinj, hrange, hg, hinj', hrange', hg', hb, hb', hzb,
    hzb', hagree⟩ := hc.exists_common_surgery hn hP hP'
  obtain ⟨s, hs, hrel⟩ := CassonGordon.exists_forall_mul_signature_sub_eq hinj hrange hg hinj'
    hrange' hg' hA hsW hA' hsW' hb hb' hzb hzb' hagree
  exact CassonGordon.eq_of_isDefect hr hr' hs hrel hd hd'

end Knot
