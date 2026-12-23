/-
Two slopes of one sign with homeomorphic surgeries force the grid invariant zero.
-/
import Canon.DehnSurgery.Cosmetic.Proofs.LineLevels
import Canon.DehnSurgery.Cosmetic.Proofs.Pair
import Canon.Lemmas.FloerApplications.Cosmetic.LineHooks
import Canon.Lemmas.GridConcordance.Algebra.LeastLevelProducts
import Canon.Lemmas.GridConcordance.Hat.FiniteModel
import Canon.Lemmas.GridConcordance.Hat.ModelConsequences
import Canon.Lemmas.GridConcordance.Invariance.HatEquivalence
import Canon.Lemmas.GridConcordance.Mirror.MirrorComplex
import Canon.Lemmas.Knot.SphereMirrorReflected
import Canon.Lemmas.KnotFloer.HatCone.HatRank
import Canon.Lemmas.FurtherProofs.RationalSurgery.Grid.PresentationExists
import Canon.Lemmas.FurtherProofs.RationalSurgery.Knot.ClaspCurve
import Canon.Lemmas.FurtherProofs.RationalSurgery.Manifold3.OrientedSurgeryMirror

/-!
# The grid invariant for two slopes of one sign

With two positive slopes of one numerator every hook is a line, so the partial signed counts are
`0` or `1`, a vanishing second moment `Δ''(1) = 0` makes them the step at zero, and the knot Floer
homology sits in Alexander grading zero, so the grid invariant is zero.
For negative slopes one passes to the mirror image.  Detection of the genus is not used.

## Main results

* `FarFloer.Cosmetic.isGridTau_zero_of_mul_pos`
-/

noncomputable section

open KnotFloer FloerAnalysis
open scoped Manifold ContDiff DirectSum
open Metric (sphere)
open FurtherProofs.RationalSurgery

namespace FarFloer.Cosmetic

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
  [IsManifold (𝓡 3) ∞ M'] {oM' : Manifold.Orientation (𝓡 3) M'}

/-- **Hooks that are lines and a vanishing second moment force the grid invariant zero.** -/
theorem isGridTau_zero_of_finrank_hatSpace_eq_one {G : Type} {C : KnotComplex G}
    (hmodel : GridConcordance.IsHatKnotComplex K (SurgeryFormula.knotColumn C))
    (h2 : PlusCone.eulerMoment C 2 = 0)
    (hline : ∀ s, Module.finrank (ZMod 2) (HatCone.hatSpace C s) = 1) : IsGridTau K 0 := by
  have := C.finite_generator
  have := Fintype.ofFinite G
  have h := isStaircaseOf_of_finrank_hatSpace_eq_one hmodel hline
  obtain ⟨n, D, hD⟩ := hmodel.1
  obtain ⟨m, rfl⟩ := hD.exists_add_two
  obtain ⟨t, ht⟩ := D.exists_isHatTau hD.comp_eq
  have hleast := (hmodel.isHatTau_iff hD t).1 ht
  suffices h0 : t = 0 from (hmodel.isGridTau_iff 0).2 (h0 ▸ hleast)
  refine eq_zero_of_mem_levelSupport h ?_ (mem_levelSupport_of_isLeast hleast)
  rwa [PlusCone.eulerMoment, finsum_eq_sum_of_fintype] at h2

/-- The invariant vanishes for a knot if it does for its mirror image. -/
theorem isGridTau_zero_of_reflected (h : IsGridTau (K.mapDiffeo Braid.reflectDiffeomorph) 0) :
    IsGridTau K 0 := by
  rw [← Knot.Link.sphereMirror_eq_reflected] at h
  have exists_model : ∀ L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      ∃ C, GridConcordance.IsHatKnotComplex L C := fun L => by
    obtain ⟨n, D, hn, hD⟩ := Grid.Diagram.exists_presents_of_smooth le_rfl L
    obtain ⟨C, hC, -⟩ := GridConcordance.exists_hatModel hD ⟨0, hn⟩
    exact ⟨C, GridConcordance.isHatKnotComplex_of_presents hD ⟨0, hn⟩ hC⟩
  obtain ⟨C, hC⟩ := exists_model K
  obtain ⟨C', hC'⟩ := exists_model K.sphereMirror
  obtain ⟨n, D, hD⟩ := hC.1
  obtain ⟨m, rfl⟩ := hD.exists_add_two
  obtain ⟨t, ht⟩ := D.exists_isHatTau hD.comp_eq
  have hleast := (hC.isHatTau_iff hD t).1 ht
  have hdual := (GridConcordance.isLeast_iff_of_filteredHomotopyEquiv
    (hC.equivalent_dual_sphereMirror hC').filteredHomotopyEquiv _).2
      (GridConcordance.FilteredComplex.isLeast_dual hC.finrank_ker_d hleast)
  exact (hC.isGridTau_iff 0).2 (neg_eq_zero.1 (hdual.unique ((hC'.isGridTau_iff 0).1 h)) ▸ hleast)

/-- **Two positive slopes with one numerator give the grid invariant zero.** -/
theorem isGridTau_zero_of_positive_slopes (hT : T.IsZeroFramed) {p q r : ℤ} (hp : 0 < p)
    (hq : 0 < q) (hr : 0 < r) (hne : q ≠ r)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p)
      (fun _ => q) oM)
    (hM' : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p)
      (fun _ => r) oM')
    {e : M ≃ₜ M'} (he : oM.HomeomorphPreserves oM' e) : IsGridTau K 0 := by
  obtain ⟨G, C, hC, hmodel, hcol, -, -, h2, π, hπ⟩ :=
    exists_pairComplex hT hp.ne' hp.ne' hq hr hM hM' he
  exact isGridTau_zero_of_finrank_hatSpace_eq_one hmodel
    (h2 fun h => hne (mul_left_cancel₀ hp.ne' h).symm)
    (HatCone.finrank_hatSpace_eq_one_of_same_numerator hcol hC hp hq hr hne π hπ)

/-- **Two slopes of one sign with one numerator give the grid invariant zero.** -/
theorem isGridTau_zero_of_mul_pos (hT : T.IsZeroFramed) {p q r : ℤ} (hp : p ≠ 0)
    (hqr : 0 < q * r) (hne : q ≠ r)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p)
      (fun _ => q) oM)
    (hM' : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p)
      (fun _ => r) oM')
    {e : M ≃ₜ M'} (he : oM.HomeomorphPreserves oM' e) : IsGridTau K 0 := by
  wlog hq : 0 < q generalizing p q r
  · have hq0 : q ≠ 0 := left_ne_zero_of_mul hqr.ne'
    exact this (p := -p) (q := -q) (r := -r) (by omega) (by rwa [neg_mul_neg]) (by omega)
      (hM.neg_coefficients fun _ => Or.inr ⟨rfl, rfl⟩)
      (hM'.neg_coefficients fun _ => Or.inr ⟨rfl, rfl⟩) (by omega)
  have hr : 0 < r := (mul_pos_iff_of_pos_left hq).1 hqr
  rcases lt_or_gt_of_ne hp with hp' | hp'
  · have hT' : (T.mapDiffeo Braid.reflectDiffeomorph).conj.IsZeroFramed :=
      (Knot.Tube.isZeroFramed_conj_iff _).2 ((T.isZeroFramed_mapDiffeo_iff _).2 hT)
    have h := isGridTau_zero_of_positive_slopes hT' (neg_pos.2 hp') hq hr hne
      (hM.mapDiffeo_conj Braid.reflectDiffeomorph_reverses)
      (hM'.mapDiffeo_conj Braid.reflectDiffeomorph_reverses) he.neg_neg
    exact isGridTau_zero_of_reflected h
  · exact isGridTau_zero_of_positive_slopes hT hp' hq hr hne hM hM' he

end FarFloer.Cosmetic

end
