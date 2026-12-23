/-
Removing regular zeros smoothly.
-/
import Canon.Lemmas.EulerStructure.Correspondence.HopfExtension
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# Removing zeros smoothly

When the signs of the zeros of a smooth map of a convex open set, all of them regular, add up to
zero, the map can be changed on a compact part of the set so as to have no zeros, and the new map
can be chosen smooth: the continuous map of `EulerVect.exists_forall_ne_zero` is approximated by a
smooth one which agrees with it off a larger compact part.

## Main results

* `EulerVect.exists_contDiffOn_forall_ne_zero`: the smooth map without zeros.
-/

open Set Module Filter Metric
open scoped Topology ContDiff Manifold

namespace EulerVect

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A continuous map without zeros in a compact set, which is smooth off a compact part of its
interior, is there as smooth as one likes: it can be changed in the compact set so as to be smooth,
without zeros. -/
theorem exists_contDiff_forall_ne_zero {F : E → E} (hF : Continuous F) {K L : Set E}
    (hK : IsCompact K) (hL : IsCompact L) (hKL : K ⊆ interior L) (hFK : ContDiffOn ℝ ∞ F Kᶜ)
    (hF0 : ∀ x ∈ L, F x ≠ 0) :
    ∃ g : E → E, ContDiff ℝ ∞ g ∧ (∀ x ∉ L, g x = F x) ∧ ∀ x ∈ L, g x ≠ 0 := by
  obtain ⟨ε, hε, hεF⟩ : ∃ ε > 0, ∀ x ∈ L, ε ≤ ‖F x‖ := by
    rcases L.eq_empty_or_nonempty with rfl | h
    · exact ⟨1, one_pos, fun _ h => h.elim⟩
    · obtain ⟨x, hx, hmin⟩ := hL.exists_isMinOn h hF.norm.continuousOn
      exact ⟨‖F x‖, norm_pos_iff.2 (hF0 x hx), hmin⟩
  obtain ⟨g, hg, hgF, hgL, -⟩ := hF.exists_contDiff_approx_and_eqOn ⊤
    (continuous_const (y := ε)) (fun _ => hε) (isOpen_interior (s := L)).isClosed_compl
    (hK.isClosed.isOpen_compl.mem_nhdsSet.2 (compl_subset_compl.2 hKL)) hFK
  refine ⟨g, hg, fun x hx => hgL fun h => hx (interior_subset h), fun x hx h => ?_⟩
  have h1 := hgF x
  rw [h, dist_eq_norm, zero_sub, norm_neg] at h1
  exact (hεF x hx).not_gt h1

/-- **Removing zeros smoothly.**  Let a smooth map of a convex open set have finitely many zeros, at
which the derivatives are invertible with signs adding up to zero.  The map can be changed on a
compact part of the set so as to be smooth, without zeros. -/
theorem exists_contDiffOn_forall_ne_zero {Ω : Set E} (hΩ : IsOpen Ω) (hΩc : Convex ℝ Ω) {F : E → E}
    (hF : ContDiffOn ℝ ∞ F Ω) (hZ : (Ω ∩ F ⁻¹' {0}).Finite)
    (hdet : ∀ x ∈ Ω, F x = 0 → (fderiv ℝ F x).det ≠ 0)
    (hsum : ∑ᶠ x ∈ Ω ∩ F ⁻¹' {0}, (SignType.sign (fderiv ℝ F x).det : ℤ) = 0) :
    ∃ (F' : E → E) (K : Set E), IsCompact K ∧ K ⊆ Ω ∧ ContDiffOn ℝ ∞ F' Ω ∧
      (∀ x ∉ K, F' x = F x) ∧ ∀ x ∈ Ω, F' x ≠ 0 := by
  -- a smaller convex open set which contains the zeros
  have hC : IsCompact (convexHull ℝ (Ω ∩ F ⁻¹' {0})) := hZ.isCompact_convexHull ℝ
  obtain ⟨ε, hε, hεΩ⟩ := hC.exists_cthickening_subset_open hΩ
    (convexHull_min inter_subset_left hΩc)
  have hT : IsCompact (cthickening ε (convexHull ℝ (Ω ∩ F ⁻¹' {0}))) := hC.cthickening
  set Ω' := thickening ε (convexHull ℝ (Ω ∩ F ⁻¹' {0})) with hΩ'
  have hΩ'o : IsOpen Ω' := isOpen_thickening
  have hΩ'c : Convex ℝ Ω' := (convex_convexHull ℝ _).thickening ε
  have hZΩ' : Ω ∩ F ⁻¹' {0} ⊆ Ω' := (subset_convexHull ℝ _).trans (self_subset_thickening hε _)
  have hΩ'T : Ω' ⊆ cthickening ε (convexHull ℝ (Ω ∩ F ⁻¹' {0})) := thickening_subset_cthickening _ _
  -- the map is made continuous on the whole space
  obtain ⟨ε', hε', hεΩ'⟩ := hT.exists_cthickening_subset_open hΩ hεΩ
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, E) (n := ⊤)
    hT.isClosed (t := cthickening ε' (cthickening ε (convexHull ℝ (Ω ∩ F ⁻¹' {0}))))
    ((self_subset_thickening hε' _).trans
      (interior_maximal (thickening_subset_cthickening _ _) isOpen_thickening))
  have hF₀ : ContDiff ℝ ∞ fun x => χ x • F x := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ Ω
    · exact χ.contMDiff.contDiff.contDiffAt.smul (hF.contDiffAt (hΩ.mem_nhds hx))
    · refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq (eventually_of_mem
        (isClosed_cthickening.isOpen_compl.mem_nhds fun h => hx (hεΩ' h)) fun y hy => ?_)
      simp only [hχ0 y hy, zero_smul]
  have hloc : ∀ x ∈ Ω', (fun x => χ x • F x) =ᶠ[𝓝 x] F := fun x hx =>
    ((eventually_nhdsSet_iff_forall.1 hχ1) x (hΩ'T hx)).mono fun y hy => by simp only [hy, one_smul]
  obtain ⟨F₁, K, hF₁, hK, hKΩ, hF₁K, hF₁0⟩ := exists_forall_ne_zero hΩ'o hΩ'c hZ.toFinset
    hF₀.continuous (fun z hz => hZΩ' (hZ.mem_toFinset.1 hz))
    (fun x hx => by
      rw [hZ.mem_toFinset, (hloc x hx).eq_of_nhds]
      exact ⟨fun h => ⟨hεΩ (hΩ'T hx), h⟩, fun h => h.2⟩)
    (fun z _ => (hF₀.differentiable (by simp)) z)
    (fun z hz => by
      have h := hZ.mem_toFinset.1 hz
      rw [(hloc z (hZΩ' h)).fderiv_eq]
      exact hdet z h.1 h.2)
    (by
      rw [← hsum, finsum_mem_eq_finite_toFinset_sum _ hZ]
      exact Finset.sum_congr rfl fun z hz => by
        rw [(hloc z (hZΩ' (hZ.mem_toFinset.1 hz))).fderiv_eq])
  -- the map without zeros is made smooth
  obtain ⟨L, hL, hKL, hLΩ⟩ := exists_compact_between hK hΩ'o hKΩ
  obtain ⟨g, hg, hgL, hg0⟩ := exists_contDiff_forall_ne_zero hF₁ hK hL hKL
    (hF₀.contDiffOn.congr hF₁K) fun x hx => hF₁0 x (hLΩ hx)
  have hgF : ∀ x ∈ Ω', F x + (g x - χ x • F x) = g x := fun x hx => by
    rw [(hloc x hx).eq_of_nhds, add_sub_cancel]
  have hgF' : ∀ x ∉ L, F x + (g x - χ x • F x) = F x := fun x hx => by
    rw [hgL x hx, hF₁K x fun h => hx (interior_subset (hKL h)), sub_self, add_zero]
  refine ⟨fun x => F x + (g x - χ x • F x), L, hL, fun x hx => hεΩ (hΩ'T (hLΩ hx)),
    hF.add (hg.sub hF₀).contDiffOn, hgF', fun x hx h => ?_⟩
  by_cases hxL : x ∈ L
  · exact hg0 x hxL ((hgF x (hLΩ hxL)).symm.trans h)
  · have h1 : F x = 0 := (hgF' x hxL).symm.trans h
    have h2 : x ∈ Ω' := hZΩ' ⟨hx, h1⟩
    refine hF₁0 x h2 ?_
    rw [hF₁K x fun h => hxL (interior_subset (hKL h)), (hloc x h2).eq_of_nhds, h1]

end EulerVect
