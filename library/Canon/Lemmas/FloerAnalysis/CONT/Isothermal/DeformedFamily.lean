/-
The adapted charts of a deformation as a complex family of charts with a parameter.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Isothermal.DeformedSurface
import Canon.Lemmas.FloerAnalysis.CONT.SymFamily.Family

/-!
# The complex family of a deformation

An adapted chart restricted to a product `I × U` of open sets is a chart with a parameter, two of
them change holomorphically, and on a compact surface finitely many of them cover the surface for
all parameters near a given one.  So the coordinates of the symmetric products of the deformed
surfaces are those of the family.

## Main results

* `FloerAnalysis.Beltrami.Deformation.IsAdapted.isFamilyChart`: the chart with a parameter.
* `FloerAnalysis.Beltrami.Deformation.exists_isComplexFamily`: a finite complex family near every
  parameter, made of slices of adapted charts.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Filter Set Function

noncomputable section

namespace FloerAnalysis.Beltrami.Deformation

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] {D : Deformation S S'}
  {E E' : OpenPartialHomeomorph (ℝ × S) (ℝ × ℂ)} {I I' : Set ℝ} {U U' : Set S}

omit [RiemannSurface S] [RiemannSurface S'] [Nonempty S] in
/-- An adapted chart on a product of open sets of parameters and points is a chart with a
parameter. -/
theorem IsAdapted.isFamilyChart (hE : D.IsAdapted E) (hI : IsOpen I) (hU : IsOpen U)
    (hsub : I ×ˢ U ⊆ E.source) :
    SymFamily.IsFamilyChart I U fun t p => (E (t, p)).2 where
  isOpen_times := hI
  isOpen_domain := hU
  injOn t ht p hp q hq h := by
    have he : E (t, p) = E (t, q) := Prod.ext
      (by rw [hE.fst_eq _ (hsub ⟨ht, hp⟩), hE.fst_eq _ (hsub ⟨ht, hq⟩)]) h
    exact congrArg Prod.snd (E.injOn (hsub ⟨ht, hp⟩) (hsub ⟨ht, hq⟩) he)
  contMDiffOn := contDiff_snd.contMDiff.comp_contMDiffOn (hE.contMDiffOn.mono hsub)
  injective_mfderiv t ht p hp := by
    obtain ⟨hd, hb⟩ := hE.beltrami (t, p) (hsub ⟨ht, hp⟩)
    have hlt : ‖dbarMap (sliceDeriv E (t, p))‖ < ‖dzMap (sliceDeriv E (t, p))‖ := by
      rw [hb, norm_mul]
      exact mul_lt_of_lt_one_left (norm_pos_iff.2 hd) (D.norm_coefficient_lt t p)
    have hinj : Injective (sliceDeriv E (t, p)) :=
      (injective_iff_map_eq_zero _).2 fun ζ hζ =>
        eq_zero_of_add_conj_eq_zero hlt ((map_eq_dz_add_dbar _ ζ).symm.trans hζ)
    exact hinj

omit [RiemannSurface S'] in
/-- Two charts with a parameter of adapted charts change holomorphically. -/
theorem IsAdapted.isHolomorphicTransition (hE : D.IsAdapted E) (hE' : D.IsAdapted E')
    (hI : IsOpen I) (hU : IsOpen U) (hsub : I ×ˢ U ⊆ E.source) (hI' : IsOpen I') (hU' : IsOpen U')
    (hsub' : I' ×ˢ U' ⊆ E'.source) :
    (hE.isFamilyChart hI hU hsub).IsHolomorphicTransition I' U' fun t p => (E' (t, p)).2 := by
  intro t
  set h := hE.isFamilyChart hI hU hsub
  have hsymm : ∀ z, (t, z) ∈ h.transitionDomain I' U' →
      (t, z) ∈ (E.symm ≫ₕ E').source ∧ E.symm (t, z) = (t, h.inv t z) := by
    intro z hz
    obtain ⟨hzt, hzs⟩ := hz
    rw [mem_preimage, h.symm_toFibred hzt] at hzs
    have hin : (t, h.inv t z) ∈ E.source := hsub ⟨h.mem_times hzt, h.inv_mem hzt⟩
    have he : E (t, h.inv t z) = (t, z) := Prod.ext (hE.fst_eq _ hin) (h.apply_inv hzt)
    have hs : E.symm (t, z) = (t, h.inv t z) := by rw [← he, E.left_inv hin]
    refine ⟨⟨he ▸ E.map_source hin, ?_⟩, hs⟩
    show E.symm (t, z) ∈ E'.source
    rw [hs]
    exact hsub' hzs
  intro z hz
  refine ((hE.differentiableAt_transition hE' (hsymm z hz).1).congr_of_eventuallyEq
    ?_).differentiableWithinAt
  filter_upwards [((h.isOpen_transitionDomain
    (hE'.isFamilyChart hI' hU' hsub')).preimage (Continuous.prodMk_right t)).mem_nhds hz]
    with ζ hζ
  show (E' (t, h.inv t ζ)).2 = (E' (E.symm (t, ζ))).2
  rw [(hsymm ζ hζ).2]

variable (D) in
/-- **A finite complex family of slices of adapted charts near every parameter.** -/
theorem exists_isComplexFamily [CompactSpace S] (t₀ : ℝ) :
    ∃ (s : Finset S) (T : Set ℝ) (U : ↥s → Set S) (φ : ↥s → ℝ → S → ℂ), t₀ ∈ T ∧
      SymFamily.IsComplexFamily T U φ ∧
      ∀ i, ∃ E, D.IsAdapted E ∧ T ×ˢ U i ⊆ E.source ∧ φ i = fun t p => (E (t, p)).2 := by
  choose E hE hmem using D.exists_isAdapted t₀
  have hrect : ∀ p, ∃ (J : Set ℝ) (V : Set S), IsOpen J ∧ IsOpen V ∧ t₀ ∈ J ∧ p ∈ V ∧
      J ×ˢ V ⊆ (E p).source := fun p => by
    obtain ⟨J, V, hJ, hV, ht, hp, hsub⟩ := isOpen_prod_iff.1 (E p).open_source t₀ p (hmem p)
    exact ⟨J, V, hJ, hV, ht, hp, hsub⟩
  choose J V hJ hV ht hp hsub using hrect
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover V hV fun p _ =>
    mem_iUnion.2 ⟨p, hp p⟩
  set T := ⋂ p ∈ s, J p with hT
  have hTo : IsOpen T := isOpen_biInter_finset fun p _ => hJ p
  have hTsub : ∀ i : ↥s, T ×ˢ V i ⊆ (E i).source := fun i =>
    (prod_mono (biInter_subset_of_mem i.2) Subset.rfl).trans (hsub i)
  refine ⟨s, T, fun i => V i, fun i t p => (E i (t, p)).2, mem_iInter₂.2 fun p _ => ht p, ?_,
    fun i => ⟨E i, hE i, hTsub i, rfl⟩⟩
  refine ⟨fun i => (hE i).isFamilyChart hTo (hV i) (hTsub i), fun p => ?_, fun i j => ?_⟩
  · obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.1 (hs (mem_univ p))
    exact ⟨⟨q, hq⟩, hpq⟩
  · exact (hE i).isHolomorphicTransition (hE j) hTo (hV i) (hTsub i) hTo (hV j) (hTsub j)

end FloerAnalysis.Beltrami.Deformation
