/-
The covering of the double branched cover of the slice disc of a twist knot.
-/
import Canon.Bridge.Proofs.CassonGordon.EndClass
import Canon.Bridge.Proofs.CassonGordon.TwistLens
import Canon.Lemmas.CassonGordon.SliceCover.CharacterCover
import Canon.Lemmas.CassonGordon.SliceCover.Data
import Canon.Lemmas.CassonGordon.SliceCover.SlicePlane
import Canon.Lemmas.CassonGordon.SliceCover.SphereEnd
import Canon.Lemmas.CassonGordon.SliceCover.TorsionCohomology

/-!
# The covering of the double branched cover of the slice disc of a twist knot

A topologically slice twist knot with `n = k (k + 1)`, `k ≥ 1`, has the data of
`CassonGordon.SliceCoverData` at `N = (2 k + 1)²`: the first homology of the lens space does not
die in the double branched cover of the disc, whose first homology is finite, so a character of
prime power order is seen on the end with prime order.

## Main results

* `Knot.IsDoubleTwist.nonempty_sliceCoverData`.
-/

open scoped Manifold ContDiff
open Metric Set Topology TopManifold CategoryTheory AlgebraicTopology CassonGordon

noncomputable section

attribute [local instance] Manifold3.ComplexSphere.fact_finrank_real

namespace Knot.IsDoubleTwist

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {k : ℕ}

/-- **The covering of a topologically slice twist knot's double branched cover.** -/
theorem nonempty_sliceCoverData (h : IsDoubleTwist (-2) (2 * ((k : ℤ) * (k + 1))) K) (hk : 1 ≤ k)
    (hK : IsTopologicallySliceKnot K.carrier) (C : CutOut K) :
    Nonempty (SliceCoverData C ((2 * k + 1) ^ 2)) := by
  obtain ⟨f, hf, hflat, hcone⟩ := exists_plane_of_isTopologicallySliceKnot hK
  obtain ⟨E, tE, p, T, hp, hs, h2, hpc, -, hT2, hpT, hTT, hfree, hfibT⟩ :=
    exists_doubleCover_compl_range_plane hf hflat isAcyclic_univ_of_contractibleSpace
  have hcone₂ := smul_mem_range_iff_mem K hcone
  have := Completion.t2Space (p := p)
  let csU := ChartedSpace.ofForallExistsChart (EuclideanSpace ℝ (Fin 4)) (Completion p)
    (exists_chart_completion hf hflat isAcyclic_univ_of_contractibleSpace hp h2)
  have : PathConnectedSpace (Completion p) := pathConnectedSpace_completion hf hflat hp h2 hs
  have : LocallyPathConnectedSpace (Completion p) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 4)) _
  -- the end and the lens covering
  obtain ⟨Φ₀, hΦ, hΦp, hΦr⟩ := exists_endEmbedding C hf hflat hcone hp h2
  let Φ : C(↥(C.rootCover 2) × ↥(Ioi (1 : ℝ)), Completion p) := ⟨Φ₀, hΦ.continuous⟩
  have hΦn : ∀ a, ‖Completion.proj (Φ a)‖ = a.2 := fun a => by
    rw [show Completion.proj (Φ a) = _ from hΦp a, norm_smul,
      mem_sphere_zero_iff_norm.1 (C.proj 2 a.1).2, mul_one,
      Real.norm_of_nonneg (zero_le_one.trans (le_of_lt a.2.2))]
  obtain ⟨π₀, hπd, hπs, hπfib⟩ := h.exists_lensCovering hk C
  let π : C(sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, ↥(C.rootCover 2)) :=
    ⟨π₀, hπd.contMDiff.continuous⟩
  have hN : 1 < (2 * k + 1) ^ 2 := Nat.one_lt_pow two_ne_zero (by omega)
  have hodd : Odd ((2 * k + 1) ^ 2) := (odd_two_mul_add_one k).pow
  have hπcov := isCoveringMap_of_lensFibres (π := π) hN hπfib hπd.isLocalHomeomorph hπs hodd
  have hM := nontrivial_chainHomology_one_of_lensFibres (π := π) hN hπfib hπd.isLocalHomeomorph
    hπs hodd
  have := Manifold3.ComplexSphere.simplyConnectedSpace
  have : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  have : PathConnectedSpace ↥(C.rootCover 2) := hπs.pathConnectedSpace π.continuous
  obtain ⟨a, ha⟩ := exists_endClass_ne_zero hf hflat hcone₂ hp hs h2 T hTT hfree hpT hfibT hM hΦ
    hΦn hΦr
  -- the first homology of the completion is finite
  obtain ⟨m₁, hm₁, hk₁⟩ :=
    exists_odd_zsmul_eq_zero_completion hf hflat hcone₂ hp h2 hs T hTT hfree hpT hfibT 0
  obtain ⟨m₂, hm₂, hk₂⟩ :=
    exists_odd_zsmul_eq_zero_completion hf hflat hcone₂ hp h2 hs T hTT hfree hpT hfibT 1
  have hfg := finite_homology_completion hf hflat hcone₂ hp h2 1
  have hm₁0 : m₁ ≠ 0 := fun h => by simp [h] at hm₁
  have : Finite ((chainHomology 1).obj (TopCat.of (Completion p))) := by
    have hfg' : AddGroup.FG ((chainHomology 1).obj (TopCat.of (Completion p))) :=
      Module.Finite.iff_addGroup_fg.1 (by convert hfg; exact Subsingleton.elim _ _)
    exact AddCommGroup.finite_of_fg_isAddTorsion _ fun x =>
      isOfFinAddOrder_iff_zsmul_eq_zero.2 ⟨m₁, hm₁0, hk₁ x⟩
  have : Finite (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of (Completion p))) :=
    Finite.of_equiv _ (intCoeffEquiv 1 (Completion p)).toEquiv
  have hU : ∀ u : Completion p,
      ∃ e : OpenPartialHomeomorph (Completion p) (EuclideanSpace ℝ (Fin 4)), u ∈ e.source :=
    exists_chart_completion hf hflat isAcyclic_univ_of_contractibleSpace hp h2
  have hslsc : SemilocallySimplyConnected (Completion p) :=
    ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin 4)) _
  -- the covering of the character
  obtain ⟨q₀, b, hq₀, B, tB, aB, q, s, k₀, hdvd, hq, hB, hk₀, hqs, hsρ⟩ :=
    exists_characterCover hslsc hπcov hπs (apply_lensRotation hπfib)
      (iterate_lensRotation_self hN) (exists_iterate_lensRotation_eq hN hπfib) (endSection Φ)
      ⟨intCoeffEquiv 1 _ a, fun h0 => ha ((intCoeffEquiv 1 _).injective
        ((intCoeffEquiv_map _ a).trans (h0.trans (map_zero _).symm)))⟩
  have : NeZero (q₀ ^ (b + 1)) := ⟨pow_ne_zero _ hq₀.ne_zero⟩
  have := hq.toContinuousConstSMul
  have : T2Space B := hq.isCoveringMap.t2Space
  obtain ⟨O, hO⟩ := exists_isOrientation_of_odd_zsmul_eq_zero (n := 4) (by norm_num) hU
    (m := m₁) hm₁ fun c => by
      obtain ⟨c, rfl⟩ := (intCoeffEquiv 1 (Completion p)).surjective c
      rw [← map_zsmul, hk₁, map_zero]
  have hcore : ∀ r : ℝ, IsCompact ((fun u : Completion p => ‖Completion.proj u‖) ⁻¹' Iic r) := by
    intro r
    convert isCompact_preimage_closedBall hf hp h2 r using 1
    ext u
    simp
  obtain ⟨m, e, he, hm, hcpt, he0, hmq, hqe, heg, her, hcl, hco⟩ :=
    exists_coverEnd hq Φ (n := fun u => ‖Completion.proj u‖) Completion.continuous_proj.norm
      hcore hΦ hΦn hΦr
  exact ⟨{
      plane := f
      isClosedEmbedding_plane := hf
      hasFlatChartAt_plane := hflat
      mem_range_plane_iff := hcone
      Sheets := E
      double := p
      isCoveringMap_double := hp
      surjective_double := hs
      natCard_preimage_double := h2
      swap := T
      swap_swap := hTT
      swap_ne := hfree
      double_swap := hpT
      eq_or_eq_swap := hfibT
      lens := π
      isLocalDiffeomorph_lens := hπd
      surjective_lens := hπs
      lens_eq_iff := hπfib
      endMap := Φ
      isOpenEmbedding_endMap := hΦ
      proj_endMap := hΦp
      range_endMap := hΦr
      subsingleton_cohomology :=
        subsingleton_singularCohomologyB_of_zsmul_eq_zero (fun h => by simp [h] at hm₂) hk₂
      p := q₀
      exponent := b
      prime_p := hq₀
      dvd_order := hdvd
      Cover := B
      cover := q
      isQuotientCoveringMap_cover := hq
      exists_chart_cover := fun x => by
        obtain ⟨e₁, he₁, hqe₁⟩ := hq.isCoveringMap.isLocalHomeomorph x
        obtain ⟨e₂, he₂⟩ := hU (q x)
        exact ⟨e₁.trans e₂, he₁, show e₁ x ∈ e₂.source by rwa [← hqe₁]⟩
      orientation := pullbackOrientation q O
      isOrientation_orientation := hO.pullback hq.isCoveringMap.isLocalHomeomorph
      mapsOrientation_smul := mapsOrientation_smul_pullback hq O
      generator := k₀
      orderOf_generator := hk₀
      lift := s
      cover_lift := hqs
      lift_lensRotation := hsρ
      fibreMap := m
      coverEnd := e
      isCoveringMap_fibreMap := hm
      compactSpace_fibre := hcpt
      isOpenEmbedding_coverEnd := he
      coverEnd_zero := he0
      cover_coe := hmq
      cover_coverEnd := hqe
      coverEnd_smul := heg
      range_coverEnd := her
      isClosed_tail := hcl
      isCompact_core := hco }⟩

end Knot.IsDoubleTwist

end
