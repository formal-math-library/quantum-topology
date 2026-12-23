/-
The type of the disc with bands of the standard pairing.
-/
import Canon.Lemmas.Bordism.CompactSurfaceDiffeomorph
import Canon.Lemmas.FloerApplications.Contact.BandedDisc.Boundary
import Canon.Lemmas.FloerAnalysis.NICE.CellsDomain
import Canon.Lemmas.FundamentalGroup.InteriorPush
import Canon.Lemmas.Manifold.CompactHomologyFinite
import Canon.Lemmas.Surface.BordismModel
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.Surface.EulerArcCut
import Canon.Lemmas.Surface.EulerType
import Canon.Lemmas.Surface.InteriorType

/-!
# The type of the disc with bands

A compact connected oriented surface has the type given by its genus and the number of its
boundary circles.  Removing the middles of the bands from the interior of the disc with bands
leaves an open disc, so its Euler characteristic is one less the number of bands.

## Main results

* `FarFloer.Contact.exists_isOfType_of_orientation`: the type of an oriented bordered surface.
* `FarFloer.Contact.BandedDisc.isOfType_stdPairing`: the standard pairing gives genus `g` and
  `m + 1` circles.
-/

open Set Function Filter Topology Metric AlgebraicTopology
open scoped ContDiff Manifold Real

noncomputable section

namespace FarFloer.Contact

/-- A compact connected oriented surface has the type of some genus and of the number of its
boundary circles. -/
theorem exists_isOfType_of_orientation {X : Type} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ConnectedSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
    [IsManifold (𝓡∂ 2) ∞ X] (o : Manifold.Orientation (𝓡∂ 2) X) :
    ∃ g, Surface.IsOfType X g (Nat.card (ConnectedComponents ((𝓡∂ 2).boundary X))) 0 := by
  obtain ⟨L, W, f, -⟩ := BordismB.exists_bordism_diffeomorph_of_compact o
  have : ConnectedSpace W.carrier :=
    f.toHomeomorph.symm.surjective.connectedSpace f.toHomeomorph.symm.continuous
  obtain ⟨x⟩ : Nonempty W.carrier := inferInstance
  have h := (BordismB.isOfType_carrier_of_connectedSpace W
    (ConnectedComponents.mk x)).of_homeomorph f.toHomeomorph
  have h' := h
  obtain ⟨D, P, hD, hdisj, hDP, -, ⟨u⟩⟩ := h'
  have hn := Surface.card_connectedComponents_not_isPlanarAt_of_homeomorph D
    (P : Set (Surface.standard _)) (fun x => Surface.StandardModel.exists_chart _ x)
    (fun j => (hD j).continuous)
    (fun j => (hD j).injective) hdisj P.finite_toSet hDP u
  have hb : (𝓡∂ 2).boundary X = {s | ¬ Surface.IsPlanarAt s} := by
    rw [← ModelWithCorners.compl_interior,
      Surface.interior_eq_setOf_isPlanarAt (𝓡∂ 2) finrank_euclideanSpace_fin]
    rfl
  refine ⟨BordismB.genus W (ConnectedComponents.mk x), ?_⟩
  rw [hb]
  exact hn.symm ▸ h

namespace BandedDisc

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {Q : ℂ → X} {S : Fin d → ℝ × ℝ → X}
  {G : Fin d → X → ℝ × ℝ}

omit [T2Space X] in
/-- The part of a strip off its ends as an open copy of the plane in the interior. -/
theorem IsBandedModel.exists_band (h : IsBandedModel e Q S G) (k : Fin d) :
    ∃ b : ℂ → (𝓡∂ 2).interior X, IsOpenEmbedding b ∧
      range b = {x : (𝓡∂ 2).interior X | (x : X) ∈ S k '' stripBox} ∧
      b '' {z | z.im = 0} = {x : (𝓡∂ 2).interior X | (x : X) ∈ S k '' (Icc 0 1 ×ˢ {0})} := by
  let box : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo (-2) 2
  let u : ℂ → ℝ × ℝ := fun z =>
    (Real.arctan z.re / π + 1 / 2, Real.arctan z.im * (4 / π))
  let v : ℝ × ℝ → ℂ := fun p =>
    ⟨Real.tan (π * (p.1 - 1 / 2)), Real.tan (p.2 * (π / 4))⟩
  have hπ := Real.pi_pos
  have hu : ∀ z, u z ∈ box := fun z => by
    have h1 := Real.arctan_mem_Ioo z.re
    have h2 := Real.arctan_mem_Ioo z.im
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [u]
    · have := (lt_div_iff₀ hπ).2 (show -(1 / 2) * π < Real.arctan z.re by linarith [h1.1])
      exact neg_lt_iff_pos_add.1 this
    · have := (div_lt_iff₀ hπ).2 (show Real.arctan z.re < 1 / 2 * π by linarith [h1.2])
      exact lt_sub_iff_add_lt.1 (this.trans_le (by norm_num))
    · rw [mul_div, lt_div_iff₀ hπ]
      linarith [h2.1]
    · rw [mul_div, div_lt_iff₀ hπ]
      linarith [h2.2]
  have hvu : ∀ z, v (u z) = z := fun z => by
    have e1 : π * (Real.arctan z.re / π + 1 / 2 - 1 / 2) = Real.arctan z.re := by field_simp; ring
    have e2 : Real.arctan z.im * (4 / π) * (π / 4) = Real.arctan z.im := by field_simp
    apply Complex.ext <;> simp only [u, v, e1, e2, Real.tan_arctan]
  have hang : ∀ p ∈ box, π * (p.1 - 1 / 2) ∈ Ioo (-(π / 2)) (π / 2) ∧
      p.2 * (π / 4) ∈ Ioo (-(π / 2)) (π / 2) := fun p hp => by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith
  have huv : ∀ p ∈ box, u (v p) = p := fun p hp => by
    obtain ⟨h1, h2⟩ := hang p hp
    ext <;> simp only [u, v, Real.arctan_tan h1.1 h1.2, Real.arctan_tan h2.1 h2.2] <;> field_simp
    exact sub_add_cancel _ _
  have hvc : ContinuousOn v box := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => Real.tan (π * (p.1 - 1 / 2))) box :=
      Real.continuousOn_tan_Ioo.comp (by fun_prop) fun p hp => (hang p hp).1
    have h2 : ContinuousOn (fun p : ℝ × ℝ => Real.tan (p.2 * (π / 4))) box :=
      Real.continuousOn_tan_Ioo.comp (by fun_prop) fun p hp => (hang p hp).2
    exact Complex.equivRealProdCLM.symm.continuous.comp_continuousOn (h1.prodMk h2)
  have hsub : box ⊆ stripBox := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hint : ∀ p ∈ stripBox, (S k p ∈ (𝓡∂ 2).interior X ↔ p ∈ box) := fun p hp => by
    rw [← ModelWithCorners.compl_boundary, mem_compl_iff, h.strip_mem_boundary_iff k p hp]
    constructor
    · intro h0
      push Not at h0
      exact ⟨⟨lt_of_le_of_ne hp.1.1 h0.1.symm, lt_of_le_of_ne hp.1.2 h0.2⟩, hp.2⟩
    · rintro ⟨⟨h1, h2⟩, -⟩ (h0 | h0) <;> linarith
  have hSu : ∀ z, S k (u z) ∈ (𝓡∂ 2).interior X := fun z => (hint _ (hsub (hu z))).2 (hu z)
  have huc : Continuous u := by fun_prop
  have hbc : Continuous fun z => S k (u z) :=
    (h.contMDiffOn_strip k).continuousOn.comp_continuous huc fun z => hsub (hu z)
  let W : Set ((𝓡∂ 2).interior X) := {x | (x : X) ∈ S k '' stripBox}
  have hG : ∀ x ∈ W, G k x ∈ box ∧ S k (G k x) = x := by
    rintro x ⟨p, hp, hx⟩
    rw [← hx, h.inv_apply k p hp]
    exact ⟨(hint p hp).1 (hx ▸ x.2), rfl⟩
  let b : ℂ → (𝓡∂ 2).interior X := fun z => ⟨S k (u z), hSu z⟩
  have hbW : ∀ z, b z ∈ W := fun z => ⟨u z, hsub (hu z), rfl⟩
  have hinv : ∀ z, v (G k (b z : X)) = z := fun z => by
    rw [h.inv_apply k _ (hsub (hu z)), hvu]
  have hbv : ∀ x ∈ W, b (v (G k x)) = x := fun x hx =>
    Subtype.ext (by show S k _ = _; rw [huv _ (hG x hx).1, (hG x hx).2])
  refine ⟨b, .of_continuous_injective_isOpenMap (hbc.subtype_mk _)
    (fun z w hzw => by rw [← hinv z, ← hinv w, hzw]) fun V hV => ?_, ?_, ?_⟩
  · have hW : IsOpen W := (h.isOpen_image k).preimage continuous_subtype_val
    have hc : ContinuousOn (fun x : (𝓡∂ 2).interior X => v (G k (x : X))) W :=
      hvc.comp (((h.contMDiffOn_inv k).continuousOn).comp continuous_subtype_val.continuousOn
        fun _ hx => hx) fun x hx => (hG x hx).1
    have : b '' V = W ∩ (fun x : (𝓡∂ 2).interior X => v (G k (x : X))) ⁻¹' V := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨hbW z, by rw [mem_preimage, hinv]; exact hz⟩
      · exact fun hx => ⟨_, hx.2, hbv x hx.1⟩
    rw [this]
    exact hc.isOpen_inter_preimage hW hV
  · ext x
    exact ⟨fun ⟨z, hz⟩ => hz ▸ hbW z, fun hx => ⟨_, hbv x hx⟩⟩
  · ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨u z, ⟨Ioo_subset_Icc_self (hu z).1, by simp [u, show z.im = 0 from hz]⟩, rfl⟩
    · rintro ⟨⟨p, q⟩, ⟨hp, hq⟩, hx⟩
      obtain rfl : q = 0 := hq
      have hpm : (p, (0 : ℝ)) ∈ stripBox := ⟨hp, by norm_num⟩
      have hb' : (p, (0 : ℝ)) ∈ box := (hint _ hpm).1 (hx ▸ x.2)
      exact ⟨v (p, 0), by simp [v], Subtype.ext (by show S k _ = _; rw [huv _ hb', hx])⟩

/-- **The Euler characteristic of the interior of a disc with `d` bands is `1 - d`.** -/
theorem IsBandedModel.eulerCharacteristic_interior [CompactSpace X] [IsManifold (𝓡∂ 2) ∞ X]
    (h : IsBandedModel e Q S G) :
    eulerCharacteristic ((𝓡∂ 2).interior X) = 1 - d := by
  choose b hb hbr hbl using h.exists_band
  obtain ⟨N, hN⟩ := exists_isHomologyFinite_of_compactSpace (𝓡∂ 2) X
  obtain ⟨E, -, -⟩ := Manifold.exists_homotopyEquiv_interior (J := 𝓡∂ 2) (F := X)
  have hline : ∀ k, IsClosed (b k '' {z | z.im = 0}) := fun k => by
    rw [hbl k]
    exact ((((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod isCompact_singleton).image_of_continuousOn
      ((h.contMDiffOn_strip k).continuousOn.mono fun p hp =>
        ⟨hp.1, by rw [mem_singleton_iff.1 hp.2]; norm_num⟩)).isClosed).preimage
      continuous_subtype_val
  obtain ⟨-, hc⟩ := Surface.eulerCharacteristic_compl_points_union_arcs
    (fun i : Empty => nomatch i) (fun i => nomatch i) (fun i => nomatch i) b hb
    (fun _ i => nomatch i) (fun k => by simpa [range_eq_empty] using hline k)
    (fun k l hkl => by
      rw [hbr k, hbl l]
      refine disjoint_left.2 fun x hx hx' => disjoint_left.1 (h.disjoint_image hkl) hx ?_
      obtain ⟨p, hp, hpx⟩ := hx'
      exact ⟨p, ⟨hp.1, by rw [mem_singleton_iff.1 hp.2]; norm_num⟩, hpx⟩)
    (hN.of_homotopyEquiv E)
  set R : Set ((𝓡∂ 2).interior X) := (range fun i : Empty => (nomatch i : ℂ → _) 0) ∪
    ⋃ k, b k '' {z | z.im = 0} with hR
  have hball : Nonempty (↥Rᶜ ≃ₜ ball (0 : ℂ) 1) := by
    have hside : ∀ p s, side e p s ∈ closedBall (0 : ℂ) 1 := fun p s =>
      mem_closedBall_zero_iff.2 (norm_side p s).le
    have hmem : ∀ x : (𝓡∂ 2).interior X, x ∈ R ↔
        ∃ k, ∃ p ∈ Icc (0 : ℝ) 1, S k (p, 0) = (x : X) := fun x => by
      simp only [hR, range_eq_empty, empty_union, mem_iUnion, hbl, mem_ofPred_eq]
      refine exists_congr fun k => ⟨?_, fun ⟨p, hp, hx⟩ => ⟨(p, 0), ⟨hp, rfl⟩, hx⟩⟩
      rintro ⟨⟨p, q⟩, ⟨hp, hq⟩, hx⟩
      obtain rfl : q = 0 := hq
      exact ⟨p, hp, hx⟩
    have hin : ∀ z ∈ ball (0 : ℂ) 1, ∃ hz : Q z ∈ (𝓡∂ 2).interior X,
        (⟨Q z, hz⟩ : (𝓡∂ 2).interior X) ∉ R := fun z hz => by
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
      have hzc : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
      refine ⟨?_, fun hzR => ?_⟩
      · rw [← ModelWithCorners.compl_boundary, mem_compl_iff, h.mem_boundary_iff hzc]
        exact fun h' => hz1.ne h'.1
      · obtain ⟨k, p, hp, hpz⟩ := (hmem _).1 hzR
        have hs : 2 * p - 1 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
        have h1 := h.apply_side k true _ hs
        rw [show (2 * p - 1 + 1) / 2 = p by ring, hpz] at h1
        rcases h.eq_or_of_apply_eq hzc (hside _ _) h1.symm with rfl | ⟨i, c, s, -, rfl, -⟩
        all_goals exact hz1.ne (norm_side _ _)
    let f : ball (0 : ℂ) 1 → ↥Rᶜ := fun z =>
      ⟨⟨Q z, (hin z z.2).1⟩, (hin z z.2).2⟩
    have hball_of : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ y : ↥Rᶜ, Q z = ((y : (𝓡∂ 2).interior X) : X) →
        z ∈ ball (0 : ℂ) 1 := fun z hz y hy => by
      refine mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hz) fun h1 => ?_)
      have hnb : Q z ∉ (𝓡∂ 2).boundary X := by
        rw [← ModelWithCorners.compl_interior, hy]
        exact not_not_intro y.1.2
      rw [h.mem_boundary_iff hz] at hnb
      push Not at hnb
      obtain ⟨⟨i, c⟩, s, hs, rfl⟩ := hnb h1
      rw [h.apply_side i c s (Ioo_subset_Icc_self hs)] at hy
      exact y.2 ((hmem _).2 ⟨i, _, ⟨by linarith [hs.1], (add_div_two_lt_right.2 hs.2).le⟩, hy⟩)
    have hfc : Continuous f := ((h.continuousOn.comp_continuous continuous_subtype_val
      fun z => ball_subset_closedBall z.2).subtype_mk _).subtype_mk _
    have hfi : Injective f := fun z w hzw => by
      rcases h.eq_or_of_apply_eq (ball_subset_closedBall z.2) (ball_subset_closedBall w.2)
        (congrArg (fun y : ↥Rᶜ => ((y : (𝓡∂ 2).interior X) : X)) hzw) with hh | ⟨i, c, s, -, hh, -⟩
      · exact Subtype.ext hh
      · exact absurd (mem_ball_zero_iff.1 z.2) (by rw [hh, norm_side]; exact lt_irrefl _)
    have hfs : Surjective f := fun y => by
      obtain ⟨z, hz, hzy⟩ := h.image_eq.ge (mem_univ ((y : (𝓡∂ 2).interior X) : X))
      exact ⟨⟨z, hball_of z hz y hzy⟩, Subtype.ext (Subtype.ext hzy)⟩
    have hfcl : IsClosedMap f := fun C hC => by
      obtain ⟨C', hC', rfl⟩ := isClosed_induced_iff.1 hC
      have hcl : IsClosed (Q '' (C' ∩ closedBall 0 1)) :=
        (((isCompact_closedBall 0 1).inter_left hC').image_of_continuousOn
          (h.continuousOn.mono inter_subset_right)).isClosed
      convert (hcl.preimage (continuous_subtype_val.comp continuous_subtype_val) :
        IsClosed ((fun y : ↥Rᶜ => ((y : (𝓡∂ 2).interior X) : X)) ⁻¹' _)) using 1
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, ⟨hz, ball_subset_closedBall z.2⟩, rfl⟩
      · rintro ⟨z, ⟨hz, hzc⟩, hzy⟩
        exact ⟨⟨z, hball_of z hzc y hzy⟩, hz, Subtype.ext (Subtype.ext hzy)⟩
    exact ⟨((IsClosedEmbedding.of_continuous_injective_isClosedMap hfc hfi
      hfcl).isEmbedding.toHomeomorphOfSurjective hfs).symm⟩
  rw [FloerAnalysis.Cells.eulerCharacteristic_of_homeomorph_ball hball] at hc
  simp only [Fintype.card_empty, Fintype.card_fin] at hc
  push_cast at hc
  linarith

/-- **The standard pairing gives genus `g` and `m + 1` circles.** -/
theorem isOfType_stdPairing [CompactSpace X] [ConnectedSpace X] [IsManifold (𝓡∂ 2) ∞ X]
    (o : Manifold.Orientation (𝓡∂ 2) X) {g m : ℕ} {S : Fin (2 * g + m) → ℝ × ℝ → X}
    {G : Fin (2 * g + m) → X → ℝ × ℝ} (h : IsBandedModel (stdPairing g m) Q S G) :
    Surface.IsOfType X g (m + 1) 0 := by
  obtain ⟨g', hg⟩ := exists_isOfType_of_orientation o
  rw [card_boundary_stdPairing h] at hg
  have h1 := (hg.interior (𝓡∂ 2) finrank_euclideanSpace_fin).eulerCharacteristic_eq_of_punctured
  rw [h.eulerCharacteristic_interior] at h1
  push_cast at h1
  obtain rfl : g' = g := by omega
  exact hg

end BandedDisc

end FarFloer.Contact
