/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Exterior.Data
import Canon.Lemmas.HQFT.OrientationPreserving
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.FurtherProofs.Exterior.CutCobordism
import Canon.Lemmas.FurtherProofs.Exterior.PointExtension
import Canon.Lemmas.FurtherProofs.Exterior.PushOff
import Canon.Lemmas.FurtherProofs.Exterior.SmoothLevel

/-!
# Every filling has an exterior of its graph

The thickened graph has a flow across its frontier, so an ambient isotopy carries it onto a
sublevel of a smooth function, and the superlevel is a cobordism onto the surface.  Pushed off
the graph along the flow, the map of the filling is defined on all of it, and a homotopy relative
to the surface gives it the value `x` at the base points of the incoming end.

## Main results

* `FurtherProofs.HQFTComparison.nonempty_exteriorData`: exteriors exist.
-/

open Set Filter Topology CategoryTheory TensorCat HQFT DefectTQFT FieldTheoryResults.SurgeryHQFT
open HQFTExterior
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherProofs.HQFTComparison

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- The graph lies in the thickened graph. -/
theorem support_subset_graphBody {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W) :
    Γ.support ⊆ graphBody Γ := by
  refine union_subset_union (iUnion_mono fun c => image_mono ?_)
    (iUnion_mono fun a => image_mono ?_)
  · rintro ⟨r, s, z⟩ ⟨hr, hs, rfl : z = 0⟩
    exact ⟨hr, hs, by norm_num⟩
  · rintro ⟨r, s, z⟩ ⟨rfl : r = 1 / 2, hs, rfl : z = 0⟩
    exact ⟨⟨by norm_num, by norm_num⟩, hs, by norm_num⟩

/-- Every filling into a path connected space has an exterior of its graph. -/
theorem nonempty_exteriorData [PathConnectedSpace X] (P : Filling S φ) :
    Nonempty (ExteriorData P) := by
  classical
  set A := graphBody P.graph
  obtain ⟨V, θ, K, hV, hK, hAK, hKint, hθ, h0, hadd, hint, hfix, hmaps, hcr, -, -⟩ :=
    exists_graph_flow P.graph
  have hA : IsCompact A := isCompact_graphBody P.graph
  have hθc : Continuous fun p : ℝ × P.bare.W => θ p.1 p.2 := hθ.continuous
  have hfwd : ∀ t q, θ t (θ (-t) q) = q := fun t q => by rw [← hadd, add_neg_cancel, h0]
  obtain ⟨ε, hε, B, τ, hB, hτc, hτ, hθτ, hneg, hpos⟩ := exists_collar hθc h0 hadd hA hcr
  have hFA : frontier A ⊆ A := hA.isClosed.frontier_subset
  have hBK : B ⊆ K := fun q hq => hfwd (τ q) q ▸ hmaps _ _ (hAK (hFA (hτ q hq).2))
  obtain ⟨f, G, -, hf, hf0, -, -, hGK, hGO, hlt, heq, hgt, -, -⟩ :=
    exists_smooth_level hθ h0 hadd hint hK hKint hfix hmaps hA hAK hcr
      (O := B ∩ τ ⁻¹' Ioo (-(ε / 4)) (ε / 4)) (hτc.isOpen_inter_preimage hB isOpen_Ioo)
      (fun p hp => by
        obtain ⟨h1, h2⟩ := hθτ p hp 0 ⟨neg_neg_of_pos hε, hε⟩
        rw [h0] at h1 h2
        exact ⟨h1, show τ p ∈ Ioo (-(ε / 4)) (ε / 4) by rw [h2]; constructor <;> linarith⟩)
  set L : Set P.bare.W := {q | 0 ≤ f q}
  have hR : ∀ q, G 1 q ∈ L ↔ q ∉ interior A := fun q => by
    refine ⟨fun h hq => (hlt q hq).not_ge h, fun hq => ?_⟩
    by_cases hqA : q ∈ A
    · exact (heq q ⟨subset_closure hqA, hq⟩).ge
    · exact (hgt q hqA).le
  have hbd : ∀ m, P.bare.incl₁ m ∉ K := fun m hm =>
    disjoint_left.1 ((𝓡∂ (2 + 1)).disjoint_interior_boundary (M := P.bare.W)) (hKint _ hm)
      (P.bare.range_union ▸ Or.inr (mem_range_self m))
  have hLnhds : ∀ q, 0 < f q → L ∈ 𝓝 q := fun q hq =>
    mem_of_superset (hf.continuous.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hq))
      fun y (hy : 0 < f y) => hy.le
  have hcut : RegularCut P.bare.toCobordism L :=
    { isEmpty₀ := P.isEmpty₀
      isClosed := isClosed_le continuous_const hf.continuous
      regular := fun q hq => (lt_or_eq_of_le (show 0 ≤ f q from hq)).imp (hLnhds q) fun h =>
        ⟨hKint q (hf0 q h.symm).1, f, univ, univ_mem, hf.contMDiffOn, h.symm, fun e => by
          have h1 := (hf0 q h.symm).2
          rw [e] at h1
          exact lt_irrefl (0 : ℝ) h1, fun y _ => Iff.rfl⟩
      incl₁_nhds := fun m => hLnhds _ <| by
        have h1 := hgt _ fun h => hbd m (hAK h)
        rwa [hGK 1 _ (hbd m)] at h1 }
  set E := cutCobordism hcut
  have : LocallyConnectedSpace E.W :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (2 + 1)) E.W
  -- the map into the manifold
  let place : C(E.W, P.bare.W) :=
    ⟨fun w => (G 1).symm (cutPlace hcut w), (G 1).symm.continuous.comp (cutPlace hcut).continuous⟩
  have hmem : ∀ w, place w ∉ interior A := fun w => by
    refine (hR _).1 ?_
    rw [show G 1 (place w) = cutPlace hcut w from (G 1).apply_symm_apply _]
    exact (w : L).2
  have hrange : range place = (interior A)ᶜ := by
    refine Subset.antisymm (range_subset_iff.2 hmem) fun q hq => ⟨⟨G 1 q, (hR q).2 hq⟩, ?_⟩
    exact (G 1).symm_apply_apply q
  have hplace : IsClosedEmbedding place :=
    place.continuous.isClosedEmbedding fun a b h =>
      Subtype.ext ((G 1).symm.injective h)
  have hone : ∀ m, place (E.incl₁ m) = P.bare.incl₁ m := fun m => by
    refine ((G 1).symm_apply_eq).2 ?_
    exact (hGK 1 _ (hbd m)).symm
  have hB1 : ∀ m, P.bare.incl₁ m ∉ B := fun m h => hbd m (hBK h)
  -- pushing off the graph
  obtain ⟨ψ, hψc, hψ0, hψ⟩ := exists_pushOff hθc h0 hadd hA hε hB hτc hτ hθτ hneg hpos
  let push : ℝ → E.W → P.bare.W := fun t w => θ (t * ψ (place w)) (place w)
  have hpush : Continuous fun a : ℝ × E.W => push a.1 a.2 := by
    have h1 : Continuous fun w => ψ (place w) := hψc.comp_continuous place.continuous hmem
    exact hθc.comp ((continuous_fst.mul (h1.comp continuous_snd)).prodMk
      (place.continuous.comp continuous_snd))
  have hoff : ∀ (t : unitInterval) w, (0 < (t : ℝ) ∨ place w ∈ P.graph.supportᶜ) →
      push t w ∈ P.graph.supportᶜ := fun t w h => by
    rcases em (0 < (t : ℝ)) with ht | ht
    · exact fun hs => ((hψ _ (hmem w) t t.2).2 (Or.inl ht)) (support_subset_graphBody _ hs)
    · have ht0 : (t : ℝ) = 0 := le_antisymm (not_lt.1 ht) t.2.1
      simpa [push, ht0, h0] using h.resolve_left ht
  let g : C(E.W, X) := P.map.comp ⟨fun w => ⟨push 1 w, hoff 1 w (Or.inl zero_lt_one)⟩,
    (hpush.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  have hpush1 : ∀ t m, push t (E.incl₁ m) = P.bare.incl₁ m := fun t m => by
    simp only [push, hone, hψ0 _ (hB1 m), mul_zero, h0]
  have hgone : ∀ m, g (E.incl₁ m) = P.map ⟨P.bare.incl₁ m, P.incl₁_mem m⟩ := fun m =>
    congrArg P.map (Subtype.ext (hpush1 1 m))
  obtain ⟨g', hgg', hg'⟩ := exists_homotopicRel_eq_of_finite (2 + 1) g
    E.isClosedEmbedding₁.isClosed_range ((finite_basepoints E.base₀).image E.incl₀)
    (disjoint_left.2 fun q hq hq' => disjoint_left.1 E.disjoint_range
      (image_subset_range _ _ hq) hq') x
  obtain ⟨Hg⟩ := hgg'
  have hg'one : ∀ m, g' (E.incl₁ m) = P.map ⟨P.bare.incl₁ m, P.incl₁_mem m⟩ := fun m =>
    ((Hg.apply_one _).symm.trans (Hg.eq_fst 1 (mem_range_self m))).trans (hgone m)
  let cob : XCobordism.{0} X x 2 :=
    { E with
      charMap := g'
      charMap_basepoint₀ := fun p hp => hg' _ (mem_image_of_mem _ hp)
      charMap_basepoint₁ := fun p hp => (hg'one p).trans (P.map_basepoint p hp _) }
  have hval : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ (cutPlace hcut) := (cut_spec hcut).1
  refine ⟨{
    cob := cob
    toSurface :=
      { toDiffeomorph := Diffeomorph.refl (𝓡 2) P.bare.base₁.M ∞
        isPreserving := ManifoldOrientation.isPreserving_id P.bare.base₁.orientation
        image_basepoints := image_id _
        charMap_comp := fun m => (hg'one m).symm }
    place := place
    isClosedEmbedding := hplace
    range_eq := hrange
    apply_incl₁ := hone
    image_incl₀ := ?_
    orientation_eq := fun w => ?_
    charMap_homotopic := ?_ }⟩
  · have hz := cutPlace_image_incl₀ hcut
    ext q
    constructor
    · rintro ⟨w, hw, rfl⟩
      have h1 : cutPlace hcut w ∈ {q | q ∈ L ∧ L ∉ 𝓝 q} := hz ▸ mem_image_of_mem _ hw
      refine ⟨subset_closure (by_contra fun hqA => h1.2 (hLnhds _ ?_)), hmem w⟩
      exact (G 1).apply_symm_apply (cutPlace hcut w) ▸ hgt _ hqA
    · intro hq
      obtain ⟨w, rfl⟩ : q ∈ range place := by rw [hrange]; exact hq.2
      refine mem_image_of_mem _ ?_
      have h1 : cutPlace hcut w ∈ {q | q ∈ L ∧ L ∉ 𝓝 q} := by
        refine ⟨(w : L).2, fun hn => ?_⟩
        have h2 : (G 1) ⁻¹' L ∈ 𝓝 (place w) := (G 1).continuous.continuousAt.preimage_mem_nhds
          (((G 1).apply_symm_apply (cutPlace hcut w)).symm ▸ hn)
        have h3 : Tendsto (fun t => θ t (place w)) (𝓝[<] 0) (𝓝 (place w)) :=
          ((hθc.comp (continuous_id.prodMk continuous_const)).tendsto' 0 _ (h0 _)).mono_left
            nhdsWithin_le_nhds
        obtain ⟨t, ht1, ht2⟩ := ((h3.eventually h2).and (Ioo_mem_nhdsLT (neg_neg_of_pos hε))).exists
        exact (hR _).1 ht1 (hneg _ hq t ht2)
      rw [← hz] at h1
      obtain ⟨w', hw', e⟩ := h1
      rwa [Subtype.ext (show (w' : L).1 = (w : L).1 from e)] at hw'
  · -- a point of the component where the isotopy rests
    suffices h : ∃ w' ∈ connectedComponent w, (𝓡∂ (2 + 1)).IsInteriorPoint w' ∧
        ∀ᶠ y in 𝓝 w', place y = cutPlace hcut y by
      obtain ⟨w', hw', hi, hev⟩ := h
      refine ⟨w', hw', hi, hev.eventually_nhds.mono fun y hy =>
        (hval y).congr_of_eventuallyEq hy, ?_⟩
      rw [ManifoldOrientation.preservesAt_toOrientation_iff, Filter.EventuallyEq.mfderiv_eq hev,
        hev.self_of_nhds]
      exact cut_isPreserving hcut w'
    have hrest : ∀ y, G 1 (place y) = place y → place y = cutPlace hcut y := fun y hy =>
      hy.symm.trans ((G 1).apply_symm_apply _)
    by_cases hex : ∃ y ∈ connectedComponent w, place y ∈ B
    · obtain ⟨y, hy, hyB⟩ := hex
      set p := θ (-τ (place y)) (place y)
      have hp : p ∈ frontier A := (hτ _ hyB).2
      have hnn : 0 ≤ τ (place y) := not_lt.1 fun h => hmem y <| by
        have := hneg p hp _ ⟨(hτ _ hyB).1.1, h⟩
        rwa [hfwd] at this
      set J := uIcc (τ (place y)) (ε / 2)
      have hJ : ∀ s ∈ J, s ∈ Ico 0 ε := fun s hs => by
        have h2 : τ (place y) < ε := (hτ _ hyB).1.2
        obtain ⟨h3, h4⟩ := hs
        exact ⟨le_trans (le_min hnn (by linarith)) h3, h4.trans_lt (max_lt h2 (by linarith))⟩
      set T := place ⁻¹' ((fun s => θ s p) '' J)
      have hTr : (fun s => θ s p) '' J ⊆ range place := by
        rw [hrange]
        rintro _ ⟨s, hs, rfl⟩ hmemA
        rcases (hJ s hs).1.eq_or_lt with rfl | hs0
        · exact hp.2 (by simpa only [h0] using hmemA)
        · exact hpos p hp s ⟨hs0, (hJ s hs).2⟩ (interior_subset hmemA)
      have hT : IsPreconnected T := by
        rw [← hplace.isInducing.isPreconnected_image, image_preimage_eq_of_subset hTr]
        exact isPreconnected_uIcc.image _
          (hθc.comp (continuous_id.prodMk continuous_const)).continuousOn
      obtain ⟨w', hw'⟩ := hTr (mem_image_of_mem _ right_mem_uIcc)
      have hcomp : w' ∈ connectedComponent w := by
        rw [connectedComponent_eq hy]
        exact hT.subset_connectedComponent (show y ∈ T from ⟨_, left_mem_uIcc, hfwd _ _⟩)
          (show w' ∈ T from ⟨_, right_mem_uIcc, hw'.symm⟩)
      obtain ⟨hqB, hqτ⟩ := hθτ p hp (ε / 2) ⟨by linarith, by linarith⟩
      have hqA : θ (ε / 2) p ∉ A := hpos p hp (ε / 2) ⟨by linarith, by linarith⟩
      have hN : ∀ᶠ q in 𝓝 (place w'), q ∉ B ∩ τ ⁻¹' Ioo (-(ε / 4)) (ε / 4) := by
        rw [hw']
        filter_upwards [(hτc.continuousAt (hB.mem_nhds hqB)).preimage_mem_nhds
          (Ioi_mem_nhds (show ε / 4 < τ (θ (ε / 2) p) by rw [hqτ]; linarith))] with q hq hq'
        exact (lt_asymm hq hq'.2.2)
      have hev : ∀ᶠ z in 𝓝 w', place z = cutPlace hcut z :=
        (place.continuous.continuousAt.eventually hN).mono fun z hz => hrest z (hGO 1 _ hz)
      refine ⟨w', hcomp, ?_, hev⟩
      rw [(𝓡∂ (2 + 1)).isInteriorPoint_iff_not_isBoundaryPoint]
      intro hb
      rcases ((cut_spec hcut).2.2 w').1 hb with ⟨m, hm⟩ | h
      · refine hB1 m ?_
        rw [hm]
        show cutPlace hcut w' ∈ B
        rw [← hrest w' (hGO 1 _ hN.self_of_nhds), hw']
        exact hqB
      · refine h (hLnhds _ ?_)
        have h1 := hgt _ (hw'.symm ▸ hqA)
        rwa [show G 1 (place w') = cutPlace hcut w' from (G 1).apply_symm_apply _] at h1
    · push Not at hex
      obtain ⟨w', hw', hi⟩ := ((𝓡∂ (2 + 1)).dense_interior (M := E.W)
        ).exists_mem_open isOpen_connectedComponent ⟨w, mem_connectedComponent⟩
      refine ⟨w', hi, hw', ?_⟩
      filter_upwards [isOpen_connectedComponent.mem_nhds hi] with z hz
      exact hrest z (hGO 1 _ fun h => hex z hz h.1)
  · let Φ : C(unitInterval × supportFree P place, P.bare.W) :=
      ⟨fun a => push a.1 a.2.1, hpush.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))⟩
    have h1 : (pulledMap P place).HomotopicRel (g.restrict (supportFree P place))
        (Subtype.val ⁻¹' range E.incl₁) := ⟨{
      toFun := fun a => P.map ⟨Φ a, hoff a.1 _ (Or.inr a.2.2)⟩
      continuous_toFun := P.map.continuous.comp (Φ.continuous.subtype_mk _)
      map_zero_left := fun y => congrArg P.map (Subtype.ext (by simp [Φ, push, h0]))
      map_one_left := fun y => rfl
      prop' := fun t y hy => by
        obtain ⟨m, hm⟩ := hy
        refine congrArg P.map (Subtype.ext ?_)
        show push t y.1 = place y.1
        rw [← hm, hpush1, hone] }⟩
    have h2 : (g.restrict (supportFree P place)).HomotopicRel
        (g'.restrict (supportFree P place)) (Subtype.val ⁻¹' range E.incl₁) := ⟨{
      toFun := fun a => Hg (a.1, a.2.1)
      continuous_toFun := Hg.continuous.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      map_zero_left := fun y => Hg.apply_zero _
      map_one_left := fun y => Hg.apply_one _
      prop' := fun t y hy => Hg.eq_fst t hy }⟩
    exact (h1.trans h2).symm

end FurtherProofs.HQFTComparison

end
