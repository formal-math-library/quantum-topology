/-
The planar cut of the middle surface of a node off the knot it carries.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.NodeLevelCut
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.SlabWalls

/-!
# The cut of a carried knot

The middle surface off the cores of the saddles of index one is the part over the source, a sphere
with punctures.  With the feet of a carried knot at zero and infinity it is a punctured plane, and
the cores with the positive axis are a planar cut.  Below a time above all tubes the slabs and the
ribbon over the axis extend this cut to the side off the knot, so circles bounding discs there are
killed.

## Main results

* `FloerAnalysis.MOV.hasKillingCut`.
-/

noncomputable section

open Set Function Filter Real Canon Canon.HeegaardFlow.MiddleSurface
open scoped Manifold ContDiff Topology

namespace FloerAnalysis.MOV

variable {M : ClosedOrientedManifold 3} {H : HeegaardFlow M} {m : H.MiddleSurface}

/-- The source with the orbits over a compact set which comes from it, up to a time, is closed. -/
theorem isClosed_insert_source_image_collar {S : Set m.surface.carrier} (hS : IsCompact S)
    (hsub : S ⊆ m.comingFrom H.source) (c : ℝ) :
    IsClosed (insert H.source (m.collar '' (S ×ˢ Iic c))) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  simp only [mem_compl_iff, mem_insert_iff, not_or] at hx
  obtain ⟨U, V, hU, hV, hsU, hxV, hUV⟩ := t2_separation (Ne.symm hx.1)
  obtain ⟨T, hT⟩ := m.exists_forall_collar_mem hS hsub (hU.mem_nhds hsU)
  have hc : Continuous m.collar := m.isLocalDiffeomorph.contMDiff.continuous
  have hK : IsCompact (m.collar '' (S ×ˢ Icc T c)) := (hS.prod isCompact_Icc).image hc
  refine ⟨V \ m.collar '' (S ×ˢ Icc T c), fun y hy => ?_, hV.sdiff hK.isClosed,
    hxV, fun h => hx.2 (image_mono (prod_mono subset_rfl Icc_subset_Iic_self) h)⟩
  rintro (rfl | ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩)
  · exact disjoint_left.1 hUV hsU hy.1
  · rcases le_total t T with h | h
    · exact disjoint_left.1 hUV (hT z hz t h) hy.1
    · exact hy.2 ⟨(z, t), ⟨hz, h, ht⟩, rfl⟩

/-- **The killing cut.**  The middle surface of a node has a planar cut off the knot it carries
which kills the circles bounding discs below it off the knot. -/
theorem hasKillingCut (m : H.MiddleSurface) {K : Circle → M.carrier}
    (h : H.toLinearZeroFlow.CarriesKnot K) : HasKillingCut m K := by
  classical
  have := m.connectedSpace
  obtain ⟨B⟩ := m.nonempty_saddleBands
  obtain ⟨c, hc⟩ := B.exists_isAboveTubes
  set n := (H.zeros 1).card
  let e : Fin n ≃ H.zeros 1 := (H.zeros 1).equivFin.symm
  have hp : H.source ∈ H.zeros 0 := H.mem_zeros_zero_iff.2 rfl
  have hK1 : K 1 = H.source := H.mem_zeros_zero_iff.1 h.source_mem
  set a := m.upperFoot K
  set b := m.lowerFoot K
  set A := m.comingFrom H.source
  have hAeq : (⋃ i, (B.core (e i)).range)ᶜ = A :=
    (congrArg compl (iUnion_congr_of_surjective e e.surjective fun _ => rfl)).trans
      (B.compl_iUnion_core hp)
  have hnotA : ∀ i t, B.band (e i) (t, 0) ∉ A := fun i t hA =>
    hAeq.symm.subset hA (mem_iUnion.2 ⟨i, t, rfl⟩)
  have hAo : IsOpen A := hAeq ▸ (isClosed_iUnion_of_finite fun i => by
    obtain ⟨f, hf, -, hfr⟩ := (B.core (e i)).exists_circleMap
    exact hfr ▸ (isCompact_range hf).isClosed).isOpen_compl
  have haA : a ∈ A := by
    have := (m.mem_comingFrom_of_eq_foot h (y := a) (.inl rfl)).1
    rwa [hK1] at this
  have hbA : b ∈ A := by
    have := (m.mem_comingFrom_of_eq_foot h (y := b) (.inr rfl)).1
    rwa [hK1] at this
  obtain ⟨g, hg, hgfin⟩ := m.exists_isEmbedding_sphere hp
  obtain ⟨f, P, η, hη, hP, hf, himg, hPη, hcomp, hball, hends⟩ :=
    exists_planeCoordinate hg hgfin haA hbA (m.upperFoot_ne_lowerFoot h)
  set A₀ := A \ {a, b}
  have hA₀o : IsOpen A₀ := hAo.sdiff (toFinite _).isClosed
  have hfc : ContinuousOn f A₀ := continuousOn_iff_continuous_domRestrict.2 hf.continuous
  set Sect := A₀ ∩ f ⁻¹' {ζ | |ζ.im| < η * ζ.re}
  have hSecto : IsOpen Sect := hfc.isOpen_inter_preimage hA₀o
    (isOpen_lt Complex.continuous_im.abs (continuous_const.mul Complex.continuous_re))
  -- thin bands
  have hTc := hcomp {ζ | |ζ.im| ≤ η * ζ.re}
    (isClosed_le Complex.continuous_im.abs (continuous_const.mul Complex.continuous_re))
    (disjoint_left.2 fun ζ hζ hζP => hPη ζ hζP hζ)
  obtain ⟨r, hr, hr4, hrT⟩ := exists_thin_bands B e hTc fun i t ht => hnotA i t (by
    rcases ht with (ht | ht) | ht
    exacts [ht ▸ haA, ht ▸ hbA, ht.1.1])
  have hband2 : ∀ i, ∀ q : ℝ × ℝ, q.2 ∈ Ioo (-(2 * r)) (2 * r) →
      B.band (e i) q ≠ a ∧ B.band (e i) q ≠ b ∧ B.band (e i) q ∉ Sect := fun i q hq => by
    have hn : B.band (e i) q ∉ ({a, b} : Set _) ∪ A₀ ∩ f ⁻¹' {ζ | |ζ.im| ≤ η * ζ.re} := fun hm =>
      disjoint_left.1 (hrT i) hm ⟨q, ⟨trivial, hq⟩, rfl⟩
    simp only [mem_union, mem_insert_iff, mem_singleton_iff, not_or] at hn
    exact ⟨hn.1.1, hn.1.2, fun hs => hn.2 ⟨hs.1, le_of_lt (show |(f _).im| < _ from hs.2)⟩⟩
  -- the walls below the time
  set Y := m.sideBelow c \ range K
  have hKfoot : ∀ y t, m.collar (y, t) ∈ range K ↔ y = a ∨ y = b := m.collar_mem_range_iff h
  have hS₀ := hcomp {ζ | ζ.im = 0 ∧ 0 ≤ ζ.re}
    ((isClosed_eq Complex.continuous_im continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_re))
    (disjoint_left.2 fun ζ hζ hζP => hPη ζ hζP (by
      rw [hζ.1, abs_zero]; exact mul_nonneg hη.le hζ.2))
  have hcl : IsClosed (Subtype.val ⁻¹'
      (m.collar '' ({y | y ∈ Sect ∧ (f y).im = 0} ×ˢ univ)) : Set Y) := by
    convert (isClosed_insert_source_image_collar hS₀ (union_subset (insert_subset haA
      (singleton_subset_iff.2 hbA)) fun y hy => hy.1.1) c).preimage
        (continuous_subtype_val (p := (· ∈ Y))) using 1
    ext x
    constructor
    · rintro ⟨⟨y, t⟩, ⟨⟨hy, h0⟩, -⟩, hx⟩
      refine Or.inr ⟨(y, t), ⟨Or.inr ⟨hy.1, h0, ?_⟩,
        m.collar_mem_sideBelow_iff.1 (hx ▸ x.2.1)⟩, hx⟩
      have h2 : |(f y).im| < η * (f y).re := hy.2
      rw [h0, abs_zero] at h2
      exact ((pos_iff_pos_of_mul_pos h2).1 hη).le
    · rintro (hx | ⟨⟨y, t⟩, ⟨hy, -⟩, hx⟩)
      · exact absurd ⟨1, hK1.trans hx.symm⟩ x.2.2
      rcases hy with hy | ⟨hy, h0, hre⟩
      · exact absurd ((hKfoot y t).2 hy) (hx ▸ x.2.2)
      · refine ⟨(y, t), ⟨⟨⟨hy, ?_⟩, h0⟩, trivial⟩, hx⟩
        show |(f y).im| < η * (f y).re
        rw [h0, abs_zero]
        refine mul_pos hη (lt_of_le_of_ne hre fun e0 => ?_)
        exact himg.subset (mem_image_of_mem f hy) (Or.inl (Complex.ext e0.symm h0))
  have hdS : ∀ i, Disjoint Sect (B.band (e i) '' (univ ×ˢ Ioo (-r) r)) := fun i =>
    disjoint_left.2 fun y hy ⟨q, ⟨_, hq⟩, hqy⟩ => (hband2 i q
      ⟨by linarith [hq.1], by linarith [hq.2]⟩).2.2 (hqy ▸ hy)
  obtain ⟨W, hW⟩ := exists_slabWalls B hc e hr hr4 hSecto (g := fun y => (f y).im)
    (Complex.continuous_im.comp_continuousOn (hfc.mono inter_subset_left)) hdS
    (sdiff_subset : Y ⊆ m.sideBelow c) hcl
  -- their traces on the surface
  have hjmem : ∀ x : knotFreeSurface m K, m.collar ((x : m.surface.carrier), c) ∈ Y := fun x =>
    ⟨m.collar_mem_sideBelow_iff.2 le_rfl, fun hx => x.2 ((hKfoot _ c).1 hx)⟩
  let j : knotFreeSurface m K → Y := fun x => ⟨m.collar ((x : m.surface.carrier), c), hjmem x⟩
  have hj : Continuous j := (m.isLocalDiffeomorph.contMDiff.continuous.comp
    (continuous_subtype_val.prodMk continuous_const)).subtype_mk _
  let W' : Walls (knotFreeSurface m K) (Option (Fin n)) :=
    ⟨fun o => j ⁻¹' W.nbhd o, fun o => W.coord o ∘ j, fun o => (W.isOpen_nbhd o).preimage hj,
      fun o o' ho => (W.pairwise_disjoint ho).preimage j,
      fun o => (W.continuousOn_coord o).comp hj.continuousOn fun _ hx => hx,
      W.isClosed_wall.preimage hj⟩
  obtain ⟨x₀, Q, hQ, hQW⟩ := exists_levelCut B e hη hP hf himg hPη hball hends hr
    (fun i q hq => ⟨(hband2 i q hq).1, (hband2 i q hq).2.1⟩) W' fun x => hW _ (hjmem x)
  refine ⟨x₀, Q, hQ, fun c' hc' hD => ?_⟩
  rw [hQW]
  -- the disc moved up to the time
  obtain ⟨D, hDr, hDb⟩ := hD
  have hflow : ∀ ζ, H.flow c (D ζ) ∈ Y := fun ζ => by
    refine ⟨?_, ?_⟩
    · rw [m.sideBelow_eq, mem_preimage, H.isFlow.neg_apply]
      exact (hDr (mem_range_self ζ)).1
    · rintro ⟨z, hz⟩
      refine (hDr (mem_range_self ζ)).2 ?_
      rw [← H.isFlow.neg_apply c (D ζ), ← hz]
      exact h.flow_mem (-c) z
  let D' : Metric.closedBall (0 : ℂ) 1 → Y := fun ζ => ⟨H.flow c (D ζ), hflow ζ⟩
  have hD' : Continuous D' :=
    (H.isFlow.continuous.comp (continuous_const.prodMk D.continuous)).subtype_mk _
  obtain ⟨ν, hν⟩ := exists_follows_starConvex W.isLocalCocycle
    ((convex_closedBall (0 : ℂ) 1).starConvex (Metric.mem_closedBall_self zero_le_one)) hD'
  let ι : Circle → Metric.closedBall (0 : ℂ) 1 := fun u =>
    ⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩
  have hι : Continuous ι := continuous_subtype_val.subtype_mk _
  have hfol := hν.comp hι
  have hrim : D' ∘ ι = j ∘ c' := funext fun u => Subtype.ext (by
    show H.flow c (D (ι u)) = m.collar (((c' u : knotFreeSurface m K) : m.surface.carrier), c)
    rw [hDb (ι u) u rfl, m.flow_collar, add_zero])
  rw [hrim] at hfol
  exact killed_range hc' (show IsLocalCocycle.Follows W'.cocycle c' (ν ∘ ι) from hfol)

end FloerAnalysis.MOV

end
