/-
Every divided net is drawn.
-/
import Canon.DefectTQFT.Proofs.FRS.Realisation.Drawings
import Canon.DefectTQFT.Proofs.FRS.Realisation.SplicedCarried
import Canon.Lemmas.DefectTQFT.FRS.Net.Substar
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.Assemble
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.BoundaryFan
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.BoundaryField
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.BulkContent
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.Fringe

/-!
# Drawing divided nets

From a carried drawing in the region every divided net is drawn: small discs are chosen at its
vertices and edges, a thin fringe around the fixed part, contents of the discs are joined along the
segments and the result is spliced into the given drawing along the fringe.

## Main results

* `DefectTQFT.FRS.exists_small_discs`: small discs at the points of a division, apart.
* `DefectTQFT.FRS.canDraw`: every divided net is drawn.
-/

open CategoryTheory MonoidalCategory Set Metric Filter DGGPR
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

open DefectTQFT.Net (Disc)

namespace DefectTQFT.FRS

/-- Small discs at the points of a division: apart, in given neighbourhoods, of two rays at the
edges. -/
theorem exists_small_discs {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y]
    [IsManifold (𝓡∂ 2) ∞ Y] [T2Space Y] {M G V E : Set Y} (hG : Net.IsNet G)
    (hdiv : IsDivision M G V E) (O : Y → Set Y) (hO : ∀ q ∈ V ∪ E, O q ∈ 𝓝 q) :
    ∀ q ∈ V ∪ E, ∃ (D : Disc Y) (n : ℕ) (θ : Fin n → ℝ → ℝ), D.centrePt = q ∧
      Net.IsStar G D θ ∧ Net.CutsCleanly ∅ G D ∧ D.carrier ⊆ O q ∧ (q ∈ E → n = 2) := by
  intro q hq
  have key : ∀ {n : ℕ} {θ : Fin n → ℝ → ℝ} (D : Disc Y), D.centrePt = q → Net.IsStar G D θ →
      ∃ D' : Disc Y, D'.centrePt = q ∧ Net.IsStar G D' θ ∧ Net.CutsCleanly ∅ G D' ∧
        D'.carrier ⊆ O q := fun {n θ} D hc h => by
    subst hc
    obtain ⟨r₀, hr₀, hle, hsub⟩ := D.exists_shrink_subset (hO _ hq)
    have hr : 0 < r₀ / 2 := half_pos hr₀
    refine ⟨D.shrink (r₀ / 2) hr (by linarith), rfl, h.shrink hr _,
      h.cutsCleanly_shrink hG.isClosed (by simp) hr (by linarith), hsub _ hr _ (by linarith)⟩
  by_cases hE : q ∈ E
  · obtain ⟨D, a, hc, h⟩ := hdiv.straight q
      ⟨hdiv.subset' hE, fun hV => disjoint_left.1 hdiv.disjoint hV hE⟩
    obtain ⟨D', h1, h2, h3, h4⟩ := key D hc h
    exact ⟨D', 2, _, h1, h2, h3, h4, fun _ => rfl⟩
  · obtain ⟨D, n, θ, hc, h⟩ := hG.hasStar q (hq.elim (fun h => hdiv.subset h) fun h => absurd h hE)
    obtain ⟨D', h1, h2, h3, h4⟩ := key D hc h
    exact ⟨D', n, θ, h1, h2, h3, h4, fun h => absurd h hE⟩

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}

/-- Near the zone a cut which misses a network on its circle misses it. -/
theorem eventually_cut_notMem {P : Model D} {b : X.Bulk} {W : Disc X.carrier} {τ : ℝ → ℝ}
    {K : Network X} (hin : W.radius < W.centre 0) (hR : (P.zone b).radius < W.radius)
    (hτ : ContinuousOn τ (Icc 0 W.radius))
    (h : W.coord.symm (Net.polar W.centre (P.zone b).radius (τ (P.zone b).radius)) ∉ K.trace) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ ρ ∈ Icc (P.zone b).radius ((P.zone b).radius + δ),
      W.coord.symm (Net.polar W.centre ρ (τ ρ)) ∉ K.trace := by
  set R₀ := (P.zone b).radius
  have h0 : 0 < R₀ := (P.zone b).radius_pos
  have hc : ContinuousOn (fun ρ => W.coord.symm (Net.polar W.centre ρ (τ ρ))) (Icc 0 W.radius) :=
    W.continuousOn_coord_symm.comp
      (continuousOn_const.add (continuousOn_id.smul (Net.continuous_dir.comp_continuousOn hτ)))
      fun ρ hρ => polar_mem_disc (r := 0) hin le_rfl le_rfl hρ _
  have hev : ∀ᶠ ρ in 𝓝 R₀, W.coord.symm (Net.polar W.centre ρ (τ ρ)) ∉ K.trace :=
    (hc.continuousAt (Icc_mem_nhds h0 hR)).eventually
      (K.isCompact_trace.isClosed.isOpen_compl.mem_nhds h)
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hev
  filter_upwards [Ioo_mem_nhdsGT hη] with δ hδ ρ hρ
  refine hball ?_
  rw [Real.dist_eq, abs_of_nonneg (by linarith [hρ.1])]
  linarith [hρ.2, hδ.2]

/-- **Every divided net is drawn** from a carried drawing in the region. -/
theorem canDraw (P : Model D) : CanDraw P := by
  classical
  intro G₁ V₁ E₁ disc₁ K₁ hK₁ hreg hcar G V E hG hdiv O hO W t hW hWd ht
  -- the width of the fringe
  obtain ⟨η, hη, hfr⟩ := hK₁.exists_isFringe
  have hin : ∀ b, (W b).radius < (W b).centre 0 := fun b =>
    radius_lt_centre_of_interior ((hW b).2.2.2.1
      ((W b).openPart_subset_carrier (W b).centrePt_mem_openPart))
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ≤ η ∧ ∀ b,
      (P.zone b).radius + 2 * δ < (W b).radius ∧
      ∀ ρ ∈ Icc (P.zone b).radius ((P.zone b).radius + 2 * δ),
        (W b).coord.symm (Net.polar (W b).centre ρ (t b ρ)) ∉ K₁.trace := by
    refine (show ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ≤ η from
      (eventually_le_nhds hη).filter_mono nhdsWithin_le_nhds).and (eventually_all.2 fun b => ?_)
    refine Eventually.and ?_ (tendsto_two_mul_nhdsGT.eventually
      (eventually_cut_notMem (hin b) (hW b).2.2.1 (ht b).1.continuousOn (ht b).2.2))
    exact (((continuous_const.add (continuous_const.mul continuous_id)).tendsto'
      0 (P.zone b).radius (by simp)).eventually
        (eventually_lt_nhds (hW b).2.2.1)).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε₀, ⟨hε₀η, hε₀W⟩, hε₀ : (0 : ℝ) < ε₀⟩ := (hev.and self_mem_nhdsWithin).exists
  set ε := ε₀ / 2 with hεdef
  have hε : 0 < ε := half_pos hε₀
  have hF₀ : IsFringe P K₁ ε₀ := hfr ε₀ ⟨hε₀, hε₀η⟩
  have hF : IsFringe P K₁ ε := hfr ε ⟨hε, by linarith⟩
  have hco : ∀ b, (W b).coord = (P.zone b).coord := fun b => by
    rw [Disc.coord, Disc.coord, (hW b).1]
  -- the rings lie in the bulk discs
  have hring : ∀ b, P.ring b (Iic ((P.zone b).radius + 2 * ε₀)) ⊆ (W b).carrier := fun b x hx => by
    refine ⟨(hW b).1 ▸ hx.1, ?_⟩
    rw [mem_preimage, mem_closedBall, hco b, (hW b).2.1]
    exact (show dist _ _ ≤ _ from hx.2).trans (hε₀W b).1.le
  have hringε : ∀ b, P.ring b (Iic ((P.zone b).radius + 2 * ε)) ⊆ (W b).carrier := fun b =>
    (P.ring_mono (Iic_subset_Iic.2 (by linarith))).trans (hring b)
  have hWc : ∀ b, (W b).centrePt = X.bulkPt b := fun b => by
    rw [← P.zone_centre b]
    simp only [Disc.centrePt, hco b, (hW b).2.1]
  -- the neighbourhoods of the small discs
  obtain ⟨S, hS, hSd⟩ := (hdiv.finite.union hdiv.finite').t2_separation
  set U : X.carrier → Set X.carrier := fun q => O q ∩ S q ∩ (⋃ b, (W b).carrier)ᶜ ∩
    (markSet X \ {q})ᶜ ∩ (if q ∈ (𝓡∂ 2).interior X.carrier then (𝓡∂ 2).interior X.carrier else univ)
  have hU : ∀ q ∈ V ∪ E, q ∉ range X.bulkPt → U q ∈ 𝓝 q := by
    intro q hq hqb
    refine inter_mem (inter_mem (inter_mem (inter_mem (hO q hq)
      ((hS q).2.mem_nhds (hS q).1)) ?_) ?_) ?_
    · refine (isClosed_iUnion_of_finite fun b => (W b).isClosed_carrier).isOpen_compl.mem_nhds ?_
      rw [mem_compl_iff, mem_iUnion]
      rintro ⟨b, hb⟩
      exact hqb ⟨b, ((hW b).2.2.2.2.1 ⟨hq, hb⟩).symm⟩
    · exact ((hdiv.finite.subset hdiv.marks).sdiff.isClosed.isOpen_compl).mem_nhds fun h => h.2 rfl
    · split_ifs with h
      · exact ((𝓡∂ 2).isOpen_interior (n := ∞) (M := X.carrier) (by simp)).mem_nhds h
      · exact univ_mem
  -- the discs
  have hall : ∀ q, ∃ (d : Disc X.carrier) (n : ℕ) (θ : Fin n → ℝ → ℝ), q ∈ V ∪ E →
      d.centrePt = q ∧ Net.IsStar G d θ ∧ Net.CutsCleanly ∅ G d ∧
      (∀ b, q = X.bulkPt b → d = W b) ∧
      (q ∉ range X.bulkPt → d.carrier ⊆ U q ∧ (q ∈ E → n = 2)) := by
    intro q
    by_cases hqb : q ∈ range X.bulkPt
    · obtain ⟨b, rfl⟩ := hqb
      obtain ⟨n, θ, hs⟩ := (hW b).2.2.2.2.2.2.2
      exact ⟨W b, n, θ, fun _ => ⟨hWc b, hs, (hW b).2.2.2.2.2.2.1,
        fun b' e => by rw [X.bulkPt_injective e], fun h => absurd ⟨b, rfl⟩ h⟩⟩
    by_cases hq : q ∈ V ∪ E
    · obtain ⟨d, n, θ, h1, h2, h3, h4, h5⟩ := exists_small_discs hG hdiv
        (fun x => if x ∈ range X.bulkPt then univ else U x)
        (fun x hx => by split_ifs with h <;> [exact univ_mem; exact hU x hx h]) q hq
      rw [if_neg hqb] at h4
      exact ⟨d, n, θ, fun _ => ⟨h1, h2, h3, fun b e => absurd ⟨b, e.symm⟩ hqb,
        fun _ => ⟨h4, h5⟩⟩⟩
    · obtain ⟨d, -⟩ := Disc.exists_centred
        (IsManifold.chart_mem_maximalAtlas (I := 𝓡∂ 2) (n := ∞) q)
        (mem_chart_source (EuclideanHalfSpace 2) q)
      exact ⟨d, 0, Fin.elim0, fun h => absurd h hq⟩
  choose disc n θ hdisc using hall
  have hVb : ∀ b, X.bulkPt b ∈ V ∪ E := fun b => Or.inl (hdiv.marks (Or.inl ⟨b, rfl⟩))
  have hdb : ∀ b, disc (X.bulkPt b) = W b := fun b => (hdisc _ (hVb b)).2.2.2.1 b rfl
  have hsmall : ∀ q ∈ V ∪ E, q ∉ range X.bulkPt → (disc q).carrier ⊆ U q ∧ (q ∈ E → n q = 2) :=
    fun q hq h => (hdisc q hq).2.2.2.2 h
  have hapart : ∀ q ∈ V ∪ E, ∀ q' ∈ V ∪ E, q ≠ q' →
      Disjoint (disc q).carrier (disc q').carrier := by
    intro q hq q' hq' hne
    have haway : ∀ p ∈ V ∪ E, p ∉ range X.bulkPt → ∀ b,
        Disjoint (disc p).carrier (W b).carrier := fun p hp hpb b =>
      disjoint_left.2 fun x hx hx' => ((hsmall p hp hpb).1 hx).1.1.2 (mem_iUnion.2 ⟨b, hx'⟩)
    by_cases h : q ∈ range X.bulkPt <;> by_cases h' : q' ∈ range X.bulkPt
    · obtain ⟨b, rfl⟩ := h
      obtain ⟨b', rfl⟩ := h'
      rw [hdb, hdb]
      exact hWd b b' fun e => hne (by rw [e])
    · obtain ⟨b, rfl⟩ := h
      rw [hdb]
      exact (haway q' hq' h' b).symm
    · obtain ⟨b', rfl⟩ := h'
      rw [hdb]
      exact haway q hq h b'
    · exact (hSd hq hq' hne).mono (fun x hx => ((hsmall q hq h).1 hx).1.1.1.2)
        fun x hx => ((hsmall q' hq' h').1 hx).1.1.1.2
  have hmarks : ∀ q ∈ V ∪ E, markSet X ∩ (disc q).carrier ⊆ {q} := by
    intro q hq x hx
    by_cases hqb : q ∈ range X.bulkPt
    · obtain ⟨b, rfl⟩ := hqb
      exact (hW b).2.2.2.2.1 ⟨Or.inl (hdiv.marks hx.1), hdb b ▸ hx.2⟩
    · by_contra hne
      exact ((hsmall q hq hqb).1 hx.2).1.2 ⟨hx.1, hne⟩
  have hinner : ∀ q ∈ V ∪ E, q ∈ (𝓡∂ 2).interior X.carrier →
      (disc q).carrier ⊆ (𝓡∂ 2).interior X.carrier := by
    intro q hq hi x hx
    by_cases hqb : q ∈ range X.bulkPt
    · obtain ⟨b, rfl⟩ := hqb
      exact (hW b).2.2.2.1 (hdb b ▸ hx)
    · have := ((hsmall q hq hqb).1 hx).2
      rwa [if_pos hi] at this
  have hfar : ∀ q ∈ V ∪ E, q ∉ range X.bulkPt → ∀ b,
      Disjoint (P.push '' (disc q).carrier) (P.ring b (Iic ((P.zone b).radius + 2 * ε))) := by
    intro q hq hqb b
    rw [disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ hr
    have hyW := hringε b hr
    exact ((hsmall q hq hqb).1 hy).1.1.2
      (mem_iUnion.2 ⟨b, P.injective_push ((hW b).2.2.2.2.2.1 _ hyW) ▸ hyW⟩)
  -- the contents
  have hcont : ∀ q ∈ V ∪ E, Nonempty (Content P G E t ε K₁ q (disc q) (θ q)) := by
    intro q hq
    have hstar := (hdisc q hq).2.1
    by_cases hqb : q ∈ range X.bulkPt
    · obtain ⟨b, rfl⟩ := hqb
      have hd := hdb b
      refine nonempty_content_bulk P t hε (by linarith) hF₀ b hstar
        (fun h => disjoint_left.1 hdiv.disjoint (hdiv.marks (Or.inl ⟨b, rfl⟩)) h)
        (by rw [hd]; exact (hW b).1) (by rw [hd]; exact (hW b).2.1)
        (by rw [hd]; exact (hε₀W b).1) (fun x hx => (hW b).2.2.2.2.2.1 x (hd ▸ hx))
        (by rw [hd]; exact (hW b).2.2.2.1)
        (fun b' hne => by rw [hd]; exact (hWd b b' hne.symm).mono_right (hring b'))
        ((ht b).1.mono (by rw [hd]; exact Icc_subset_Icc_left (P.zone b).radius_pos.le)) ?_
        fun ρ hρ => by rw [hd]; exact (hε₀W b).2 ρ hρ
      intro ρ hρ j l e
      have hρ' : ρ ∈ Ioc 0 (W b).radius :=
        ⟨(P.zone b).radius_pos.trans_le hρ.1, hρ.2.trans_eq (congrArg Disc.radius hd)⟩
      refine (ht b).2.1 ρ hρ' ?_
      rw [← hd]
      have := (hstar.rayCurve_mem (j := j) ⟨hρ'.1.le, hρ.2⟩).1
      have hdir : Net.dir (t b ρ) = Net.dir (θ (X.bulkPt b) j ρ) :=
        Net.dir_eq_dir_iff.2 ⟨-l, by push_cast; linarith⟩
      simpa [Disc.rayCurve, Net.polar, hdir] using this
    have hF' := hfar q hq hqb
    by_cases hqi : q ∈ (𝓡∂ 2).interior X.carrier
    · have hnm : q ∉ markSet X := by
        rintro (h | ⟨b, rfl⟩)
        · exact hqb h
        · have := X.bdryPt_boundary b
          rw [← ModelWithCorners.compl_interior] at this
          exact this hqi
      have hdeep : ∀ x ∈ P.push '' (disc q).carrier, 1 < P.depth x := by
        rintro _ ⟨y, hy, rfl⟩
        exact P.one_lt_depth_push (hinner q hq hqi hy)
      refine nonempty_content_interior P t hε hstar (hinner q hq hqi) hnm (hsmall q hq hqb).2 ?_ ?_
      · refine disjoint_left.2 fun x hx hcl => ?_
        rcases P.closure_inside_subset hF.target_half hcl with h | h
        · linarith [show P.depth x ≤ 1 / 2 + ε from h, hdeep x hx, hF.small]
        · obtain ⟨b, hb⟩ := mem_iUnion.1 h
          exact disjoint_left.1 (hF' b) hx (P.ring_mono (Iic_subset_Iic.2 (by linarith)) hb)
      · refine disjoint_left.2 fun x hx hf => ?_
        rcases hf with h | h
        · linarith [h.2, hdeep x hx, hF.small]
        · obtain ⟨b, hb⟩ := mem_iUnion.1 h
          exact disjoint_left.1 (hF' b) hx (P.ring_mono (fun ρ hρ => hρ.2.le) hb)
    · have hb : q ∈ (𝓡∂ 2).boundary X.carrier := by
        rw [← ModelWithCorners.compl_interior]; exact hqi
      have hqE : q ∉ E := fun h => hqi (hdiv.edge_interior q h)
      by_cases hqy : q ∈ range X.bdryPt
      · obtain ⟨b, rfl⟩ := hqy
        exact nonempty_content_boundaryField P t hF hG.boundary_subset hstar (hdisc _ hq).1 hqE
          (hmarks _ hq) hF'
      · exact nonempty_content_boundaryFan P t hF hG.boundary_subset hstar (hdisc q hq).1 hb hqy
          hqE (hmarks q hq) hF'
  -- the outer part, spliced
  obtain ⟨K, hK⟩ := exists_isOuterPart_of_contents P hG hdiv disc n θ t hF
    (fun b x hx => (hW b).2.2.2.2.2.1 x (hringε b hx)) (fun q hq => (hdisc q hq).1)
    (fun q hq => (hdisc q hq).2.1) (fun q hq => (hdisc q hq).2.2.1) hapart hmarks hinner
    (fun b => by rw [hdb]; exact ⟨(hW b).1, (hW b).2.1, by linarith [(hε₀W b).1]⟩)
    (fun b => by rw [hdb]; exact (ht b).2.1) hcont
  obtain ⟨H, hH⟩ := Network.exists_isSplice hF.spliceable hK.spliceable (P.isOpen_inside ε)
    (P.isOpen_fringe ε) (P.frontier_inside_subset_fringe hε hF.target_half)
    (fun _ hx => hF.height_pos hx) hK.agree.symm
  have S' : IsFringeSplice P G₁ V₁ E₁ disc₁ G V E disc t ε K₁ K H := ⟨hF, hK₁, hK, hdiv, hH⟩
  obtain ⟨M, hM⟩ := hcar
  refine ⟨disc, H, S'.isDrawnAlong
    (fun b => (ht b).1.mono (by rw [hdb]; exact Icc_subset_Icc_left (P.zone b).radius_pos.le))
    (fun b ρ hρ => by
      rw [hdb] at hρ
      rw [← hco b, ← (hW b).2.1]
      exact (ht b).2.1 ρ ⟨(P.zone b).radius_pos.trans_le hρ.1, hρ.2⟩)
    (fun b x hx => (hW b).2.2.2.2.2.1 x (hdb b ▸ hx)), S'.isInRegion hreg,
    S'.exists_isCarried hreg hM, fun q hq hqb x hx => ((hsmall q hq hqb).1 hx).1.1.1.1, hdb,
    fun b ρ hρ => ?_⟩
  rw [hco b, (hW b).2.1]
  exact S'.zone_cut b (by rw [hdb]; exact hρ)

end DefectTQFT.FRS

end
