/-
A least surface has no accidental annulus.
-/
import Canon.Bridge.Proofs.Manifold3.AnnularSurgery.BandData
import Canon.Bridge.Proofs.Manifold3.AnnularSurgery.CutPiece
import Canon.Bridge.Proofs.Manifold3.AnnularSurgery.NoAnnulusBand
import Canon.Bridge.Proofs.Manifold3.AnnularSurgery.TorusBand
import Canon.Bridge.Proofs.Manifold3.EssentialRim

/-!
# No accidental annulus

Let a surface of a compact side be least in a surgery-closed family relative to an open part `O`
of the boundary, whose components lie in bands or are π₁-injective tori, with lifts meeting each
lift of the surface once and with malnormal stabilisers. A deck transformation that is not one
and keeps a lift of the surface and a lifted component of `O` can only do so if these meet.

Route: otherwise some kept lift of the surface borders the piece of a point of the component off
the surface; the loop along the component is then a power of the core of a band there, as the rim
circles in a torus are essential, and the case of a band applies.

## Main results

* `NormalSurfaces.Haken.Hierarchy.IsCutSurface.curveClass_rim_ne_one`
* `Canon.nonempty_inter_of_smul_eq`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff Pointwise

namespace NormalSurfaces.Haken.Hierarchy

open Canon

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] {S : Set M}

/-- A rim circle of a cut surface in an injective part of the boundary is not null-homotopic. -/
theorem IsCutSurface.curveClass_rim_ne_one (hS : IsCutSurface S) {T : Set M}
    (hTB : T ⊆ manifoldBoundary 3 M)
    (hinj : ∀ z : T, Injective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(T, M)) z))
    {z : manifoldBoundary 3 M} (hz : (z : M) ∈ S) (c : C(Circle, manifoldBoundary 3 M))
    (hc : IsEmbedding c) (hcr : range c = connectedComponentIn (Subtype.val ⁻¹' S) z)
    (hcT : ∀ u, (c u : M) ∈ T) :
    curveClass ((⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldBoundary 3 M, M)).comp c) ≠ 1 :=
  fun h => by
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have hM : IsTopologicalManifoldWithBoundary 3 M :=
    ⟨inferInstance, inferInstance, fun x => ⟨chartAt _ x, mem_chart_source _ x⟩⟩
  let γ : C(Circle, T) := ⟨fun u => ⟨c u, hcT u⟩, by fun_prop⟩
  have hnull : γ.Nullhomotopic := by
    refine nullhomotopic_of_injective ⟨Subtype.val, continuous_subtype_val⟩ γ (hinj _) ?_
    exact (FundamentalGroup.circleLoop_homotopic_refl_iff _).1 (Quotient.exact h)
  let incl : C(T, (univ : Set (manifoldBoundary 3 M))) :=
    ⟨fun w => ⟨⟨w, hTB w.2⟩, mem_univ _⟩, by fun_prop⟩
  obtain ⟨F, hF, -, hFc⟩ :=
    Chartwise.exists_disc_of_nullhomotopic (incl.comp γ) (hnull.comp_right incl)
  replace hFc : ∀ u : Circle, F u = c u := fun u => hFc u
  obtain ⟨G, hG, hGs⟩ := exists_isDiscMap_of_injOn_sphere
    (DehnLemma.hasPlaneCharts_manifoldBoundary hM) hF fun u hu v hv he => congrArg Subtype.val
      (hc.injective ((hFc ⟨u, hu⟩).symm.trans (he.trans (hFc ⟨v, hv⟩))))
  refine hS.rim_not_subset_disc hG hz ?_
  rw [← hcr]
  rintro _ ⟨u, rfl⟩
  obtain ⟨w, hw, hwe⟩ := hGs.ge ⟨u, u.2, hFc u⟩
  exact ⟨w, sphere_subset_closedBall hw, hwe⟩

end NormalSurfaces.Haken.Hierarchy

namespace Canon

open NormalSurfaces.Haken.Hierarchy

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {k : N → ℝ}
  [ChartedSpace (EuclideanHalfSpace 3) {x // 0 ≤ k x}] [IsManifold (𝓡∂ 3) ∞ {x // 0 ≤ k x}]
  [ConnectedSpace {x // 0 ≤ k x}]

/-- **A least surface has no accidental annulus.** A deck transformation that is not one and keeps
a lift of the surface and a lifted component of the part keeps them meeting. -/
theorem nonempty_inter_of_smul_eq (o : ManifoldOrientation (𝓡 3) N)
    (hk : Chartwise.IsCompactSide k) (hbk : Chartwise.SpheresBoundBalls {x | 0 < k x})
    (hval : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ (Subtype.val : {x // 0 ≤ k x} → N))
    (hbd : manifoldBoundary 3 {x // 0 ≤ k x} = {x : {x // 0 ≤ k x} | k x = 0})
    (hinv : ∀ r : N → {x // 0 ≤ k x}, (∀ x : {x // 0 ≤ k x}, r x = x) →
      ContMDiffOn (𝓡 3) (𝓡∂ 3) ∞ r {x | 0 ≤ k x})
    {Q : Set {x // 0 ≤ k x} → Prop} (hQ : IsSurgeryClosed Q) {S : Set {x // 0 ≤ k x}}
    (hSQ : Q S) {O : Set {x // 0 ≤ k x}} (hOB : O ⊆ manifoldBoundary 3 {x // 0 ≤ k x})
    (hO : IsOpen (Subtype.val ⁻¹' O : Set (manifoldBoundary 3 {x // 0 ≤ k x})))
    (hmin : ∀ U, Q U → cuspComplexity O S ≤ cuspComplexity O U)
    {W : Type} [TopologicalSpace W] {p : W → {x // 0 ≤ k x}} (hp : IsUniversalCover p)
    (honce : ∀ u v, IsPreconnected (connectedComponentIn (p ⁻¹' S) u ∩
      connectedComponentIn (p ⁻¹' O) v))
    (hmal : ∀ g : deckTransformations p, g ≠ 1 → ∀ u v, p u ∈ O → p v ∈ O →
      g • connectedComponentIn (p ⁻¹' O) u = connectedComponentIn (p ⁻¹' O) u →
      g • connectedComponentIn (p ⁻¹' O) v = connectedComponentIn (p ⁻¹' O) v →
      connectedComponentIn (p ⁻¹' O) u = connectedComponentIn (p ⁻¹' O) v)
    (htf : ∀ g : deckTransformations p, g ≠ 1 → ¬ IsOfFinOrder g)
    {g : deckTransformations p} (hg : g ≠ 1) {e v : W} (he : p e ∈ S) (hv : p v ∈ O)
    (hge : g • connectedComponentIn (p ⁻¹' S) e = connectedComponentIn (p ⁻¹' S) e)
    (hgv : g • connectedComponentIn (p ⁻¹' O) v = connectedComponentIn (p ⁻¹' O) v)
    (hcomp : (∃ κ : C(Circle × ℝ, {x // 0 ≤ k x}), IsEmbedding κ ∧
        range κ ⊆ manifoldBoundary 3 {x // 0 ≤ k x} ∧
        IsOpen (Subtype.val ⁻¹' range κ : Set (manifoldBoundary 3 {x // 0 ≤ k x})) ∧
        connectedComponentIn O (p v) ⊆ range κ) ∨
      ∃ T : Set {x // 0 ≤ k x}, Nonempty (Circle × Circle ≃ₜ T) ∧
        IsOpen (Subtype.val ⁻¹' T : Set (manifoldBoundary 3 {x // 0 ≤ k x})) ∧
        connectedComponentIn O (p v) = T ∧ ∀ z : T, Injective (FundamentalGroup.map
          (⟨Subtype.val, continuous_subtype_val⟩ : C(T, {x // 0 ≤ k x})) z)) :
    (connectedComponentIn (p ⁻¹' S) e ∩ connectedComponentIn (p ⁻¹' O) v).Nonempty := by
  classical
  by_contra hne
  have hev := disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hne)
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have : CompactSpace {x // 0 ≤ k x} := isCompact_iff_compactSpace.1 hk.isCompact
  have : LocallyPathConnectedSpace {x // 0 ≤ k x} :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) _
  have : PathConnectedSpace {x // 0 ≤ k x} :=
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : LocallyPathConnectedSpace W := hp.isCoveringMap.locallyPathConnectedSpace
  have hor : IsOrientableManifold 3 {x // 0 ≤ k x} :=
    hk.isOrientableManifold (isOrientableManifold_of_manifoldOrientation o)
  have hS : IsCutSurface S := hQ.isCutSurface hSQ
  have hSc : IsCompact S := hS.1.1.isCompact
  obtain ⟨D₀⟩ := hS.1.nonempty_cutFrame
  -- the piece next to a kept lift
  obtain ⟨x, z, hxC, hxS, hz, hdisj, hgz, hgx, hzx⟩ :=
    (D₀.twoSidedCut hSc).exists_fixed_piece hp v
      (fun q => by
        obtain ⟨V, hV, hqV, hVh⟩ := hp.exists_isOpen_paths_homotopic q
        exact ⟨V, hV.mem_nhds hqV, fun a l hl => hVh a a l (Path.refl a)
          (fun t => hl (mem_range_self t)) fun t => by simpa using hl ⟨0, l.source⟩⟩)
      (D₀.eventually_twoSidedCut_mem_iff hSc hOB hO) (fun u => honce u v) he hv g hge hgv hev
  have hxO : p x ∈ O := connectedComponentIn_subset (p ⁻¹' O) v hxC
  rw [connectedComponentIn_eq hxC] at hdisj
  have hxv : connectedComponentIn O (p v) = connectedComponentIn O (p x) :=
    connectedComponentIn_eq ((isPreconnected_connectedComponentIn.image p
      hp.isCoveringMap.continuous.continuousOn).subset_connectedComponentIn
        ⟨v, mem_connectedComponentIn hv, rfl⟩
        (image_subset_iff.2 (connectedComponentIn_subset _ _)) ⟨x, hxC, rfl⟩)
  -- the part is in a band, or is a torus
  have hdata : (∃ κ : C(Circle × ℝ, {x // 0 ≤ k x}), IsEmbedding κ ∧
      range κ ⊆ manifoldBoundary 3 {x // 0 ≤ k x} ∧
      IsOpen (Subtype.val ⁻¹' range κ : Set (manifoldBoundary 3 {x // 0 ≤ k x})) ∧
      connectedComponentIn (O \ S) (p x) ⊆ range κ) ∨
      ∃ T : Set {x // 0 ≤ k x}, Nonempty (Circle × Circle ≃ₜ T) ∧
        T ⊆ manifoldBoundary 3 {x // 0 ≤ k x} ∧
        IsOpen (Subtype.val ⁻¹' T : Set (manifoldBoundary 3 {x // 0 ≤ k x})) ∧
        connectedComponentIn (O \ S) (p x) = T := by
    have hsub : connectedComponentIn (O \ S) (p x) ⊆ connectedComponentIn O (p x) :=
      connectedComponentIn_mono _ sdiff_subset
    rw [hxv] at hcomp
    rcases hcomp with ⟨κ, hκ, hκB, hκo, hκC⟩ | ⟨T, ⟨eT⟩, hTo, hTC, hTinj⟩
    · exact Or.inl ⟨κ, hκ, hκB, hκo, hsub.trans hκC⟩
    have hTB : T ⊆ manifoldBoundary 3 {x // 0 ≤ k x} :=
      hTC ▸ (connectedComponentIn_subset _ _).trans hOB
    by_cases hTS : (T ∩ S).Nonempty
    swap
    · refine Or.inr ⟨T, ⟨eT⟩, hTB, hTo, Subset.antisymm (hTC ▸ hsub) ?_⟩
      subst hTC
      exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hxO) fun q hq =>
          ⟨connectedComponentIn_subset _ _ hq, fun h => hTS ⟨q, hq, h⟩⟩
    obtain ⟨q, hqT, hqS⟩ := hTS
    obtain ⟨c, hc, hcr⟩ := hS.exists_rim_circle (z := ⟨q, hTB hqT⟩) hqS
    have hTcl : IsClopen (Subtype.val ⁻¹' T : Set (manifoldBoundary 3 {x // 0 ≤ k x})) := by
      have : CompactSpace T := eT.compactSpace
      exact ⟨(isCompact_iff_compactSpace.2 inferInstance).isClosed.preimage
        continuous_subtype_val, hTo⟩
    have hcT : ∀ u, (c u : {x // 0 ≤ k x}) ∈ T := fun u =>
      (isPreconnected_range c.continuous).subset_isClopen hTcl
        ⟨⟨q, hTB hqT⟩, hcr.symm ▸ mem_connectedComponentIn hqS, hqT⟩ (mem_range_self u)
    obtain ⟨η₁, hη₁, hη₁B, hη₁o, hη₁r, -⟩ := exists_torusBand_compl_curve eT hTB hTo
      hTinj ((⟨Subtype.val, continuous_subtype_val⟩ : C(_, {x // 0 ≤ k x})).comp c)
      (IsEmbedding.subtypeVal.comp hc) (range_subset_iff.2 hcT)
      (hS.curveClass_rim_ne_one hTB hTinj hqS c hc hcr hcT)
    refine Or.inl ⟨η₁, hη₁, hη₁B, hη₁o, fun w hw => ?_⟩
    rw [hη₁r]
    refine ⟨hTC ▸ hsub hw, ?_⟩
    rintro ⟨u, rfl⟩
    exact (connectedComponentIn_subset _ _ hw).2
      (show c u ∈ Subtype.val ⁻¹' S from
        connectedComponentIn_subset _ _ (hcr.le (mem_range_self u)))
  obtain ⟨η, u, hu, b, K, m, hη, hηK, hηo, hK, hKO, hxu, hb, hcomm, hgen, hgm⟩ :=
    exists_bandData hp hS.1.1 hOB hO ⟨hxO, hxS⟩ hg hgx htf hdata
  -- a thin frame off the data
  obtain ⟨V, hV, hVO⟩ := isOpen_induced_iff.1 hO
  obtain ⟨D, hDK, hDV⟩ := exists_cutFrame_thin hS.1 (hS.finite_rims hor) hV hK.isClosed
    (Set.disjoint_left.2 fun q hq hqK => (hKO hqK).2 hq)
  have hKD : ∀ {q}, q ∈ K → q ∈ (O \ S) \ range D.slab := fun {q} hq =>
    ⟨hKO hq, fun h => Set.disjoint_left.1 hDK h hq⟩
  have hmemV : ∀ {q}, q ∈ manifoldBoundary 3 {x // 0 ≤ k x} → (q ∈ V ↔ q ∈ O) := fun {q} hq =>
    Set.ext_iff.1 hVO ⟨q, hq⟩
  have hthin : ∀ R ∈ rims S, R ⊆ O → ∀ (s : S) (t), (s : {x // 0 ≤ k x}) ∈ R →
      D.slab (s, t) ∈ O := fun R hR hRO s t hs =>
    (hmemV ((D.slab_mem_boundary _).2 (hOB (hRO hs)))).1
      (hDV R hR (fun q hq => (hmemV (hOB (hRO hq))).2 (hRO hq)) s t hs)
  -- the piece
  have huD := hKD hxu.target_mem
  let q₀ : manifoldBoundary 3 {x // 0 ≤ k x} × Ico (0 : ℝ) 1 :=
    (⟨p u, hOB huD.1.1⟩,
      ⟨3 * D.depth / 4, by linarith [D.depth_pos], by linarith [D.depth_pos, D.depth_lt]⟩)
  have hq₀ : 1 / 2 ≤ D.cutFunction (D.collar q₀) := by
    rw [CutFrame.cutFunction, D.collarFactor_collar,
      D.slabFactor_collar (p := q₀) (show 3 * D.depth / 4 ≤ D.depth by linarith [D.depth_pos]),
      CutFrame.slabFactor, if_neg huD.2, mul_one]
    exact (half_le_collarProfile_iff D.depth_pos).2 le_rfl
  obtain ⟨Y, _, _, _, _, ι, ρ, hY, hιs, hρι, hρ, hrange, hopen, hbdY, hιinj⟩ :=
    D.exists_cutPiece o hk hbk hval hbd hinv hS.1 hS.2.2.1 hS.2.1 hS.2.2.2.1 hq₀
  refine D.false_of_band hor hQ hSQ hOB hO hthin hmin hp honce hmal htf η hη
    (hηK.trans hKO) hηo (hDK.mono_right hηK) (hxu.mono fun w hw => hKD hw) hu b ?_ hcomm hgen
    hg hgm hz hzx hgz hdisj hY hιs hρι hρ hrange hopen hbdY hιinj fun q hq hq2 => ?_
  · exact hb.imp_left fun ⟨ξ, hξ, hbξ⟩ => ⟨ξ, fun s => ⟨(hKD (hξ s).1).1,
      fun h => h.elim (hKD (hξ s).1).2 (hξ s).2⟩, hbξ⟩
  · rw [hrange, show q = q₀ from Prod.ext (Subtype.ext hq) (Subtype.ext hq2)]
    exact mem_connectedComponentIn hq₀

end Canon

end
