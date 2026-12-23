/-
The filling and the value of a thickened middle.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Clauses.SingleWall.Middle
import Canon.DefectTQFT.RTDefect.Proofs.Marks.EndMotion
import Canon.DefectTQFT.RTDefect.Proofs.Topology.SurfaceModel
import Canon.DefectTQFT.RTDefect.Proofs.Value.FlipLaws
import Canon.DefectTQFT.RTDefect.Proofs.Value.ModelValue
import Canon.Lemmas.Manifold.OverHalfSpaceT2
import Canon.Lemmas.Surface.PositiveFaceMap
import Canon.Lemmas.FieldTheoryResults.RTDefect.FibreSqueeze

/-!
# The filling and the value of a thickened middle

The middle of a tube around a closed surface, seen as walls, has between states without circles a
smooth model whose sheets are the components of the surface, each with its orientation, and whose
bands are the fibres of the tube, squeezed into it.  So, as soon as dual graphs drawn on the sheets
of such a model have the map of a picture of it, the value of the middle is the map of its dual
graphs.

## Main definitions

* `FieldTheoryResults.RTDefect.IsSheeting`: the sheets of a model are the components of a surface.

## Main results

* `FieldTheoryResults.RTDefect.eventually_notMem_endZone`: a compact part of the inside avoids thin zones at
  the ends.
* `FieldTheoryResults.RTDefect.exists_thickenedWall`: a thin tube is walls in the bordism.
* `FieldTheoryResults.RTDefect.exists_thickFilling`: the model.
* `FieldTheoryResults.RTDefect.isWallGraph_squeeze`: squeezing a thickening keeps its dual graphs.
* `FieldTheoryResults.RTDefect.wallValue_thickenedMiddle`: the value.
-/

open Set Function Filter Topology CategoryTheory MonoidalCategory BordismB
open DGGPR DefectTQFT DefectTQFT.RTDefect
open DefectTQFT.RTDefect.IsEvaluatedByGraphs (IsWallGraph)
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

/-- A compact part of the inside of a bordism avoids the thin zones at the ends. -/
theorem eventually_notMem_endZone {m : ℕ} {M N : BordismB.ClosedOrientedManifold m}
    {V : BordismB M N}
    {K : Set V.carrier} (hK : IsCompact K) (hKi : K ⊆ (𝓡∂ (m + 1)).interior V.carrier) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ K, x ∉ endZone V (Iic ε) := by
  have key : ∀ (P : BordismB.ClosedOrientedManifold m)
      (j : EuclideanHalfSpace 1 × P.carrier → V.carrier),
      Continuous j → (∀ p, Manifold.halfLineCoord p.1 = 0 → j p ∈ endZone V {0}) →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p, Manifold.halfLineCoord p.1 ≤ ε → j p ∉ K := by
    intro P j hj h0
    set D := (fun p : EuclideanHalfSpace 1 × P.carrier => Manifold.halfLineCoord p.1) ''
      ({p | Manifold.halfLineCoord p.1 ≤ 1} ∩ j ⁻¹' K)
    have hD : IsClosed D := (((isCompact_halfLineCoord_le P.carrier 1).inter_right
      (hK.isClosed.preimage hj)).image
        (Manifold.continuous_halfLineCoord.comp continuous_fst)).isClosed
    have hD0 : (0 : ℝ) ∉ D := by
      rintro ⟨p, ⟨-, hp⟩, hp0⟩
      refine ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hKi hp)) ?_
      have := h0 p hp0
      rwa [← boundary_eq_endZone] at this
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hD.isOpen_compl.mem_nhds hD0)
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδ one_pos)] with ε hε p hp hpK
    refine hball ?_ ⟨p, ⟨hp.trans (hε.2.le.trans (min_le_right _ _)), hpK⟩, rfl⟩
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
      abs_of_nonneg (Manifold.halfLineCoord_nonneg _)]
    exact hp.trans_lt (hε.2.trans_le (min_le_left _ _))
  filter_upwards [key M V.inCollar V.continuous_inCollar
      (fun p hp => (inCollar_mem_endZone p).2 hp),
    key N V.outCollar V.continuous_outCollar (fun p hp => (outCollar_mem_endZone p).2 hp)]
    with ε hi ho x hx
  rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
  exacts [hi p hp hx, ho p hp hx]

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {S S' : BordismB.ExtendedSurface}
  {V : BordismB S.surface S'.surface} {F : BordismB.ClosedOrientedManifold 2}
  {Φ : F.carrier × ℝ → V.carrier} {ε : ℝ} {A : WallAlgebra θ}
  {Wᵢ : WallPattern θ S.surface.carrier} {Wₒ : WallPattern θ S'.surface.carrier}

omit [Preadditive C] [MonoidalPreadditive C] in
/-- **A thin tube around the surface**: its middle is walls of the bordism between ends without
walls. -/
theorem exists_thickenedWall (hΦ : IsThickening V.orientation Φ) (A : WallAlgebra θ)
    (hi : Wᵢ.support = ∅ ∧ Wᵢ.front = ∅) (ho : Wₒ.support = ∅ ∧ Wₒ.front = ∅) :
    ∃ ε > (0 : ℝ), InjOn Φ ((univ : Set F.carrier) ×ˢ Ioo (-ε) ε) ∧
      (∀ z ∈ (univ : Set F.carrier) ×ˢ Ioo (-ε) ε,
        IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡∂ (2 + 1)) ∞ Φ z) ∧
      IsWallBordism V (thickenedMiddle Φ ε A) Wᵢ Wₒ := by
  obtain ⟨ε₀, hε₀, hinj, hloc⟩ := exists_thickenedTube hΦ
  set K := Φ '' ((univ : Set F.carrier) ×ˢ Icc (-(ε₀ / 2)) (ε₀ / 2))
  have hK : IsCompact K := (isCompact_univ.prod isCompact_Icc).image hΦ.1.continuous
  have hmem : ∀ z ∈ (univ : Set F.carrier) ×ˢ Icc (-(ε₀ / 2)) (ε₀ / 2),
      z ∈ (univ : Set F.carrier) ×ˢ Ioo (-ε₀) ε₀ := fun z hz =>
    ⟨trivial, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hKi : K ⊆ (𝓡∂ (2 + 1)).interior V.carrier := by
    rintro _ ⟨z, hz, rfl⟩
    exact hΦ.1.mdifferentiableAt (by simp) |>.isInteriorPoint_of_surjective_mfderiv
      ((hloc z (hmem z hz)).mfderivToContinuousLinearEquiv (by simp)).surjective
      BoundarylessManifold.isInteriorPoint
  obtain ⟨δ, hzone, hδ⟩ :=
    ((eventually_notMem_endZone hK hKi).and self_mem_nhdsWithin).exists
  have hε : 0 < ε₀ / 2 := half_pos hε₀
  have hsub : (univ : Set F.carrier) ×ˢ Ioo (-(ε₀ / 2)) (ε₀ / 2) ⊆
      (univ : Set F.carrier) ×ˢ Ioo (-ε₀) ε₀ := fun z hz =>
    hmem z ⟨trivial, Ioo_subset_Icc_self hz.2⟩
  have hout : ∀ y ∈ endZone V (Iic δ), y ∉ (thickenedMiddle Φ (ε₀ / 2) A).support ∧
      y ∉ (thickenedMiddle Φ (ε₀ / 2) A).front := fun y hy =>
    ⟨fun ⟨p, hp⟩ => hzone y ⟨(p, 0), ⟨trivial, by linarith, hε.le⟩, hp⟩ hy,
      fun ⟨z, hz, hp⟩ => hzone y ⟨z, ⟨trivial, by linarith [hz.2.1], hz.2.2.le⟩, hp⟩ hy⟩
  refine ⟨ε₀ / 2, hε, hinj.mono hsub, fun z hz => hloc z (hsub hz), ?_,
    ⟨δ, hδ, fun t ht y => ?_⟩, ⟨δ, hδ, fun t ht y => ?_⟩⟩
  · have h := isTameOn_thickenedMiddle (A := A) hε hΦ.1.continuous (hinj.mono hsub)
      fun z hz => hloc z (hsub hz)
    exact ⟨h.isClosed, fun x hx => h.exists_chart x ⟨hx.1, trivial⟩, h.eventually_colour_eq⟩
  · have h := hout _
      ((inCollar_mem_endZone (t, y)).2 (show Manifold.halfLineCoord t ≤ δ from ht.le))
    exact ⟨iff_of_false h.1 (by simp [hi.1]), iff_of_false h.2 (by simp [hi.2]),
      fun h' => absurd h' h.1⟩
  · have h := hout _
      ((outCollar_mem_endZone (t, y)).2 (show Manifold.halfLineCoord t ≤ δ from ht.le))
    exact ⟨iff_of_false h.1 (by simp [ho.1]), iff_of_false h.2 (by simp [ho.2]),
      fun h' => absurd h' h.1⟩

/-- The sheets of the model are, by `incl`, the components of the oriented surface `F`, all coloured
by `A`, and its bicollars are the tube `Ψ` around the surface. -/
structure IsSheeting {P : CircleModel θ S} {P' : CircleModel θ S'} (M : WallModel k P P' V)
    (A : WallAlgebra θ) (Ψ : F.carrier × ℝ → V.carrier)
    (incl : ∀ i, (M.sheet i).carrier → F.carrier) : Prop where
  algebra_eq : ∀ i, M.algebra i = A
  isLocalDiffeomorph : ∀ i, IsLocalDiffeomorph (𝓡∂ 2) (𝓡 2) ∞ (incl i)
  preserves : ∀ i, (M.sheet i).orientation.Preserves F.orientation (incl i)
  bijective : Bijective fun p : Σ i, (M.sheet i).carrier => incl p.1 p.2
  band_eq : ∀ i x t, M.band i (x, t) = Ψ (incl i x, t)

variable (k) in
/-- **The filling of a thickened middle**: its sheets are the components of the surface. -/
theorem exists_thickFilling (hΦ : IsThickening V.orientation Φ) (hε : 0 < ε)
    (hinj : InjOn Φ ((univ : Set F.carrier) ×ˢ Ioo (-ε) ε))
    (hloc : ∀ z ∈ (univ : Set F.carrier) ×ˢ Ioo (-ε) ε,
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡∂ (2 + 1)) ∞ Φ z)
    {a : CircleMarks Wᵢ} {b : CircleMarks Wₒ} (ha : a.model.count = 0) (hb : b.model.count = 0) :
    ∃ (E : WallFilling k (thickenedMiddle Φ ε A) a b)
      (incl : ∀ i, (E.model.sheet i).carrier → F.carrier) (κ : ℝ), 0 ≤ κ ∧
      IsSheeting E.model A (fun p => Φ (p.1, squeeze κ p.2)) incl := by
  have : IsEmpty (Fin a.model.count ⊕ Fin b.model.count) := by rw [ha, hb]; infer_instance
  let L := Manifold.OverHalfSpace 2 F.carrier
  let d := Manifold.OverHalfSpace.diffeomorph 2 F.carrier ∞
  have : CompactSpace L := d.toHomeomorph.compactSpace
  set κ := (ε ^ 2)⁻¹
  have hκ : 0 ≤ κ := inv_nonneg.2 (sq_nonneg ε)
  have htube : ∀ (p : F.carrier) r, ((p, squeeze κ r) : F.carrier × ℝ) ∈
      (univ : Set F.carrier) ×ˢ Ioo (-ε) ε := fun p r =>
    ⟨mem_univ _, abs_lt.1 (abs_squeeze_lt hε le_rfl r)⟩
  let q : L × ℝ → F.carrier × ℝ := fun p => (d.symm p.1, squeeze κ p.2)
  have hq : IsLocalDiffeomorph ((𝓡∂ 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞ q := fun p =>
    ((d.symm.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)).isLocalDiffeomorph p).comp
      ((𝓡 2).prod 𝓘(ℝ)) (F.carrier × ℝ)
      (isLocalDiffeomorph_squeeze (contMDiff_const (c := κ)) (fun _ => hκ) _)
  have hc : IsLocalDiffeomorph ((𝓡∂ 2).prod 𝓘(ℝ)) (𝓡∂ (2 + 1)) ∞ (Φ ∘ q) := fun p =>
    (hq p).comp (𝓡∂ (2 + 1)) V.carrier (hloc _ (htube _ _))
  have hci : Injective (Φ ∘ q) := fun p p' h => by
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (hinj (htube _ _) (htube _ _) h)
    exact Prod.ext (d.symm.injective h₁) (injective_squeeze hκ h₂)
  obtain ⟨M, j, hj, hjb, hband, halg, -⟩ := exists_wallModel_of_band k (P := a.model)
    (P' := b.model) V (Φ ∘ q) hc hci isEmptyElim isEmptyElim (fun p => isEmptyElim p.1)
    (fun x hx => absurd hx
      ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint x).1
        BoundarylessManifold.isInteriorPoint))
    ⟨1, one_pos, fun u _ z r =>
      ⟨fun i => isEmptyElim (α := Fin a.model.count ⊕ Fin b.model.count) (.inl i),
        fun i => isEmptyElim (α := Fin a.model.count ⊕ Fin b.model.count) (.inr i)⟩⟩
    (fun _ => A) (IsLocallyConstant.const A) isEmptyElim
  let incl : ∀ i, (M.sheet i).carrier → F.carrier := fun i x => d.symm (j i x)
  have hincl : ∀ i, IsLocalDiffeomorph (𝓡∂ 2) (𝓡 2) ∞ (incl i) := fun i x =>
    (hj i x).comp (𝓡 2) F.carrier (d.symm.isLocalDiffeomorph _)
  have hpres : ∀ i, (M.sheet i).orientation.Preserves F.orientation (incl i) := fun i x => by
    have hsq : FRS.realLine.PreservesAt FRS.realLine (squeeze κ) (0 : ℝ) :=
      Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos (hasDerivAt_squeeze_zero κ)
        one_pos _
    have hfd := (hincl i x).mdifferentiableAt (n := ∞) (by simp)
    have hgd : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (squeeze κ) (0 : ℝ) :=
      (hasDerivAt_squeeze_zero κ).differentiableAt.mdifferentiableAt
    have hΦd := hΦ.1.mdifferentiableAt (x := (incl i x, squeeze κ 0)) (by simp)
    have hb' : ((M.sheet i).orientation.prod FRS.realLine).PreservesAt V.orientation
        (Φ ∘ Prod.map (incl i) (squeeze κ)) (x, 0) :=
      (M.preserves_band i (x, 0)).congr_of_eventuallyEq
        (Eventually.of_forall fun p => hband i p.1 p.2)
    refine Manifold.Orientation.PreservesAt.fst_of_prodMap (p := (x, (0 : ℝ))) ?_ hsq
      ((hincl i x).mfderivToContinuousLinearEquiv (by simp)).bijective hfd hgd
    refine Manifold.Orientation.PreservesAt.of_comp_left (ψ := Φ) ?_ hb' hΦd
      (hfd.prodMap hgd)
    rw [show Prod.map (incl i) (squeeze κ) (x, (0 : ℝ)) = (incl i x, 0) by simp]
    exact hΦ.2.2 _
  have hsurj : ∀ p : F.carrier, ∃ i x, incl i x = p := fun p => by
    obtain ⟨⟨i, x⟩, h⟩ := hjb.surjective (d p)
    exact ⟨i, x, by show d.symm (j i x) = p; rw [show j i x = d p from h, d.symm_apply_apply]⟩
  have hmidpt : ∀ i x, Φ (q (j i x, 0)) = Φ (incl i x, 0) := fun i x => by
    simp [q, incl]
  -- the motion rests near the middle
  have hmid : IsCompact (range fun p : F.carrier => Φ (p, 0)) :=
    isCompact_range (hΦ.1.continuous.comp (Continuous.prodMk_left 0))
  obtain ⟨δ, hzone, hδ⟩ := ((eventually_notMem_endZone hmid
    (range_subset_iff.2 fun p => thickening_mem_interior hΦ p)).and self_mem_nhdsWithin).exists
  obtain ⟨G, hGi, hGo, -, hrest⟩ := exists_endMotion V a.motion b.motion (half_pos hδ)
  rw [mul_div_cancel₀ δ two_ne_zero] at hrest
  have h0 : Manifold.halfLineCoord (Manifold.halfLineMk 0) ≤ δ / 2 := by
    simp [(half_pos hδ).le]
  have hlast : ∀ y ∉ endZone V (Iic δ), G.last.symm y = y := fun y hy =>
    G.last.symm_apply_eq.2 (hrest 1 y hy).symm
  refine ⟨⟨G, fun s x => hGi s (Manifold.halfLineMk 0, x) h0,
    fun s x => hGo s (Manifold.halfLineMk 0, x) h0, M, ?_, fun i x => ?_, fun i x h => ?_⟩,
    incl, κ, hκ, ⟨fun i => ?_, hincl, hpres, d.symm.bijective.comp hjb,
      fun i x t => hband i x t⟩⟩
  · refine Set.ext fun y => ⟨?_, ?_⟩
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
      obtain ⟨i, x, rfl⟩ := hsurj p
      exact mem_iUnion.2 ⟨i, x, ((hband i x 0).trans (hmidpt i x)).trans
        (hrest 1 _ (hzone _ ⟨_, rfl⟩)).symm⟩
    · rintro hy
      obtain ⟨i, x, rfl⟩ := mem_iUnion.1 hy
      exact ⟨Φ (incl i x, 0), ⟨_, rfl⟩,
        (hrest 1 _ (hzone _ ⟨_, rfl⟩)).trans ((hband i x 0).trans (hmidpt i x)).symm⟩
  · have hband' : ∀ r, M.band i (x, r) = Φ (incl i x, squeeze κ r) := fun r => hband i x r
    have hev : ∀ᶠ r in 𝓝 (0 : ℝ), G.last.symm (M.band i (x, r)) = Φ (incl i x, squeeze κ r) := by
      have hcont : Continuous fun r : ℝ => M.band i (x, r) :=
        (M.isLocalDiffeomorph_band i).contMDiff.continuous.comp (Continuous.prodMk_right x)
      refine ((hcont.tendsto 0).eventually ((isClosed_endZone isClosed_Iic
        subset_rfl).isOpen_compl.mem_nhds (hzone _ ⟨incl i x, ?_⟩))).mono fun r hr => ?_
      · rw [hband', squeeze_zero_right]
      · rw [hlast _ hr, hband']
    constructor
    · filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with r hr hpos
      rw [hr, mem_front_thickenedMiddle hε hinj (htube (incl i x) r).2, squeeze_pos_iff hκ]
      exact hpos
    · filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with r hr hneg
      rw [hr, mem_front_thickenedMiddle hε hinj (htube (incl i x) r).2, squeeze_pos_iff hκ]
      exact (le_of_lt hneg).not_gt
  · obtain ⟨z⟩ := (M.connectedSpace i).toNonempty
    exact (halg i z).symm
  · obtain ⟨z⟩ := (M.connectedSpace i).toNonempty
    exact halg i z

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C] in
/-- **Squeezing a thickening keeps its dual graphs**: along the surface the squeeze has slope
one. -/
theorem isWallGraph_squeeze {B : C} [FrobeniusObj B] {T : TriangulationB F.carrier}
    {G : BordismFigure C V.carrier} (hG : IsWallGraph B V.orientation Φ T G) {κ : ℝ}
    (hκ : 0 ≤ κ) {Ψ : F.carrier × ℝ → V.carrier} (hΨ : ∀ x t, Ψ (x, t) = Φ (x, squeeze κ t)) :
    IsWallGraph B V.orientation Ψ T G := by
  obtain ⟨hΦ, square, core, hdr, h₁, h₂⟩ := hG
  have hΨ' : Ψ = Φ ∘ fun q : F.carrier × ℝ => (q.1, squeeze κ q.2) := funext fun q => hΨ q.1 q.2
  have h0 : ∀ x, Ψ (x, 0) = Φ (x, 0) := fun x => by rw [hΨ, squeeze_zero_right]
  have hsq : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞
      fun q : F.carrier × ℝ => (q.1, squeeze κ q.2) :=
    (isLocalDiffeomorph_squeeze (contMDiff_const (c := κ)) fun _ => hκ).contMDiff
  have hline : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (squeeze κ) (0 : ℝ) :=
    (hasDerivAt_squeeze_zero κ).differentiableAt.mdifferentiableAt
  have hfib : ∀ x, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun r => Ψ (x, r)) 0 1 =
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun r => Φ (x, r)) 0 1 := fun x => by
    have hd : MDifferentiableAt 𝓘(ℝ) (𝓡∂ (2 + 1)) (fun r : ℝ => Φ (x, r)) (squeeze κ 0) :=
      (hΦ.1.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
    rw [show (fun r => Ψ (x, r)) = (fun r => Φ (x, r)) ∘ squeeze κ from funext fun r => hΨ x r]
    refine (mfderiv_comp_apply (0 : ℝ) hd hline (1 : ℝ)).trans ?_
    rw [Manifold.mfderiv_eq_smul_id_of_hasDerivAt (hasDerivAt_squeeze_zero κ), one_smul,
      squeeze_zero_right]
    rfl
  refine ⟨⟨hΨ' ▸ hΦ.1.comp hsq, fun x y h => hΦ.2.1 (by simpa only [h0] using h), fun x => ?_⟩,
    square, core, hdr, ?_, ?_⟩
  · rw [hΨ']
    refine Manifold.Orientation.PreservesAt.comp (by rw [squeeze_zero_right]; exact hΦ.2.2 x) ?_
      (hΦ.1.mdifferentiableAt (by simp)) (hsq.mdifferentiableAt (by simp))
    exact Manifold.Orientation.PreservesAt.prodMap (f := id) (g := squeeze κ)
      (Manifold.Orientation.preservesAt_id _ _)
      (Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos (hasDerivAt_squeeze_zero κ)
        one_pos _) mdifferentiableAt_id hline
  · refine h₁.trans (Set.ext fun z => exists_congr fun i => exists_congr fun j =>
      and_congr_right fun _ => and_congr_right fun _ => exists_congr fun s =>
        and_congr_right fun _ => ?_)
    have hcur : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun r => Ψ (core i j r, 0)) s 1 =
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun r => Φ (core i j r, 0)) s 1 :=
      congrArg (fun f : ℝ → V.carrier => mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) f s 1)
        (funext fun r => h0 _)
    simp only [hfib]
    erw [hcur, h0]
  · simp only [h₂, h0]

variable {D : k} {Z : RTTheory k θ D} (hp : PicturesDetermine Z) {V' : ExtendedBordismB S S'}
  {Φ' : F.carrier × ℝ → V'.toBordismB.carrier}

include hp in
/-- **The value of the middle of a surface is the map of its dual graphs**, as soon as dual graphs
on the sheets of a model have the map of a picture of it. -/
theorem wallValue_thickenedMiddle {T : TriangulationB F.carrier}
    (hΦ : IsThickening V'.toBordismB.orientation Φ') (hε : 0 < ε)
    (hinj : InjOn Φ' ((univ : Set F.carrier) ×ˢ Ioo (-ε) ε))
    (hloc : ∀ z ∈ (univ : Set F.carrier) ×ˢ Ioo (-ε) ε,
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡∂ (2 + 1)) ∞ Φ' z)
    (a : CircleMarks Wᵢ) (b : CircleMarks Wₒ) (ha : a.model.count = 0) (hb : b.model.count = 0)
    (hW : IsWallBordism V'.toBordismB (thickenedMiddle Φ' ε A) Wᵢ Wₒ)
    (hpic : ∀ (M : WallModel k a.model b.model V'.toBordismB)
      (Ψ : F.carrier × ℝ → V'.toBordismB.carrier) (incl : ∀ i, (M.sheet i).carrier → F.carrier),
      IsSheeting M A Ψ incl →
      ∀ G : CobordismGraph (S := a.model.marked true) (S' := b.model.marked false) V'.toBordismB,
        IsWallGraph A.obj V'.toBordismB.orientation Ψ T G.figure →
        ∃ G₂, M.IsPicture G₂ ∧
          Z.map (S := a.model.marked true) (T := b.model.marked false)
              ⟨V'.toBordismB, G₂, V'.weight⟩ =
            Z.map (S := a.model.marked true) (T := b.model.marked false)
              ⟨V'.toBordismB, G, V'.weight⟩)
    (G : CobordismGraph (S := a.model.marked true) (S' := b.model.marked true) V'.toBordismB)
    (hG : IsWallGraph A.obj V'.toBordismB.orientation Φ' T G.figure) :
    wallValue Z (fun _ P => flipMap Z P) V' (thickenedMiddle Φ' ε A) a b =
      Z.map (S := a.model.marked true) (T := b.model.marked true)
        ⟨V'.toBordismB, G, V'.weight⟩ := by
  obtain ⟨E, incl, κ, hκ, hE⟩ := exists_thickFilling (A := A) k hΦ hε hinj hloc ha hb
  have hmark : b.model.marked false = b.model.marked true := by
    have : IsEmpty (Fin b.model.count) := hb ▸ Fin.isEmpty
    simp only [CircleModel.marked]
    congr 1
    simp [range_eq_empty]
  obtain ⟨G₀, hfig, hmap⟩ := exists_graph_eqToHom Z.map (a := a.model.marked true)
    (b := b.model.marked false) rfl hmark HEq.rfl G
  have hG₀ : IsWallGraph A.obj V'.toBordismB.orientation Φ' T G₀.figure := by
    rw [eq_of_heq hfig]
    exact hG
  obtain ⟨G₂, hG₂, hmap₂⟩ :=
    hpic E.model _ incl hE G₀ (isWallGraph_squeeze hG₀ hκ fun _ _ => rfl)
  rw [wallValue, dif_pos ⟨E⟩, modelMap_eq_of_filling hp hW (Nonempty.some ⟨E⟩) E V'.weight,
    modelMap_eq hp _ hG₂, hmap₂, hmap, flipMap_eq_eqToHom Z b.model hb hmark]
  simp

end FieldTheoryResults.RTDefect

end
