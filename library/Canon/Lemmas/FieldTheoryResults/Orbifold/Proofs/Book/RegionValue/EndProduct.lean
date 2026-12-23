/-
A filling read in space near its marked points.
-/
import Canon.Homfly.GraphBasis.Proofs.Spanning.EndReading

/-!
# A filling drawn in space, near the marked points

An embedding of an open set of the open cube into a filling reaches a marked point straight at a
point of the bottom or of the top face when, near them, it is the collar over a chart of the
surface, the height being affine.  A graph of the filling read in such an embedding is, near each
of its ends, the product of a map of the plane and a monotone height.

## Main definitions

* `FieldTheoryResults.Orbifold.ReachesMark`: straight arrival at a marked point.
* `FieldTheoryResults.Orbifold.EndProduct`: the product near an end.

## Main results

* `FieldTheoryResults.Orbifold.exists_spaceLift`: the map of space.
* `FieldTheoryResults.Orbifold.exists_endProduct`: the product.
* `FieldTheoryResults.Orbifold.EndProduct.image_segment_eq`: heights of the same range give one figure.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory DGGPR DGGPR.Gluing RibbonGraphB Set Filter Manifold
open SkeinStructure.GraphBasis (fderiv_planeLine nearLevel_true)
open CGP (nearLevel mem_nearLevel_iff isOpen_nearLevel)
open CGP.GluingExists (area)

noncomputable section

universe v u

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : DecoratedSurface C}
  {W : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface S.surface}

/-- Near the point `b` of the face `top` the map `β` is the collar over a chart `χ` of the
surface at the marked point `p`, the height being affine in the parameter of the collar; colours
agree and `b` is directed like `p` on the top face and against it on the bottom face. -/
def ReachesMark (β : ℝ × ℝ × ℝ → W.carrier) (U : Set (ℝ × ℝ × ℝ)) (top : Bool)
    (b : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) (p : MarkedPoint C S.surface) : Prop :=
  b.2.2.1 = p.colour ∧ b.2.2.2 = (p.positive == top) ∧
    ∃ (χ : S.surface.carrier → ℝ × ℝ) (N : Set S.surface.carrier) (γ δ : ℝ),
      IsOpen N ∧ p.pt ∈ N ∧ 0 < γ ∧ 0 < δ ∧ ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ χ N ∧
      χ p.pt = b.1 ∧ mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ) χ p.pt p.vec = b.2.1 ∧
      ∀ x ∈ N, ∀ u ∈ Ioo (0 : ℝ) δ,
        (((χ x).1, (χ x).2, level top - outward top * (γ * u)) : ℝ × ℝ × ℝ) ∈ U ∧
        β ((χ x).1, (χ x).2, level top - outward top * (γ * u)) =
          W.outCollar (halfLineMk u, x)

variable {β : ℝ × ℝ × ℝ → W.carrier} {U : Set (ℝ × ℝ × ℝ)}

/-- **Reading in space**: where the chart of a graph takes values in the image of an embedding of
an open set of space, it is the embedding after a map of space that keeps the orientation. -/
theorem exists_spaceLift (hU : IsOpen U)
    (hβ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ β U) (hβi : InjOn β U)
    (hβo : ∀ p ∈ U, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      W.orientation β p)
    (T : CobordismGraph (S := DecoratedSurface.empty) (S' := S) W) (h : T.nhd.Nonempty) :
    IsOpen (T.nhd ∩ openCube ∩ T.chart h ⁻¹' (β '' U)) ∧
    ∃ L : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ,
      ContDiffOn ℝ ∞ L (T.nhd ∩ openCube ∩ T.chart h ⁻¹' (β '' U)) ∧
      ∀ p ∈ T.nhd ∩ openCube ∩ T.chart h ⁻¹' (β '' U),
        L p ∈ U ∧ β (L p) = T.chart h p ∧
          0 < det3 (fderiv ℝ L p (1, 0, 0)) (fderiv ℝ L p (0, 1, 0))
            (fderiv ℝ L p (0, 0, 1)) := by
  set φ := T.chart h
  set O := T.nhd ∩ openCube ∩ φ ⁻¹' (β '' U)
  have hloc : ∀ v ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ β v := fun v hv =>
    (hβo v hv).isLocalDiffeomorphAt BoundarylessManifold.isInteriorPoint
      (eventually_of_mem (hU.mem_nhds hv) fun y hy => hβ.contMDiffAt (hU.mem_nhds hy))
  have hO : IsOpen O := ((T.contMDiffOn_chart h).continuousOn.mono
    inter_subset_left).isOpen_inter_preimage (T.isOpen_nhd.inter isOpen_openCube)
    (Manifold.isOpen_image_of_isLocalDiffeomorphAt hU hloc)
  set I := Function.invFunOn β U
  refine ⟨hO, I ∘ φ, ?_, ?_⟩
  · intro p hp
    obtain ⟨v, hv, e⟩ := hp.2
    have hI : IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ I (φ p) :=
      e ▸ Manifold.isLocalDiffeomorphAt_invFunOn hU hβi hv (hloc v hv)
    exact (hI.contMDiffAt.comp p ((T.contMDiffOn_chart h).contMDiffAt
      (T.isOpen_nhd.mem_nhds hp.1.1))).contDiffAt.contDiffWithinAt
  · intro p hp
    obtain ⟨v, hv, e⟩ := hp.2
    have hLp : (I ∘ φ) p = v := by
      rw [Function.comp_apply, ← e]
      exact hβi.leftInvOn_invFunOn hv
    have hI : IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ I (β v) :=
      Manifold.isLocalDiffeomorphAt_invFunOn hU hβi hv (hloc v hv)
    refine ⟨hLp.symm ▸ hv, by rw [hLp, e], DGGPR.Spanning.det3_pos_of_preservesAt ?_⟩
    refine Manifold.Orientation.PreservesAt.comp (g := I) ?_ (T.preservesAt_chart h p hp.1.1)
      (e ▸ hI.mdifferentiableAt (by simp)) (T.mdifferentiableAt_chart h hp.1.1)
    rw [← e]
    exact Manifold.Orientation.PreservesAt.of_comp_right (j := β) (ψ := I) (w := v) (hβo v hv)
      ((Manifold.Orientation.preservesAt_id _ v).congr_of_eventuallyEq
        (eventually_of_mem (hU.mem_nhds hv) fun y hy => (hβi.leftInvOn_invFunOn hy).symm))
      (hI.mdifferentiableAt (by simp)) ((hloc v hv).mdifferentiableAt (by simp))

variable {T : CobordismGraph (S := DecoratedSurface.empty) (S' := S) W} {h : T.nhd.Nonempty}
  {a b : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} {p : MarkedPoint C S.surface} {top : Bool}

/-- The map `L` near the end `a` of the graph is the product of a map of the plane to the point
`b` of the face `top` and a monotone height, a constant times the parameter of the collar. -/
structure EndProduct (GT : FaceGerm W.outCollar T.nhd (T.chart h) true a p) (top : Bool)
    (b : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) (β : ℝ × ℝ × ℝ → W.carrier) (U : Set (ℝ × ℝ × ℝ))
    (L : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) where
  /-- The neighbourhood of the position. -/
  dom : Set (ℝ × ℝ)
  /-- The height from which on `L` is the product. -/
  start : ℝ
  /-- The map of the plane. -/
  map : ℝ × ℝ → ℝ × ℝ
  /-- The scale of the heights. -/
  scale : ℝ
  isOpen_dom : IsOpen dom
  mem_dom : a.1 ∈ dom
  dom_subset : dom ⊆ GT.dom
  start_mem : start ∈ Ioo (0 : ℝ) 1
  subset_nearLevel : Ioo start 1 ⊆ nearLevel true GT.width
  scale_pos : 0 < scale
  map_eq : map a.1 = b.1
  contDiffOn_map : ContDiffOn ℝ ∞ map dom
  fderiv_map : fderiv ℝ map a.1 a.2.1 = b.2.1
  area_pos : ∀ q ∈ dom,
    0 < outward top * area (fderiv ℝ map q (1, 0)) (fderiv ℝ map q (0, 1))
  lift_eq : ∀ q ∈ dom, ∀ z ∈ Ioo start 1,
    ((q.1, q.2, z) : ℝ × ℝ × ℝ) ∈ T.nhd ∩ openCube ∩ T.chart h ⁻¹' (β '' U) ∧
      L (q.1, q.2, z) = ((map q).1, (map q).2, level top - outward top * (scale * GT.height z))

/-- The depth below the face decreases. -/
theorem strictAntiOn_height (GT : FaceGerm W.outCollar T.nhd (T.chart h) true a p) :
    StrictAntiOn GT.height (nearLevel true GT.width) :=
  strictAntiOn_of_deriv_neg (CGP.convex_nearLevel _ _) GT.contDiffOn_height.continuousOn
    fun z hz => by
      have := GT.height_deriv z (interior_subset hz)
      simp only [outward, if_true, one_mul] at this
      linarith

/-- **The product near an end.** -/
theorem exists_endProduct (GT : FaceGerm W.outCollar T.nhd (T.chart h) true a p)
    (hβi : InjOn β U) (hb : ReachesMark β U top b p) {L : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hLs : ∀ x ∈ T.nhd ∩ openCube ∩ T.chart h ⁻¹' (β '' U),
      L x ∈ U ∧ β (L x) = T.chart h x ∧
        0 < det3 (fderiv ℝ L x (1, 0, 0)) (fderiv ℝ L x (0, 1, 0)) (fderiv ℝ L x (0, 0, 1))) :
    Nonempty (EndProduct GT top b β U L) := by
  set O := T.nhd ∩ openCube ∩ T.chart h ⁻¹' (β '' U)
  obtain ⟨-, -, χ, N, γ, δ, hN, hpN, hγ, hδ, hχ, hχp, hχv, hprod⟩ := hb
  obtain ⟨z₀, hz₀, hz₀'⟩ := GT.height_small δ hδ
  obtain ⟨h00, h01, h02⟩ := nearLevel_true.1 hz₀
  have hI : Ioo z₀ 1 ⊆ nearLevel true GT.width := fun z hz =>
    nearLevel_true.2 ⟨h00.trans hz.1, hz.2, h02.trans hz.1⟩
  set D := GT.dom ∩ GT.map ⁻¹' N
  have hD : IsOpen D := GT.contMDiffOn_map.continuousOn.isOpen_inter_preimage GT.isOpen_dom hN
  have haD : a.1 ∈ D := ⟨GT.mem_dom, by rw [mem_preimage, GT.map_eq]; exact hpN⟩
  have hlift : ∀ q ∈ D, ∀ z ∈ Ioo z₀ 1, ((q.1, q.2, z) : ℝ × ℝ × ℝ) ∈ O ∧
      L (q.1, q.2, z) = ((χ (GT.map q)).1, (χ (GT.map q)).2,
        level top - outward top * (γ * GT.height z)) := fun q hq z hz => by
    obtain ⟨hTm, hTe⟩ := GT.product q hq.1 z (hI hz)
    have hlt : GT.height z ∈ Ioo (0 : ℝ) δ :=
      ⟨GT.height_pos _ (hI hz), (strictAntiOn_height GT hz₀ (hI hz) hz.1).trans hz₀'⟩
    obtain ⟨hβm, hβe⟩ := hprod _ hq.2 _ hlt
    have hmem : ((q.1, q.2, z) : ℝ × ℝ × ℝ) ∈ O :=
      ⟨⟨hTm, GT.dom_subset hq.1, ⟨h00.trans hz.1, hz.2⟩⟩, _, hβm, hβe.trans hTe.symm⟩
    exact ⟨hmem, hβi (hLs _ hmem).1 hβm ((hLs _ hmem).2.1.trans (hTe.trans hβe.symm))⟩
  have hfs : ContDiffOn ℝ ∞ (χ ∘ GT.map) D :=
    ((hχ.comp (GT.contMDiffOn_map.mono inter_subset_left) fun q hq => hq.2)).contDiffOn
  refine ⟨{
    dom := D
    start := z₀
    map := χ ∘ GT.map
    scale := γ
    isOpen_dom := hD
    mem_dom := haD
    dom_subset := inter_subset_left
    start_mem := ⟨h00, h01⟩
    subset_nearLevel := hI
    scale_pos := hγ
    map_eq := by rw [Function.comp_apply, GT.map_eq, hχp]
    contDiffOn_map := hfs
    fderiv_map := ?_
    area_pos := fun q hq => ?_
    lift_eq := hlift }⟩
  · have h1 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) χ (GT.map a.1) := by
      rw [GT.map_eq]
      exact (hχ.contMDiffAt (hN.mem_nhds hpN)).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) GT.map a.1 :=
      (GT.contMDiffOn_map.contMDiffAt (GT.isOpen_dom.mem_nhds GT.mem_dom)).mdifferentiableAt
        (by simp)
    rw [← mfderiv_eq_fderiv, mfderiv_comp a.1 h1 h2]
    show mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ) χ (GT.map a.1)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) GT.map a.1 a.2.1) = b.2.1
    rw [GT.mfderiv_map, GT.map_eq, hχv]
  · obtain ⟨zs, hzs⟩ := exists_between h01
    set l := fun z : ℝ => level top - outward top * (γ * GT.height z)
    have hl : DifferentiableAt ℝ GT.height zs :=
      (GT.contDiffOn_height.contDiffAt ((isOpen_nearLevel _ _).mem_nhds (hI hzs))).differentiableAt
        (by simp)
    have hev : L =ᶠ[𝓝 ((q.1, q.2, zs) : ℝ × ℝ × ℝ)]
        fun y => (((χ ∘ GT.map) (y.1, y.2.1)).1, ((χ ∘ GT.map) (y.1, y.2.1)).2, l y.2.2) := by
      filter_upwards [((show Continuous fun y : ℝ × ℝ × ℝ => (y.1, y.2.1) by fun_prop).continuousAt
        ).eventually_mem (hD.mem_nhds hq),
        ((show Continuous fun y : ℝ × ℝ × ℝ => y.2.2 by fun_prop).continuousAt).eventually_mem
          (isOpen_Ioo.mem_nhds hzs)] with y h1 h2
      exact (hlift _ h1 _ h2).2
    have hld : deriv l zs = outward top * (γ * -deriv GT.height zs) := by
      rw [((((hl.hasDerivAt.const_mul γ).const_mul (outward top))).const_sub (level top)).deriv]
      ring
    have h4 := (hLs _ (hlift q hq zs hzs).1).2.2
    rw [(fderiv_planeLine (x := (q.1, q.2, zs))
      ((hfs.contDiffAt (hD.mem_nhds hq)).differentiableAt (by simp))
      ((((hl.const_mul γ).const_mul _).const_sub _)) hev).2.2, hld] at h4
    have h5 : 0 < γ * -deriv GT.height zs := mul_pos hγ (by
      have := GT.height_deriv zs (hI hzs)
      simp only [outward, if_true, one_mul] at this
      linarith)
    nlinarith

namespace EndProduct

variable {GT : FaceGerm W.outCollar T.nhd (T.chart h) true a p} {L : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- **The figure over a marked point.**  A map that near the segment over `a` is the product with
a height of the same range pushes the figure there to the same set as the chart. -/
theorem image_segment_eq (E : EndProduct GT top b β U L) (hU : IsOpen U)
    (hβ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ β U)
    (hLs : ∀ x ∈ T.nhd ∩ openCube ∩ T.chart h ⁻¹' (β '' U), L x ∈ U ∧ β (L x) = T.chart h x)
    {ε : ℝ} (hgood : IsGoodGerm T.diagram GT ε)
    (ha : a ∈ T.top.pts) (hcol : a.2.2.1 = p.colour) (hpos : a.2.2.2 = p.positive) {r : ℝ}
    (hr : r ∈ Ico E.start 1) {k : ℝ → ℝ} (hk : ContDiffOn ℝ ∞ k (Ioi r))
    (hkd : ∀ z, r < z → 0 < deriv k z)
    (hk' : ∀ z ∈ Ioo r 1, ∃ z' ∈ Ioo r 1, k z = 1 - E.scale * GT.height z')
    (hk'' : ∀ z ∈ Ioo r 1, ∃ z' ∈ Ioo r 1, 1 - E.scale * GT.height z = k z')
    {Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hΘ : ∀ z ∈ Ioo r 1, Θ =ᶠ[𝓝 ((a.1.1, a.1.2, z) : ℝ × ℝ × ℝ)]
      fun y => ((E.map (y.1, y.2.1)).1, (E.map (y.1, y.2.1)).2,
        level top - outward top * (1 - k y.2.2))) :
    pushPoint (β ∘ Θ) '' {w ∈ T.diagram.figure.1 | ∃ z ∈ Ioo r 1, w.1 = (a.1.1, a.1.2, z)} =
      pushPoint (T.chart h) ''
        {w ∈ T.diagram.figure.1 | ∃ z ∈ Ioo r 1, w.1 = (a.1.1, a.1.2, z)} := by
  have hγ := E.scale_pos
  set Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun y =>
    ((E.map (y.1, y.2.1)).1, (E.map (y.1, y.2.1)).2, level top - outward top * (1 - k y.2.2))
  have hI : Ioo r 1 ⊆ Ioo E.start 1 := Ioo_subset_Ioo_left hr.1
  have hlev : nearLevel true (1 - r) = Ioo r 1 := Set.ext fun z => by
    rw [nearLevel_true, sub_sub_cancel]
    exact ⟨fun hz => ⟨hz.2.2, hz.2.1⟩, fun hz => ⟨E.start_mem.1.trans (hI hz).1, hz.2, hz.1⟩⟩
  -- the new depths are depths of the germ
  have hkm : ∀ z ∈ Ioo r 1, ∃ z' ∈ Ioo r 1, GT.height z' = (1 - k z) / E.scale := fun z hz => by
    obtain ⟨z', hz', e⟩ := hk' z hz
    exact ⟨z', hz', by rw [e]; field_simp; ring⟩
  have hprod : ∀ q ∈ E.dom, ∀ z ∈ Ioo r 1, Φ (q.1, q.2, z) ∈ U ∧
      β (Φ (q.1, q.2, z)) = W.outCollar (halfLineMk ((1 - k z) / E.scale), GT.map q) :=
    fun q hq z hz => by
      obtain ⟨z', hz', e⟩ := hkm z hz
      obtain ⟨hm, hL⟩ := E.lift_eq q hq z' (hI hz')
      have hΦ : Φ (q.1, q.2, z) = L (q.1, q.2, z') := by
        rw [hL, e, mul_div_cancel₀ _ hγ.ne']
      rw [hΦ, ← e]
      exact ⟨(hLs _ hm).1, (hLs _ hm).2.trans
        (GT.product q (E.dom_subset hq) z' (E.subset_nearLevel (hI hz'))).2⟩
  have hkdiff : ∀ z ∈ Ioo r 1, DifferentiableAt ℝ k z := fun z hz =>
    (hk.contDiffAt (Ioi_mem_nhds hz.1)).differentiableAt (by simp)
  -- the new map has a germ at the point
  let H : FaceGerm W.outCollar univ (β ∘ Φ) true a p :=
    { dom := E.dom
      map := GT.map
      width := 1 - r
      height := fun z => (1 - k z) / E.scale
      isOpen_dom := E.isOpen_dom
      mem_dom := E.mem_dom
      dom_subset := E.dom_subset.trans GT.dom_subset
      map_eq := GT.map_eq
      mfderiv_map := GT.mfderiv_map
      contMDiffOn_map := GT.contMDiffOn_map.mono E.dom_subset
      bijective_map := GT.bijective_map
      contDiffOn_height := by
        rw [hlev]
        exact (contDiffOn_const.sub (hk.mono Ioo_subset_Ioi_self)).div_const _
      height_pos := fun z hz => by
        obtain ⟨z', hz', e⟩ := hkm z (hlev ▸ hz)
        exact e ▸ GT.height_pos _ (E.subset_nearLevel (hI hz'))
      height_deriv := fun z hz => by
        rw [hlev] at hz
        rw [(((hkdiff z hz).hasDerivAt.const_sub 1).div_const E.scale).deriv]
        simp only [outward, if_true, one_mul, neg_div, neg_neg]
        exact div_pos (hkd z hz.1) hγ
      height_small := fun e he => by
        obtain ⟨w, hw, hwe⟩ := GT.height_small e he
        obtain ⟨hw0, hw1, hwr⟩ := nearLevel_true.1 hw
        obtain ⟨z, hz⟩ := exists_between (max_lt hw1 hr.2)
        have hzr : z ∈ Ioo r 1 := ⟨(le_max_right _ _).trans_lt hz.1, hz.2⟩
        obtain ⟨z', hz', e'⟩ := hk'' z hzr
        refine ⟨z', hlev ▸ hz', ?_⟩
        show (1 - k z') / E.scale < e
        rw [← e', sub_sub_cancel, mul_div_cancel_left₀ _ hγ.ne']
        exact (strictAntiOn_height GT hw (E.subset_nearLevel (hI hzr))
          ((le_max_left _ _).trans_lt hz.1)).trans hwe
      product := fun q hq z hz => ⟨trivial, (hprod q hq z (hlev ▸ hz)).2⟩ }
  set Ψ := collarLine W.outCollar true with hΨdef
  have hjc : ∀ u : ℝ, 0 ≤ u → ∀ y,
      id (W.outCollar (halfLineMk u, y)) = Ψ (-outward true * u, y) := fun u _ y => by
    simp only [id_eq, hΨdef, collarLine, DGGPR.outward_mul_self]
  have hΨd : ∀ u > (0 : ℝ), MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) Ψ
      (-outward true * u, p.pt) := fun u hu =>
    mdifferentiableAt_collarLine W.isLocalDiffeomorph_outCollar
      (by rw [DGGPR.outward_mul_self]; exact hu) _
  have hT : ∀ z ∈ Ioo r 1,
      pushPoint (T.chart h) '' {w ∈ T.diagram.figure.1 | w.1 = (a.1.1, a.1.2, z)} =
        coreFigure Ψ p (-outward true * GT.height z) := fun z hz =>
    GT.image_eq_coreFigure (j := id) hjc hgood.2.1 hgood.2.2.1 ha hcol hpos
      (E.subset_nearLevel (hI hz)) (hΨd _ (GT.height_pos _ (E.subset_nearLevel (hI hz))))
      (T.mdifferentiableAt_chart h (E.lift_eq a.1 E.mem_dom z (hI hz)).1.1.1)
  have hM : ∀ z ∈ Ioo r 1,
      pushPoint (β ∘ Θ) '' {w ∈ T.diagram.figure.1 | w.1 = (a.1.1, a.1.2, z)} =
        coreFigure Ψ p (-outward true * ((1 - k z) / E.scale)) := fun z hz => by
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (β ∘ Φ) (a.1.1, a.1.2, z) := by
      have hmd : DifferentiableAt ℝ E.map ((a.1.1, a.1.2, z).1, (a.1.1, a.1.2, z).2.1) :=
        (E.contDiffOn_map.contDiffAt (E.isOpen_dom.mem_nhds E.mem_dom)).differentiableAt (by simp)
      refine ((hβ.contMDiffAt (hU.mem_nhds (hprod a.1 E.mem_dom z hz).1)).mdifferentiableAt
        (by simp)).comp ((a.1.1, a.1.2, z) : ℝ × ℝ × ℝ)
        (DifferentiableAt.mdifferentiableAt ?_)
      have h1 : DifferentiableAt ℝ (fun y : ℝ × ℝ × ℝ => E.map (y.1, y.2.1)) (a.1.1, a.1.2, z) :=
        hmd.comp (f := fun y : ℝ × ℝ × ℝ => (y.1, y.2.1)) (a.1.1, a.1.2, z) (by fun_prop)
      have h2 : DifferentiableAt ℝ (fun y : ℝ × ℝ × ℝ => k y.2.2) (a.1.1, a.1.2, z) :=
        (hkdiff z hz).comp (f := fun y : ℝ × ℝ × ℝ => y.2.2) (a.1.1, a.1.2, z) (by fun_prop)
      exact h1.fst.prodMk (h1.snd.prodMk (((h2.const_sub 1).const_mul _).const_sub _))
    refine (image_congr fun w hw => pushPoint_congr w ?_).trans
      (H.image_eq_coreFigure (j := id)
        hjc (fun ρ s hs y hy => hgood.2.1 ρ s hs y (E.subset_nearLevel (hI (hlev ▸ hy))))
        (fun y hy => hgood.2.2.1 y (E.subset_nearLevel (hI (hlev ▸ hy)))) ha hcol hpos
        (hlev.symm ▸ hz) (hΨd _ (H.height_pos z (hlev.symm ▸ hz))) hd)
    rw [hw.2]
    exact (hΘ z hz).fun_comp β
  ext x
  constructor
  · rintro ⟨w, ⟨hw, z, hz, e⟩, rfl⟩
    obtain ⟨z', hz', e'⟩ := hkm z hz
    have hx := (hM z hz).subset
      (mem_image_of_mem (pushPoint (β ∘ Θ)) (show w ∈ {w ∈ T.diagram.figure.1 |
        w.1 = (a.1.1, a.1.2, z)} from ⟨hw, e⟩))
    rw [← e', ← hT z' hz'] at hx
    obtain ⟨w', hw', ew⟩ := hx
    exact ⟨w', ⟨hw'.1, z', hz', hw'.2⟩, ew⟩
  · rintro ⟨w, ⟨hw, z, hz, e⟩, rfl⟩
    obtain ⟨z', hz', e'⟩ := hk'' z hz
    have hx := (hT z hz).subset
      (mem_image_of_mem (pushPoint (T.chart h)) (show w ∈ {w ∈ T.diagram.figure.1 |
        w.1 = (a.1.1, a.1.2, z)} from ⟨hw, e⟩))
    rw [show GT.height z = (1 - k z') / E.scale by rw [← e']; field_simp; ring,
      ← hM z' hz'] at hx
    obtain ⟨w', hw', ew⟩ := hx
    exact ⟨w', ⟨hw'.1, z', hz', hw'.2⟩, ew⟩

end EndProduct

end FieldTheoryResults.Orbifold

end
