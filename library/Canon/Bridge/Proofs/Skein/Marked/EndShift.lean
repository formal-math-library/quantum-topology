/-
Points over marked points are moved off the corners of the ends.
-/
import Canon.Bridge.Proofs.Skein.Marked.EndLevel
import Canon.Bridge.Proofs.Skein.Marked.EndPush
import Canon.Other.Proofs.Lemmas.Analysis.DiffeomorphStep
import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.Pinning.EdgeChart
import Canon.Other.Proofs.Lemmas.Skein.TangleGeneralPosition.LayeredMap

/-!
# Ends shifted along the boundary

The point of an end over a marked point may be a corner of the band.  A small translation along
the boundary, done at the height of that end only, makes it an inner point of the end.  Links with
the same points outside a compact part `K` of the interior share their ends there, so the one
translation serves all of them; it fixes `K`, and the links keep their classes and good bands.

## Main results

* `Skein.MarkedBridge.exists_cornerShift`, and with the map of the shift
  `Skein.MarkedBridge.exists_cornerShift_map`.
-/

noncomputable section

open Set Filter Function Manifold Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

section Layer

variable {Φ : ℝ → F ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ F} {ρ : ℝ → ℝ}

/-- A layered motion which fixes the annuli carries a system of bands to a system of bands. -/
theorem isBandSystem_layerMap [IsManifold (𝓡∂ 2) ∞ F]
    (hΦ : ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ fun p : ℝ × F => Φ p.1 p.2)
    (hρ : ContDiff ℝ ∞ ρ) {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}
    (h : IsBandSystem thickeningModel c a) (hc : ∀ y ∈ bandSet c, layerMap Φ ρ y = y) :
    IsBandSystem thickeningModel c fun j => layerMap Φ ρ ∘ a j := by
  obtain ⟨hC, hs, hi, he, hb, hd⟩ := h
  have hL := contMDiff_layerMap hΦ hρ
  refine ⟨hC, fun j => hL.comp_contMDiffOn (hs j), fun j p hp => ?_,
    fun j j' p hp p' hp' e => he j j' p hp p' hp' (injective_layerMap e), fun j p hp => ?_, ?_⟩
  · rw [mfderiv_comp_mfderivWithin p (hL.mdifferentiableAt (by simp))
      ((hs j p hp).mdifferentiableWithinAt (by simp))
      (uniqueDiffOn_bandRect p hp).uniqueMDiffWithinAt]
    exact (injective_mfderiv_layerMap hΦ hρ _).comp (hi j p hp)
  · rw [← hb j p hp, TangleStack.mem_boundary_prod_real_iff,
      TangleStack.mem_boundary_prod_real_iff]
    exact isBoundaryPoint_diffeomorph _ _
  · rw [disjoint_left]
    intro y hy hy'
    obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hy'
    have e := hc _ hy
    rw [injective_layerMap e] at hy
    exact disjoint_left.1 hd hy (mem_iUnion.2 ⟨j, p, hp, rfl⟩)

/-- Where the motion does not depend on the height at the ends, good bands stay good. -/
theorem isGood_layerMap (hρ : ContDiff ℝ ∞ ρ)
    (hΦ : ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ fun p : ℝ × F => Φ p.1 p.2)
    {g : ℝ × ℝ → F × ℝ} (hs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ g bandRect)
    (hb : ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → (𝓡∂ 2).IsBoundaryPoint (g p).1)
    (hloc : ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → ∀ᶠ u in 𝓝 (g p).2, ρ u = ρ (g p).2)
    (hgood : IsGood g) : IsGood (layerMap Φ ρ ∘ g) := by
  intro p hp he hz
  set ψ := Φ (ρ (g p).2)
  set v : EuclideanSpace ℝ (Fin 2) × ℝ := bandVel g p with hv
  have hvel : bandVel (layerMap Φ ρ ∘ g) p =
      ((mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ (g p).1 v.1, v.2) : EuclideanSpace ℝ (Fin 2) × ℝ) := by
    show mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (layerMap Φ ρ ∘ g) bandRect p
      ((1 : ℝ), (0 : ℝ)) = _
    rw [mfderiv_comp_mfderivWithin p ((contMDiff_layerMap hΦ hρ).mdifferentiableAt (by simp))
      ((hs p hp).mdifferentiableWithinAt (by simp))
      (uniqueDiffOn_bandRect p hp).uniqueMDiffWithinAt,
      (IsLayerPoint.eventuallyEq (Or.inl (hloc p hp he))).mfderiv_eq]
    exact mfderiv_thickMap ψ (g p) v
  have hx := hb p hp he
  have hy : (𝓡∂ 2).IsBoundaryPoint (ψ (g p).1) := (isBoundaryPoint_diffeomorph ψ _).2 hx
  rw [hvel] at hz
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ (g p).1
  let L' : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ.symm (ψ (g p).1)
  have hback : L' (L v.1) = v.1 := by
    have h := mfderiv_comp (g p).1 (g := ⇑ψ.symm) (f := ⇑ψ)
      (ψ.symm.contMDiff.mdifferentiableAt (by simp)) (ψ.contMDiff.mdifferentiableAt (by simp))
    rw [show (⇑ψ.symm ∘ ⇑ψ) = id from funext ψ.symm_apply_apply, mfderiv_id] at h
    exact (DFunLike.congr_fun h v.1).symm
  refine hgood p hp he ?_
  show v.1 0 = 0
  rw [← hback]
  exact mfderiv_apply_zero_of_isBoundaryPoint (ψ.symm.contMDiff.mdifferentiableAt (by simp)) hy
    (by rw [ψ.symm_apply_apply]; exact hx) (L v.1) hz

/-- A band which is untwisted stays untwisted under small layered motions. -/
theorem eventually_isUntwistedBand_layerMap [IsManifold (𝓡∂ 2) ∞ F]
    (hΦ : ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ fun p : ℝ × F => Φ p.1 p.2)
    (h0 : ∀ x, Φ 0 x = x) (hρ : ContDiff ℝ ∞ ρ) {g : ℝ × ℝ → F × ℝ}
    (hu : IsUntwistedBand (𝓡∂ 2) g) :
    ∀ᶠ s in 𝓝 (0 : ℝ), IsUntwistedBand (𝓡∂ 2) (layerMap Φ (fun u => s * ρ u) ∘ g) := by
  obtain ⟨G, ⟨-, hG⟩, hb, he, hG0, hf⟩ := hu
  have h1 := (hb 1 (right_mem_Icc.2 zero_le_one)).2.1 0
  set S : ℝ × ℝ × ℝ → F := fun z => Φ (z.1 * ρ (G 1 0 z.2).2) (G 1 0 z.2).1
  have hS : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) ∞ S (univ ×ˢ bandRect) := by
    have hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) thickeningModel ∞ (fun z => G 1 0 z.2)
        (univ ×ˢ bandRect) :=
      h1.comp (f := fun z : ℝ × ℝ × ℝ => z.2) contDiff_snd.contMDiff.contMDiffOn fun z hz => hz.2
    have hh : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ) ∞ (fun z => z.1 * ρ (G 1 0 z.2).2)
        (univ ×ˢ bandRect) :=
      contDiff_fst.contMDiff.contMDiffOn.mul
        (hρ.contMDiff.comp_contMDiffOn (contMDiff_snd.comp_contMDiffOn hg))
    exact hΦ.comp_contMDiffOn (hh.prodMk (contMDiff_fst.comp_contMDiffOn hg))
  have hS0 : ∀ q, S (0, q) = (G 1 0 q).1 := fun q => by simp [S, h0]
  have hflat : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ p ∈ bandRect, p ∈ bandRect →
      Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => S (s, q)) bandRect p) := by
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun p hp => ?_
    have key := KRel.eventually_injective_mfderivWithin_slice_prod (x₀ := ((0 : ℝ), p))
      uniqueDiffOn_bandRect hS ⟨trivial, hp⟩
      (by rw [funext hS0]; exact hf p hp)
    rw [eventually_nhdsWithin_iff] at key
    exact key.mono fun z hz hz' => hz ⟨trivial, hz'⟩
  filter_upwards [hflat] with s hs
  have hρs : ContDiff ℝ ∞ fun u => s * ρ u := contDiff_const.mul hρ
  refine ⟨fun u k => layerMap Φ (fun u => s * ρ u) ∘ G u k,
    ⟨fun i => i.elim0, fun k => (contMDiff_layerMap hΦ hρs).comp_contMDiffOn (hG k)⟩,
    fun u hu' => isBandSystem_layerMap hΦ hρs (hb u hu') fun y hy => hy.choose.elim0,
    fun u hu' p hp hp' => ?_, fun p hp => ?_, fun p hp => hs p hp hp⟩
  · show layerMap Φ _ (G u 0 p) = layerMap Φ _ (g p)
    rw [he u hu' p hp hp']
  · show layerMap Φ _ (G 0 0 p) = layerMap Φ _ (g p)
    rw [hG0 p hp]

end Layer

/-- Where a connected part of the boundary in a chart joins the middle of the edge to another of
its points it holds the segment of the edge between them. -/
theorem exists_segment_subset [IsManifold (𝓡∂ 2) ∞ F] {o : ManifoldOrientation (𝓡∂ 2) F}
    {ψ : EuclideanHalfSpace 2 → F} (hψ : Canon.Skein.IsPositiveHalfPlaneChart o ψ) {J : Set F}
    (hJ : IsPreconnected J) (hJr : J ⊆ range ψ) (hJb : ∀ x ∈ J, (𝓡∂ 2).IsBoundaryPoint x)
    {x : F} (hx : x ∈ J) (h0 : ψ (edgePoint 0) ∈ J) (hne : x ≠ ψ (edgePoint 0)) :
    ∃ v : ℝ, v ≠ 0 ∧ ∀ τ ∈ Icc (0 : ℝ) 1, ψ (edgePoint (τ * v)) ∈ J := by
  have he : Topology.IsInducing (ψ ∘ edgePoint) := by
    refine hψ.1.isEmbedding.isInducing.comp (Topology.IsEmbedding.isInducing ?_)
    exact LeftInverse.isEmbedding (f := fun p : EuclideanHalfSpace 2 => p.1 1)
      (fun v => by simp [edgePoint_val])
      ((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val) continuous_edgePoint
  have hP : IsPreconnected ((ψ ∘ edgePoint) ⁻¹' J) := by
    refine he.isPreconnected_image.1 ?_
    rw [image_preimage_eq_of_subset (f := ψ ∘ edgePoint)
      fun y hy => hψ.eq_edgePoint (hJb y hy) (hJr hy)]
    exact hJ
  obtain ⟨v, hv⟩ := hψ.eq_edgePoint (hJb x hx) (hJr hx)
  have hv0 : v ≠ 0 := by rintro rfl; exact hne hv.symm
  refine ⟨v, hv0, fun τ hτ => ?_⟩
  have hvP : v ∈ (ψ ∘ edgePoint) ⁻¹' J := by show ψ (edgePoint v) ∈ J; rw [hv]; exact hx
  exact hP.ordConnected.uIcc_subset h0 hvP (segment_eq_uIcc (0 : ℝ) v ▸
    ⟨1 - τ, τ, by linarith [hτ.2], hτ.1, by ring, by simp⟩)

variable [IsManifold (𝓡∂ 2) ∞ F] {B : Set F} {ι : Type*} {N M : ι → ℕ}
  {c : ∀ i, Fin (N i) → ℝ × ℝ → F × ℝ} {a : ∀ i, Fin (M i) → ℝ × ℝ → F × ℝ}

/-- The ends whose points over `B` are corners. -/
def cornerEnds (B : Set F) (a : ∀ i, Fin (M i) → ℝ × ℝ → F × ℝ) :
    Set (Σ i, Fin (M i) × Bool) :=
  {e | endLevel B (a e.1 e.2.1) (endTime e.2.2) ∉ Ioo (-1 : ℝ) 1}

/-- One corner is moved off by a small translation along the boundary at its height. -/
theorem exists_cornerStep [T2Space F] [Finite ι] (o : ManifoldOrientation (𝓡∂ 2) F)
    (hB : B.Finite) (h : ∀ i, IsMarkedLinkParam (𝓡∂ 2) B (c i) (a i)) {K : Set (F × ℝ)}
    (hK : IsCompact K) (hKi : ∀ x ∈ K, (𝓡∂ 2).IsInteriorPoint x.1)
    (heq : ∀ i i', bandSystemSet (c i) (a i) \ K = bandSystemSet (c i') (a i') \ K)
    {e₀ : Σ i, Fin (M i) × Bool} (he₀ : e₀ ∈ cornerEnds B a) :
    ∃ a' : ∀ i, Fin (M i) → ℝ × ℝ → F × ℝ,
      (∀ i, IsMarkedLinkParam (𝓡∂ 2) B (c i) (a' i)) ∧
      cornerEnds B a' ⊆ cornerEnds B a \ {e₀} ∧
      (∀ i j, IsGood (a i j) → IsGood (a' i j)) ∧
      (∀ i (L L' : MarkedLink (𝓡∂ 2) B), L.1 = bandSystemSet (c i) (a i) →
        L'.1 = bandSystemSet (c i) (a' i) → MarkedLinkClass.mk L = MarkedLinkClass.mk L') ∧
      (∀ i i', bandSystemSet (c i) (a' i) \ K = bandSystemSet (c i') (a' i') \ K) ∧
      (∀ i, bandSystemSet (c i) (a' i) ∩ K = bandSystemSet (c i) (a i) ∩ K) ∧
      (∀ i j, ∀ p ∈ bandRect, a i j p ∈ K ∨ a' i j p ∈ K → a' i j p = a i j p) ∧
      ∃ R : F × ℝ → F × ℝ, Continuous R ∧ Injective R ∧
        (∀ y ∈ thickeningModel.boundary (F × ℝ), R y ∈ thickeningModel.boundary (F × ℝ)) ∧
        (∀ i, ∀ y ∈ bandSet (c i), R y = y) ∧ ∀ i j, a' i j = R ∘ a i j := by
  classical
  -- the ends, their heights and their points over marked points
  have hmem : ∀ (b : Bool) {r : ℝ}, r ∈ Icc (-1 : ℝ) 1 → ((endTime b, r) : ℝ × ℝ) ∈ bandRect :=
    fun b r hr => mem_bandRect_end (by cases b <;> simp [endTime]) hr
  have hend : ∀ b, endTime b = 0 ∨ endTime b = 1 := fun b => by cases b <;> simp [endTime]
  have h0m : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  set hgt : (Σ i, Fin (M i) × Bool) → ℝ := fun e => (a e.1 e.2.1 (endTime e.2.2, 0)).2
  set lev : (Σ i, Fin (M i) × Bool) → ℝ := fun e => endLevel B (a e.1 e.2.1) (endTime e.2.2)
  set pt : (Σ i, Fin (M i) × Bool) → F := fun e => (a e.1 e.2.1 (endTime e.2.2, lev e)).1
  have huniq : ∀ e : Σ i, Fin (M i) × Bool,
      ∃! p, p ∈ bandRect ∧ p.1 = endTime e.2.2 ∧ (a e.1 e.2.1 p).1 ∈ B := fun e =>
    (h e.1).2.2.1 e.2.1 _ (hend e.2.2)
  have hlevI : ∀ e, lev e ∈ Icc (-1 : ℝ) 1 := fun e => (endLevel_spec (huniq e)).1
  have hptB : ∀ e, pt e ∈ B := fun e => (endLevel_spec (huniq e)).2
  have hbd : ∀ i j, ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → (𝓡∂ 2).IsBoundaryPoint (a i j p).1 :=
    fun i j p hp he => TangleStack.mem_boundary_prod_real_iff.1 (((h i).1.2.2.2.2.1 j p hp).2 he)
  have hheight : ∀ e, ∀ r ∈ Icc (-1 : ℝ) 1, (a e.1 e.2.1 (endTime e.2.2, r)).2 = hgt e :=
    fun e r hr => (h e.1).2.1 e.2.1 _ (hmem _ hr) _ (hmem _ h0m) rfl (hend _)
  set x₀ := pt e₀
  set h₀ := hgt e₀
  have hx₀b : (𝓡∂ 2).IsBoundaryPoint x₀ := hbd _ _ _ (hmem _ (hlevI e₀)) (hend _)
  -- a chart at the corner away from the other marked points, from `K` and from the annuli
  set W : Set F := ((B \ {x₀}) ∪ Prod.fst '' K ∪ ⋃ i, Prod.fst '' bandSet (c i))ᶜ
  have hcint : ∀ i, ∀ y ∈ bandSet (c i), (𝓡∂ 2).IsInteriorPoint y.1 := fun i y hy => by
    obtain ⟨k, s, t, ht, rfl⟩ := hy
    have := (h i).1.1.2.2.2.2 k s t ht
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint] at this
    exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb =>
      this (TangleStack.mem_boundary_prod_real_iff.2 hb)
  have hWx : W ∈ 𝓝 x₀ := by
    have hcc : ∀ i, IsCompact (bandSet (c i)) := fun i => by
      rw [bandSet_eq_iUnion]
      exact isCompact_iUnion fun k => (h i).1.1.isCompact_band k
    refine (((hB.sdiff (t := {x₀})).isClosed.union (hK.image continuous_fst).isClosed).union
      (isClosed_iUnion_of_finite fun i =>
        ((hcc i).image continuous_fst).isClosed)).isOpen_compl.mem_nhds ?_
    rintro ((hx | ⟨y, hy, e⟩) | hx)
    · exact hx.2 rfl
    · exact ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).1 hx₀b (e ▸ hKi y hy)
    · obtain ⟨i, y, hy, e⟩ := mem_iUnion.1 hx
      exact ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).1 hx₀b (e ▸ hcint i y hy)
  obtain ⟨ψ, hψ, hψ0, hψW⟩ := exists_isPositiveHalfPlaneChart (o := o) hx₀b hWx
  rw [← edgePoint_zero] at hψ0
  obtain ⟨δ, hδ, -, hshift⟩ := exists_chartShift (F := F) (o := o)
  obtain ⟨Φ, hΦ, hΦ0, ⟨C, -, hCψ, hΦout⟩, hΦv⟩ := hshift hψ
  have hfixW : ∀ s, ∀ x ∉ W, Φ s x = x := fun s x hx => hΦout s x fun hxC => by
    obtain ⟨q, rfl⟩ := hCψ hxC
    exact hx (hψW q)
  -- a bump at the height of the corner
  obtain ⟨χ, hχ, hχ1, -, hχO⟩ := exists_contDiff_bump (isCompact_singleton (x := h₀))
    (((finite_range hgt).sdiff (t := {h₀})).isClosed.isOpen_compl)
    (singleton_subset_iff.2 fun hh => hh.2 rfl)
  rw [nhdsSet_singleton] at hχ1
  have hχ0 : ∀ e, hgt e ≠ h₀ → ∀ᶠ u in 𝓝 (hgt e), χ u = 0 := fun e hne =>
    notMem_tsupport_iff_eventuallyEq.1 fun hmem => hχO hmem ⟨⟨e, rfl⟩, hne⟩
  have hloc : ∀ e, ∀ᶠ u in 𝓝 (hgt e), χ u = χ (hgt e) := fun e => by
    by_cases hne : hgt e = h₀
    · rw [hne]
      exact hχ1.mono fun u hu => hu.trans hχ1.self_of_nhds.symm
    · exact (hχ0 e hne).mono fun u hu => hu.trans (hχ0 e hne).self_of_nhds.symm
  set R : ℝ → F × ℝ → F × ℝ := fun s => layerMap Φ fun u => s * χ u with hR
  have hρ : ∀ s : ℝ, ContDiff ℝ ∞ fun u => s * χ u := fun s => contDiff_const.mul hχ
  have hR0 : ∀ z, R 0 z = z := fun z => by simp [hR, layerMap, hΦ0]
  have hRW : ∀ s z, z.1 ∉ W → R s z = z := fun s z hz => Prod.ext (hfixW _ _ hz) rfl
  have hRK : ∀ s, ∀ z ∈ K, R s z = z := fun s z hz =>
    hRW s z fun hw => hw (.inl (.inr (mem_image_of_mem _ hz)))
  have hRc : ∀ i s, ∀ z ∈ bandSet (c i), R s z = z := fun i s z hz =>
    hRW s z fun hw => hw (.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ hz⟩))
  have hRinj : ∀ s, Injective (R s) := fun s => injective_layerMap
  -- the translated point and the marked points
  set q₀ : ℝ → F := fun s => ψ (edgePoint (-s)) with hq₀
  have hq₀c : Continuous q₀ := hψ.1.continuous.comp (continuous_edgePoint.comp continuous_neg)
  have hq₀0 : q₀ 0 = x₀ := by simp [hq₀, hψ0]
  have hq₀ne : ∀ s, s ≠ 0 → q₀ s ≠ x₀ := fun s hs e => by
    have e' := congrArg (fun p : EuclideanHalfSpace 2 => p.1 1)
      (hψ.1.injective (e.trans hψ0.symm))
    simp [edgePoint_val] at e'
    exact hs e'
  have hmove : ∀ s, |s| < δ → ∀ x, Φ s x ∈ B ↔ (x ∈ B ∧ x ≠ x₀) ∨ x = q₀ s := by
    intro s hs x
    have hq₀' : Φ s (q₀ s) = x₀ := by
      have := hΦv (-s) 0 (by simpa using hs) (by simpa using hδ)
      rwa [sub_neg_eq_add, zero_add, hψ0] at this
    have hfix : ∀ b ∈ B, b ≠ x₀ → Φ s b = b := fun b hb hne =>
      hfixW s b fun hw => hw (.inl (.inl ⟨hb, hne⟩))
    refine ⟨fun hx => ?_, ?_⟩
    · by_cases hne : Φ s x = x₀
      · exact .inr ((Φ s).injective (hne.trans hq₀'.symm))
      · have : x = Φ s x := (Φ s).injective (hfix _ hx hne).symm
        exact .inl ⟨this ▸ hx, this ▸ hne⟩
    · rintro (⟨hx, hne⟩ | rfl)
      · rwa [hfix x hx hne]
      · rw [hq₀']
        exact hptB e₀
  -- the side of the end
  have hJex : ∃ v : ℝ, v ≠ 0 ∧ ∀ τ ∈ Icc (0 : ℝ) 1, ∃ r ∈ Icc (-1 : ℝ) 1,
      (a e₀.1 e₀.2.1 (endTime e₀.2.2, r)).1 = ψ (edgePoint (τ * v)) := by
    set f : ℝ → F := fun r => (a e₀.1 e₀.2.1 (endTime e₀.2.2, r)).1 with hf
    have hfc : ContinuousOn f (Icc (-1) 1) := continuous_fst.comp_continuousOn
      (((h e₀.1).1.2.1 e₀.2.1).continuousOn.comp (by fun_prop) fun r hr => hmem _ hr)
    obtain ⟨η, hη, hηsub⟩ := Metric.mem_nhdsWithin_iff.1
      ((hfc _ (hlevI e₀)).preimage_mem_nhdsWithin
        (hψ.1.isOpen_range.mem_nhds (show f (lev e₀) ∈ range ψ from ⟨_, hψ0⟩)))
    set κ := min (η / 2) 1
    have hκ : 0 < κ := lt_min (half_pos hη) one_pos
    set r₁ := lev e₀ * (1 - κ)
    have hs₀ : lev e₀ = 1 ∨ lev e₀ = -1 := by
      by_contra hne
      push Not at hne
      exact he₀ ⟨(hlevI e₀).1.lt_of_ne hne.2.symm, (hlevI e₀).2.lt_of_ne hne.1⟩
    have hr₁ : r₁ ∈ Icc (-1 : ℝ) 1 ∧ r₁ ≠ lev e₀ ∧ |r₁ - lev e₀| < η := by
      have h1 : κ ≤ 1 := min_le_right _ _
      have h2 : κ ≤ η / 2 := min_le_left _ _
      rcases hs₀ with e | e <;> simp only [r₁, e] <;>
        refine ⟨⟨by linarith, by linarith⟩, by linarith [hκ], ?_⟩ <;>
        rw [abs_lt] <;> constructor <;> linarith
    have hsub : uIcc (lev e₀) r₁ ⊆ Icc (-1) 1 := uIcc_subset_Icc (hlevI e₀) hr₁.1
    obtain ⟨v, hv, hseg⟩ := exists_segment_subset hψ
      (J := f '' uIcc (lev e₀) r₁) (isPreconnected_uIcc.image f (hfc.mono hsub))
      (image_subset_iff.2 fun r hr => hηsub ⟨by
        rw [Metric.mem_ball, Real.dist_eq]
        exact (abs_sub_left_of_mem_uIcc hr).trans_lt hr₁.2.2, hsub hr⟩)
      (by rintro _ ⟨r, hr, rfl⟩; exact hbd _ _ _ (hmem _ (hsub hr)) (hend _))
      (mem_image_of_mem f right_mem_uIcc) (by rw [hψ0]; exact mem_image_of_mem f left_mem_uIcc)
      fun e => hr₁.2.1 (congrArg Prod.snd (((h e₀.1).1.2.2.2.1 e₀.2.1 e₀.2.1 _ (hmem _ hr₁.1) _
        (hmem _ (hlevI e₀)) (Prod.ext (e.trans hψ0) ((hheight e₀ _ hr₁.1).trans
          (hheight e₀ _ (hlevI e₀)).symm))).2))
    exact ⟨v, hv, fun τ hτ => let ⟨r, hr, e⟩ := hseg τ hτ; ⟨r, hsub hr, e⟩⟩
  obtain ⟨v, hv, hside⟩ := hJex
  -- small translations to that side
  set σ : ℝ → ℝ := fun τ => τ * -v with hσ
  have hσc : Tendsto σ (𝓝 0) (𝓝 0) := (continuous_id.mul continuous_const).tendsto' 0 0 (by simp)
  have hq₀σ : Tendsto (q₀ ∘ σ) (𝓝 0) (𝓝 x₀) := (hq₀c.tendsto' 0 x₀ hq₀0).comp hσc
  have hsmall : ∀ᶠ τ in 𝓝 (0 : ℝ), |σ τ| < δ :=
    hσc.eventually ((continuous_abs.tendsto' 0 0 abs_zero).eventually (eventually_lt_nhds hδ))
  have hoff : ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ e, hgt e = h₀ → pt e ≠ x₀ →
      ∀ r ∈ Icc (-1 : ℝ) 1, (a e.1 e.2.1 (endTime e.2.2, r)).1 ≠ q₀ (σ τ) := by
    refine eventually_all.2 fun e => eventually_imp_distrib_left.2 fun hh =>
      eventually_imp_distrib_left.2 fun hne => ?_
    have hcl : IsClosed ((fun r => (a e.1 e.2.1 (endTime e.2.2, r)).1) '' Icc (-1 : ℝ) 1) :=
      (isCompact_Icc.image_of_continuousOn (continuous_fst.comp_continuousOn
        (((h e.1).1.2.1 e.2.1).continuousOn.comp (by fun_prop) fun r hr => hmem _ hr))).isClosed
    refine (hq₀σ.eventually (hcl.isOpen_compl.mem_nhds ?_)).mono fun τ hτ r hr er =>
      hτ ⟨r, hr, er⟩
    rintro ⟨r, hr, er⟩
    refine hne ?_
    show (a e.1 e.2.1 (endTime e.2.2, lev e)).1 = x₀
    rw [show lev e = r from (eq_endLevel (hmem e.2.2 h0m).1 (huniq e) hr
      (by rw [show (a e.1 e.2.1 (endTime e.2.2, r)).1 = x₀ from er]; exact hptB e₀)).symm]
    exact er
  have hcorner : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ e : Σ i, Fin (M i) × Bool, ∀ r ∈ ({-1, 1} : Set ℝ),
      (a e.1 e.2.1 (endTime e.2.2, r)).1 ≠ q₀ (σ τ) := by
    refine eventually_all.2 fun e => (toFinite ({-1, 1} : Set ℝ)).eventually_all.2 fun r _ => ?_
    by_cases hne : (a e.1 e.2.1 (endTime e.2.2, r)).1 = x₀
    · filter_upwards [self_mem_nhdsWithin] with τ hτ
      rw [hne]
      exact (hq₀ne _ (mul_ne_zero (ne_of_gt hτ) (neg_ne_zero.2 hv))).symm
    · exact ((hq₀σ.eventually (isOpen_compl_singleton.mem_nhds (Ne.symm hne))).mono
        fun τ hτ => Ne.symm hτ).filter_mono nhdsWithin_le_nhds
  have huntw : ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ i j, IsUntwistedBand (𝓡∂ 2) (R (σ τ) ∘ a i j) :=
    eventually_all.2 fun i => eventually_all.2 fun j =>
      hσc.eventually (eventually_isUntwistedBand_layerMap hΦ hΦ0 hχ ((h i).2.2.2 j))
  obtain ⟨τ₁, hτ₁, hgood⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    ((((hsmall.and hoff).and huntw).filter_mono nhdsWithin_le_nhds).and
      (hcorner.and (Ioc_mem_nhdsGT zero_lt_one)))
  -- the moved ends
  have hends : ∀ τ ∈ Ioc 0 τ₁, ∀ e : Σ i, Fin (M i) × Bool,
      ∃ r, (r ∈ Icc (-1 : ℝ) 1 ∧ (R (σ τ) (a e.1 e.2.1 (endTime e.2.2, r))).1 ∈ B ∧
        ∀ r' ∈ Icc (-1 : ℝ) 1, (R (σ τ) (a e.1 e.2.1 (endTime e.2.2, r'))).1 ∈ B → r' = r) ∧
      (r ∈ Ioo (-1 : ℝ) 1 ∨ (r = lev e ∧ e ≠ e₀)) := by
    intro τ hτ e
    obtain ⟨⟨⟨hsm, hof⟩, -⟩, hco, hτ01⟩ := hgood hτ
    have hval : ∀ r ∈ Icc (-1 : ℝ) 1, (R (σ τ) (a e.1 e.2.1 (endTime e.2.2, r))).1 =
        Φ (σ τ * χ (hgt e)) (a e.1 e.2.1 (endTime e.2.2, r)).1 := fun r hr => by
      show Φ (σ τ * χ (a e.1 e.2.1 (endTime e.2.2, r)).2) _ = _
      rw [hheight e r hr]
    have heq_lev : ∀ r' ∈ Icc (-1 : ℝ) 1, (a e.1 e.2.1 (endTime e.2.2, r')).1 ∈ B → r' = lev e :=
      fun r' hr' hB' => eq_endLevel (hmem e.2.2 h0m).1 (huniq e) hr' hB'
    by_cases hh : hgt e = h₀
    swap
    · have hfix : ∀ r ∈ Icc (-1 : ℝ) 1, (R (σ τ) (a e.1 e.2.1 (endTime e.2.2, r))).1 =
          (a e.1 e.2.1 (endTime e.2.2, r)).1 := fun r hr => by
        rw [hval r hr, (hχ0 e hh).self_of_nhds, mul_zero, hΦ0]
      exact ⟨lev e, ⟨hlevI e, by rw [hfix _ (hlevI e)]; exact hptB e,
        fun r' hr' hB' => heq_lev r' hr' (by rwa [hfix r' hr'] at hB')⟩,
        .inr ⟨rfl, fun he => hh (congrArg hgt he)⟩⟩
    have hmem' : ∀ r ∈ Icc (-1 : ℝ) 1, (R (σ τ) (a e.1 e.2.1 (endTime e.2.2, r))).1 ∈ B ↔
        ((a e.1 e.2.1 (endTime e.2.2, r)).1 ∈ B ∧ (a e.1 e.2.1 (endTime e.2.2, r)).1 ≠ x₀) ∨
          (a e.1 e.2.1 (endTime e.2.2, r)).1 = q₀ (σ τ) := fun r hr => by
      rw [hval r hr, hh, hχ1.self_of_nhds, mul_one]
      exact hmove _ hsm _
    by_cases hp : pt e = x₀
    swap
    · refine ⟨lev e, ⟨hlevI e, (hmem' _ (hlevI e)).2 (.inl ⟨hptB e, hp⟩),
        fun r' hr' hB' => ?_⟩, .inr ⟨rfl, fun he => hp (congrArg pt he)⟩⟩
      exact ((hmem' r' hr').1 hB').elim (fun h' => heq_lev r' hr' h'.1)
        fun h' => absurd h' (hof e hh hp r' hr')
    -- the end through the corner holds the translated point
    obtain ⟨r₀, hr₀, he₀'⟩ := hside τ (Ioc_subset_Icc_self hτ01)
    have hq₀eq : ψ (edgePoint (τ * v)) = q₀ (σ τ) := by simp [hq₀, hσ]
    rw [hq₀eq] at he₀'
    have hpoint : a e₀.1 e₀.2.1 (endTime e₀.2.2, r₀) = (q₀ (σ τ), h₀) :=
      Prod.ext he₀' (hheight e₀ r₀ hr₀)
    have hq₀b : (𝓡∂ 2).IsBoundaryPoint (q₀ (σ τ)) := he₀' ▸ hbd _ _ _ (hmem _ hr₀) (hend _)
    have hin : (q₀ (σ τ), h₀) ∈ bandSystemSet (c e.1) (a e.1) \ K := by
      rw [← heq e₀.1 e.1]
      exact ⟨.inr (mem_iUnion.2 ⟨e₀.2.1, _, hmem _ hr₀, hpoint⟩),
        fun hk => ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).1 hq₀b (hKi _ hk)⟩
    rcases hin.1 with hc | ha
    · exact absurd (hcint _ _ hc)
        (((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).1 hq₀b)
    obtain ⟨j', ⟨t', r⟩, hpr, epr⟩ := mem_iUnion.1 ha
    have ht' : t' = 0 ∨ t' = 1 := ((h e.1).1.2.2.2.2.1 j' _ hpr).1
      (TangleStack.mem_boundary_prod_real_iff.2 (by rw [epr]; exact hq₀b))
    obtain ⟨b', rfl⟩ : ∃ b', endTime b' = t' := by
      rcases ht' with rfl | rfl
      exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
    set e' : Σ i, Fin (M i) × Bool := ⟨e.1, j', b'⟩
    have hh' : hgt e' = h₀ := by
      rw [← hheight e' r hpr.2, show a e'.1 e'.2.1 (endTime e'.2.2, r) = (q₀ (σ τ), h₀) from epr]
    have hp' : pt e' = x₀ := by
      by_contra hne
      exact hof e' hh' hne r hpr.2 (congrArg Prod.fst epr)
    obtain ⟨hjj, htt⟩ := (h e.1).1.2.2.2.1 j' e.2.1 _ (hmem b' (hlevI e')) _
      (hmem e.2.2 (hlevI e)) (Prod.ext (hp'.trans hp.symm)
        (((hheight e' _ (hlevI e')).trans hh').trans (hh.symm.trans (hheight e _ (hlevI e)).symm)))
    rw [hjj, show endTime b' = endTime e.2.2 from congrArg Prod.fst htt] at epr
    have hr1 : r ∈ Ioo (-1 : ℝ) 1 := by
      refine ⟨hpr.2.1.lt_of_ne ?_, hpr.2.2.lt_of_ne ?_⟩
      · intro e1
        exact hco e r (.inl e1.symm) (congrArg Prod.fst epr)
      · intro e1
        exact hco e r (.inr e1) (congrArg Prod.fst epr)
    refine ⟨r, ⟨hpr.2, (hmem' r hpr.2).2 (.inr (congrArg Prod.fst epr)), fun r' hr' hB' => ?_⟩,
      .inl hr1⟩
    rcases (hmem' r' hr').1 hB' with ⟨h1, h2⟩ | h1
    · exact absurd (by rw [heq_lev r' hr' h1]; exact hp) h2
    · refine congrArg Prod.snd ((h e.1).1.2.2.2.1 e.2.1 e.2.1 (endTime e.2.2, r')
        (hmem e.2.2 hr') (endTime e.2.2, r) (hmem e.2.2 hpr.2) ?_).2
      exact (Prod.ext (y := (q₀ (σ τ), h₀)) h1 ((hheight e r' hr').trans hh)).trans epr.symm
  -- the links of all smaller translations
  have hparam : ∀ τ ∈ Icc 0 τ₁, ∀ i,
      IsMarkedLinkParam (𝓡∂ 2) B (c i) fun j => R (σ τ) ∘ a i j := by
    intro τ hτ i
    rcases hτ.1.eq_or_lt with rfl | hτ0
    · simpa [hσ, hR0, comp_def] using h i
    refine ⟨isBandSystem_layerMap hΦ (hρ _) (h i).1 (hRc i _), fun j => (h i).2.1 j,
      fun j t ht => ?_, fun j => (hgood ⟨hτ0, hτ.2⟩).1.2 i j⟩
    obtain ⟨b, rfl⟩ : ∃ b, endTime b = t := by
      rcases ht with rfl | rfl
      exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
    obtain ⟨r, ⟨hr, hrB, hru⟩, -⟩ := hends τ ⟨hτ0, hτ.2⟩ ⟨i, j, b⟩
    refine ⟨(endTime b, r), ⟨hmem b hr, rfl, hrB⟩, ?_⟩
    rintro ⟨t', r'⟩ ⟨hp, rfl : t' = endTime b, hB'⟩
    exact Prod.ext rfl (hru r' hp.2 hB')
  have hset : ∀ i τ, bandSystemSet (c i) (fun j => R (σ τ) ∘ a i j) =
      R (σ τ) '' bandSystemSet (c i) (a i) := fun i τ =>
    bandSystemSet_comp_of_fix fun y hy => hRc i _ y hy
  have hout : ∀ s y, y ∉ K → R s y ∉ K := fun s y hy hyK =>
    hy ((hRinj s (hRK s _ hyK)) ▸ hyK)
  refine ⟨fun i j => R (σ τ₁) ∘ a i j, fun i => hparam τ₁ ⟨(le_of_lt hτ₁), le_rfl⟩ i,
    fun e he => ?_, fun i j hg => ?_, fun i L L' hL hL' => ?_, fun i i' => ?_, fun i => ?_,
    fun i j p hp hor => ?_, R (σ τ₁), (contMDiff_layerMap hΦ (hρ _)).continuous, hRinj _,
    fun y hy => TangleStack.mem_boundary_prod_real_iff.2
      ((isBoundaryPoint_diffeomorph _ _).2 (TangleStack.mem_boundary_prod_real_iff.1 hy)),
    fun i => hRc i _, fun i j => rfl⟩
  · obtain ⟨r, ⟨hr, hrB, -⟩, hcase⟩ := hends τ₁ ⟨hτ₁, le_rfl⟩ e
    have hre : r = endLevel B (R (σ τ₁) ∘ a e.1 e.2.1) (endTime e.2.2) :=
      eq_endLevel (hmem e.2.2 h0m).1
        ((hparam τ₁ ⟨le_of_lt hτ₁, le_rfl⟩ e.1).2.2.1 e.2.1 _ (hend _)) hr hrB
    rcases hcase with hI | ⟨rfl, hne⟩
    · exact absurd (hre ▸ hI) he
    · refine ⟨fun hI => he ?_, hne⟩
      show endLevel B (R (σ τ₁) ∘ a e.1 e.2.1) (endTime e.2.2) ∈ _
      rw [← hre]
      exact hI
  · refine isGood_layerMap (hρ _) hΦ ((h i).1.2.1 j) (hbd i j) (fun p hp hpe => ?_) hg
    obtain ⟨b, hb⟩ : ∃ b, endTime b = p.1 := by
      rcases hpe with e | e
      exacts [⟨false, e.symm⟩, ⟨true, e.symm⟩]
    have e2 : (a i j p).2 = hgt ⟨i, j, b⟩ := (h i).2.1 j p hp _ (hmem b h0m) hb.symm hpe
    rw [e2]
    exact (hloc ⟨i, j, b⟩).mono fun u hu => by rw [hu]
  · let u' : ℝ → ℝ := fun u => σ (τ₁ * Real.smoothTransition u)
    let A : ℝ → Fin (M i) → ℝ × ℝ → F × ℝ := fun u j => R (u' u) ∘ a i j
    have hu' : ContDiff ℝ ∞ u' :=
      ((contDiff_const.mul Real.smoothTransition.contDiff).mul contDiff_const)
    have hd : IsSmoothBandDeformation thickeningModel (fun _ => c i) A :=
      ⟨fun l => ((h i).1.1.1 l).comp contDiff_snd.contMDiff, fun j => by
        have hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) thickeningModel ∞ (fun z => a i j z.2)
            (univ ×ˢ bandRect) :=
          ((h i).1.2.1 j).comp (f := fun z : ℝ × ℝ × ℝ => z.2) contDiff_snd.contMDiff.contMDiffOn
            fun z hz => hz.2
        have hh : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ) ∞
            (fun z : ℝ × ℝ × ℝ => u' z.1 * χ (a i j z.2).2) (univ ×ˢ bandRect) :=
          (hu'.comp contDiff_fst).contMDiff.contMDiffOn.mul
            (hχ.contMDiff.comp_contMDiffOn (contMDiff_snd.comp_contMDiffOn hg))
        exact (hΦ.comp_contMDiffOn (hh.prodMk (contMDiff_fst.comp_contMDiffOn hg))).prodMk
          (contMDiff_snd.comp_contMDiffOn hg)⟩
    refine markedLinkClass_eq_of_family hd (fun u _ => hparam _
      ⟨mul_nonneg (le_of_lt hτ₁) (Real.smoothTransition.nonneg u),
        mul_le_of_le_one_right (le_of_lt hτ₁) (Real.smoothTransition.le_one u)⟩ i) ?_ ?_
    · rw [hL, show bandSystemSet (c i) (A 0) = R (σ _) '' bandSystemSet (c i) (a i) from
        hset i (τ₁ * Real.smoothTransition 0)]
      exact (EqOn.image_eq_self fun y _ => by simp [hσ, hR0]).symm
    · rw [hL', show A 1 = fun j => R (σ τ₁) ∘ a i j by simp [A, u']]
  · rw [hset, hset]
    have key : ∀ S : Set (F × ℝ), R (σ τ₁) '' S \ K = R (σ τ₁) '' (S \ K) := fun S => by
      ext z
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, hz⟩
        exact ⟨y, ⟨hy, fun hyK => hz ((hRK _ y hyK).symm ▸ hyK)⟩, rfl⟩
      · rintro ⟨y, ⟨hy, hyK⟩, rfl⟩
        exact ⟨⟨y, hy, rfl⟩, hout _ y hyK⟩
    rw [key, key, heq i i']
  · rw [hset]
    ext z
    refine ⟨?_, fun hz => ⟨⟨z, hz.1, hRK _ z hz.2⟩, hz.2⟩⟩
    rintro ⟨⟨y, hy, rfl⟩, hz⟩
    by_cases hyK : y ∈ K
    · rw [hRK _ y hyK]
      exact ⟨hy, hyK⟩
    · exact absurd hz (hout _ y hyK)
  · rcases hor with hK' | hK'
    · exact hRK _ _ hK'
    · have hin : a i j p ∈ K := by_contra fun hn => hout _ _ hn hK'
      exact hRK _ _ hin

/-- **Corners shifted away.**  Parametrised links with the same points outside a compact subset
`K` of the interior are moved by translations along the boundary to parametrised links with the
same classes in which no point over a marked point is a corner; good bands stay good, the links
keep having the same points outside `K`, and in `K` nothing moves.  One map of the thickened
surface, injective and keeping the wall, does all the moves. -/
theorem exists_cornerShift_map [T2Space F] [Finite ι] (o : ManifoldOrientation (𝓡∂ 2) F)
    (hB : B.Finite) (h : ∀ i, IsMarkedLinkParam (𝓡∂ 2) B (c i) (a i)) {K : Set (F × ℝ)}
    (hK : IsCompact K) (hKi : ∀ x ∈ K, (𝓡∂ 2).IsInteriorPoint x.1)
    (heq : ∀ i i', bandSystemSet (c i) (a i) \ K = bandSystemSet (c i') (a i') \ K) :
    ∃ a' : ∀ i, Fin (M i) → ℝ × ℝ → F × ℝ,
      (∀ i, IsMarkedLinkParam (𝓡∂ 2) B (c i) (a' i)) ∧
      (∀ i j b, endLevel B (a' i j) (endTime b) ∈ Ioo (-1 : ℝ) 1) ∧
      (∀ i j, IsGood (a i j) → IsGood (a' i j)) ∧
      (∀ i (L L' : MarkedLink (𝓡∂ 2) B), L.1 = bandSystemSet (c i) (a i) →
        L'.1 = bandSystemSet (c i) (a' i) → MarkedLinkClass.mk L = MarkedLinkClass.mk L') ∧
      (∀ i i', bandSystemSet (c i) (a' i) \ K = bandSystemSet (c i') (a' i') \ K) ∧
      (∀ i, bandSystemSet (c i) (a' i) ∩ K = bandSystemSet (c i) (a i) ∩ K) ∧
      (∀ i j, ∀ p ∈ bandRect, a i j p ∈ K ∨ a' i j p ∈ K → a' i j p = a i j p) ∧
      ∃ R : F × ℝ → F × ℝ, Continuous R ∧ Injective R ∧
        (∀ y ∈ thickeningModel.boundary (F × ℝ), R y ∈ thickeningModel.boundary (F × ℝ)) ∧
        (∀ i, ∀ y ∈ bandSet (c i), R y = y) ∧ ∀ i j, a' i j = R ∘ a i j := by
  induction hk : (cornerEnds B a).ncard using Nat.strong_induction_on generalizing a with
  | _ k ih =>
  rcases (cornerEnds B a).eq_empty_or_nonempty with he | ⟨e₀, he₀⟩
  · exact ⟨a, h, fun i j b => by_contra fun hn => (he ▸ (show (⟨i, j, b⟩ : Σ i, Fin (M i) × Bool)
      ∈ cornerEnds B a from hn) : (⟨i, j, b⟩ : Σ i, Fin (M i) × Bool) ∈ (∅ : Set _)),
      fun _ _ => id, fun i L L' hL hL' => by rw [Subtype.ext (hL.trans hL'.symm)], heq,
      fun _ => rfl, fun _ _ _ _ _ => rfl, id, continuous_id, injective_id, fun _ hy => hy,
      fun _ _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨a₁, h₁, hless, hg₁, hc₁, heq₁, hK₁, hfix₁, R₁, hR₁, hR₁i, hR₁b, hR₁c, hR₁a⟩ :=
    exists_cornerStep o hB h hK hKi heq he₀
  obtain ⟨a', h', hI, hg', hc', heq', hK', hfix', R, hR, hRi, hRb, hRc, hRa⟩ := ih _
    (hk ▸ ncard_lt_ncard ((ssubset_iff_of_subset fun e he => (hless he).1).2
      ⟨e₀, he₀, fun he => (hless he).2 rfl⟩) (toFinite _)) h₁ heq₁ rfl
  refine ⟨a', h', hI, fun i j hg => hg' i j (hg₁ i j hg), fun i L L' hL hL' => ?_, heq',
    fun i => (hK' i).trans (hK₁ i), fun i j p hp hor => ?_, R ∘ R₁, hR.comp hR₁, hRi.comp hR₁i,
    fun y hy => hRb _ (hR₁b y hy), fun i y hy => (congrArg R (hR₁c i y hy)).trans (hRc i y hy),
    fun i j => by rw [hRa, hR₁a]; rfl⟩
  · exact (hc₁ i L ⟨_, _, _, _, _, h₁ i, rfl⟩ hL rfl).trans (hc' i _ L' rfl hL')
  · rcases hor with hm | hm
    · have e := hfix₁ i j p hp (.inl hm)
      rw [hfix' i j p hp (.inl (e.symm ▸ hm)), e]
    · have e := hfix' i j p hp (.inr hm)
      rw [e, hfix₁ i j p hp (.inr (e ▸ hm))]

/-- **Corners shifted away.**  Parametrised links with the same points outside a compact subset
`K` of the interior are moved by translations along the boundary to parametrised links with the
same classes in which no point over a marked point is a corner; good bands stay good, the links
keep having the same points outside `K`, and in `K` nothing moves. -/
theorem exists_cornerShift [T2Space F] [Finite ι] (o : ManifoldOrientation (𝓡∂ 2) F)
    (hB : B.Finite) (h : ∀ i, IsMarkedLinkParam (𝓡∂ 2) B (c i) (a i)) {K : Set (F × ℝ)}
    (hK : IsCompact K) (hKi : ∀ x ∈ K, (𝓡∂ 2).IsInteriorPoint x.1)
    (heq : ∀ i i', bandSystemSet (c i) (a i) \ K = bandSystemSet (c i') (a i') \ K) :
    ∃ a' : ∀ i, Fin (M i) → ℝ × ℝ → F × ℝ,
      (∀ i, IsMarkedLinkParam (𝓡∂ 2) B (c i) (a' i)) ∧
      (∀ i j b, endLevel B (a' i j) (endTime b) ∈ Ioo (-1 : ℝ) 1) ∧
      (∀ i j, IsGood (a i j) → IsGood (a' i j)) ∧
      (∀ i (L L' : MarkedLink (𝓡∂ 2) B), L.1 = bandSystemSet (c i) (a i) →
        L'.1 = bandSystemSet (c i) (a' i) → MarkedLinkClass.mk L = MarkedLinkClass.mk L') ∧
      (∀ i i', bandSystemSet (c i) (a' i) \ K = bandSystemSet (c i') (a' i') \ K) ∧
      (∀ i, bandSystemSet (c i) (a' i) ∩ K = bandSystemSet (c i) (a i) ∩ K) ∧
      ∀ i j, ∀ p ∈ bandRect, a i j p ∈ K ∨ a' i j p ∈ K → a' i j p = a i j p := by
  obtain ⟨a', h', hI, hg, hc, heq', hK', hfix, -⟩ := exists_cornerShift_map o hB h hK hKi heq
  exact ⟨a', h', hI, hg, hc, heq', hK', hfix⟩

end Skein.MarkedBridge
