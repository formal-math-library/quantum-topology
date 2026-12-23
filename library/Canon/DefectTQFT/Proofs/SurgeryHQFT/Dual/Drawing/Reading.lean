/-
Ribbons and coupons in a bordism read in space.
-/
import Canon.Bridge.Proofs.Bordism.Gluing
import Canon.DefectTQFT.Proofs.GraphDrawing.Picture
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.BordismRibbons
import Canon.Lemmas.Manifold.Orientation.SupportedDiffeomorph
import Canon.Lemmas.RibbonGraph.SpaceChart
import Canon.Lemmas.RibbonGraph.Surface.Confine

/-!
# Ribbons and coupons in a bordism read in space

The arcs and squares of ribbons in a bordism meet the boundary in the marked points only, along
lines of the collars, so a neighbourhood of them is embedded in space with the squares upright,
the inner points in the open cube and the collars near the marks going to products with the two
faces of the cube.

## Main definitions

* `DefectTQFT.BordismRibbons.points`: the points of the cores and coupons.
* `DefectTQFT.BordismRibbons.Reading`: such an embedding.

## Main results

* `DefectTQFT.BordismRibbons.exists_reading`
-/

open Set Function Filter Metric CategoryTheory MonoidalCategory BordismB DGGPR RibbonGraphB
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.BordismRibbons

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface} (T : BordismRibbons S S' W)

/-- The points of the cores and of the coupons. -/
def points : Set W.carrier :=
  (⋃ r, T.strand r '' Icc (0 : ℝ) 1) ∪ ⋃ c, T.plaque c '' unitSquare

theorem strand_mem_points (r : Fin T.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    T.strand r s ∈ T.points :=
  Or.inl (mem_iUnion.2 ⟨r, s, hs, rfl⟩)

theorem plaque_mem_points (c : Fin T.graph.coupons) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    T.plaque c q ∈ T.points :=
  Or.inr (mem_iUnion.2 ⟨c, q, hq, rfl⟩)

omit T in
theorem level_mem (e : Bool) : level e ∈ Icc (0 : ℝ) 1 := by
  cases e <;> simp [level]

omit T in
theorem level_injective : Function.Injective level := fun e e' h => by
  cases e <;> cases e' <;> simp_all [level]

/-- A free base is no point of a coupon. -/
theorem plaque_ne_free {b : Fin T.graph.ribbons × Bool} (hb : T.graph.IsFree b)
    (c : Fin T.graph.coupons) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    T.plaque c q ≠ T.strand b.1 (level b.2) := fun h => by
  obtain ⟨e, top, hmem, hs, -⟩ := T.strand_plaque b.1 c _ (level_mem b.2) q hq h.symm
  exact hb.2 c top ((show (b.1, e) = b from Prod.ext rfl (level_injective hs).symm) ▸ hmem)

/-- A marked point of the incoming end has a free base on it, run along the line of the collar. -/
theorem exists_end_bottom {p : MarkedPoint C S.surface} (hp : p ∈ S.marks) :
    ∃ b, T.graph.IsFree b ∧ p.colour = T.colouring.ribbon b.1 ∧
      p.positive = T.graph.upward b false ∧ T.strand b.1 (level b.2) = W.inEnd p.pt ∧
      ∃ δ > 0, ∃ k > 0, ∀ s ∈ Icc (0 : ℝ) 1, |s - level b.2| < δ →
        (⟨T.strand b.1 s, T.framing b.1 s⟩ : TangentBundle (𝓡∂ (2 + 1)) W.carrier) =
          tangentMap (𝓡 2) (𝓡∂ (2 + 1))
            (fun y => W.inCollar (Manifold.halfLineMk (k * |s - level b.2|), y))
            ⟨p.pt, p.vec⟩ := by
  obtain ⟨b, hb, hst⟩ := T.marks_bottom p hp
  obtain ⟨_ | _, p', hp', hc, hpos, hst', hline⟩ := T.free_end b hb
  · obtain rfl : p' = p := S.injOn_pt hp' hp
      (congrArg Prod.snd (W.injective_inCollar (hst'.symm.trans hst)))
    exact ⟨b, hb, hc, hpos, hst, hline⟩
  · exact absurd ⟨_, hst'.symm.trans hst⟩
      (disjoint_left.1 W.disjoint_range ⟨_, rfl⟩)

/-- A marked point of the outgoing end has a free base on it, run along the line of the collar. -/
theorem exists_end_top {p : MarkedPoint C S'.surface} (hp : p ∈ S'.marks) :
    ∃ b, T.graph.IsFree b ∧ p.colour = T.colouring.ribbon b.1 ∧
      p.positive = T.graph.upward b true ∧ T.strand b.1 (level b.2) = W.outEnd p.pt ∧
      ∃ δ > 0, ∃ k > 0, ∀ s ∈ Icc (0 : ℝ) 1, |s - level b.2| < δ →
        (⟨T.strand b.1 s, T.framing b.1 s⟩ : TangentBundle (𝓡∂ (2 + 1)) W.carrier) =
          tangentMap (𝓡 2) (𝓡∂ (2 + 1))
            (fun y => W.outCollar (Manifold.halfLineMk (k * |s - level b.2|), y))
            ⟨p.pt, p.vec⟩ := by
  obtain ⟨b, hb, hst⟩ := T.marks_top p hp
  obtain ⟨_ | _, p', hp', hc, hpos, hst', hline⟩ := T.free_end b hb
  · exact absurd ⟨_, hst.symm.trans hst'⟩
      (disjoint_left.1 W.disjoint_range ⟨_, rfl⟩)
  · obtain rfl : p' = p := S'.injOn_pt hp' hp
      (congrArg Prod.snd (W.injective_outCollar (hst'.symm.trans hst)))
    exact ⟨b, hb, hc, hpos, hst, hline⟩

/-- Near a free base that runs along the line over `y` of a collar, the points are on that
line. -/
theorem eventually_line {Z : ClosedOrientedManifold 2}
    {c : EuclideanHalfSpace 1 × Z.carrier → W.carrier} (hc : Continuous c)
    (hci : Function.Injective c)
    {b : Fin T.graph.ribbons × Bool} (hb : T.graph.IsFree b) {y : Z.carrier}
    (hy : T.strand b.1 (level b.2) = c (Manifold.halfLineMk 0, y)) {δ : ℝ} (hδ : 0 < δ)
    (hline : ∀ s ∈ Icc (0 : ℝ) 1, |s - level b.2| < δ → ∃ z, T.strand b.1 s = c (z, y)) :
    ∀ᶠ q in 𝓝 (Manifold.halfLineMk 0, y), c q ∈ T.points → q.2 = y := by
  let J : Fin T.graph.ribbons → Set ℝ := fun r =>
    {s ∈ Icc (0 : ℝ) 1 | r = b.1 → δ ≤ |s - level b.2|}
  let K : Set W.carrier := (⋃ r, T.strand r '' J r) ∪ ⋃ c, T.plaque c '' unitSquare
  have hJ : ∀ r, IsCompact (J r) := fun r => by
    by_cases hr : r = b.1
    · have : J r = Icc (0 : ℝ) 1 ∩ {s | δ ≤ |s - level b.2|} := by
        ext s
        simp [J, hr]
      rw [this]
      exact isCompact_Icc.inter_right (isClosed_le continuous_const (by fun_prop))
    · have : J r = Icc (0 : ℝ) 1 := by
        ext s
        simp [J, hr]
      rw [this]
      exact isCompact_Icc
  have hK : IsCompact K :=
    (isCompact_iUnion fun r => (hJ r).image_of_continuousOn
      ((T.strand_contMDiffOn r).continuousOn.mono fun _ h => h.1)).union
    (isCompact_iUnion fun i => (isCompact_Icc.prod isCompact_Icc :
      IsCompact unitSquare).image_of_continuousOn fun q hq => by
        obtain ⟨O, hO, hsq, hsm⟩ := T.plaque_contMDiffOn i
        exact ((hsm.contMDiffAt (hO.mem_nhds (hsq hq))).continuousAt).continuousWithinAt)
  have hnot : c (Manifold.halfLineMk 0, y) ∉ K := by
    rw [← hy]
    rintro (h | h)
    · obtain ⟨r, s, hs, h⟩ := mem_iUnion.1 h
      obtain ⟨rfl, rfl⟩ := T.strand_injective r b.1 s hs.1 _ (level_mem b.2) h
      have := hs.2 rfl
      rw [sub_self, abs_zero] at this
      linarith
    · obtain ⟨i, q, hq, h⟩ := mem_iUnion.1 h
      exact T.plaque_ne_free hb i hq h
  filter_upwards [hc.continuousAt.eventually_mem (hK.isClosed.isOpen_compl.mem_nhds hnot)]
    with q hq hqT
  rcases hqT with h | h
  · obtain ⟨r, s, hs, h⟩ := mem_iUnion.1 h
    by_cases hr : r = b.1 → δ ≤ |s - level b.2|
    · exact absurd (show c q ∈ K from Or.inl (mem_iUnion.2 ⟨r, s, ⟨hs, hr⟩, h⟩)) hq
    · obtain ⟨rfl, hs'⟩ := Classical.not_imp.1 hr
      obtain ⟨z, hz⟩ := hline s hs (not_le.1 hs')
      exact congrArg Prod.snd (hci (h.symm.trans hz))
  · exact absurd (show c q ∈ K from Or.inr h) hq

/-- An orientation-preserving embedding of a neighbourhood of the ribbons and coupons into space:
the coupons upright, the inner points in the open cube, and the collars near the marks products
with the two faces. -/
structure Reading where
  /-- The embedding, which matters on `dom` only. -/
  map : W.carrier → ℝ × ℝ × ℝ
  /-- The open set on which it is an embedding. -/
  dom : Set W.carrier
  isOpen_dom : IsOpen dom
  points_subset : T.points ⊆ dom
  contMDiffOn : ContMDiffOn (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ map dom
  injOn : InjOn map dom
  bijective : ∀ x ∈ dom, Bijective (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) map x)
  preserves : ∀ x ∈ dom, x ∈ (𝓡∂ (2 + 1)).interior W.carrier → W.orientation.PreservesAt
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) map x
  upward : ∀ c, ∀ q ∈ unitSquare, 0 < (fderiv ℝ (map ∘ T.plaque c) q ((0 : ℝ), (1 : ℝ))).2.2
  mem_openCube : ∀ x ∈ T.points, x ∈ (𝓡∂ (2 + 1)).interior W.carrier → map x ∈ openCube
  /-- The positions of the incoming marks on the bottom face. -/
  bottom : S.marks → ℝ × ℝ
  /-- The positions of the outgoing marks on the top face. -/
  top : S'.marks → ℝ × ℝ
  bottom_injective : Function.Injective bottom
  top_injective : Function.Injective top
  bottom_mem : ∀ p, bottom p ∈ openSquare
  top_mem : ∀ p, top p ∈ openSquare
  /-- The factor from collar heights to heights in the cube. -/
  scale : ℝ
  scale_pos : 0 < scale
  /-- The height up to which the products hold. -/
  width : ℝ
  width_pos : 0 < width
  scale_width : scale * width < 1
  /-- The coordinates of the incoming surface near the marks. -/
  bottomMap : S.marks → ℝ × ℝ → S.surface.carrier
  /-- Where they are defined. -/
  bottomSet : S.marks → Set (ℝ × ℝ)
  /-- The coordinates of the outgoing surface near the marks. -/
  topMap : S'.marks → ℝ × ℝ → S'.surface.carrier
  /-- Where they are defined. -/
  topSet : S'.marks → Set (ℝ × ℝ)
  bottomMap_spec : ∀ p, IsOpen (bottomSet p) ∧ bottom p ∈ bottomSet p ∧
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (bottomMap p) (bottomSet p) ∧
    bottomMap p (bottom p) = p.1.pt ∧
    Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (bottomMap p) (bottom p))
  bottom_product : ∀ p, ∀ q ∈ bottomSet p, ∀ u ∈ Ico (0 : ℝ) width,
    W.inCollar (Manifold.halfLineMk u, bottomMap p q) ∈ dom ∧
      map (W.inCollar (Manifold.halfLineMk u, bottomMap p q)) = (q.1, q.2, scale * u)
  topMap_spec : ∀ p, IsOpen (topSet p) ∧ top p ∈ topSet p ∧
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (topMap p) (topSet p) ∧
    topMap p (top p) = p.1.pt ∧
    Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (topMap p) (top p))
  top_product : ∀ p, ∀ q ∈ topSet p, ∀ u ∈ Ico (0 : ℝ) width,
    W.outCollar (Manifold.halfLineMk u, topMap p q) ∈ dom ∧
      map (W.outCollar (Manifold.halfLineMk u, topMap p q)) = (q.1, q.2, 1 - scale * u)

/-- A coupon has a globally defined smooth map agreeing with it near the unit square. -/
theorem exists_global_plaque (c : Fin T.graph.coupons) :
    ∃ g : ℝ × ℝ → W.carrier, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ g ∧
      ∀ q ∈ unitSquare, g =ᶠ[𝓝 q] T.plaque c := by
  obtain ⟨O, hO, hsq, hsm⟩ := T.plaque_contMDiffOn c
  obtain ⟨δ, hδ, hδO⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)).exists_thickening_subset_open hO hsq
  obtain ⟨ρ, hρ, hρm, hρe⟩ := exists_smooth_retraction hδ
  have hin : ∀ q : ℝ × ℝ, (ρ q.1, ρ q.2) ∈ O := fun q => by
    refine hδO (mem_thickening_iff.2
      ⟨(max 0 (min 1 (ρ q.1)), max 0 (min 1 (ρ q.2))),
        ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩,
          le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, ?_⟩)
    have h : ∀ s, dist (ρ s) (max 0 (min 1 (ρ s))) < δ := fun s => by
      obtain ⟨h1, h2⟩ := hρm s
      rw [Real.dist_eq, abs_lt]
      rcases le_total (ρ s) 0 with h0 | h0
      · rw [max_eq_left ((min_le_right _ _).trans h0)]
        constructor <;> linarith
      · rcases le_total (ρ s) 1 with h3 | h3
        · rw [min_eq_right h3, max_eq_right h0]
          constructor <;> linarith
        · rw [min_eq_left h3, max_eq_right zero_le_one]
          constructor <;> linarith
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨h _, h _⟩
  refine ⟨fun q => T.plaque c (ρ q.1, ρ q.2), hsm.comp_contMDiff
    ((hρ.comp contDiff_fst).prodMk (hρ.comp contDiff_snd)).contMDiff hin, fun q hq => ?_⟩
  filter_upwards [continuous_fst.continuousAt.eventually (hρe q.1 hq.1),
    continuous_snd.continuousAt.eventually (hρe q.2 hq.2)] with w h1 h2
  show T.plaque c (ρ w.1, ρ w.2) = T.plaque c w
  rw [h1, h2, id, id]

/-- **The ribbons and coupons have a reading in space.** -/
theorem exists_reading : Nonempty T.Reading := by
  classical
  choose g hg hge using T.exists_global_plaque
  let Φ := W.toOtherDiffeomorph
  have hdΦ : ∀ x, Bijective (mfderiv (𝓡∂ (2 + 1)) (Canon.collarModel 2) Φ x) := fun x =>
    (Φ.mfderivToContinuousLinearEquiv (by simp) x).bijective
  have hsquare : Icc (0 : ℝ × ℝ) 1 = unitSquare := RibbonSkein.OtherBridge.unitSquare_eq.symm
  have : Finite S.marks := S.finite_marks.to_subtype
  have : Finite S'.marks := S'.finite_marks.to_subtype
  have hgq : ∀ c, ∀ q ∈ unitSquare, g c q = T.plaque c q := fun c q hq => (hge c q hq).eq_of_nhds
  have hA : Φ '' T.points = (⋃ r, (Φ ∘ T.strand r) '' Icc (0 : ℝ) 1) ∪
      ⋃ c, (Φ ∘ g c) '' Icc (0 : ℝ × ℝ) 1 := by
    rw [points, image_union, image_iUnion, image_iUnion, hsquare]
    refine congrArg₂ _ (iUnion_congr fun r => (image_comp _ _ _).symm) (iUnion_congr fun c => ?_)
    rw [← image_comp]
    exact image_congr fun q hq => congrArg Φ (hgq c q hq).symm
  have h0 : ((0 : EuclideanHalfSpace 1)) = Manifold.halfLineMk 0 := halfLineMk_zero.symm
  have hendI : ∀ p : S.marks, W.toOther.inCollar (p.1.pt, 0) = Φ (W.inEnd p.1.pt) := fun p => by
    rw [h0]
    rfl
  have hendO : ∀ p : S'.marks, W.toOther.outCollar (p.1.pt, 0) = Φ (W.outEnd p.1.pt) := fun p => by
    rw [h0]
    rfl
  obtain ⟨P⟩ := GraphDrawing.exists_piecesPicture (B := W.toOther) (A := Φ '' T.points)
    (γ₀ := fun r => Φ ∘ T.strand r) (sq := fun c => Φ ∘ g c)
    (pI := fun p : S.marks => p.1.pt) (pO := fun p : S'.marks => p.1.pt) hA
    (fun r => Φ.contMDiff.comp_contMDiffOn (T.strand_contMDiffOn r))
    (fun c => Φ.contMDiff.comp (hg c))
    (fun c q hq => by
      show Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (Canon.collarModel 2) (Φ ∘ g c) q)
      rw [mfderiv_comp q (Φ.mdifferentiable (by simp) _) ((hg c).mdifferentiableAt (by simp)),
        (hge c q (hsquare ▸ hq)).mfderiv_eq]
      exact (hdΦ _).injective.comp (T.plaque_immersion c q (hsquare ▸ hq)))
    (by
      rintro ⟨c, q⟩ hq ⟨c', q'⟩ hq' h
      have hq1 : q ∈ unitSquare := hsquare ▸ hq
      have hq2 : q' ∈ unitSquare := hsquare ▸ hq'
      have h' := Φ.injective h
      rw [hgq c q hq1, hgq c' q' hq2] at h'
      obtain ⟨rfl, rfl⟩ := T.plaque_injective c c' q hq1 q' hq2 h'
      rfl)
    (fun p p' h => Subtype.ext (S.injOn_pt p.2 p'.2 h))
    (fun p p' h => Subtype.ext (S'.injOn_pt p.2 p'.2 h))
    (fun p => by
      obtain ⟨b, -, -, -, hst, -⟩ := T.exists_end_bottom p.2
      rw [hendI, ← hst]
      exact mem_image_of_mem _ (T.strand_mem_points _ (level_mem _)))
    (fun p => by
      obtain ⟨b, -, -, -, hst, -⟩ := T.exists_end_top p.2
      rw [hendO, ← hst]
      exact mem_image_of_mem _ (T.strand_mem_points _ (level_mem _)))
    (fun p c q hq h => by
      obtain ⟨b, hb, -, -, hst, -⟩ := T.exists_end_bottom p.2
      rw [hendI, ← hst] at h
      have hq' : q ∈ unitSquare := hsquare ▸ hq
      exact T.plaque_ne_free hb c hq' ((hgq c q hq').symm.trans (Φ.injective h)))
    (fun p c q hq h => by
      obtain ⟨b, hb, -, -, hst, -⟩ := T.exists_end_top p.2
      rw [hendO, ← hst] at h
      have hq' : q ∈ unitSquare := hsquare ▸ hq
      exact T.plaque_ne_free hb c hq' ((hgq c q hq').symm.trans (Φ.injective h)))
    (fun p => by
      obtain ⟨b, hb, -, -, hst, δ, hδ, k, -, hline⟩ := T.exists_end_bottom p.2
      have h := T.eventually_line (c := W.inCollar)
        W.isLocalDiffeomorph_inCollar.contMDiff.continuous W.injective_inCollar hb hst hδ
        fun s hs hs' => ⟨_, congrArg (fun z => z.proj) (hline s hs hs')⟩
      have hsw : Tendsto (Prod.swap : S.surface.carrier × EuclideanHalfSpace 1 → _)
          (𝓝 (p.1.pt, 0)) (𝓝 (Manifold.halfLineMk 0, p.1.pt)) := by
        rw [← h0]
        exact continuous_swap.tendsto _
      filter_upwards [hsw.eventually h] with q hq
      rintro ⟨x, hx, he⟩
      have hx' : x = W.inCollar q.swap := Φ.injective he
      exact hq (hx' ▸ hx))
    (fun p => by
      obtain ⟨b, hb, -, -, hst, δ, hδ, k, -, hline⟩ := T.exists_end_top p.2
      have h := T.eventually_line (c := W.outCollar)
        W.isLocalDiffeomorph_outCollar.contMDiff.continuous W.injective_outCollar hb hst hδ
        fun s hs hs' => ⟨_, congrArg (fun z => z.proj) (hline s hs hs')⟩
      have hsw : Tendsto (Prod.swap : S'.surface.carrier × EuclideanHalfSpace 1 → _)
          (𝓝 (p.1.pt, 0)) (𝓝 (Manifold.halfLineMk 0, p.1.pt)) := by
        rw [← h0]
        exact continuous_swap.tendsto _
      filter_upwards [hsw.eventually h] with q hq
      rintro ⟨x, hx, he⟩
      have hx' : x = W.outCollar q.swap := Φ.injective he
      exact hq (hx' ▸ hx))
  choose gI UI dI hUI hmI hdI hdI1 hptI hgdI hbI hgI _hinjI hprI using P.bottom_product
  choose gO UO dO hUO hmO hdO hdO1 hptO hgdO hbO hgO _hinjO hprO using P.top_product
  obtain ⟨w, hw, hwI, hwO, hw1⟩ : ∃ w : ℝ, 0 < w ∧ (∀ j, w ≤ dI j) ∧ (∀ j, w ≤ dO j) ∧
      P.scale * w < 1 := by
    have h := ((eventually_all.2 fun j => Ioc_mem_nhdsGT (hdI j)).and
      (eventually_all.2 fun j => Ioc_mem_nhdsGT (hdO j))).and
        (Ioo_mem_nhdsGT (inv_pos.2 P.scale_pos))
    obtain ⟨w, ⟨h1, h2⟩, h3⟩ := Filter.Eventually.exists h
    refine ⟨w, h3.1, fun j => (h1 j).2, fun j => (h2 j).2, ?_⟩
    have := mul_lt_mul_of_pos_left h3.2 P.scale_pos
    rwa [mul_inv_cancel₀ P.scale_pos.ne'] at this
  have hint : ∀ x : W.carrier, x ∈ (𝓡∂ (2 + 1)).interior W.carrier →
      (Canon.collarModel 2).IsInteriorPoint (Φ x) := fun x hx =>
    (Φ.image_interior (by simp)).le (mem_image_of_mem Φ hx)
  have hd1 : ∀ x ∈ Φ ⁻¹' P.dom, MDifferentiableAt (Canon.collarModel 2) (𝓡 3) P.map (Φ x) :=
    fun x hx => (P.contMDiffOn.contMDiffAt (P.isOpen_dom.mem_nhds hx)).mdifferentiableAt (by simp)
  have hd2 : ∀ x ∈ Φ ⁻¹' P.dom,
      MDifferentiableAt (Canon.collarModel 2) 𝓘(ℝ, ℝ × ℝ × ℝ) (Knot.coords3 ∘ P.map) (Φ x) :=
    fun x hx => Knot.coords3.differentiableAt.mdifferentiableAt.comp _ (hd1 x hx)
  refine ⟨{
    map := Knot.coords3 ∘ P.map ∘ Φ
    dom := Φ ⁻¹' P.dom
    isOpen_dom := P.isOpen_dom.preimage Φ.continuous
    points_subset := fun x hx => P.image_subset (mem_image_of_mem _ hx)
    contMDiffOn := Knot.coords3.contMDiff.comp_contMDiffOn
      (P.contMDiffOn.comp Φ.contMDiff.contMDiffOn fun _ h => h)
    injOn := fun x hx y hy h => Φ.injective (P.injOn hx hy (Knot.coords3_injective h))
    bijective := fun x hx => ?_
    preserves := fun x hx hxi => ?_
    upward := fun c q hq => ?_
    mem_openCube := fun x hx hxi => P.mem_openCube _ (mem_image_of_mem _ hx) (hint x hxi)
    bottom := P.bottom
    top := P.top
    bottom_injective := P.bottom_injective
    top_injective := P.top_injective
    bottom_mem := P.bottom_mem
    top_mem := P.top_mem
    scale := P.scale
    scale_pos := P.scale_pos
    width := w
    width_pos := hw
    scale_width := hw1
    bottomMap := gI
    bottomSet := UI
    topMap := gO
    topSet := UO
    bottomMap_spec := fun j => ⟨hUI j, hmI j, hgI j, hptI j, hbI j⟩
    bottom_product := fun j q hq u hu => by
      rw [halfLineMk_eq]
      exact hprI j q hq u ⟨hu.1, hu.2.trans_le (hwI j)⟩
    topMap_spec := fun j => ⟨hUO j, hmO j, hgO j, hptO j, hbO j⟩
    top_product := fun j q hq u hu => by
      rw [halfLineMk_eq]
      exact hprO j q hq u ⟨hu.1, hu.2.trans_le (hwO j)⟩ }⟩
  · rw [show Knot.coords3 ∘ P.map ∘ Φ = (Knot.coords3 ∘ P.map) ∘ Φ from rfl,
      mfderiv_comp x (hd2 x hx) (Φ.mdifferentiable (by simp) x),
      mfderiv_comp (Φ x) Knot.coords3.differentiableAt.mdifferentiableAt (hd1 x hx),
      mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    have hc : Bijective Knot.coords3 :=
      ⟨Knot.coords3_injective, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := Knot.coords3.toLinearMap) (by simp)).1 Knot.coords3_injective⟩
    exact (hc.comp (P.bijective _ hx)).comp (hdΦ x)
  · have h1 : (Manifold.Orientation.ofOther W.toOther.orientation).PreservesAt
        (Manifold.Orientation.euclidean 3) P.map (Φ x) := by
      rw [Manifold.Orientation.preservesAt_iff_other]
      have h := P.preserves _ hx (hint x hxi)
      rwa [← Manifold.Orientation.toOther_euclidean] at h
    have h2 : (Manifold.Orientation.euclidean 3).PreservesAt
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation)
        Knot.coords3 (P.map (Φ x)) := by
      have h := Manifold.Orientation.PreservesAt.of_comp_right (j := ⇑_root_.Skein.ofCoords3)
        (w := Knot.coords3 (P.map (Φ x))) (preserves_ofCoords3 _)
        (Manifold.Orientation.preservesAt_of_eventuallyEq_id
          (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation)
          (f := ⇑Knot.coords3 ∘ ⇑_root_.Skein.ofCoords3)
          (Eventually.of_forall fun q => _root_.Skein.coords3_ofCoords3 q))
        Knot.coords3.differentiableAt.mdifferentiableAt
        _root_.Skein.ofCoords3.differentiableAt.mdifferentiableAt
      rwa [_root_.Skein.ofCoords3_coords3] at h
    have h12 := h2.comp h1 Knot.coords3.differentiableAt.mdifferentiableAt (hd1 x hx)
    rw [Manifold.Orientation.ofOther_toOther] at h12
    exact h12.comp (Manifold.ModelChange.preserves_equiv (contMDiffOn_collarHomeomorph_symm 1)
      (contMDiffOn_collarHomeomorph_symm_symm 1) W.orientation x) (hd2 x hx)
      (Φ.mdifferentiable (by simp) x)
  · have hup := P.upward c q (hsquare.symm ▸ hq)
    have heq : Knot.coords3 ∘ P.map ∘ Φ ∘ T.plaque c =ᶠ[𝓝 q]
        Knot.coords3 ∘ (P.map ∘ (Φ ∘ g c)) :=
      (hge c q hq).symm.fun_comp (Knot.coords3 ∘ P.map ∘ Φ)
    have hdiff : DifferentiableAt ℝ (P.map ∘ (Φ ∘ g c)) q := by
      refine mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.comp q ?_
        ((Φ.mdifferentiable (by simp) _).comp q ((hg c).mdifferentiableAt (by simp))))
      exact hd1 _ (P.image_subset (mem_image_of_mem _
        ((hgq c q hq).symm ▸ T.plaque_mem_points c hq)))
    show 0 < (fderiv ℝ (Knot.coords3 ∘ P.map ∘ Φ ∘ T.plaque c) q ((0 : ℝ), (1 : ℝ))).2.2
    rw [heq.fderiv_eq, fderiv_comp q Knot.coords3.differentiableAt hdiff,
      ContinuousLinearMap.fderiv]
    exact hup

end DefectTQFT.BordismRibbons

end
