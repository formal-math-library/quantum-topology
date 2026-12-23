/-
Flat discs from tower models in the manifold and an extension step.
-/
import Canon.Lemmas.DiscEmbedding.BoundaryCollar.SkyscraperDiscs
import Canon.Lemmas.DiscEmbedding.Endgame.TowerTree

/-!
# Flat discs from tower models

Let discs in a 4-manifold be collared. Let for each disc an extension step be given, and let the
model of a good first block with the rooms of its children lie in the interior, disjointly for
different discs, attached to the inner edge of the collar and meeting the collars only there. Then
there are disjoint flat discs which over the circles are squeezed thickenings: the skyscraper tree
of the step has its lower branch in the model, and half of the collar takes the annulus outside
half the disc.

## Main results

* `DiscEmbedding.exists_flatDiscs_of_towerModels`: models and a step give flat discs.
-/

open Set Metric Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

open BingWhitehead (SolidTorus torusInterior)

attribute [local instance] PlacedFamily.finite ChartedPattern.finite BingWhitehead.Tower.finite
  LevelTori.finite

/-- The plane. -/
private abbrev P₂ : Type := EuclideanSpace ℝ (Fin 2)

/-- The closed disc. -/
private abbrev D₂ : Set P₂ := closedBall 0 1

/-- The circle. -/
private abbrev S₁ : Set P₂ := sphere 0 1

variable {ι : Type*} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M] {f : ι → P₂ → M} {F : ι → P₂ × P₂ → M} {δ : ℝ}

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) ∞ M] in
/-- Narrower collars are collars. -/
theorem IsCollared.mono (h : IsCollared F δ) {δ' : ℝ} (hpos : 0 < δ') (hle : δ' ≤ δ) :
    IsCollared F δ' :=
  ⟨hpos, hle.trans_lt h.lt_one, fun i j _ hp q hq hq' => h.eq_of_apply_eq i j _
    ⟨by linarith [hp.1], hp.2.1, hp.2.2.trans hle⟩ q hq (hq'.trans hle)⟩

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) ∞ M] in
/-- Narrower half collars lie in wider ones. -/
theorem collarUnion_mono {δ' : ℝ} (hle : δ' ≤ δ) : collarUnion F δ' ⊆ collarUnion F δ :=
  iUnion_mono fun _ => image_mono fun _ hp =>
    ⟨by linarith [hp.1], hp.2.1, hp.2.2.trans (by linarith)⟩

/-- The annulus outside half the disc in the coordinates of a thickening: radius `1 / 2` to
`1 - δ / 2`, radius `1` to `1 - δ / 4`, the fibres scaled from `δ / 2` to `δ / 4`. -/
def annulusCoord (δ : ℝ) (x : ℂ × ℂ) : P₂ × P₂ :=
  (((1 - δ / 2 + (2 * ‖x.1‖ - 1) * (δ / 4)) / ‖x.1‖) • toPlane x.1,
    (δ / 2 - (2 * ‖x.1‖ - 1) * (δ / 4)) • toPlane x.2)

/-- The annulus outside half the disc. -/
def halfAnnulus : Set (ℂ × ℂ) := {z | 1 / 2 ≤ ‖z.1‖ ∧ ‖z.1‖ ≤ 1 ∧ ‖z.2‖ ≤ 5 / 12}

theorem isCompact_halfAnnulus : IsCompact halfAnnulus :=
  ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) (5 / 12))).of_isClosed_subset
    ((isClosed_le continuous_const continuous_fst.norm).inter
      ((isClosed_le continuous_fst.norm continuous_const).inter
        (isClosed_le continuous_snd.norm continuous_const)))
    fun _ hz => ⟨mem_closedBall_zero_iff.2 hz.2.1, mem_closedBall_zero_iff.2 hz.2.2⟩

theorem norm_annulusCoord_fst (hδ : 0 < δ) (hδ1 : δ < 1) {x : ℂ × ℂ} (hx : x ∈ halfAnnulus) :
    ‖(annulusCoord δ x).1‖ = 1 - δ / 2 + (2 * ‖x.1‖ - 1) * (δ / 4) := by
  have h0 : 0 < ‖x.1‖ := lt_of_lt_of_le (by norm_num) hx.1
  have h : 0 ≤ 1 - δ / 2 + (2 * ‖x.1‖ - 1) * (δ / 4) := by nlinarith [hx.1]
  rw [annulusCoord, norm_smul, LinearIsometryEquiv.norm_map,
    Real.norm_of_nonneg (div_nonneg h h0.le), div_mul_cancel₀ _ h0.ne']

theorem annulusCoord_mem_rimBlock (hδ : 0 < δ) (hδ1 : δ < 1) {x : ℂ × ℂ} (hx : x ∈ halfAnnulus) :
    annulusCoord δ x ∈ rimBlock (δ / 2) := by
  obtain ⟨h1, h2, h3⟩ := hx
  have hn := norm_annulusCoord_fst hδ hδ1 ⟨h1, h2, h3⟩
  refine ⟨by rw [hn]; nlinarith, by rw [hn]; nlinarith, ?_⟩
  show ‖(δ / 2 - (2 * ‖x.1‖ - 1) * (δ / 4)) • toPlane x.2‖ ≤ δ / 2
  rw [norm_smul, LinearIsometryEquiv.norm_map, Real.norm_of_nonneg (by nlinarith)]
  calc (δ / 2 - (2 * ‖x.1‖ - 1) * (δ / 4)) * ‖x.2‖ ≤ δ / 2 * (5 / 12) :=
        mul_le_mul (by nlinarith) h3 (norm_nonneg _) (by linarith)
    _ ≤ δ / 2 := by linarith

theorem injOn_annulusCoord (hδ : 0 < δ) (hδ1 : δ < 1) : InjOn (annulusCoord δ) halfAnnulus := by
  intro x hx y hy he
  have hn := congrArg (fun p : P₂ × P₂ => ‖p.1‖) he
  simp only [norm_annulusCoord_fst hδ hδ1 hx, norm_annulusCoord_fst hδ hδ1 hy] at hn
  have hxy : ‖x.1‖ = ‖y.1‖ := by nlinarith
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  simp only [annulusCoord, hxy] at h1 h2
  have h0 : 0 < ‖y.1‖ := lt_of_lt_of_le (by norm_num) hy.1
  refine Prod.ext (toPlane.injective (smul_right_injective P₂ ?_ h1))
    (toPlane.injective (smul_right_injective P₂ ?_ h2))
  · exact (div_pos (by nlinarith [hy.1]) h0).ne'
  · nlinarith [hy.2.1]

theorem continuousOn_annulusCoord : ContinuousOn (annulusCoord δ) halfAnnulus := by
  have hn : Continuous fun x : ℂ × ℂ => ‖x.1‖ := continuous_fst.norm
  refine ContinuousOn.prodMk (ContinuousOn.smul (ContinuousOn.div
    (continuous_const.add
      (((continuous_const.mul hn).sub continuous_const).mul continuous_const)).continuousOn
    hn.continuousOn fun x hx => (lt_of_lt_of_le (show (0 : ℝ) < 1 / 2 by norm_num) hx.1).ne')
    (toPlane.continuous.comp continuous_fst).continuousOn)
    (show Continuous fun x : ℂ × ℂ =>
      (δ / 2 - (2 * ‖x.1‖ - 1) * (δ / 4)) • toPlane x.2 by fun_prop).continuousOn

/-- The inner edge of the collar, in coordinates. -/
theorem shrunkDisc_eq_annulusCoord {N : Type*} (hδ : 0 < δ) (hδ1 : δ < 1) (g : P₂ × P₂ → N)
    {z : ℂ} (hz : ‖z‖ = 1) (w : ℂ) :
    shrunkDisc g δ (z, (δ / 2 : ℝ) • w) = g (annulusCoord δ ((1 / 2 : ℝ) • z, w)) := by
  have hn : ‖(1 / 2 : ℝ) • z‖ = 1 / 2 := by
    rw [norm_smul, hz, mul_one, Real.norm_of_nonneg (by norm_num)]
  refine congrArg g (Prod.ext ?_ ?_)
  · show shrinkDisc δ z = ((1 - δ / 2 + (2 * ‖(1 / 2 : ℝ) • z‖ - 1) * (δ / 4)) /
      ‖(1 / 2 : ℝ) • z‖) • toPlane ((1 / 2 : ℝ) • z)
    rw [shrinkDisc_of_norm_eq_one hδ hδ1 hz, hn, map_smul, smul_smul]
    norm_num
  · show toPlane ((δ / 2 : ℝ) • w) = (δ / 2 - (2 * ‖(1 / 2 : ℝ) • z‖ - 1) * (δ / 4)) • toPlane w
    rw [hn, map_smul]
    norm_num

/-- The middle of the collar, in coordinates. -/
theorem shrunkDisc_half_eq_annulusCoord {N : Type*} (hδ : 0 < δ) (hδ1 : δ < 1)
    (g : P₂ × P₂ → N) {z : ℂ} (hz : ‖z‖ = 1) (w : ℂ) :
    shrunkDisc g (δ / 2) (z, (δ / 2 / 2 : ℝ) • w) = g (annulusCoord δ (z, w)) := by
  refine congrArg g (Prod.ext ?_ ?_)
  · show shrinkDisc (δ / 2) z = ((1 - δ / 2 + (2 * ‖z‖ - 1) * (δ / 4)) / ‖z‖) • toPlane z
    rw [shrinkDisc_of_norm_eq_one (half_pos hδ) (by linarith) hz, hz]
    congr 1
    ring
  · show toPlane ((δ / 2 / 2 : ℝ) • w) = (δ / 2 - (2 * ‖z‖ - 1) * (δ / 4)) • toPlane w
    rw [hz, map_smul]
    congr 1
    ring

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) ∞ M] in
theorem IsCollared.eq_of_apply_annulusCoord (h : IsCollared F δ) {i j : ι} {x x' : ℂ × ℂ}
    (hx : x ∈ halfAnnulus) (hx' : x' ∈ halfAnnulus)
    (he : F i (annulusCoord δ x) = F j (annulusCoord δ x')) : i = j ∧ x = x' := by
  have hq := annulusCoord_mem_rimBlock h.pos h.lt_one hx'
  obtain ⟨hij, hc⟩ := h.eq_of_apply_eq i j _
    (rimBlock_half_subset h.pos.le (annulusCoord_mem_rimBlock h.pos h.lt_one hx)) _ hq.2.1
    (hq.2.2.trans (by linarith [h.pos])) he
  exact ⟨hij, injOn_annulusCoord h.pos h.lt_one hx hx' hc⟩

/-- A map `H` shows the set `L` over half the disc in the model `K`. -/
structure IsHalfModel (H : ℂ × ℂ → ℂ × ℂ) (K L : Set (ℂ × ℂ)) : Prop where
  isCompact : IsCompact L
  continuousOn : ContinuousOn H {z | ‖z.1‖ ≤ 1}
  injOn : InjOn H {z | ‖z.1‖ ≤ 1}
  apply_edge : ∀ z, ‖z.1‖ = 1 → H z = ((1 / 2 : ℝ) • z.1, z.2)
  norm_fst_lt : ∀ z, ‖z.1‖ < 1 → ‖(H z).1‖ < 1 / 2
  subset_handleBlock : K ⊆ handleBlock
  norm_snd_le : ∀ y ∈ K, ‖y.1‖ = 1 → ‖y.2‖ ≤ 5 / 12
  edge_subset : edge (5 / 12) ⊆ K
  subset_image : L ⊆ H '' K ∪ {z | 1 / 2 ≤ ‖z.1‖ ∧ ‖z.2‖ ≤ 5 / 12}

open scoped Classical in
/-- The model map in half the disc, the collar outside. -/
def gluedMap (δ : ℝ) (g : P₂ × P₂ → M) (κ : ℂ × ℂ → M) (H : ℂ × ℂ → ℂ × ℂ) (x : ℂ × ℂ) : M :=
  if ‖x.1‖ ≤ 1 / 2 then κ (invFunOn H {z | ‖z.1‖ ≤ 1} x) else g (annulusCoord δ x)

namespace IsHalfModel

variable {H : ℂ × ℂ → ℂ × ℂ} {K L : Set (ℂ × ℂ)} {g : P₂ × P₂ → M} {κ : ℂ × ℂ → M}

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) ∞ M] in
theorem exists_inner (hH : IsHalfModel H K L) {x : ℂ × ℂ} (hx : x ∈ L) (h1 : ‖x.1‖ ≤ 1 / 2) :
    ∃ y ∈ K, H y = x ∧ gluedMap δ g κ H x = κ y := by
  suffices key : ∃ y ∈ K, H y = x by
    obtain ⟨y, hy, rfl⟩ := key
    refine ⟨y, hy, rfl, (if_pos h1).trans (congrArg κ ?_)⟩
    exact hH.injOn.leftInvOn_invFunOn (hH.subset_handleBlock hy).1
  rcases hH.subset_image hx with ⟨y, hy, hyx⟩ | ⟨h2, h3⟩
  · exact ⟨y, hy, hyx⟩
  have hy : ‖(2 : ℝ) • x.1‖ = 1 := by
    rw [norm_smul, le_antisymm h1 h2, Real.norm_two]
    norm_num
  refine ⟨((2 : ℝ) • x.1, x.2), hH.edge_subset ⟨hy, h3⟩, ?_⟩
  rw [hH.apply_edge _ hy, smul_smul]
  norm_num

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) ∞ M] in
theorem eq_outer (hH : IsHalfModel H K L) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hrim : ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ ≤ 5 / 12 → κ (z, w) = shrunkDisc g δ (z, (δ / 2 : ℝ) • w))
    {x : ℂ × ℂ} (hx : x ∈ L) (h1 : 1 / 2 ≤ ‖x.1‖) (h2 : ‖x.1‖ ≤ 1) :
    x ∈ halfAnnulus ∧ gluedMap δ g κ H x = g (annulusCoord δ x) := by
  have hedge : ∀ y ∈ K, H y = x → ‖y.1‖ = 1 := fun y hy hyx =>
    le_antisymm (hH.subset_handleBlock hy).1 (not_lt.1 fun hlt =>
      (hyx ▸ hH.norm_fst_lt y hlt).not_ge h1)
  have hA : x ∈ halfAnnulus := by
    rcases hH.subset_image hx with ⟨y, hy, hyx⟩ | ⟨-, h3⟩
    · have hy1 := hedge y hy hyx
      refine ⟨h1, h2, ?_⟩
      rw [← hyx, hH.apply_edge y hy1]
      exact hH.norm_snd_le y hy hy1
    · exact ⟨h1, h2, h3⟩
  refine ⟨hA, ?_⟩
  rcases h1.eq_or_lt with he | hlt
  · obtain ⟨y, hy, hyx, hκ⟩ := hH.exists_inner (δ := δ) (g := g) (κ := κ) hx he.ge
    have hy1 := hedge y hy hyx
    rw [hκ, ← hyx, hH.apply_edge y hy1, ← shrunkDisc_eq_annulusCoord hδ hδ1 g hy1 y.2]
    exact hrim y.1 y.2 hy1 (hH.norm_snd_le y hy hy1)
  · exact if_neg (not_le.2 hlt)

omit [IsManifold (𝓡∂ 4) ∞ M] [ChartedSpace (EuclideanHalfSpace 4) M] in
theorem continuousOn_gluedMap (hH : IsHalfModel H K L) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hrim : ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ ≤ 5 / 12 → κ (z, w) = shrunkDisc g δ (z, (δ / 2 : ℝ) • w))
    (hg : ContinuousOn g (D₂ ×ˢ (univ : Set P₂))) (hκ : ContinuousOn κ K) :
    ContinuousOn (gluedMap δ g κ H) (L ∩ {x | ‖x.1‖ ≤ 1}) := by
  let B := L ∩ {x | ‖x.1‖ ≤ 1 / 2}
  let K₁ := handleBlock ∩ H ⁻¹' B
  have hHK : ContinuousOn H K₁ := hH.continuousOn.mono fun _ hy => hy.1.1
  have hK₁ : IsCompact K₁ :=
    isCompact_handleBlock.of_isClosed_subset
      ((hH.continuousOn.mono fun _ hz => hz.1).preimage_isClosed_of_isClosed
        isCompact_handleBlock.isClosed (hH.isCompact.isClosed.inter
          (isClosed_le continuous_fst.norm continuous_const))) inter_subset_left
  have hsub : K₁ ⊆ K := fun y hy => by
    obtain ⟨y', hy', he, -⟩ := hH.exists_inner (δ := δ) (g := g) (κ := κ) hy.2.1 hy.2.2
    rwa [← hH.injOn (hH.subset_handleBlock hy').1 hy.1.1 he]
  have h1 : ContinuousOn (gluedMap δ g κ H) (H '' K₁) :=
    (continuousOn_comp_invFunOn hK₁ (fun _ hy => hy.1.1) hHK hH.injOn (hκ.mono hsub)).congr
      fun x hx => by
        obtain ⟨y, hy, rfl⟩ := hx
        exact if_pos hy.2.2
  have hD : MapsTo (annulusCoord δ) halfAnnulus (D₂ ×ˢ (univ : Set P₂)) := fun x hx =>
    ⟨mem_closedBall_zero_iff.2 (annulusCoord_mem_rimBlock hδ hδ1 hx).2.1, mem_univ _⟩
  have h2 : ContinuousOn (gluedMap δ g κ H) (L ∩ halfAnnulus) :=
    ((hg.comp continuousOn_annulusCoord hD).mono inter_subset_right).congr fun x hx =>
      (hH.eq_outer hδ hδ1 hrim hx.1 hx.2.1 hx.2.2.1).2
  refine (h1.union_of_isClosed h2 (hK₁.image_of_continuousOn hHK).isClosed
    (hH.isCompact.isClosed.inter isCompact_halfAnnulus.isClosed)).mono ?_
  rintro x ⟨hx, hx1⟩
  rcases le_or_gt ‖x.1‖ (1 / 2) with ha | ha
  · obtain ⟨y, hy, hyx, -⟩ := hH.exists_inner (δ := δ) (g := g) (κ := κ) hx ha
    exact Or.inl ⟨y, ⟨hH.subset_handleBlock hy, show H y ∈ B from hyx.symm ▸ ⟨hx, ha⟩⟩, hyx⟩
  · exact Or.inr ⟨hx, (hH.eq_outer hδ hδ1 hrim hx ha.le hx1).1⟩

end IsHalfModel

namespace RootPiece

variable {k : ℕ} (R : RootPiece k)

/-- The model of a first block with the rooms of its children. -/
def model : Set (ℂ × ℂ) :=
  blockDom (cellRadius []) (5 / 12) R.handles.map ∪ ⋃ c, R.room c

variable {R} {G : List Bool → (ℂ × ℂ → ℂ × ℂ) → Set (ℂ × ℂ) → Prop}

theorem norm_lt_of_mem_longImage {y : ℂ × ℂ} (c : R.block.Child)
    (hy : y ∈ longMap (cellRadius []) (R.handles.map c) '' {z | ‖z.1‖ < 1}) : ‖y.1‖ < 1 := by
  obtain ⟨q, hq, rfl⟩ := hy
  exact ((R.handles.isHandleMap c).isLong (cellRadius_pos [])).mapsTo_open hq

theorem edge_subset_model : edge (5 / 12) ⊆ R.model := fun _ hy =>
  Or.inl ⟨⟨hy.1.le, hy.2⟩, fun hm =>
    let ⟨c, hc⟩ := mem_iUnion.1 hm
    (norm_lt_of_mem_longImage c hc).ne hy.1⟩

theorem IsGood.model_subset (hR : R.IsGood G) : R.model ⊆ handleBlock := by
  refine union_subset (fun y hy => ⟨hy.1.1, hy.1.2.trans (by norm_num)⟩)
    (iUnion_subset fun c => (hR.room_subset c).trans (image_subset_iff.2 fun y hy => ?_))
  have hL := (R.handles.isHandleMap c).isLong (cellRadius_pos [])
  refine ⟨hL.mapsTo hy.1.le, (hL.norm_snd_le ?_ hy.1.le).2 ?_⟩
  · exact (cellRadius_lt_topRadius []).le.trans (topRadius_le_three_quarters _)
  · exact hy.2.le.trans ((bottomRadius_lt_topRadius [true]).le.trans
      (topRadius_le_three_quarters _))

theorem IsGood.norm_snd_le_of_mem_model (hR : R.IsGood G) {y : ℂ × ℂ} (hy : y ∈ R.model)
    (h1 : ‖y.1‖ = 1) : ‖y.2‖ ≤ 5 / 12 := by
  rcases hy with hy | hy
  · exact hy.1.2
  obtain ⟨c, hc⟩ := mem_iUnion.1 hy
  exact absurd h1
    (norm_lt_of_mem_longImage c (image_mono (fun _ hz => hz.1) (hR.room_subset c hc))).ne

end RootPiece

/-- **Flat discs from tower models.** -/
theorem exists_flatDiscs_of_towerModels [T2Space M]
    (hF : ∀ i, Manifold.IsNormalThickening (f i) (F i)) (h : IsCollared F δ)
    {G : ι → List Bool → (ℂ × ℂ → ℂ × ℂ) → Set (ℂ × ℂ) → Prop} (hG : ∀ i, IsExtensionStep (G i))
    {R : ι → ∀ k, RootPiece k} (hR : ∀ i k, (R i k).IsGood (G i)) {κ : ι → ℂ × ℂ → M}
    (hκc : ∀ i, ContinuousOn (κ i) (R i rootChambers).model)
    (hκi : ∀ i, InjOn (κ i) (R i rootChambers).model)
    (hκint : ∀ i, MapsTo (κ i) (R i rootChambers).model ((𝓡∂ 4).interior M))
    (hκdisj : Pairwise fun i j =>
      Disjoint (κ i '' (R i rootChambers).model) (κ j '' (R j rootChambers).model))
    (hκrim : ∀ i, ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ ≤ 5 / 12 →
      κ i (z, w) = shrunkDisc (F i) δ (z, (δ / 2 : ℝ) • w))
    (hκoff : ∀ i, ∀ y ∈ (R i rootChambers).model, κ i y ∈ collarUnion F δ → ‖y.1‖ = 1) :
    ∃ e : ι → D₂ × P₂ → M, (∀ i, TopManifold.IsFlatDiscEmbedding (e i)) ∧
      (Pairwise fun i j => Disjoint (range (e i)) (range (e j))) ∧
      (∀ i (s : S₁) (v : P₂), e i (⟨s, sphere_subset_closedBall s.2⟩, v) =
        F i (s, (δ / 2 / 2 * (3 / 8)) • OpenPartialHomeomorph.univUnitBall v)) ∧
      ∀ i, range (e i) ⊆ collarUnion F δ ∪ κ i '' (R i rootChambers).model := by
  choose T S H hsub hHc hHi hHedge _hHhalf hHopen hsubset using fun i =>
    exists_skyscraperTree_of_extensionStep (hG i) (hR i)
  have hH : ∀ i, IsHalfModel (H i) (R i rootChambers).model (S i).lowerBranch := fun i =>
    ⟨(S i).isCompact_lowerBranch, hHc i, hHi i, hHedge i, hHopen i,
      (hR i rootChambers).model_subset, fun _ => (hR i rootChambers).norm_snd_le_of_mem_model,
      RootPiece.edge_subset_model, hsubset i⟩
  have hout := fun i (x : ℂ × ℂ) => (hH i).eq_outer h.pos h.lt_one (hκrim i) (x := x)
  -- a value in the collars comes from the half annulus
  have hcollar : ∀ i, ∀ x ∈ (S i).lowerBranch, ‖x.1‖ ≤ 1 →
      gluedMap δ (F i) (κ i) (H i) x ∈ collarUnion F δ →
      x ∈ halfAnnulus ∧ gluedMap δ (F i) (κ i) (H i) x = F i (annulusCoord δ x) := by
    intro i x hx hx1 hmem
    refine hout i x hx (not_lt.1 fun hlt => ?_) hx1
    obtain ⟨y, hy, hyx, hκ⟩ := (hH i).exists_inner (δ := δ) (g := F i) (κ := κ i) hx hlt.le
    have hy1 := hκoff i y hy (hκ ▸ hmem)
    rw [← hyx, hHedge i y hy1, norm_smul, hy1] at hlt
    norm_num at hlt
  have houter : ∀ i, ∀ x ∈ (S i).lowerBranch, ‖x.1‖ ≤ 1 → 1 / 2 < ‖x.1‖ →
      gluedMap δ (F i) (κ i) (H i) x ∈ collarUnion F δ := by
    intro i x hx hx1 ha
    obtain ⟨hA, he⟩ := hout i x hx ha.le hx1
    rw [he]
    exact mem_iUnion.2 ⟨i, mem_image_of_mem _ (annulusCoord_mem_rimBlock h.pos h.lt_one hA)⟩
  have hall : ∀ i j, ∀ x ∈ (S i).lowerBranch ∩ {x | ‖x.1‖ ≤ 1},
      ∀ x' ∈ (S j).lowerBranch ∩ {x | ‖x.1‖ ≤ 1},
      gluedMap δ (F i) (κ i) (H i) x = gluedMap δ (F j) (κ j) (H j) x' → i = j ∧ x = x' := by
    intro i j x hx x' hx' he
    by_cases hmem : gluedMap δ (F i) (κ i) (H i) x ∈ collarUnion F δ
    · obtain ⟨hA, h1⟩ := hcollar i x hx.1 hx.2 hmem
      obtain ⟨hA', h2⟩ := hcollar j x' hx'.1 hx'.2 (he ▸ hmem)
      exact h.eq_of_apply_annulusCoord hA hA' (h1.symm.trans (he.trans h2))
    have ha : ‖x.1‖ ≤ 1 / 2 := not_lt.1 fun ha => hmem (houter i x hx.1 hx.2 ha)
    have hb : ‖x'.1‖ ≤ 1 / 2 := not_lt.1 fun hb => hmem (he ▸ houter j x' hx'.1 hx'.2 hb)
    obtain ⟨y, hy, hyx, hκ⟩ := (hH i).exists_inner (δ := δ) (g := F i) (κ := κ i) hx.1 ha
    obtain ⟨y', hy', hyx', hκ'⟩ := (hH j).exists_inner (δ := δ) (g := F j) (κ := κ j) hx'.1 hb
    rw [hκ, hκ'] at he
    obtain rfl : i = j := by_contra fun hne =>
      (hκdisj hne).le_bot ⟨mem_image_of_mem _ hy, he ▸ mem_image_of_mem _ hy'⟩
    exact ⟨rfl, by rw [← hyx, ← hyx', hκi i hy hy' he]⟩
  have himage : ∀ i, gluedMap δ (F i) (κ i) (H i) '' ((S i).lowerBranch ∩ {x | ‖x.1‖ ≤ 1}) ⊆
      collarUnion F δ ∪ κ i '' (R i rootChambers).model := by
    intro i
    rintro _ ⟨x, ⟨hx, hx1⟩, rfl⟩
    rcases le_or_gt ‖x.1‖ (1 / 2) with ha | ha
    · obtain ⟨y, hy, -, hκ⟩ := (hH i).exists_inner (δ := δ) (g := F i) (κ := κ i) hx ha
      exact Or.inr ⟨y, hy, hκ.symm⟩
    · exact Or.inl (houter i x hx hx1 ha)
  refine (exists_flatDiscs_of_skyscraperTrees (κ := fun i => gluedMap δ (F i) (κ i) (H i)) hF
    (h.mono (half_pos h.pos) (by linarith [h.pos])) hsub S
    (fun i => (hH i).continuousOn_gluedMap h.pos h.lt_one (hκrim i)
      (hF i).contMDiffOn.continuousOn (hκc i))
    (fun i x hx x' hx' he => (hall i i x hx x' hx' he).2) (fun i x hx => ?_)
    (fun i j hij => disjoint_left.2 fun _ ⟨x, hx, hxe⟩ ⟨x', hx', hxe'⟩ =>
      hij (hall i j x hx x' hx' (hxe.trans hxe'.symm)).1)
    (fun i z w hz _ => ?_) fun i x hx hx1 hmem => ?_).imp fun e he => ⟨he.1, he.2.1, he.2.2.1,
      fun i => (he.2.2.2 i).trans (union_subset
        ((collarUnion_mono (by linarith [h.pos])).trans subset_union_left) (himage i))⟩
  · show gluedMap δ (F i) (κ i) (H i) x ∈ (𝓡∂ 4).interior M
    rcases le_or_gt ‖x.1‖ (1 / 2) with ha | ha
    · obtain ⟨y, hy, -, hκ⟩ := (hH i).exists_inner (δ := δ) (g := F i) (κ := κ i) hx.1 ha
      exact hκ ▸ hκint i hy
    obtain ⟨hA, hκ⟩ := hout i x hx.1 ha.le hx.2
    have hlt : ‖(annulusCoord δ x).1‖ < 1 := by
      rw [norm_annulusCoord_fst h.pos h.lt_one hA]
      have := mul_le_mul_of_nonneg_right (show 2 * ‖x.1‖ - 1 ≤ 1 by linarith [hA.2.1])
        (show 0 ≤ δ / 4 by linarith [h.pos])
      linarith [h.pos]
    rw [hκ, ← ModelWithCorners.compl_boundary, mem_compl_iff,
      (hF i).mem_boundary_iff _ (mem_closedBall_zero_iff.2 hlt.le), mem_sphere_zero_iff_norm]
    exact hlt.ne
  · show gluedMap δ (F i) (κ i) (H i) (z, w) = _
    rw [gluedMap, if_neg (by rw [hz]; norm_num),
      shrunkDisc_half_eq_annulusCoord h.pos h.lt_one (F i) hz]
  · obtain ⟨hA, hκ⟩ := hcollar i x hx hx1 (collarUnion_mono (by linarith [h.pos]) hmem)
    rw [hκ] at hmem
    obtain ⟨j, p, hp, hpe⟩ := mem_iUnion.1 hmem
    have hq := annulusCoord_mem_rimBlock h.pos h.lt_one hA
    obtain ⟨-, rfl⟩ := h.eq_of_apply_eq j i p
      ⟨by linarith [hp.1, h.pos], hp.2.1, hp.2.2.trans (by linarith [h.pos])⟩ _ hq.2.1
      (hq.2.2.trans (by linarith [h.pos])) hpe
    have := hp.1
    rw [norm_annulusCoord_fst h.pos h.lt_one hA] at this
    exact le_antisymm hx1 (le_of_mul_le_mul_right (by linarith) h.pos)

end DiscEmbedding
