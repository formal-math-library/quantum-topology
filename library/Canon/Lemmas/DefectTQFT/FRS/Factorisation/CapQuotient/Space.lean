/-
The glued cylinder as an oriented manifold with boundary.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapQuotient.Changes
import Canon.Lemmas.Manifold.DiscreteSheets
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.HalfSpaceCurve
import Canon.Lemmas.Manifold.OrbitManifold
import Canon.Lemmas.Manifold.Orientation.Pullback

/-!
# The glued cylinder as a manifold

The glued cylinder is covered by the cylinder off the closed caps on top and by the disc and seam
coordinates.  The changes between them are smooth and preserve orientation, so it is an oriented
manifold with boundary, and the projection is a local diffeomorphism where no two points are
identified and smooth and orientation-preserving off the seam.

## Main definitions

* `DefectTQFT.FRS.CapCharts.cover`: the map of the covering pieces.
* `DefectTQFT.FRS.CapCharts.chartedSpace`, `DefectTQFT.FRS.CapCharts.orientation`: the manifold.

## Main results

* `DefectTQFT.FRS.CapCharts.contMDiffAt_glued_and_preservesAt`: the projection off the seam.
* `DefectTQFT.FRS.CapCharts.isBoundaryPoint_glued`: the boundary.
-/

open CategoryTheory MonoidalCategory DGGPR RibbonGraphB Set Filter Manifold Function Module
open Topology
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace DefectTQFT.FRS

open CapModel HalfAngle

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S T : DecoratedSurface C} {P : ArcPairs S} {glue : S.surface.carrier → T.surface.carrier}

namespace CapModel

/-- The point of the coordinate space of a point of copies of an open part of it. -/
def sheetPoint {ι : Type} {U : TopologicalSpace.Opens Model} (x : Sheets ι U) : Model :=
  (Sheets.proj x : U)

theorem isLocalDiffeomorph_sheetPoint {ι : Type} (U : TopologicalSpace.Opens Model) :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞
      (sheetPoint : Sheets ι U → Model) := fun x =>
  IsLocalDiffeomorphAt.comp _ _ (Sheets.isLocalDiffeomorph_proj x)
    (isLocalDiffeomorph_subtype_val U _)

theorem continuous_sheetPoint {ι : Type} (U : TopologicalSpace.Opens Model) :
    Continuous (sheetPoint : Sheets ι U → Model) :=
  continuous_subtype_val.comp Sheets.continuous_proj

theorem isOpenMap_sheetPoint {ι : Type} (U : TopologicalSpace.Opens Model) :
    IsOpenMap (sheetPoint : Sheets ι U → Model) :=
  U.2.isOpenMap_subtype_val.comp Sheets.isLocalHomeomorph_proj.isOpenMap

/-- An orientation of the coordinate space, carried to copies of an open part of it. -/
def sheetOrientation {ι : Type} (U : TopologicalSpace.Opens Model)
    (o : Orientation ((𝓡∂ 1).prod (𝓡 2)) Model) :
    Orientation ((𝓡∂ 1).prod (𝓡 2)) (Sheets ι U) :=
  o.comap sheetPoint ((isLocalDiffeomorph_sheetPoint U).contMDiff.of_le (by simp))
    fun x => (isLocalDiffeomorph_sheetPoint U x).bijective_mfderiv (by simp)

theorem preservesAt_sheetPoint {ι : Type} (U : TopologicalSpace.Opens Model)
    (o : Orientation ((𝓡∂ 1).prod (𝓡 2)) Model) (x : Sheets ι U) :
    (sheetOrientation U o).PreservesAt o sheetPoint x :=
  Orientation.preserves_iff_forall_preservesAt.1 (Orientation.preserves_comap _ _ _ _) x

theorem sheet_ext {ι : Type} {U : TopologicalSpace.Opens Model} {x y : Sheets ι U}
    (h : Sheets.index x = Sheets.index y) (h' : sheetPoint x = sheetPoint y) : x = y := by
  rw [← Sheets.mk_index_proj x, ← Sheets.mk_index_proj y, h,
    show Sheets.proj x = Sheets.proj y from Subtype.ext h']

theorem eventually_index_eq {ι : Type} {U : TopologicalSpace.Opens Model} (x : Sheets ι U) :
    ∀ᶠ y in 𝓝 x, Sheets.index y = Sheets.index x :=
  (Sheets.isOpen_index _).mem_nhds rfl

end CapModel

namespace ArcPairs

theorem openCaps_iff {s : S.surface.carrier} :
    s ∈ P.openCaps ↔ ∃ i b, ∃ p ∈ hemisphere b, p.2.2 ≠ 0 ∧ P.cap i b p = s := by
  simp only [openCaps, mem_iUnion, mem_image, mem_ofPred_eq]
  tauto

/-- The cylinder without the closed caps on top. -/
def cylDomain (P : ArcPairs S) : TopologicalSpace.Opens (Icc (0 : ℝ) 1 × S.surface.carrier) :=
  ⟨{a | ¬ ((a.1 : ℝ) = 1 ∧ a.2 ∈ P.closedCaps)},
    ((isClosed_eq (continuous_subtype_val.comp continuous_fst) continuous_const).inter
      (P.isCompact_closedCaps.isClosed.preimage continuous_snd)).isOpen_compl⟩

theorem eq_of_mem_cylDomain {a b : Icc (0 : ℝ) 1 × S.surface.carrier} (ha : a ∈ P.cylDomain)
    (h : P.glued a = P.glued b) : a = b := by
  rcases P.glued_eq_iff.1 h with h | ⟨h1, -, h3⟩
  · exact h
  · exact absurd ⟨h1, h3.mem_closedCaps⟩ ha

end ArcPairs

namespace CapCharts

variable (K : CapCharts P glue)

/-- The pieces that cover the glued cylinder. -/
abbrev Pieces : Type :=
  P.cylDomain ⊕ (Sheets (Fin P.num) (discDomain K.width) ⊕ Sheets (Fin P.num) (seamDomain K.width))

/-- The cover of the glued cylinder. -/
def cover : K.Pieces → P.Glued :=
  Sum.elim (fun a => P.glued a.1)
    (Sum.elim (fun x => K.discQ (Sheets.index x) (sheetPoint x))
      (fun x => K.seamQ (Sheets.index x) (sheetPoint x)))

/-- The orientation of the seam coordinates. -/
def seamOrientation : Orientation ((𝓡∂ 1).prod (𝓡 2)) Model :=
  K.exists_seamOrientation.choose

/-- The orientation of the pieces. -/
def piecesOrientation : Orientation ((𝓡∂ 1).prod (𝓡 2)) K.Pieces :=
  Orientation.sum (((Orientation.icc 0 1).prod S.surface.orientation).restrictOpens P.cylDomain)
    (Orientation.sum (sheetOrientation _ (-modelOrientation))
      (sheetOrientation _ K.seamOrientation))

theorem height_pos_of_mem_openCaps {i : Fin P.num} {b : Bool} {s : S.surface.carrier}
    (hs : s ∈ K.region i b) (h : s ∈ P.openCaps) : 0 < K.height i b s := by
  obtain ⟨j, c, p, hp, hp0, rfl⟩ := ArcPairs.openCaps_iff.1 h
  obtain ⟨hm, he⟩ := K.mem_region_of_hemisphere (i := j) hp
  obtain ⟨rfl, rfl⟩ := K.disjoint _ _ _ _ _ hs hm
  rw [height, he]
  exact lt_of_le_of_ne hp.2 fun h => hp0 (eq_zero_of_side_mul_eq_zero h.symm)

theorem discMap_notMem_cylDomain {i : Fin P.num} {b : Bool} {x : Model}
    (hx : x ∈ discDomain K.width) (h0 : depth x = 0) : discMap i b x ∉ P.cylDomain := fun h =>
  h ⟨by simp [discMap, h0, coe_topHeight],
    P.cap_mem_closedCaps i ⟨(discPoint_mem b (le_of_lt hx.2)).1,
      (discPoint_mem b (le_of_lt hx.2)).2⟩⟩

theorem seamMap_notMem_cylDomain {i : Fin P.num} {b : Bool} {x : Model}
    (hx : x ∈ seamDomain K.width) (h0 : (seamPair x).2 = 0) : seamMap i b x ∉ P.cylDomain := by
  have hs : (seamHeight x).2 = 0 := by simp [seamHeight, doubleAngle, h0]
  have hz : 0 ≤ (seamHeight x).1 := by
    simp only [seamHeight, doubleAngle, h0]
    exact div_nonneg (by nlinarith [sq_nonneg (seamPair x).1]) (radius_nonneg _)
  exact fun h => h ⟨by simp [seamMap, hs, coe_topHeight],
    P.cap_mem_closedCaps i ⟨seamPoint_mem b K.width_le_half hx,
      show 0 ≤ side b * (seamPoint b x).2.2 from (side_mul_side_mul b _).symm ▸ hz⟩⟩

/-- Near a point over the cylinder off the top caps the cover factors through the cylinder. -/
theorem exists_factor_cylinder (x : K.Pieces) {a : Icc (0 : ℝ) 1 × S.surface.carrier}
    (ha : a ∈ P.cylDomain) (h : K.cover x = P.glued a) :
    ∃ G : K.Pieces → Icc (0 : ℝ) 1 × S.surface.carrier,
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞ G x ∧
      K.piecesOrientation.PreservesAt ((Orientation.icc 0 1).prod S.surface.orientation) G x ∧
      G x = a ∧ ∀ᶠ z in 𝓝 x, K.cover z = P.glued (G z) := by
  rcases x with w | (w | w)
  · refine ⟨Sum.elim Subtype.val fun _ => a,
      isLocalDiffeomorphAt_comp_inl_iff.1 (isLocalDiffeomorph_subtype_val _ w),
      (Orientation.preservesAt_comp_inl_iff _ _ _ _ _).1
        (Orientation.preserves_iff_forall_preservesAt.1
          (Orientation.restrictOpens_preserves _ _) w),
      P.eq_of_mem_cylDomain ha h.symm |>.symm, ?_⟩
    filter_upwards [IsOpenEmbedding.inl.isOpen_range.mem_nhds (mem_range_self w)]
    rintro _ ⟨z, rfl⟩
    rfl
  · obtain ⟨b, hb, rfl⟩ := K.exists_of_glued_eq_discQ (Sheets.proj w).2 h.symm
    have hb' : 0 < side b * depth (sheetPoint w) := lt_of_le_of_ne hb fun h0 =>
      K.discMap_notMem_cylDomain (Sheets.proj w).2 (eq_zero_of_side_mul_eq_zero h0.symm) ha
    have hd := K.isLocalDiffeomorphAt_discMap (i := Sheets.index w) (Sheets.proj w).2 hb'
    have hc := IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorph_sheetPoint _ w) hd
    refine ⟨Sum.elim (fun _ => discMap (Sheets.index w) b (sheetPoint w))
        (Sum.elim (discMap (Sheets.index w) b ∘ sheetPoint)
          fun _ => discMap (Sheets.index w) b (sheetPoint w)),
      isLocalDiffeomorphAt_comp_inr_iff.1 (isLocalDiffeomorphAt_comp_inl_iff.1 hc),
      (Orientation.preservesAt_comp_inr_iff _ _ _ _ _).1
        ((Orientation.preservesAt_comp_inl_iff _ _ _ _ _).1
          (Orientation.PreservesAt.comp (f := sheetPoint) (x := w)
            (K.preservesAt_discMap (Sheets.proj w).2 hb') (preservesAt_sheetPoint _ _ w)
            (hd.contMDiffAt.mdifferentiableAt (by simp))
            ((isLocalDiffeomorph_sheetPoint _ w).contMDiffAt.mdifferentiableAt (by simp)))),
      rfl, ?_⟩
    rw [show (Sum.inr (Sum.inl w) : K.Pieces) = (Sum.inr ∘ Sum.inl) w from rfl,
      ← (IsOpenEmbedding.inr.comp IsOpenEmbedding.inl).map_nhds_eq w, eventually_map]
    filter_upwards [eventually_index_eq w,
      ((isOpen_lt continuous_const (continuous_const.mul continuous_depth)).preimage
        (continuous_sheetPoint _)).mem_nhds hb'] with z hz hz'
    show K.discQ (Sheets.index z) (sheetPoint z) =
      P.glued (discMap (Sheets.index w) b (sheetPoint z))
    rw [hz]
    exact K.discQ_eq (Sheets.proj z).2 (le_of_lt hz')
  · obtain ⟨b, hb, rfl⟩ := K.exists_of_glued_eq_seamQ (Sheets.proj w).2 h.symm
    have hb' : 0 < side b * (seamPair (sheetPoint w)).2 := lt_of_le_of_ne hb fun h0 =>
      K.seamMap_notMem_cylDomain (Sheets.proj w).2 (eq_zero_of_side_mul_eq_zero h0.symm) ha
    have hd := K.isLocalDiffeomorphAt_seamMap (i := Sheets.index w) (Sheets.proj w).2 hb'
    have hc := IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorph_sheetPoint _ w) hd
    refine ⟨Sum.elim (fun _ => seamMap (Sheets.index w) b (sheetPoint w))
        (Sum.elim (fun _ => seamMap (Sheets.index w) b (sheetPoint w))
          (seamMap (Sheets.index w) b ∘ sheetPoint)),
      isLocalDiffeomorphAt_comp_inr_iff.1 (isLocalDiffeomorphAt_comp_inr_iff.1 hc),
      (Orientation.preservesAt_comp_inr_iff _ _ _ _ _).1
        ((Orientation.preservesAt_comp_inr_iff _ _ _ _ _).1
          (Orientation.PreservesAt.comp (f := sheetPoint) (x := w)
            (K.exists_seamOrientation.choose_spec.2 _ b _ (Sheets.proj w).2 hb')
            (preservesAt_sheetPoint _ _ w)
            (hd.contMDiffAt.mdifferentiableAt (by simp))
            ((isLocalDiffeomorph_sheetPoint _ w).contMDiffAt.mdifferentiableAt (by simp)))),
      rfl, ?_⟩
    rw [show (Sum.inr (Sum.inr w) : K.Pieces) = (Sum.inr ∘ Sum.inr) w from rfl,
      ← (IsOpenEmbedding.inr.comp IsOpenEmbedding.inr).map_nhds_eq w, eventually_map]
    filter_upwards [eventually_index_eq w,
      ((isOpen_lt continuous_const (continuous_const.mul continuous_seamPair.snd)).preimage
        (continuous_sheetPoint _)).mem_nhds hb'] with z hz hz'
    show K.seamQ (Sheets.index z) (sheetPoint z) =
      P.glued (seamMap (Sheets.index w) b (sheetPoint z))
    rw [hz]
    exact K.seamQ_eq (Sheets.proj z).2 (le_of_lt hz')

theorem discQ_seamToDisc {i : Fin P.num} {x : Model} (hx : x ∈ overDisc K.width) :
    K.seamQ i x = K.discQ i (seamToDisc x) := by
  obtain ⟨b, hb⟩ := exists_side_mul_nonneg (seamPair x).2
  rw [K.seamQ_eq hx.1 hb, K.discQ_eq (seamToDisc_mem K.width_le_half hx).2
    ((depth_seamToDisc K.width_le_half hx.1).symm ▸ side_mul_seamHeight_nonneg x hb),
    K.discMap_seamToDisc hx]

/-- A seam coordinate with the image of a disc coordinate lies over the disc. -/
theorem eq_of_seamQ_eq_discQ {i j : Fin P.num} {x z : Model} (hx : x ∈ seamDomain K.width)
    (hz : z ∈ discDomain K.width) (h : K.seamQ j x = K.discQ i z) :
    j = i ∧ x ∈ overDisc K.width ∧ seamToDisc x = z := by
  obtain ⟨b, hb⟩ := exists_side_mul_nonneg (seamPair x).2
  rw [K.seamQ_eq hx hb] at h
  obtain ⟨c, hc, e⟩ := K.exists_of_glued_eq_discQ hz h
  obtain ⟨hm, -, hh, -⟩ := K.seamMap_mem (i := j) hx hb
  obtain ⟨hm', hi⟩ := K.discMap_mem (i := i) hz hc
  obtain ⟨rfl, rfl⟩ := K.disjoint _ _ _ _ _ hm.1 (e ▸ hm'.1)
  have hpos : 0 < (seamHeight x).1 := hh ▸ e ▸ hm'.2.1
  have hx' : x ∈ overDisc K.width := by
    refine ⟨hx, ?_⟩
    have h2 : 0 < ((seamPair x).1 ^ 2 - (seamPair x).2 ^ 2) / radius (seamPair x) := hpos
    have h3 : 0 < (seamPair x).1 ^ 2 - (seamPair x).2 ^ 2 := by
      by_contra hn
      exact absurd (div_nonpos_of_nonpos_of_nonneg (not_lt.1 hn) (radius_nonneg _))
        (not_le.2 h2)
    exact abs_lt_of_sq_lt_sq (by linarith)
      (show 0 ≤ (seamPair x).1 from halfLineCoord_nonneg x.1)
  refine ⟨rfl, hx', ?_⟩
  obtain ⟨-, hi'⟩ := K.discMap_mem (i := j) (b := b) (seamToDisc_mem K.width_le_half hx').2
    ((depth_seamToDisc K.width_le_half hx).symm ▸ side_mul_seamHeight_nonneg x hb)
  rw [← hi', K.discMap_seamToDisc hx', e, hi]

/-- Near a point over an identified disc the cover factors through its coordinates. -/
theorem exists_factor_disc (x : K.Pieces)
    (hA : ∀ a ∈ P.cylDomain, K.cover x ≠ P.glued a) {i : Fin P.num} {z : Model}
    (hz : z ∈ discDomain K.width) (h : K.cover x = K.discQ i z) :
    ∃ G : K.Pieces → Model,
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞ G x ∧
      K.piecesOrientation.PreservesAt (-modelOrientation) G x ∧
      G x = z ∧ ∀ᶠ w in 𝓝 x, K.cover w = K.discQ i (G w) := by
  rcases x with w | (w | w)
  · exact absurd rfl (hA w.1 w.2)
  · obtain ⟨rfl, rfl⟩ := K.discQ_injective (Sheets.proj w).2 hz h
    refine ⟨Sum.elim (fun _ => sheetPoint w) (Sum.elim sheetPoint fun _ => sheetPoint w),
      isLocalDiffeomorphAt_comp_inr_iff.1
        (isLocalDiffeomorphAt_comp_inl_iff.1 (isLocalDiffeomorph_sheetPoint _ w)),
      (Orientation.preservesAt_comp_inr_iff _ _ _ _ _).1
        ((Orientation.preservesAt_comp_inl_iff _ _ _ _ _).1 (preservesAt_sheetPoint _ _ w)),
      rfl, ?_⟩
    rw [show (Sum.inr (Sum.inl w) : K.Pieces) = (Sum.inr ∘ Sum.inl) w from rfl,
      ← (IsOpenEmbedding.inr.comp IsOpenEmbedding.inl).map_nhds_eq w, eventually_map]
    filter_upwards [eventually_index_eq w] with y hy
    show K.discQ (Sheets.index y) (sheetPoint y) = K.discQ (Sheets.index w) (sheetPoint y)
    rw [hy]
  · obtain ⟨rfl, hx, rfl⟩ := K.eq_of_seamQ_eq_discQ (Sheets.proj w).2 hz h
    have hd := isLocalDiffeomorphAt_seamToDisc K.width_le_half hx
    have hc := IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorph_sheetPoint _ w) hd
    refine ⟨Sum.elim (fun _ => seamToDisc (sheetPoint w))
        (Sum.elim (fun _ => seamToDisc (sheetPoint w)) (seamToDisc ∘ sheetPoint)),
      isLocalDiffeomorphAt_comp_inr_iff.1 (isLocalDiffeomorphAt_comp_inr_iff.1 hc),
      (Orientation.preservesAt_comp_inr_iff _ _ _ _ _).1
        ((Orientation.preservesAt_comp_inr_iff _ _ _ _ _).1
          (Orientation.PreservesAt.comp (f := sheetPoint) (x := w)
            (K.exists_seamOrientation.choose_spec.1 _ hx) (preservesAt_sheetPoint _ _ w)
            (hd.contMDiffAt.mdifferentiableAt (by simp))
            ((isLocalDiffeomorph_sheetPoint _ w).contMDiffAt.mdifferentiableAt (by simp)))),
      rfl, ?_⟩
    rw [show (Sum.inr (Sum.inr w) : K.Pieces) = (Sum.inr ∘ Sum.inr) w from rfl,
      ← (IsOpenEmbedding.inr.comp IsOpenEmbedding.inr).map_nhds_eq w, eventually_map]
    filter_upwards [eventually_index_eq w, ((isOpen_overDisc K.width).preimage
      (continuous_sheetPoint _)).mem_nhds hx] with y hy hy'
    show K.seamQ (Sheets.index y) (sheetPoint y) =
      K.discQ (Sheets.index w) (seamToDisc (sheetPoint y))
    rw [hy]
    exact K.discQ_seamToDisc hy'

/-- The changes of coordinates of the cover are smooth and preserve orientation. -/
theorem exists_transition (x y : K.Pieces) (h : K.cover x = K.cover y) :
    ∃ φ : K.Pieces → K.Pieces,
      ContMDiffAt ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞ φ x ∧ φ x = y ∧
      (∀ᶠ z in 𝓝 x, K.cover (φ z) = K.cover z) ∧
      K.piecesOrientation.PreservesAt K.piecesOrientation φ x := by
  by_cases hA : ∃ a ∈ P.cylDomain, K.cover x = P.glued a
  · obtain ⟨a, ha, hxa⟩ := hA
    obtain ⟨G₁, h1, h2, h3, h4⟩ := K.exists_factor_cylinder x ha hxa
    obtain ⟨G₂, k1, k2, k3, k4⟩ := K.exists_factor_cylinder y ha (h.symm.trans hxa)
    exact exists_preservesAt_transition_of_eventually (n := ∞) (by simp) h1 k1
      (h3.trans k3.symm) h4 k4 h2 k2
  push Not at hA
  by_cases hB : ∃ i, ∃ z ∈ discDomain K.width, K.cover x = K.discQ i z
  · obtain ⟨i, z, hz, hxz⟩ := hB
    obtain ⟨G₁, h1, h2, h3, h4⟩ := K.exists_factor_disc x hA hz hxz
    obtain ⟨G₂, k1, k2, k3, k4⟩ := K.exists_factor_disc y (fun a ha => h ▸ hA a ha) hz
      (h.symm.trans hxz)
    exact exists_preservesAt_transition_of_eventually (n := ∞) (by simp) h1 k1
      (h3.trans k3.symm) h4 k4 h2 k2
  push Not at hB
  rcases x with w | (w | w)
  · exact absurd rfl (hA w.1 w.2)
  · exact absurd rfl (hB _ _ (Sheets.proj w).2)
  rcases y with v | (v | v)
  · exact absurd h (hA v.1 v.2)
  · exact absurd h (hB _ _ (Sheets.proj v).2)
  obtain ⟨h1, h2⟩ := K.seamQ_injective (Sheets.proj w).2 (Sheets.proj v).2 h
  obtain rfl : w = v := sheet_ext h1 h2
  exact ⟨id, contMDiffAt_id, rfl, Eventually.of_forall fun _ => rfl,
    Orientation.preservesAt_id _ _⟩

theorem surjective_cover : Surjective K.cover := fun p => by
  obtain ⟨a, rfl⟩ := P.surjective_glued p
  by_cases ha : a ∈ P.cylDomain
  · exact ⟨Sum.inl ⟨a, ha⟩, rfl⟩
  obtain ⟨ht, hs⟩ : (a.1 : ℝ) = 1 ∧ a.2 ∈ P.closedCaps := not_not.1 ha
  obtain ⟨i, b, p, hp, hpa⟩ := P.exists_of_mem_closedCaps hs
  obtain ⟨hm, he⟩ := K.mem_region_of_hemisphere (i := i) hp
  rw [hpa] at hm he
  rcases (show 0 ≤ K.height i b a.2 by rw [height, he]; exact hp.2).eq_or_lt with h0 | hpos
  · obtain ⟨h1, h2, h3, -⟩ := K.seamInv_mem (i := i) (b := b) (a := a) ⟨hm, by
      rw [← h0, ht, sub_self]
      simpa [radius] using K.width_mem.1⟩
    refine ⟨Sum.inr (Sum.inr (Sheets.mk i ⟨_, h1⟩)), ?_⟩
    show K.seamQ i (K.seamInv i b a) = P.glued a
    rw [K.seamQ_eq h1 h2, h3]
  · obtain ⟨h1, h2, h3⟩ := K.discInv_mem (i := i) (b := b) (a := a)
      ⟨hm, hpos, by rw [ht, sub_self]; exact K.width_mem.1⟩
    refine ⟨Sum.inr (Sum.inl (Sheets.mk i ⟨_, h1⟩)), ?_⟩
    show K.discQ i (K.discInv i b a) = P.glued a
    rw [K.discQ_eq h1 h2, h3]

theorem isLocalHomeomorph_cover : IsLocalHomeomorph K.cover := by
  refine isLocalHomeomorph_sumElim ?_ (isLocalHomeomorph_sumElim ?_ ?_)
  · refine (IsOpenEmbedding.of_continuous_injective_isOpenMap
      (P.continuous_glued.comp continuous_subtype_val)
      (fun a b h => Subtype.ext (P.eq_of_mem_cylDomain a.2 h))
      fun U hU => P.isOpen_image_glued ?_).isLocalHomeomorph
    have e : P.glued ⁻¹' ((fun a : P.cylDomain => P.glued a.1) '' U) = Subtype.val '' U := by
      ext a
      constructor
      · rintro ⟨c, hc, hca⟩
        exact ⟨c, hc, P.eq_of_mem_cylDomain c.2 hca⟩
      · rintro ⟨c, hc, rfl⟩
        exact ⟨c, hc, rfl⟩
    refine Eq.subst (motive := IsOpen) e.symm ?_
    exact P.cylDomain.2.isOpenMap_subtype_val U hU
  · refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun w => ⟨_,
      (Sheets.isOpen_index (Sheets.index w)).mem_nhds rfl, ?_⟩
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ fun U hU => ?_
    · refine continuous_iff_continuousAt.2 fun v => ?_
      have hc := ContinuousAt.comp (x := v)
        (K.continuousAt_discQ (i := Sheets.index w) (x := sheetPoint v.1) (Sheets.proj v.1).2)
        (f := fun u => sheetPoint u.1)
        ((continuous_sheetPoint _).comp continuous_subtype_val).continuousAt
      refine hc.congr (Eventually.of_forall fun u => ?_)
      show K.discQ (Sheets.index w) (sheetPoint u.1) =
        K.discQ (Sheets.index u.1) (sheetPoint u.1)
      rw [show Sheets.index u.1 = Sheets.index w from u.2]
    · intro u v h
      obtain ⟨h1, h2⟩ := K.discQ_injective (Sheets.proj u.1).2 (Sheets.proj v.1).2 h
      exact Subtype.ext (sheet_ext h1 h2)
    · convert K.isOpen_image_discQ (Sheets.index w)
        (isOpenMap_sheetPoint (ι := Fin P.num) (discDomain K.width) _
          ((Sheets.isOpen_index (Sheets.index w)).isOpenMap_subtype_val U hU))
        (by rintro _ ⟨z, -, rfl⟩; exact (Sheets.proj z).2) using 1
      rw [image_image, image_image]
      refine image_congr fun u _ => ?_
      show K.discQ (Sheets.index u.1) (sheetPoint u.1) =
        K.discQ (Sheets.index w) (sheetPoint u.1)
      rw [show Sheets.index u.1 = Sheets.index w from u.2]
  · refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun w => ⟨_,
      (Sheets.isOpen_index (Sheets.index w)).mem_nhds rfl, ?_⟩
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ fun U hU => ?_
    · refine continuous_iff_continuousAt.2 fun v => ?_
      have hc := ContinuousAt.comp (x := v)
        (K.continuousAt_seamQ (i := Sheets.index w) (x := sheetPoint v.1) (Sheets.proj v.1).2)
        (f := fun u => sheetPoint u.1)
        ((continuous_sheetPoint _).comp continuous_subtype_val).continuousAt
      refine hc.congr (Eventually.of_forall fun u => ?_)
      show K.seamQ (Sheets.index w) (sheetPoint u.1) =
        K.seamQ (Sheets.index u.1) (sheetPoint u.1)
      rw [show Sheets.index u.1 = Sheets.index w from u.2]
    · intro u v h
      obtain ⟨h1, h2⟩ := K.seamQ_injective (Sheets.proj u.1).2 (Sheets.proj v.1).2 h
      exact Subtype.ext (sheet_ext h1 h2)
    · convert K.isOpen_image_seamQ (Sheets.index w)
        (isOpenMap_sheetPoint (ι := Fin P.num) (seamDomain K.width) _
          ((Sheets.isOpen_index (Sheets.index w)).isOpenMap_subtype_val U hU))
        (by rintro _ ⟨z, -, rfl⟩; exact (Sheets.proj z).2) using 1
      rw [image_image, image_image]
      refine image_congr fun u _ => ?_
      show K.seamQ (Sheets.index u.1) (sheetPoint u.1) =
        K.seamQ (Sheets.index w) (sheetPoint u.1)
      rw [show Sheets.index u.1 = Sheets.index w from u.2]

/-- The charts of the glued cylinder. -/
@[implicit_reducible]
def chartedSpace : ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanSpace ℝ (Fin 2)))
    P.Glued :=
  K.isLocalHomeomorph_cover.chartedSpace K.surjective_cover

theorem hasContMDiffTransitions_cover :
    HasContMDiffTransitions ((𝓡∂ 1).prod (𝓡 2)) ∞ K.cover := fun x y h => by
  obtain ⟨φ, h1, h2, h3, -⟩ := K.exists_transition x y h
  exact ⟨φ, h1, h2, h3⟩

theorem isManifold :
    @IsManifold ℝ _ _ _ _ _ _ ((𝓡∂ 1).prod (𝓡 2)) ∞ P.Glued _ K.chartedSpace :=
  isManifold_chartedSpace _ _ K.hasContMDiffTransitions_cover

theorem isManifold_one :
    @IsManifold ℝ _ _ _ _ _ _ ((𝓡∂ 1).prod (𝓡 2)) 1 P.Glued _ K.chartedSpace :=
  letI := K.chartedSpace
  haveI := K.isManifold
  IsManifold.of_le (n := ∞) (by simp)

theorem isLocalDiffeomorph_cover :
    letI := K.chartedSpace
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞ K.cover :=
  isLocalDiffeomorph_chartedSpace _ _ K.hasContMDiffTransitions_cover

theorem exists_orientation :
    letI := K.chartedSpace
    haveI := K.isManifold_one
    ∃ o : Orientation ((𝓡∂ 1).prod (𝓡 2)) P.Glued, K.piecesOrientation.Preserves o K.cover := by
  let := K.chartedSpace
  have := K.isManifold_one
  exact (Orientation.existsUnique_preserves_of_isLocalDiffeomorph (n := ∞) (by simp)
    K.piecesOrientation K.isLocalDiffeomorph_cover K.surjective_cover fun x y h => by
      obtain ⟨φ, h1, h2, h3, h4⟩ := K.exists_transition x y h
      exact ⟨φ, h2, h3, h1.mdifferentiableAt (by simp), h4⟩).exists

/-- The orientation of the glued cylinder. -/
def orientation :
    letI := K.chartedSpace
    haveI := K.isManifold_one
    Orientation ((𝓡∂ 1).prod (𝓡 2)) P.Glued :=
  K.exists_orientation.choose

/-- The part of the cylinder where the projection is smooth: off the seam. -/
theorem mem_discZone_of_notMem {a : Icc (0 : ℝ) 1 × S.surface.carrier} (ha : a ∉ P.seam)
    (hc : a ∉ P.cylDomain) : ∃ i b, a ∈ K.discZone i b ∧ (a.1 : ℝ) = 1 := by
  obtain ⟨ht, hs⟩ : (a.1 : ℝ) = 1 ∧ a.2 ∈ P.closedCaps := not_not.1 hc
  obtain ⟨i, b, p, hp, hpa⟩ := P.exists_of_mem_closedCaps hs
  obtain ⟨hm, he⟩ := K.mem_region_of_hemisphere (i := i) hp
  rw [hpa] at hm he
  refine ⟨i, b, ⟨hm, ?_, by rw [ht, sub_self]; exact K.width_mem.1⟩, ht⟩
  rw [height, he]
  refine lt_of_le_of_ne hp.2 fun h0 => ha ⟨ht, ?_⟩
  exact mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨b, p, ⟨hp, eq_zero_of_side_mul_eq_zero h0.symm⟩, hpa⟩⟩

theorem contMDiffAt_discInv {i : Fin P.num} {b : Bool} {a : Icc (0 : ℝ) 1 × S.surface.carrier}
    (ha : a ∈ K.discZone i b) :
    ContMDiffAt ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞ (K.discInv i b) a := by
  refine ContMDiffAt.prodMk ?_ (K.contMDiffAt_planePart_coord ha.1)
  rw [contMDiffAt_iff_halfLineCoord_comp]
  refine ((contMDiffAt_const (c := (2 : ℝ))).add
    ((contMDiffAt_const (c := side b)).mul (contMDiffAt_oneSub a))).congr_of_eventuallyEq ?_
  refine Eventually.of_forall fun c => halfLineCoord_mk_of_nonneg ?_
  cases b <;> simp [side] <;> linarith [c.1.2.1, c.1.2.2]

theorem injective_mfderiv_subtypeVal_Icc (z : Icc (0 : ℝ) 1) :
    Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) z) := by
  have hp : Injective (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) :=
    fun v w h => by
      ext k
      rw [Subsingleton.elim k 0]
      exact h
  by_cases hz : (z : ℝ) < 1
  · rw [(hasMFDerivAt_subtypeVal_Icc_of_lt 0 1 hz).mfderiv]
    exact hp
  · rw [(hasMFDerivAt_subtypeVal_Icc_of_le 0 1 (not_lt.1 hz)).mfderiv]
    exact fun v w h => hp (neg_injective h)

theorem bijective_mfderiv_discInv {i : Fin P.num} {b : Bool}
    {a : Icc (0 : ℝ) 1 × S.surface.carrier} (ha : a ∈ K.discZone i b) :
    Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) (K.discInv i b) a) := by
  set J : Model → ℝ × S.surface.carrier :=
    fun x => (1 - side b * depth x, P.cap i b (discPoint b x.2))
  obtain ⟨h1, -, -⟩ := K.discInv_mem ha
  have hJ : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 2)) (𝓘(ℝ).prod (𝓡 2)) J (K.discInv i b a) :=
    ((contMDiffAt_const.sub (contMDiffAt_const.mul contMDiff_depth.contMDiffAt)).prodMk
      (ContMDiffAt.comp (f := fun x : Model => discPoint b x.2) _
        (K.contMDiffAt_cap i b _ (K.discPoint_mem_sphereCap h1))
        ((contMDiffAt_discPoint b h1.2).comp _ contMDiffAt_snd))).mdifferentiableAt
      (n := ∞) (by simp)
  have he : ∀ᶠ c in 𝓝 a, (J ∘ K.discInv i b) c = Prod.map Subtype.val id c := by
    filter_upwards [(K.isOpen_discZone i b).mem_nhds ha] with c hc
    obtain ⟨hm, hz, ht⟩ := hc
    obtain ⟨hp, hq⟩ := K.coord_mem i b c.2 hm
    refine Prod.ext ?_ ?_
    · show 1 - side b * (halfLineCoord (halfLineMk (2 + side b * (1 - (c.1 : ℝ)))) - 2) = _
      rw [halfLineCoord_mk_of_nonneg (by cases b <;> simp [side] <;>
        linarith [c.1.2.1, c.1.2.2]), add_sub_cancel_left, side_mul_side_mul, sub_sub_cancel]
      rfl
    · show P.cap i b (discPoint b (planePart (K.coord i b c.2))) = c.2
      rw [discPoint_planePart hp.1 hz.le, hq]
  have hd := (K.contMDiffAt_discInv ha).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hval : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) a.1 :=
    (contMDiff_subtypeVal_Icc (n := ∞) (x := (0 : ℝ)) (y := 1)).contMDiffAt.mdifferentiableAt
      (by simp)
  have hinj : Injective (mfderiv ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) (K.discInv i b) a) := by
    intro v w hvw
    have e : ∀ u, mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓘(ℝ).prod (𝓡 2)) (Prod.map Subtype.val id) a u =
        mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓘(ℝ).prod (𝓡 2)) J (K.discInv i b a)
          (mfderiv ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) (K.discInv i b) a u) := fun u =>
      (DFunLike.congr_fun (Filter.EventuallyEq.mfderiv_eq he).symm u).trans
        (mfderiv_comp_apply a hJ hd u)
    have h := (e v).trans ((congrArg _ hvw).trans (e w).symm)
    rw [mfderiv_prodMap hval mdifferentiableAt_id, mfderiv_id] at h
    exact Prod.ext (injective_mfderiv_subtypeVal_Icc a.1 (congrArg Prod.fst h))
      (congrArg Prod.snd h :)
  let L : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) :=
    (mfderiv ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) (K.discInv i b) a).toLinearMap
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := L)).1 hinj⟩

theorem preservesAt_discInv {i : Fin P.num} {b : Bool}
    {a : Icc (0 : ℝ) 1 × S.surface.carrier} (ha : a ∈ K.discZone i b) :
    ((Orientation.icc 0 1).prod S.surface.orientation).PreservesAt (-modelOrientation)
      (K.discInv i b) a := by
  refine Orientation.preservesAt_of_mem_closure ((K.contMDiffAt_discInv ha).of_le (by simp))
    (K.bijective_mfderiv_discInv ha) ?_
  refine closure_mono (s := {c | c ∈ K.discZone i b ∧ (c.1 : ℝ) < 1}) ?_ ?_
  · rintro c ⟨hc, hc1⟩
    obtain ⟨h1, h2, h3⟩ := K.discInv_mem hc
    have hd : 0 < side b * depth (K.discInv i b c) := lt_of_le_of_ne h2 fun h0 => by
      have h4 : ((discMap i b (K.discInv i b c)).1 : ℝ) < 1 := by rw [h3]; exact hc1
      simp [discMap, ← h0, coe_topHeight] at h4
    have hP := Orientation.PreservesAt.of_comp_right (ψ := K.discInv i b)
      (K.preservesAt_discMap (i := i) h1 hd)
      ((Orientation.preservesAt_id (-modelOrientation) _).congr_of_eventuallyEq ?_)
      ((K.contMDiffAt_discInv (h3.symm ▸ hc)).mdifferentiableAt (by simp))
      ((K.isLocalDiffeomorphAt_discMap (i := i) h1 hd).contMDiffAt.mdifferentiableAt (by simp))
    · show Orientation.PreservesAt _ _ _ c
      rw [← h3]
      exact hP
    · filter_upwards [(discDomain K.width).2.mem_nhds h1,
        (isOpen_lt continuous_const (continuous_const.mul continuous_depth)).mem_nhds hd]
        with y hy hy'
      exact (K.discMap_mem hy (le_of_lt hy')).2.symm
  · rw [mem_closure_iff_nhds]
    intro V hV
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1
      (inter_mem hV ((K.isOpen_discZone i b).mem_nhds ha))
    rcases a.1.2.2.lt_or_eq with h | h
    · exact ⟨a, mem_of_mem_nhds hV, ha, h⟩
    have hne : a.1 ∈ closure {t : Icc (0 : ℝ) 1 | (t : ℝ) < 1} := by
      rw [show a.1 = ⟨1, right_mem_Icc.2 zero_le_one⟩ from Subtype.ext h, closure_subtype]
      refine closure_mono (s := Ico (0 : ℝ) 1) ?_ ?_
      · exact fun t ht => mem_image_of_mem Subtype.val
          (show (⟨t, ht.1, ht.2.le⟩ : Icc (0 : ℝ) 1) ∈ {t : Icc (0 : ℝ) 1 | (t : ℝ) < 1} from ht.2)
      rw [closure_Ico zero_ne_one]
      exact right_mem_Icc.2 zero_le_one
    obtain ⟨t, ht, ht1⟩ := mem_closure_iff_nhds.1 hne A hA
    have hm := hAB (mk_mem_prod ht (mem_of_mem_nhds hB))
    exact ⟨(t, a.2), hm.1, hm.2, ht1⟩

theorem contMDiffAt_discQ_and_preservesAt {i : Fin P.num} {x : Model}
    (hx : x ∈ discDomain K.width) :
    letI := K.chartedSpace
    haveI := K.isManifold_one
    ContMDiffAt ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞ (K.discQ i) x ∧
      (-modelOrientation).PreservesAt K.orientation (K.discQ i) x := by
  let := K.chartedSpace
  have := K.isManifold
  have := K.isManifold_one
  set w : Sheets (Fin P.num) (discDomain K.width) := Sheets.mk i ⟨x, hx⟩
  have hπ := isLocalDiffeomorph_sheetPoint (discDomain K.width) w
  have hin : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞
      (fun z => (Sum.inr (Sum.inl z) : K.Pieces)) w :=
    IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorphAt_inl w) (isLocalDiffeomorphAt_inr _)
  have hev : ∀ᶠ z in 𝓝 w, K.cover (Sum.inr (Sum.inl z)) = K.discQ i (sheetPoint z) := by
    filter_upwards [eventually_index_eq w] with z hz'
    show K.discQ (Sheets.index z) (sheetPoint z) = K.discQ i (sheetPoint z)
    rw [hz']
    rfl
  have hq : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞ (K.discQ i) x :=
    isLocalDiffeomorphAt_of_comp_right (ψ := K.discQ i) (j := sheetPoint) hπ
      (isLocalDiffeomorphAt_congr_of_eventuallyEq
        (IsLocalDiffeomorphAt.comp _ _ hin (K.isLocalDiffeomorph_cover _)) hev)
  refine ⟨hq.contMDiffAt, ?_⟩
  refine Orientation.PreservesAt.of_comp_right (ψ := K.discQ i) (j := sheetPoint) (w := w)
    (preservesAt_sheetPoint (discDomain K.width) (-modelOrientation) w) ?_
    (hq.contMDiffAt.mdifferentiableAt (by simp)) (hπ.contMDiffAt.mdifferentiableAt (by simp))
  exact Orientation.PreservesAt.congr_of_eventuallyEq
    ((Orientation.preservesAt_comp_inl_iff _ _ _ (K.cover ∘ Sum.inr) _).2
      ((Orientation.preservesAt_comp_inr_iff _ _ _ K.cover _).2
        (Orientation.preserves_iff_forall_preservesAt.1 K.exists_orientation.choose_spec
          (Sum.inr (Sum.inl w))))) hev

theorem contMDiffAt_glued_and_preservesAt {a : Icc (0 : ℝ) 1 × S.surface.carrier}
    (ha : a ∉ P.seam) :
    letI := K.chartedSpace
    haveI := K.isManifold_one
    ContMDiffAt ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞ P.glued a ∧
      ((Orientation.icc 0 1).prod S.surface.orientation).PreservesAt K.orientation P.glued a := by
  let := K.chartedSpace
  have := K.isManifold
  have := K.isManifold_one
  have ho : ∀ x, K.piecesOrientation.PreservesAt K.orientation K.cover x :=
    Orientation.preserves_iff_forall_preservesAt.1 K.exists_orientation.choose_spec
  have hcd : ∀ x, MDifferentiableAt ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) K.cover x :=
    fun x => (K.isLocalDiffeomorph_cover x).contMDiffAt.mdifferentiableAt (by simp)
  by_cases hc : a ∈ P.cylDomain
  · have hv := isLocalDiffeomorph_subtype_val (I := (𝓡∂ 1).prod (𝓡 2)) (n := ∞) P.cylDomain
      ⟨a, hc⟩
    have hi := isLocalDiffeomorphAt_inl (I := (𝓡∂ 1).prod (𝓡 2)) (n := ∞)
      (M' := Sheets (Fin P.num) (discDomain K.width) ⊕ Sheets (Fin P.num) (seamDomain K.width))
      (⟨a, hc⟩ : P.cylDomain)
    have hqi : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞
        (P.glued ∘ Subtype.val) (⟨a, hc⟩ : P.cylDomain) :=
      IsLocalDiffeomorphAt.comp _ _ hi (K.isLocalDiffeomorph_cover _)
    have hq := isLocalDiffeomorphAt_of_comp_right hv hqi
    refine ⟨hq.contMDiffAt, ?_⟩
    refine Orientation.PreservesAt.of_comp_right (ψ := P.glued)
      (Orientation.preserves_iff_forall_preservesAt.1
        (Orientation.restrictOpens_preserves _ P.cylDomain) ⟨a, hc⟩) ?_
      (hq.contMDiffAt.mdifferentiableAt (by simp)) (hv.contMDiffAt.mdifferentiableAt (by simp))
    exact (Orientation.preservesAt_comp_inl_iff _ _ _ K.cover _).2 (ho (Sum.inl ⟨a, hc⟩))
  · obtain ⟨i, b, hz, -⟩ := K.mem_discZone_of_notMem ha hc
    obtain ⟨h1, h2, h3⟩ := K.discInv_mem hz
    obtain ⟨hqs, hqo⟩ := K.contMDiffAt_discQ_and_preservesAt (i := i) h1
    have hev : P.glued =ᶠ[𝓝 a] K.discQ i ∘ K.discInv i b := by
      filter_upwards [(K.isOpen_discZone i b).mem_nhds hz] with c hc'
      obtain ⟨k1, k2, k3⟩ := K.discInv_mem hc'
      show P.glued c = K.discQ i (K.discInv i b c)
      rw [K.discQ_eq k1 k2, k3]
    refine ⟨(hqs.comp a (K.contMDiffAt_discInv hz)).congr_of_eventuallyEq hev, ?_⟩
    exact Orientation.PreservesAt.congr_of_eventuallyEq (hqo.comp (K.preservesAt_discInv hz)
      (hqs.mdifferentiableAt (by simp))
      ((K.contMDiffAt_discInv hz).mdifferentiableAt (by simp))) hev.symm

theorem isBoundaryPoint_prod_iff {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N] (a : M × N) :
    (I.prod (𝓡 2)).IsBoundaryPoint a ↔ I.IsBoundaryPoint a.1 := by
  show a ∈ (I.prod (𝓡 2)).boundary (M × N) ↔ _
  rw [ModelWithCorners.boundary_of_boundaryless_right]
  exact ⟨fun h => h.1, fun h => ⟨h, mem_univ _⟩⟩

/-- The boundary of the glued cylinder: the bottom and the top off the open caps. -/
theorem isBoundaryPoint_glued (a : Icc (0 : ℝ) 1 × S.surface.carrier) :
    letI := K.chartedSpace
    ((𝓡∂ 1).prod (𝓡 2)).IsBoundaryPoint (P.glued a) ↔
      (a.1 : ℝ) = 0 ∨ ((a.1 : ℝ) = 1 ∧ a.2 ∉ P.openCaps) := by
  let := K.chartedSpace
  have := K.isManifold
  have := K.isManifold_one
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hcov : ∀ {X : Type} [TopologicalSpace X]
      [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanSpace ℝ (Fin 2))) X]
      [IsManifold ((𝓡∂ 1).prod (𝓡 2)) ∞ X] (ι : X → K.Pieces) (π : X → Model),
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞ ι →
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞ π → ∀ w : X,
      (((𝓡∂ 1).prod (𝓡 2)).IsBoundaryPoint (K.cover (ι w)) ↔ halfLineCoord (π w).1 = 0) := by
    intro X _ _ _ ι π hι hπ w
    have h1 := (Set.ext_iff.1 (IsLocalDiffeomorph.preimage_boundary (by simp)
      (fun x => IsLocalDiffeomorphAt.comp _ _ (hι x) (K.isLocalDiffeomorph_cover _) :
        IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞ (K.cover ∘ ι))) w)
    have h2 := Set.ext_iff.1 (IsLocalDiffeomorph.preimage_boundary (by simp) hπ) w
    refine (h1.trans h2.symm).trans ((isBoundaryPoint_prod_iff (π w)).trans ?_)
    exact mem_boundary_euclideanHalfSpace_iff _
  have hdisc : ∀ i (x : Model) (hx : x ∈ discDomain K.width),
      ¬ ((𝓡∂ 1).prod (𝓡 2)).IsBoundaryPoint (K.discQ i x) := fun i x hx => by
    refine (not_congr (hcov (fun z => Sum.inr (Sum.inl z)) sheetPoint
      (fun z => IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorphAt_inl z)
        (isLocalDiffeomorphAt_inr _)) (isLocalDiffeomorph_sheetPoint _)
      (Sheets.mk i ⟨x, hx⟩))).2 fun h => ?_
    have h' := (abs_lt.1 hx.1).1
    simp only [depth, show halfLineCoord x.1 = 0 from h] at h'
    linarith [K.width_le_half]
  have hseam : ∀ i (x : Model) (hx : x ∈ seamDomain K.width),
      ((𝓡∂ 1).prod (𝓡 2)).IsBoundaryPoint (K.seamQ i x) ↔ (seamPair x).1 = 0 := fun i x hx =>
    hcov (fun z => Sum.inr (Sum.inr z)) sheetPoint
      (fun z => IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorphAt_inr z)
        (isLocalDiffeomorphAt_inr _)) (isLocalDiffeomorph_sheetPoint _)
      (Sheets.mk i ⟨x, hx⟩)
  by_cases hc : a ∈ P.cylDomain
  · have h1 := (Set.ext_iff.1 (IsLocalDiffeomorph.preimage_boundary (by simp)
      (fun x => IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorphAt_inl x)
        (K.isLocalDiffeomorph_cover _) :
        IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞
          (fun z : P.cylDomain => K.cover (Sum.inl z)))) ⟨a, hc⟩)
    have h2 := Set.ext_iff.1 (IsLocalDiffeomorph.preimage_boundary (by simp)
      (isLocalDiffeomorph_subtype_val (I := (𝓡∂ 1).prod (𝓡 2)) (n := ∞) P.cylDomain)) ⟨a, hc⟩
    refine (h1.trans h2.symm).trans ((isBoundaryPoint_prod_iff a).trans ?_)
    show a.1 ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) ↔ _
    rw [boundary_Icc]
    simp only [mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro (h | h)
      · exact Or.inl (congrArg Subtype.val h)
      · have ht : (a.1 : ℝ) = 1 := congrArg Subtype.val h
        exact Or.inr ⟨ht, fun ho => hc ⟨ht, P.openCaps_subset_closedCaps ho⟩⟩
    · rintro (h | ⟨h, -⟩)
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)
  obtain ⟨ht, hs⟩ : (a.1 : ℝ) = 1 ∧ a.2 ∈ P.closedCaps := not_not.1 hc
  obtain ⟨i, b, p, hp, hpa⟩ := P.exists_of_mem_closedCaps hs
  obtain ⟨hm, he⟩ := K.mem_region_of_hemisphere (i := i) hp
  rw [hpa] at hm he
  rcases (show 0 ≤ K.height i b a.2 by rw [height, he]; exact hp.2).eq_or_lt with h0 | hpos
  · obtain ⟨h1, h2, h3, h4⟩ := K.seamInv_mem (i := i) (b := b) (a := a) ⟨hm, by
      rw [← h0, ht, sub_self]
      simpa [radius] using K.width_mem.1⟩
    have hb' : ((𝓡∂ 1).prod (𝓡 2)).IsBoundaryPoint (P.glued a) := by
      rw [← h3, ← K.seamQ_eq h1 h2, hseam i _ h1, h4, ← h0, ht, sub_self]
      simp [halveAngle, radius]
    refine iff_of_true hb' (Or.inr ⟨ht, fun ho => ?_⟩)
    exact (K.height_pos_of_mem_openCaps hm ho).ne h0
  · obtain ⟨h1, h2, h3⟩ := K.discInv_mem (i := i) (b := b) (a := a)
      ⟨hm, hpos, by rw [ht, sub_self]; exact K.width_mem.1⟩
    refine iff_of_false ?_ ?_
    · rw [← h3, ← K.discQ_eq h1 h2]
      exact hdisc i _ h1
    · rintro (h | ⟨-, h⟩)
      · rw [ht] at h
        exact one_ne_zero h
      · exact h (ArcPairs.openCaps_iff.2 ⟨i, b, p, hp, fun hz => by
          rw [height, he, hz, mul_zero] at hpos
          exact lt_irrefl _ hpos, hpa⟩)

end CapCharts

end DefectTQFT.FRS

end
