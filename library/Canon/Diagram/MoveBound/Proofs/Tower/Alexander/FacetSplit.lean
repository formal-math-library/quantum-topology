/-
A disc on the boundary of a tetrahedron carried onto a facet.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Discs
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.SphereChart
import Canon.Diagram.MoveBound.Proofs.Tower.SimplexExtension
import Canon.Lemmas.LowDimensionalTopology.Tower.Plane.LoopPolygon
import Canon.Lemmas.LowDimensionalTopology.Tower.Plane.PolygonDisc

/-!
# A disc on the boundary of a tetrahedron carried onto a facet

If a straightened disc and a second disc with the same rim make up the boundary of a tetrahedron,
the second is straightened too, with polynomially many pieces: in a chart it is the cell of a
polygon.  So a homeomorphism of space with polynomially many pieces keeps the tetrahedron and
carries the first disc onto one facet and the second onto the other three.

## Main definitions

* `LowDimensionalTopology.Tower.facetUnion`: the union of the facets opposite some corners.

## Main results

* `LowDimensionalTopology.Tower.exists_isStraightened_complement`.
* `LowDimensionalTopology.Tower.exists_facetSplit`.
-/

open Set

noncomputable section

namespace LowDimensionalTopology.Tower

open Plane

/-- The points of a simplex on the facets opposite the given corners. -/
def facetUnion {ι : Type*} (c : AffineBasis ι ℝ Space3) (Q : Finset ι) : Set Space3 :=
  {x | (∀ i, 0 ≤ c.coord i x) ∧ ∃ q ∈ Q, c.coord q x = 0}

/-- A homeomorphism of space carries a straightened cell to one. -/
theorem IsStraightened.image {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K L : ℕ}
    {b : AffineBasis ι ℝ E} {A Z : Set Space3} (hA : IsStraightened K b A Z)
    (g : Space3 ≃ₜ Space3) (hg : HasPieces L g) :
    IsStraightened (L * K) b (g '' A) (g '' Z) := by
  obtain ⟨hZ, h, hi, hinv, hbij, hrim, hc, hic, hp, hip⟩ := hA
  have hback : MapsTo g.symm (g '' A) A := by
    rintro _ ⟨x, hx, rfl⟩
    rwa [g.symm_apply_apply]
  refine ⟨image_mono hZ, h ∘ g.symm, g ∘ hi, ⟨?_, ?_⟩,
    hbij.comp ⟨hback, g.symm.injective.injOn, fun x hx => ⟨g x, mem_image_of_mem g hx,
      g.symm_apply_apply x⟩⟩,
    ?_, hc.comp g.symm.continuous.continuousOn hback, g.continuous.comp_continuousOn hic, ?_,
    HasPiecesOn.comp hg hip (mapsTo_univ _ _)⟩
  · rintro _ ⟨x, hx, rfl⟩
    simp [hinv.left hx]
  · intro y hy
    simp [hinv.right hy]
  · rw [← hrim, image_image]
    simp
  · exact (hp.comp (hg.symm.mono_set (subset_univ _)) hback).mono (Nat.mul_comm _ _).le

/-- **The complementary disc is straightened.** -/
theorem exists_isStraightened_complement {K : ℕ} (c : AffineBasis (Fin 4) ℝ Space3)
    {b : AffineBasis (Fin 3) ℝ ℂ} {A X Z : Set Space3} (hA : IsStraightened K b A Z)
    (hX : IsDiscWithRim X Z) (hXA : X ∩ A = Z)
    (hun : X ∪ A = frontier (convexHull ℝ (range c))) :
    IsStraightened (84 * (2 * (84 * (K * 9)) ^ 2 + 2) ^ 2) b X Z := by
  have hXc : IsCompact X := hX.isCompact
  have hAc : IsCompact A := hA.isCompact
  obtain ⟨hZA, h, hi, hinv, hbij, hrim, hc, hic, hp, hip⟩ := hA
  have hfr : frontier (convexHull ℝ (range b)) ⊆ convexHull ℝ (range b) :=
    ((finite_range b).isCompact_convexHull ℝ).isClosed.frontier_subset
  -- a point of the first disc off the second
  have hne : (Xᶜ ∩ frontier (convexHull ℝ (range c))).Nonempty := by
    obtain ⟨y, hy⟩ : (interior (convexHull ℝ (range b))).Nonempty :=
      ⟨_, b.centroid_mem_interior_convexHull⟩
    obtain ⟨x, hxA, rfl⟩ := hbij.surjOn (interior_subset hy)
    refine ⟨x, fun hxX => ?_, hun ▸ .inr hxA⟩
    have : h x ∈ frontier (convexHull ℝ (range b)) :=
      hrim ▸ mem_image_of_mem h (hXA ▸ ⟨hxX, hxA⟩)
    exact this.2 hy
  obtain ⟨B, D, ψ, ψi, hDC, hCD, hD, hψ, hψb, hψc, hψic, hψp, hψip, hψint⟩ :=
    exists_sphereChart c hXc.isClosed.isOpen_compl hne
  have hXD : X ⊆ D := fun x hx =>
    (hCD (hun ▸ .inl hx)).resolve_right fun h => h hx
  have hZX : Z ⊆ X := hX.rim_subset
  -- the rim in the chart is a polygon
  obtain ⟨τ, hτp, hτc, hτ01, hτi, hτim⟩ := exists_triangleLoop b
  have hτm : MapsTo τ (Icc 0 1) (frontier (convexHull ℝ (range b))) := fun s hs =>
    hτim ▸ mem_image_of_mem τ hs
  have hiZ : MapsTo hi (frontier (convexHull ℝ (range b))) Z := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := hrim.symm ▸ hy
    rwa [hinv.left (hZA hx)]
  have hZD : MapsTo hi (frontier (convexHull ℝ (range b))) D := fun y hy => hXD (hZX (hiZ hy))
  obtain ⟨m, v, hv, hm, hchain⟩ := exists_isSimple_of_loop (θ := ψ ∘ hi ∘ τ)
    (hψp.comp ((hip.mono_set hfr).comp hτp hτm) (hZD.comp hτm))
    (hψc.comp ((hic.mono hfr).comp hτc hτm) (hZD.comp hτm))
    (by simp [hτ01])
    (fun s hs r hr e => hτi hs hr ((hinv.symm.left.injOn)
      (hfr (hτm (Ico_subset_Icc_self hs))) (hfr (hτm (Ico_subset_Icc_self hr)))
      (hψ.left.injOn (hZD (hτm (Ico_subset_Icc_self hs)))
        (hZD (hτm (Ico_subset_Icc_self hr))) e)))
  have hiZ' : hi '' frontier (convexHull ℝ (range b)) = Z := by
    rw [← hrim, image_image]
    exact (image_congr fun x hx => hinv.left (hZA hx)).trans (image_id' Z)
  have hchain' : chain v 0 m = ψ '' Z := by
    rw [hchain, image_comp, image_comp, hτim, hiZ']
  -- the image of the disc is the cell
  set H := convexHull ℝ (range B)
  have hXint : MapsTo ψ X (interior H) := fun x hx => hψint x (hXD hx) fun h => h hx
  have hopen : IsOpen (ψ '' (X \ Z)) := by
    have heq : ψ '' (X \ Z) = interior H ∩ ψi ⁻¹' Aᶜ := by
      ext y
      constructor
      · rintro ⟨x, ⟨hx, hxZ⟩, rfl⟩
        refine ⟨hXint hx, ?_⟩
        rw [mem_preimage, hψ.left (hXD hx)]
        exact fun hxA => hxZ (hXA ▸ ⟨hx, hxA⟩)
      · rintro ⟨hy, hyA⟩
        obtain ⟨x, hx, rfl⟩ := hψb.surjOn (interior_subset hy)
        rw [mem_preimage, hψ.left hx] at hyA
        have hxX : x ∈ X := (show x ∈ X ∪ A from hun.symm ▸ hDC hx).resolve_right hyA
        exact ⟨x, ⟨hxX, fun hxZ => hyA (hZA hxZ)⟩, rfl⟩
    rw [heq]
    exact (hψic.mono interior_subset).isOpen_inter_preimage isOpen_interior
      hAc.isClosed.isOpen_compl
  obtain ⟨hconn, -⟩ := hX.isConnected_diff
  have hcell : ψ '' X = Jordan.cell (chain v 0 m) := by
    have hin : Jordan.inside (chain v 0 m) = ψ '' (X \ Z) := by
      refine hv.isJordanCurve.inside_eq_of_frontier_subset hopen
        (hconn.image ψ (hψc.mono (sdiff_subset.trans hXD)))
        ((hXc.image_of_continuousOn (hψc.mono hXD)).isBounded.subset (image_mono sdiff_subset))
        (fun y hy => ?_) ?_
      · rw [hopen.frontier_eq] at hy
        obtain ⟨x, hx, rfl⟩ := closure_minimal (image_mono sdiff_subset)
          (hXc.image_of_continuousOn (hψc.mono hXD)).isClosed hy.1
        rw [hchain']
        exact mem_image_of_mem ψ (by_contra fun hxZ => hy.2 (mem_image_of_mem ψ ⟨hx, hxZ⟩))
      · rw [hchain', disjoint_left]
        rintro _ ⟨x, hx, rfl⟩ ⟨z, hz, e⟩
        exact hx.2 (hψb.injOn (hXD (hZX hz)) (hXD hx.1) e ▸ hz)
    rw [Jordan.cell, hin, hchain', ← image_union, sdiff_union_of_subset hZX]
  -- the chart and the cell map together
  obtain ⟨-, g, gi, hg, hgb, hgrim, hgc, hgic, hgp, hgip⟩ := hv.isStraightened b
  rw [← hcell] at hg hgb hgc hgp
  rw [hchain'] at hgrim
  have hback : MapsTo gi (convexHull ℝ (range b)) H := fun y hy => by
    obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hgb.surjOn hy
    rw [hg.left (mem_image_of_mem ψ hx)]
    exact hψb.mapsTo (hXD hx)
  have hψX : MapsTo ψ X (ψ '' X) := mapsTo_image ψ X
  have hm' : (m - 2) ^ 2 ≤ (2 * (84 * (K * 9)) ^ 2 + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  refine ⟨hZX, g ∘ ψ, ψi ∘ gi, ⟨fun x hx => ?_, fun y hy => ?_⟩,
    hgb.comp (hψb.injOn.mono hXD).bijOn_image, by rw [image_comp, hgrim],
    hgc.comp (hψc.mono hXD) hψX, hψic.comp hgic hback, ?_, ?_⟩
  · simp only [Function.comp_apply]
    rw [hg.left (mem_image_of_mem ψ hx), hψ.left (hXD hx)]
  · simp only [Function.comp_apply]
    rw [hψ.right (hback hy), hg.right hy]
  · exact (hgp.comp (hψp.mono_set hXD) hψX).mono
      ((Nat.mul_comm _ _).trans_le (Nat.mul_le_mul_left _ hm'))
  · exact (hψip.comp hgip hback).mono (Nat.mul_le_mul_left _ hm')

/-- One facet is straightened by the projection. -/
theorem isStraightened_lowerFacet (c : AffineBasis (Fin 4) ℝ Space3)
    (b : AffineBasis (Fin 3) ℝ ℂ) :
    IsStraightened 1 b (facetUnion c {3}) (facetUnion c {3} ∩ facetUnion c {3}ᶜ) := by
  have hmem : ∀ x, x ∈ facetUnion c {3} ↔ (∀ i, 0 ≤ c.coord i x) ∧ c.coord 3 x = 0 := fun x => by
    simp [facetUnion]
  have hlift : ∀ y ∈ convexHull ℝ (range b), lowerLift c b y ∈ facetUnion c {3} := fun y hy => by
    rw [b.convexHull_eq_nonneg_coord] at hy
    obtain ⟨hc, hc3⟩ := coord_lowerLift c b y
    refine (hmem _).2 ⟨fun i => ?_, hc3⟩
    induction i using Fin.lastCases with
    | last => exact hc3.ge
    | cast i => rw [hc]; exact hy i
  refine ⟨inter_subset_left, facetProjection c b, lowerLift c b, ⟨fun x hx =>
    lowerLift_facetProjection c b ((hmem x).1 hx).2, fun y _ => facetProjection_lowerLift c b y⟩,
    ⟨fun x hx => facetProjection_mem c b hx.1, ?_, fun y hy => ⟨_, hlift y hy,
      facetProjection_lowerLift c b y⟩⟩, ?_,
    (facetProjection c b).continuous_of_finiteDimensional.continuousOn,
    (lowerLift c b).continuous_of_finiteDimensional.continuousOn,
    hasPiecesOn_affine _ _, hasPiecesOn_affine _ _⟩
  · intro x hx x' hx' e
    rw [← lowerLift_facetProjection c b ((hmem x).1 hx).2, e,
      lowerLift_facetProjection c b ((hmem x').1 hx').2]
  · ext y
    rw [mem_frontier_iff_coord]
    constructor
    · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
      obtain ⟨hn, j, hj, hj0⟩ := hx'
      induction j using Fin.lastCases with
      | last => exact absurd hj (by simp [Fin.last])
      | cast j =>
        refine ⟨fun i => ?_, j, ?_⟩ <;> rw [coord_facetProjection, ((hmem x).1 hx).2] <;> simp
        exacts [hn _, hj0]
    · rintro ⟨hn, j, hj⟩
      have hy : y ∈ convexHull ℝ (range b) := b.convexHull_eq_nonneg_coord ▸ hn
      refine ⟨lowerLift c b y, ⟨hlift y hy, (hlift y hy).1, j.castSucc, ?_, ?_⟩,
        facetProjection_lowerLift c b y⟩
      · simp [Fin.ext_iff]
        omega
      · rw [(coord_lowerLift c b y).1, hj]

/-- Three facets are straightened by the projection. -/
theorem isStraightened_upperFacets (c : AffineBasis (Fin 4) ℝ Space3)
    (b : AffineBasis (Fin 3) ℝ ℂ) :
    IsStraightened 3 b (facetUnion c {3}ᶜ) (facetUnion c {3} ∩ facetUnion c {3}ᶜ) := by
  have hup : ∀ x ∈ facetUnion c {3}ᶜ, upperLift c b (facetProjection c b x) = x := by
    rintro x ⟨hn, j, hj, hj0⟩
    induction j using Fin.lastCases with
    | last => exact absurd hj (by simp [Fin.last])
    | cast j => exact upperLift_facetProjection c b hn hj0
  have hlift : ∀ y ∈ convexHull ℝ (range b), upperLift c b y ∈ facetUnion c {3}ᶜ := fun y hy => by
    rw [b.convexHull_eq_nonneg_coord] at hy
    obtain ⟨hc, hc3⟩ := coord_upperLift c b y
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun i => b.coord i y
    refine ⟨fun i => ?_, j.castSucc, by simp [Fin.ext_iff]; omega, by rw [hc, hj, sub_self]⟩
    induction i using Fin.lastCases with
    | last =>
      show 0 ≤ c.coord 3 _
      rw [hc3]
      exact mul_nonneg (by norm_num) (Finset.le_inf' _ _ fun i _ => hy i)
    | cast i => rw [hc]; exact sub_nonneg.2 (Finset.inf'_le _ (Finset.mem_univ i))
  have hcont : Continuous (upperLift c b) := by
    have hm : Continuous fun y => Finset.univ.inf' Finset.univ_nonempty fun i => b.coord i y :=
      Continuous.finset_inf'_apply _ fun i _ => (b.coord i).continuous_of_finiteDimensional
    exact (continuous_finsetSum _ fun i _ =>
      ((b.coord i).continuous_of_finiteDimensional.sub hm).smul continuous_const).add
        ((continuous_const.mul hm).smul continuous_const)
  refine ⟨inter_subset_right, facetProjection c b, upperLift c b, ⟨hup,
    fun y _ => facetProjection_upperLift c b y⟩,
    ⟨fun x hx => facetProjection_mem c b hx.1, fun x hx x' hx' e => by
      rw [← hup x hx, e, hup x' hx'],
      fun y hy => ⟨_, hlift y hy, facetProjection_upperLift c b y⟩⟩, ?_,
    (facetProjection c b).continuous_of_finiteDimensional.continuousOn, hcont.continuousOn,
    (hasPiecesOn_affine _ _).mono (by norm_num), hasPiecesOn_upperLift c b _⟩
  obtain ⟨-, _, _, -, -, hrim, -⟩ := isStraightened_lowerFacet c b
  refine Subset.antisymm ?_ ?_
  · rw [image_subset_iff]
    rintro x ⟨⟨hn, q, hq, hq0⟩, _, j, hj, hj0⟩
    obtain rfl := Finset.mem_singleton.1 hq
    rw [mem_preimage, mem_frontier_iff_coord]
    induction j using Fin.lastCases with
    | last => exact absurd hj (by simp [Fin.last])
    | cast j =>
      refine ⟨fun i => ?_, j, ?_⟩ <;> rw [coord_facetProjection, hq0] <;> simp
      exacts [hn _, hj0]
  · intro y hy
    rw [mem_frontier_iff_coord] at hy
    obtain ⟨hn, j, hj⟩ := hy
    obtain ⟨hc, hc3⟩ := coord_upperLift c b y
    have hm : (Finset.univ.inf' Finset.univ_nonempty fun i => b.coord i y) = 0 :=
      le_antisymm ((Finset.inf'_le _ (Finset.mem_univ j)).trans_eq hj)
        (Finset.le_inf' _ _ fun i _ => hn i)
    have hu := hlift y (b.convexHull_eq_nonneg_coord ▸ hn)
    exact ⟨upperLift c b y, ⟨⟨hu.1, 3, by simp, by rw [hc3, hm, mul_zero]⟩, hu⟩,
      facetProjection_upperLift c b y⟩

/-- **The disc goes onto a facet**, the other onto the other three. -/
theorem exists_facetSplit {K : ℕ} (hK : 1 ≤ K) (c : AffineBasis (Fin 4) ℝ Space3)
    {b : AffineBasis (Fin 3) ℝ ℂ} {A X Z : Set Space3} (hA : IsStraightened K b A Z)
    (hX : IsDiscWithRim X Z) (hXA : X ∩ A = Z)
    (hun : X ∪ A = frontier (convexHull ℝ (range c))) :
    ∃ G : Space3 ≃ₜ Space3,
      HasPieces (20 * (K + 3 * (84 * (2 * (84 * (K * 9)) ^ 2 + 2) ^ 2) ^ 4 * K)) G ∧
      G '' A = facetUnion c {3} ∧ G '' X = facetUnion c {3}ᶜ ∧
      G '' convexHull ℝ (range c) = convexHull ℝ (range c) := by
  set L := 84 * (2 * (84 * (K * 9)) ^ 2 + 2) ^ 2
  have hL3 : 3 ≤ L := le_trans (by norm_num) (Nat.le_mul_of_pos_right 84 (by positivity))
  have hXs : IsStraightened L b X Z := exists_isStraightened_complement c hA hX hXA hun
  have hAc := hA.isCompact
  obtain ⟨hZA, h, hi, hinv, hbij, hrim, hc, hic, hp, hip⟩ := hA
  obtain ⟨-, P, Pi, hPinv, hPbij, hPrim, hPc, hPic, hPp, hPip⟩ := isStraightened_lowerFacet c b
  set R := facetUnion c {3} ∩ facetUnion c {3}ᶜ
  have hfA : BijOn (Pi ∘ h) A (facetUnion c {3}) := (hPbij.symm hPinv.symm).comp hbij
  have hfZ : (Pi ∘ h) '' Z = R := by
    rw [image_comp, hrim, ← hPrim, image_image]
    exact (image_congr fun x hx => hPinv.left hx.1).trans (image_id' R)
  obtain ⟨fX, hfXp, hfXc, hfXb, hfXeq⟩ := hXs.exists_extension
    ((isStraightened_upperFacets c b).mono hL3) (g := Pi ∘ h)
    ((hPip.comp (hp.mono_set hZA) (hbij.mapsTo.mono_left hZA)).mono (one_mul K).le)
    ((hPic.comp hc hbij.mapsTo).mono hZA)
    (show BijOn (Pi ∘ h) Z R by rw [← hfZ]; exact (hfA.injOn.mono hZA).bijOn_image)
  obtain ⟨F, hFp, hFc, hFb, hFA, hFX⟩ := exists_glue_pair hAc.isClosed hX.isCompact.isClosed
    ((hPip.comp hp hbij.mapsTo).mono (one_mul K).le) hfXp (hPic.comp hc hbij.mapsTo) hfXc hfA hfXb
    (fun x hx => (hfXeq (hXA ▸ ⟨hx.2, hx.1⟩)).symm) (by rw [inter_comm, hXA, hfZ])
  set C := convexHull ℝ (range c)
  have hfr : facetUnion c {3} ∪ facetUnion c {3}ᶜ = frontier C := by
    ext x
    rw [mem_frontier_iff_coord]
    constructor
    · rintro (⟨hn, i, -, hi⟩ | ⟨hn, i, -, hi⟩) <;> exact ⟨hn, i, hi⟩
    · rintro ⟨hn, i, hi⟩
      by_cases h3 : i = 3
      · exact .inl ⟨hn, i, by simp [h3], hi⟩
      · exact .inr ⟨hn, i, by simp [h3], hi⟩
  rw [union_comm A X, hun] at hFp hFc hFb
  rw [hfr] at hFb
  have hball : IsStraightened 1 c C (frontier C) :=
    ⟨((finite_range c).isCompact_convexHull ℝ).isClosed.frontier_subset, id, id,
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩, bijOn_id _, image_id _, continuousOn_id, continuousOn_id,
      hasPiecesOn_affine (AffineMap.id ℝ Space3) _, hasPiecesOn_affine (AffineMap.id ℝ Space3) _⟩
  obtain ⟨f, hfp, hfc, hfb, hfeq⟩ := hball.exists_extension hball hFp hFc hFb
  obtain ⟨G, hG, hGf⟩ := exists_homeomorph_extension c hfc hfb (hFb.congr hfeq.symm) hfp
  refine ⟨G, hG.mono (le_of_eq (by simp [Fintype.card_fin]; ring)), ?_, ?_, ?_⟩
  · rw [← hfA.image_eq]
    refine image_congr fun x hx => ?_
    have hxC : x ∈ frontier C := hun ▸ .inr hx
    rw [hGf (hball.1 hxC), hfeq hxC, hFA hx]
  · rw [← hfXb.image_eq]
    refine image_congr fun x hx => ?_
    have hxC : x ∈ frontier C := hun ▸ .inl hx
    rw [hGf (hball.1 hxC), hfeq hxC, hFX hx]
  · rw [hGf.image_eq, hfb.image_eq]

end LowDimensionalTopology.Tower
