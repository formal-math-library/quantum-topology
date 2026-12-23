/-
Walls below the middle surface of a flow: thin slabs and one ribbon of orbits.
-/
import Canon.Bridge.Proofs.Heegaard.KnotFlowDisc
import Canon.Lemmas.FloerAnalysis.MOV.CrossingWord
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.SameSide.Slab

/-!
# Slabs and a ribbon of orbits as walls

Below a time above all tubes the middle discs of thin slabs about the saddles of index one are
walls.  On the level their neighbourhoods are thin bands about the cores and their coordinates
have the sign of the height in the bands.  An open set of feet missing these bands gives one more
wall, the ribbon of orbits over the zeros of a function on it.

## Main results

* `FloerAnalysis.MOV.exists_slabWalls`.
-/

noncomputable section

open Set Function Filter Real Canon Canon.HeegaardFlow.MiddleSurface
open scoped Manifold ContDiff Topology

namespace FloerAnalysis.MOV

variable {M : ClosedOrientedManifold 3} {H : HeegaardFlow M} {m : H.MiddleSurface}
  (B : m.SaddleBands) {c : ℝ}

/-- The level of a point of a slab is at most three quarters of its height. -/
theorem abs_slabLevel_div_le (w : SlabDomain) :
    |B.slabLevel w / B.thickness| ≤ 3 / 4 * |(w.2 : ℝ)| := by
  have hd := B.thickness_pos
  rw [abs_div, abs_of_pos hd, div_le_iff₀ hd, SaddleBands.slabLevel, SaddleBands.slabHeight,
    abs_mul, abs_mul, abs_of_pos (half_pos hd)]
  have hk : |(if ‖(w.1 : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 / 2 then
      2 * ‖(w.1 : EuclideanSpace ℝ (Fin 2))‖ else 1 / 2 + ‖(w.1 : EuclideanSpace ℝ (Fin 2))‖)| ≤
      3 / 2 := by
    have := mem_closedBall_zero_iff.1 w.1.2
    have := norm_nonneg (w.1 : EuclideanSpace ℝ (Fin 2))
    split_ifs <;> rw [abs_of_nonneg (by linarith)] <;> linarith
  calc |(w.2 : ℝ)| * (B.thickness / 2) * _ ≤ |(w.2 : ℝ)| * (B.thickness / 2) * (3 / 2) := by gcongr
    _ = _ := by ring

/-- A point of a slab in the collar lies over the band at the level of the point. -/
theorem exists_eq_band_of_slab_eq_collar {q : H.zeros 1} {w : SlabDomain}
    {y : m.surface.carrier} {t : ℝ} (h : B.slab q c w = m.collar (y, t)) :
    ∃ x, y = B.band q (x, tan (B.slabLevel w / B.thickness)) := by
  have hw : (w.1 : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h0 =>
    (m.mem_range_iff.1 (h ▸ mem_range_self _)).1 (B.slab_mem_lowGraph q c h0)
  rw [B.slab_eq_collar q c hw] at h
  obtain ⟨x, hx⟩ := exists_saddleTube_eq_axialPoint (B.radius_pos q)
    (B.abs_slabLevel_le_thickness w) B.thickness_pos (B.norm_rimVector q hw)
  refine ⟨x, ?_⟩
  have hf : m.foot (B.chartPoint q (B.slabLevel w) (B.rimVector q w.1)) = y :=
    (Prod.ext_iff.1 (m.injective h)).1
  rw [SaddleBands.band, chartFoot, hx, ← hf]
  rfl

/-- On the level a point of a slab lies at three quarters of its height. -/
theorem exists_eq_band_of_slab_eq_level (hc : B.IsAboveTubes c) {q : H.zeros 1} {w : SlabDomain}
    {y : m.surface.carrier} (h : B.slab q c w = m.collar (y, c)) :
    ∃ x, y = B.band q (x, tan (3 / 4 * (w.2 : ℝ))) := by
  obtain ⟨x, hx⟩ := exists_eq_band_of_slab_eq_collar B h
  refine ⟨x, ?_⟩
  have hn := (B.norm_eq_one_of_slab_eq_collar hc h).1
  rw [hx, SaddleBands.slabLevel, if_neg (by rw [hn]; norm_num), hn, SaddleBands.slabHeight]
  congr 3
  field_simp [B.thickness_pos.ne']
  ring

/-- The tangent takes small angles into a small interval. -/
theorem tan_mem_Ioo {a r : ℝ} (h : |a| < arctan r) : tan a ∈ Ioo (-r) r := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have hm : a ∈ Ioo (-(π / 2)) (π / 2) :=
    ⟨by linarith [arctan_lt_pi_div_two r], h2.trans (arctan_lt_pi_div_two r)⟩
  constructor
  · refine arctan_strictMono.lt_iff_lt.1 ?_
    rwa [arctan_neg, arctan_tan hm.1 hm.2]
  · refine arctan_strictMono.lt_iff_lt.1 ?_
    rwa [arctan_tan hm.1 hm.2]

/-- The thin slabs and the ribbon over the zeros of a function on an open set of feet which
misses thin bands are walls, on the level the bands and the set, with coordinates of the same
sign as the height in the bands and equal to the function. -/
theorem exists_slabWalls (hc : B.IsAboveTubes c) {n : ℕ} (e : Fin n ≃ H.zeros 1) {r : ℝ}
    (hr : 0 < r) (hr' : r < 1 / 4) {Sect : Set m.surface.carrier} (hSect : IsOpen Sect)
    {g : m.surface.carrier → ℝ} (hg : ContinuousOn g Sect)
    (hd : ∀ i, Disjoint Sect (B.band (e i) '' (univ ×ˢ Ioo (-r) r))) {Y : Set M.carrier}
    (hY : Y ⊆ m.sideBelow c)
    (hcl : IsClosed (Subtype.val ⁻¹' (m.collar '' ({y | y ∈ Sect ∧ g y = 0} ×ˢ univ)) : Set Y)) :
    ∃ W : Walls Y (Option (Fin n)), ∀ p (hp : m.collar (p, c) ∈ Y),
      (⟨_, hp⟩ ∈ W.nbhd none ↔ p ∈ Sect) ∧ W.coord none ⟨_, hp⟩ = g p ∧
        ∀ i, (⟨_, hp⟩ ∈ W.nbhd (some i) ↔ p ∈ B.band (e i) '' (univ ×ˢ Ioo (-r) r)) ∧
          ∀ x u, u ∈ Ioo (-r) r → p = B.band (e i) (x, u) →
            W.coord (some i) ⟨_, hp⟩ = 4 / 3 * arctan u := by
  have := m.connectedSpace
  set σ := 4 / 3 * arctan r with hσ
  have har : 0 < arctan r := arctan_pos.2 hr
  have har' : arctan r < 1 / 2 := by
    have h1 := Real.lt_tan (show (0 : ℝ) < 1 / 2 by norm_num) (by linarith [Real.pi_gt_three])
    refine lt_of_lt_of_eq (arctan_strictMono (show r < tan (1 / 2) by linarith)) ?_
    exact arctan_tan (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])
  have : CompactSpace SlabDomain := by
    have := isCompact_iff_compactSpace.1
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    have := isCompact_iff_compactSpace.1 (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
    infer_instance
  have hE : ∀ q, Topology.IsClosedEmbedding (B.slab q c) := fun q =>
    (B.continuous_slab q).isClosedEmbedding fun w w' h => (B.slab_injective q hc h).2
  let thin : H.zeros 1 → Set M.carrier := fun q => B.slab q c '' {w | |(w.2 : ℝ)| < σ}
  let nb : Option (Fin n) → Set Y := fun o => Subtype.val ⁻¹'
    o.elim (m.collar '' (Sect ×ˢ univ)) fun i => thin (e i)
  let co : Option (Fin n) → Y → ℝ := fun o x => o.elim (g (m.foot (x : M.carrier)))
    fun i => Function.extend (B.slab (e i) c) (fun w : SlabDomain => (w.2 : ℝ)) 0 (x : M.carrier)
  have hco : ∀ i (x : Y) w, B.slab (e i) c w = x → co (some i) x = w.2 := fun i x w hw => by
    show Function.extend (B.slab (e i) c) (fun w : SlabDomain => (w.2 : ℝ)) 0 (x : M.carrier) = _
    rw [← hw, (hE (e i)).injective.extend_apply]
  -- a thin slab misses the ribbon
  have hmiss : ∀ i, Disjoint (m.collar '' (Sect ×ˢ univ)) (thin (e i)) := fun i => by
    refine disjoint_left.2 ?_
    rintro _ ⟨⟨y, t⟩, ⟨hy, -⟩, rfl⟩ ⟨w, hw, he⟩
    obtain ⟨x, hx⟩ := exists_eq_band_of_slab_eq_collar B he
    refine disjoint_left.1 (hd i) hy ⟨_, ⟨trivial, tan_mem_Ioo ?_⟩, hx.symm⟩
    have hw' : |(w.2 : ℝ)| < σ := hw
    linarith [abs_slabLevel_div_le B w]
  have hcoord : ∀ o, ContinuousOn (co o) (nb o) := by
    refine Option.forall.2 ⟨fun x hx => ?_, fun i => ?_⟩
    · obtain ⟨⟨y, t⟩, ⟨hy, -⟩, hxy⟩ := hx
      have hr : (x : M.carrier) ∈ range m.collar := ⟨_, hxy⟩
      have hfoot : ContinuousAt m.foot (x : M.carrier) :=
        continuous_fst.continuousAt.comp (m.contMDiffAt_coords hr).continuousAt
      have hyf : m.foot (x : M.carrier) = y := by rw [← hxy, foot, coords_collar]
      exact (((hg.continuousAt (hSect.mem_nhds hy)).comp_of_eq hfoot hyf).comp
        continuousAt_subtype_val).continuousWithinAt
    · rw [continuousOn_iff_continuous_domRestrict]
      have hmem : ∀ x : nb (some i), ((x : Y) : M.carrier) ∈ range (B.slab (e i) c) := fun x =>
        let ⟨w, _, hw⟩ := x.2
        ⟨w, hw⟩
      let back : nb (some i) → SlabDomain := fun x =>
        (hE (e i)).isEmbedding.toHomeomorph.symm ⟨_, hmem x⟩
      have hback : Continuous back := (hE (e i)).isEmbedding.toHomeomorph.symm.continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
      refine ((continuous_subtype_val.comp continuous_snd).comp hback).congr fun x => ?_
      refine (hco i x _ ?_).symm
      exact congrArg Subtype.val ((hE (e i)).isEmbedding.toHomeomorph.apply_symm_apply ⟨_, hmem x⟩)
  have hopen : ∀ o, IsOpen (nb o) := by
    refine Option.forall.2 ⟨(m.isLocalDiffeomorph.isOpenMap _
      (hSect.prod isOpen_univ)).preimage continuous_subtype_val, fun i => ?_⟩
    obtain ⟨W, hW, hWeq⟩ := B.exists_isOpen_openSlab hc (e i)
    convert (hW.sdiff ((hE (e i)).isClosedMap {w | σ ≤ |(w.2 : ℝ)|}
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd).abs))).preimage
        (continuous_subtype_val (p := (· ∈ Y))) using 1
    ext x
    constructor
    · rintro ⟨w, hw, hwx⟩
      have hw1 : |(w.2 : ℝ)| < 1 := lt_trans hw (by linarith)
      refine ⟨(hWeq.subset ⟨w, hw1, hwx⟩).1, ?_⟩
      rintro ⟨w', hw', hwx'⟩
      obtain ⟨-, rfl⟩ := B.slab_injective (e i) hc (hwx.trans hwx'.symm)
      exact (show σ ≤ _ from hw').not_gt hw
    · rintro ⟨hxW, hxn⟩
      obtain ⟨w, -, hwx⟩ := hWeq.symm.subset ⟨hxW, hY x.2⟩
      exact ⟨w, show |(w.2 : ℝ)| < σ from not_le.1 fun h => hxn ⟨w, h, hwx⟩, hwx⟩
  refine ⟨⟨nb, co, hopen, ?_, hcoord, ?_⟩, fun p hp => ⟨?_, ?_, fun i => ⟨?_, ?_⟩⟩⟩
  · rintro (_ | i) (_ | j) hij
    · exact absurd rfl hij
    · exact (hmiss j).preimage _
    · exact (hmiss i).symm.preimage _
    · refine Disjoint.preimage _ (disjoint_left.2 ?_)
      rintro _ ⟨w, -, rfl⟩ ⟨w', -, h⟩
      exact hij (congrArg some (e.injective (B.slab_injective (e j) hc h).1).symm)
  · have hnone : ∀ x : Y, (x ∈ nb none ∧ co none x = 0) ↔
        x ∈ Subtype.val ⁻¹' (m.collar '' ({y | y ∈ Sect ∧ g y = 0} ×ˢ univ)) := fun x => by
      constructor
      · rintro ⟨⟨⟨y, t⟩, ⟨hy, -⟩, hxy⟩, h0⟩
        refine ⟨(y, t), ⟨⟨hy, ?_⟩, trivial⟩, hxy⟩
        change g (m.foot (x : M.carrier)) = 0 at h0
        rwa [← hxy, foot, coords_collar] at h0
      · rintro ⟨⟨y, t⟩, ⟨⟨hy, h0⟩, -⟩, hxy⟩
        refine ⟨⟨(y, t), ⟨hy, trivial⟩, hxy⟩, ?_⟩
        change g (m.foot (x : M.carrier)) = 0
        rwa [← hxy, foot, coords_collar]
    have hsome : ∀ i (x : Y), (x ∈ nb (some i) ∧ co (some i) x = 0) ↔
        x ∈ Subtype.val ⁻¹' (B.slab (e i) c '' {w | (w.2 : ℝ) = 0}) := fun i x => by
      constructor
      · rintro ⟨⟨w, -, hw⟩, h0⟩
        exact ⟨w, (hco i x w hw).symm.trans h0, hw⟩
      · rintro ⟨w, h0, hw⟩
        exact ⟨⟨w, show |(w.2 : ℝ)| < σ by rw [show (w.2 : ℝ) = 0 from h0, abs_zero]; positivity,
          hw⟩, (hco i x w hw).trans h0⟩
    convert hcl.union (isClosed_iUnion_of_finite fun i => ((hE (e i)).isClosedMap _
      (isClosed_eq (continuous_subtype_val.comp continuous_snd)
        (continuous_const (y := (0 : ℝ))))).preimage
        (continuous_subtype_val (p := (· ∈ Y)))) using 1
    ext x
    simp only [mem_ofPred_eq, Option.exists, hnone, hsome, mem_union, mem_iUnion, comp_apply]
  · refine ⟨?_, fun hy => ⟨(p, c), ⟨hy, trivial⟩, rfl⟩⟩
    rintro ⟨⟨y, t⟩, ⟨hy, -⟩, he⟩
    obtain rfl : y = p := (Prod.ext_iff.1 (m.injective he)).1
    exact hy
  · show g (m.foot (m.collar (p, c))) = g p
    rw [foot, coords_collar]
  · constructor
    · rintro ⟨w, hw, he⟩
      obtain ⟨x, hx⟩ := exists_eq_band_of_slab_eq_level B hc he
      refine ⟨_, ⟨trivial, tan_mem_Ioo ?_⟩, hx.symm⟩
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
      linarith [show |(w.2 : ℝ)| < σ from hw]
    · rintro ⟨⟨x, u⟩, ⟨-, hu⟩, rfl⟩
      obtain ⟨w, hw, hs⟩ : ∃ w, B.slab (e i) c w = m.collar (B.band (e i) (x, u), c) ∧
          (w.2 : ℝ) = 4 / 3 * arctan u := by
        have hau : |arctan u| < arctan r :=
          abs_lt.2 ⟨arctan_neg r ▸ arctan_strictMono hu.1, arctan_strictMono hu.2⟩
        obtain ⟨w, hw, hw1, -⟩ := B.exists_slab_eq_band (c := c) (e i) x (u := u) (hau.trans har')
        refine ⟨w, hw, ?_⟩
        obtain ⟨x', hx'⟩ := exists_eq_band_of_slab_eq_level B hc hw
        have hu' : u = tan (3 / 4 * (w.2 : ℝ)) :=
          ((B.isAnnularBand (e i)).injective_mod _ _ hx').1
        obtain ⟨h1, h2⟩ := abs_lt.1 hw1
        rw [hu', arctan_tan (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])]
        ring
      refine ⟨w, ?_, hw⟩
      show |(w.2 : ℝ)| < σ
      rw [hs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3), hσ]
      exact mul_lt_mul_of_pos_left
        (abs_lt.2 ⟨arctan_neg r ▸ arctan_strictMono hu.1, arctan_strictMono hu.2⟩) (by norm_num)
  · intro x u hu hpu
    subst hpu
    have hau : |arctan u| < arctan r :=
      abs_lt.2 ⟨arctan_neg r ▸ arctan_strictMono hu.1, arctan_strictMono hu.2⟩
    obtain ⟨w, hw, hw1, -⟩ := B.exists_slab_eq_band (c := c) (e i) x (u := u) (hau.trans har')
    show co (some i) _ = _
    rw [hco i ⟨_, hp⟩ w hw]
    obtain ⟨x', hx'⟩ := exists_eq_band_of_slab_eq_level B hc hw
    have hu' : u = tan (3 / 4 * (w.2 : ℝ)) := ((B.isAnnularBand (e i)).injective_mod _ _ hx').1
    obtain ⟨h1, h2⟩ := abs_lt.1 hw1
    rw [hu', arctan_tan (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])]
    ring

end FloerAnalysis.MOV

end
