/-
A clasper is not homotopic to its half-twist.
-/
import Canon.Lemmas.ComplementaryLemmas.Clasper.CrossingSign
import Canon.Lemmas.ComplementaryLemmas.Clasper.EdgeRegion
import Canon.Lemmas.Clasper.CarriedOnto
import Canon.Lemmas.Clasper.HalfTwistedEdge

/-!
# The edge between two disk-leaves and its half-twist are not homotopic

## Main results

* `ComplementaryLemmas.Clasper.isPlanarModel_periodicEdge`,
  `ComplementaryLemmas.Clasper.isPlanarModel_twistedEdge`: planar models of the surface of the edge between
  two disk-leaves and of the surface of this edge with one half-twist.
* `ComplementaryLemmas.Clasper.not_isDeformationRel_periodicEdge_twistedEdge`: **an edge is not homotopic to
  its half-twist**: the periodic lines cross the two disk-leaves of the edge from the same side of its
  surface, and those of the half-twisted edge from different sides.
-/

namespace ComplementaryLemmas.Clasper

open Set _root_.Clasper _root_.Clasper.TreeClasper
open scoped Manifold ContDiff Topology

/-- The periodic lines lie over countably many points of the plane. -/
theorem countable_snd_periodicLines : (Prod.snd '' periodicLines).Countable := by
  refine (countable_range fun n : ℤ => (26 / 5 : ℂ) * n).mono ?_
  rintro _ ⟨p, ⟨n, hn⟩, rfl⟩
  exact ⟨n, hn.symm⟩

/-- The surface of the edge between two disk-leaves is the region of an edge at height `0`. -/
theorem mem_carrier_periodicEdge_iff {p : ℝ × ℂ} :
    p ∈ periodicEdge.carrier ↔ p.1 = 0 ∧ p.2 ∈ edgeRegion := by
  rw [carrier_periodicEdge]
  have key : p.1 = 0 → ((0 : ℝ), p.2) = p := fun h0 => Prod.ext h0.symm rfl
  constructor
  · intro h
    have h0 : p.1 = 0 := (periodicEdge_carrier_subset (by rwa [carrier_periodicEdge])).1
    refine ⟨h0, ?_⟩
    rw [edgeRegion, mem_ofPred_eq, key h0]
    exact h
  · rintro ⟨h0, h⟩
    rw [edgeRegion, mem_ofPred_eq, key h0] at h
    exact h

/-- The surface of the edge between two disk-leaves in its planar model. -/
theorem isPlanarModel_periodicEdge :
    IsPlanarModel periodicEdge.carrier edgeRegion (fun z => (0, z)) Prod.snd where
  contDiffOn := (contDiff_const.prodMk contDiff_id).contDiffOn
  contDiffOn_inv := contDiff_snd.contDiffOn
  mem z hz := ⟨mem_carrier_periodicEdge_iff.2 ⟨rfl, hz⟩, rfl⟩
  mem_inv y hy := by
    obtain ⟨h0, h⟩ := mem_carrier_periodicEdge_iff.1 hy
    exact ⟨h, Prod.ext h0.symm rfl⟩
  isPreconnected := isPreconnected_interior_edgeRegion

/-- The surface of the edge with one half-twist in its planar model. -/
theorem isPlanarModel_twistedEdge :
    IsPlanarModel twistedEdge.carrier edgeRegion (fun z => twistMap (0, z))
      (fun p => (turnMap (fun x => -edgeTwistAngle x) p).2) where
  contDiffOn := ((contDiff_turnMap contDiff_edgeTwistAngle).comp
    (contDiff_const.prodMk contDiff_id)).contDiffOn
  contDiffOn_inv := (contDiff_snd.comp (contDiff_turnMap contDiff_edgeTwistAngle.neg)).contDiffOn
  mem z hz := by
    refine ⟨?_, ?_⟩
    · rw [carrier_twistedEdge]
      exact mem_image_of_mem _ (mem_carrier_periodicEdge_iff.2 ⟨rfl, hz⟩)
    · show (turnMap (fun x => -edgeTwistAngle x) (turnMap edgeTwistAngle (0, z))).2 = z
      rw [turnMap_neg_turnMap]
  mem_inv y hy := by
    rw [carrier_twistedEdge] at hy
    obtain ⟨p, hp, rfl⟩ := hy
    obtain ⟨h0, h⟩ := mem_carrier_periodicEdge_iff.1 hp
    have e : turnMap (fun x => -edgeTwistAngle x) (twistMap p) = p := turnMap_neg_turnMap _ p
    refine ⟨?_, ?_⟩
    · show (turnMap (fun x => -edgeTwistAngle x) (twistMap p)).2 ∈ edgeRegion
      rwa [e]
    · show twistMap (0, (turnMap (fun x => -edgeTwistAngle x) (twistMap p)).2) = twistMap p
      rw [e]
      exact congrArg twistMap (Prod.ext h0.symm rfl)
  isPreconnected := isPreconnected_interior_edgeRegion

/-- The lines cross the edge between two disk-leaves from the same side everywhere. -/
theorem planarJacobian_periodicEdge (z : ℂ) : planarJacobian (fun z => (0, z)) z = 1 := by
  rw [planarJacobian_eq (hasFDerivAt_id (𝕜 := ℝ) z)]
  exact LinearMap.det_id

/-- The lines cross the first disk-leaf of the half-twisted edge from the side from which they cross
the edge without the half-twist. -/
theorem planarJacobian_twistedEdge_zero : planarJacobian (fun z => twistMap (0, z)) 0 = 1 := by
  have h : HasFDerivAt (fun z : ℂ => (twistMap (0, z)).2) (ContinuousLinearMap.id ℝ ℂ) 0 := by
    refine (hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ)).congr_of_eventuallyEq ?_
    have hc : Continuous fun z : ℂ => z.re := Complex.continuous_re
    filter_upwards [hc.continuousAt.eventually_lt continuousAt_const
      (show (0 : ℂ).re < 47 / 20 by norm_num)] with z hz
    refine Complex.ext ?_ ?_ <;> simp [twistMap, turnMap, edgeTwistAngle_of_le hz.le]
  rw [planarJacobian_eq h]
  exact LinearMap.det_id

/-- The lines cross the second disk-leaf of the half-twisted edge from the other side. -/
theorem planarJacobian_twistedEdge_one :
    planarJacobian (fun z => twistMap (0, z)) (26 / 5) = -1 := by
  have h : HasFDerivAt (fun z : ℂ => (twistMap (0, z)).2) Complex.conjCLE.toContinuousLinearMap
      (26 / 5) := by
    refine (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt).congr_of_eventuallyEq ?_
    have hc : Continuous fun z : ℂ => z.re := Complex.continuous_re
    filter_upwards [continuousAt_const.eventually_lt hc.continuousAt
      (show 57 / 20 < (26 / 5 : ℂ).re by norm_num)] with z hz
    refine Complex.ext ?_ ?_ <;> simp [twistMap, turnMap, edgeTwistAngle_of_ge hz.le]
  rw [planarJacobian_eq h]
  exact Complex.det_conjAe

/-- The periodic lines meet the first disk-leaf of the edge in the origin. -/
theorem diskLeaf_zero_inter : periodicEdge.diskLeaf (0 : Fin 2) ∩ periodicLines = {(0, 0)} := by
  obtain ⟨x, hx⟩ := isSimple_periodicEdge.2 (0 : Fin 2)
  have h : ((0 : ℝ), (0 : ℂ)) ∈ periodicEdge.diskLeaf (0 : Fin 2) ∩ periodicLines := by
    refine ⟨?_, 0, by simp⟩
    have hD : periodicEdge.diskLeaf (0 : Fin 2) = stdDisc := Set.image_id _
    rw [hD]
    exact zero_mem_stdDisc
  rw [hx] at h ⊢
  rw [mem_singleton_iff.1 h]

/-- The periodic lines meet the second disk-leaf of the edge in the point over `26/5`. -/
theorem diskLeaf_one_inter :
    periodicEdge.diskLeaf (1 : Fin 2) ∩ periodicLines = {(0, 26 / 5)} := by
  obtain ⟨x, hx⟩ := isSimple_periodicEdge.2 (1 : Fin 2)
  have h : ((0 : ℝ), (26 / 5 : ℂ)) ∈ periodicEdge.diskLeaf (1 : Fin 2) ∩ periodicLines := by
    refine ⟨?_, 1, by simp⟩
    have hD : periodicEdge.diskLeaf (1 : Fin 2) = stdFlip false '' stdDisc := rfl
    rw [hD]
    exact ⟨_, zero_mem_stdDisc, by rw [stdFlip_false, sub_zero]⟩
  rw [hx] at h ⊢
  rw [mem_singleton_iff.1 h]

/-- **An edge is not homotopic to its half-twist.**  The edge between two disk-leaves for the
periodic lines is not homotopic, with respect to the lines, to the same two disk-leaves joined by a
band with one half-twist. -/
theorem not_isDeformationRel_periodicEdge_twistedEdge :
    ¬ periodicEdge.toBoxedClasper.IsDeformationRel false twistedEdge.toBoxedClasper := by
  rintro ⟨f, hf, h0, ⟨hc, g, hg, hgf⟩, h3, -⟩
  have hf' : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℂ => f p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ periodicEdge.carrier) := by
    rw [← contMDiffOn_iff_contDiffOn, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hf
  have h1 : ∀ x ∈ periodicEdge.carrier, f 1 x ∈ twistedEdge.carrier := fun x hx => by
    have := hc.image_carrier
    change f 1 '' periodicEdge.carrier = twistedEdge.carrier at this
    rw [← this]
    exact mem_image_of_mem _ hx
  have hinj : InjOn (f 1) periodicEdge.carrier := fun x hx y hy hxy => by
    rw [← hgf x hx, hxy, hgf y hy]
  have hDS : ∀ d : Fin 2, periodicEdge.diskLeaf d ⊆ periodicEdge.carrier := fun d =>
    periodicEdge.toGraphClasper.diskLeaf_subset_carrier d
  have hcr : ∀ d : Fin 2, ∀ t ∈ Icc (0 : ℝ) 1, ∃ x ∈ periodicEdge.diskLeaf d,
      CrossesOnceAt (I := 𝓘(ℝ, ℝ × ℂ)) (f t) (periodicEdge.diskLeaf d) periodicLines x := by
    intro d t ht
    obtain ⟨x, hx, hxc⟩ := h3 t ht d
    exact ⟨x, hx.1, hxc⟩
  -- the images of the two disk-leaves are the two disk-leaves
  have himg : ∀ d : Fin 2, ∃ d' : Fin 2, f 1 '' periodicEdge.diskLeaf d = periodicEdge.diskLeaf d' := by
    intro d
    obtain ⟨d', hd'⟩ := hc.exists_diskLeaf_eq d
    refine ⟨d', hd'.trans ?_⟩
    exact twistMap_image_diskLeaf d'
  have hx₀ : ((0 : ℝ), (0 : ℂ)) ∈ periodicEdge.diskLeaf (0 : Fin 2) ∩ periodicLines := by
    rw [diskLeaf_zero_inter]
    exact mem_singleton _
  have hx₁ : ((0 : ℝ), (26 / 5 : ℂ)) ∈ periodicEdge.diskLeaf (1 : Fin 2) ∩ periodicLines := by
    rw [diskLeaf_one_inter]
    exact mem_singleton _
  have hΨ₀ : (turnMap (fun x => -edgeTwistAngle x) ((0 : ℝ), (0 : ℂ))).2 = 0 := by
    refine Complex.ext ?_ ?_ <;> simp [turnMap]
  have hΨ₁ : (turnMap (fun x => -edgeTwistAngle x) ((0 : ℝ), (26 / 5 : ℂ))).2 = 26 / 5 := by
    refine Complex.ext ?_ ?_ <;> simp [turnMap]
  have key : ∀ y₀ ∈ f 1 '' periodicEdge.diskLeaf (0 : Fin 2) ∩ periodicLines,
      ∀ y₁ ∈ f 1 '' periodicEdge.diskLeaf (1 : Fin 2) ∩ periodicLines,
      0 < planarJacobian (fun z => twistMap (0, z)) (turnMap (fun x => -edgeTwistAngle x) y₀).2 *
        planarJacobian (fun z => twistMap (0, z)) (turnMap (fun x => -edgeTwistAngle x) y₁).2 := by
    intro y₀ hy₀ y₁ hy₁
    refine (isPlanarModel_periodicEdge.mul_pos_iff isPlanarModel_twistedEdge isClosed_periodicLines
      countable_snd_periodicLines hf' h0 h1 (contMDiffOn_iff_contDiffOn.1 hg) hgf
      (periodicEdge.toGraphClasper.isCompact_diskLeaf (0 : Fin 2)) (hDS 0)
      (periodicEdge.toGraphClasper.isCompact_diskLeaf (1 : Fin 2)) (hDS 1) (hcr 0) (hcr 1) hx₀ hx₁
      hy₀ hy₁).1 ?_
    rw [planarJacobian_periodicEdge, planarJacobian_periodicEdge]
    norm_num
  obtain ⟨d₀, hd₀⟩ := himg 0
  obtain ⟨d₁, hd₁⟩ := himg 1
  have hne : d₀ ≠ d₁ := by
    rintro rfl
    have h := (hinj.image_eq_image_iff (hDS 0) (hDS 1)).1 (hd₀.trans hd₁.symm)
    have h2 : ((0 : ℝ), (0 : ℂ)) ∈ periodicEdge.diskLeaf (1 : Fin 2) ∩ periodicLines := by
      rw [← h]
      exact hx₀
    rw [diskLeaf_one_inter, mem_singleton_iff, Prod.mk.injEq] at h2
    norm_num at h2
  rw [hd₀, hd₁] at key
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (d₀ = 0 ∧ d₁ = 1) ∨ (d₀ = 1 ∧ d₁ = 0) := by omega
  · have := key _ hx₀ _ hx₁
    rw [hΨ₀, hΨ₁, planarJacobian_twistedEdge_zero, planarJacobian_twistedEdge_one] at this
    norm_num at this
  · have := key _ hx₁ _ hx₀
    rw [hΨ₀, hΨ₁, planarJacobian_twistedEdge_zero, planarJacobian_twistedEdge_one] at this
    norm_num at this

end ComplementaryLemmas.Clasper
