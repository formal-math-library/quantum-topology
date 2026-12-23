/-
Discs off a carried knot under the cores of the saddles.
-/
import Canon.Bridge.Proofs.Heegaard.KnotFlowDisc
import Canon.Bridge.Proofs.Heegaard.NodeSides
import Canon.Lemmas.FloerAnalysis.MOV.DiscTransfer

/-!
# Discs of the cores off a carried knot

The middle sections of the slabs of the saddles of index one, brought to the middle surface, are
discs in the closed low side of the surface whose rims are the cores.  A knot carried by the flow
misses them, since its orbits come from the source and its feet lie off the cores.

## Main results

* `FloerAnalysis.MOV.exists_disc_comingFrom`.
-/

noncomputable section

open Set Function Metric Topology
open scoped Manifold ContDiff

namespace FloerAnalysis.MOV

open Canon

variable {M : ClosedOrientedManifold 3} {H : HeegaardFlow M} (m : H.MiddleSurface)

/-- The middle section of a slab misses a knot which the flow carries. -/
theorem slab_notMem_range {K : Circle → M.carrier} (hc : H.toLinearZeroFlow.CarriesKnot K)
    (B : m.SaddleBands) (q : H.zeros 1) (c : ℝ) {w : SlabDomain} (hw : (w.2 : ℝ) = 0) :
    B.slab q c w ∉ range K := by
  rintro ⟨s, hs⟩
  by_cases h0 : (w.1 : EuclideanSpace ℝ (Fin 2)) = 0
  · -- on the axis the orbit runs into the saddle
    obtain rfl : s = 1 := by_contra fun h1 =>
      hc.notMem_lowGraph h1 (hs ▸ B.slab_mem_lowGraph q c h0)
    have hlim := B.slab_tendsto_atTop q c h0
    rw [← hs] at hlim
    have hconst : ∀ t, H.flow t (K 1) = K 1 := H.toLinearZeroFlow.flow_zero_eq hc.source_mem
    simp only [hconst, tendsto_const_nhds_iff] at hlim
    exact LinearZeroFlow.notMem_zeros_zero_of_mem_zeros_one q.2 (hlim ▸ hc.source_mem)
  · -- off the axis it runs over a point of the core
    rw [B.slab_eq_collar q c h0] at hs
    have hl : B.slabLevel w = 0 := by simp [HeegaardFlow.MiddleSurface.SaddleBands.slabLevel, hw]
    rw [hl] at hs
    obtain ⟨x, hx⟩ := exists_saddleTube_eq_axialPoint (η := B.thickness) (σ := 0) (B.radius_pos q)
      (by simpa using B.thickness_pos.le) B.thickness_pos (B.norm_rimVector q h0)
    have hfoot : m.foot (B.chartPoint q 0 (B.rimVector q w.1)) ∈ m.comingFrom q.1 := by
      rw [← B.range_core q]
      refine ⟨x, ?_⟩
      show m.foot ((B.chart q).symm (saddleTube (B.radius q) B.thickness (x, 0))) = _
      rw [HeegaardFlow.MiddleSurface.SaddleBands.chartPoint, ← hx]
      simp
    exact m.notMem_comingFrom_of_eq_foot hc ((m.collar_mem_range_iff hc _ _).1 ⟨s, hs⟩) q.2 hfoot

/-- A circle in the set of feet of the orbits coming from a saddle of index one bounds a disc in
the closed low side off a knot which the flow carries. -/
theorem exists_disc_comingFrom {K : Circle → M.carrier} (hc : H.toLinearZeroFlow.CarriesKnot K)
    {q : M.carrier} (hq : q ∈ H.zeros 1) {γ : Circle → m.surface.carrier} (hγ : Continuous γ)
    (hγr : range γ ⊆ m.comingFrom q) :
    ∃ F : C(closedBall (0 : ℂ) 1, M.carrier), range F ⊆ closure m.lowSide \ range K ∧
      ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = m.collar (γ u, 0) := by
  obtain ⟨B⟩ := m.nonempty_saddleBands
  obtain ⟨c, hc'⟩ := B.exists_isAboveTubes
  set ι := Complex.orthonormalBasisOneI.repr
  have hmem : ∀ ζ : closedBall (0 : ℂ) 1, ι ζ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun ζ => mem_closedBall_zero_iff.2 (by
      rw [ι.norm_map]; exact mem_closedBall_zero_iff.1 ζ.2)
  set d : closedBall (0 : ℂ) 1 → SlabDomain := fun ζ =>
    (⟨ι ζ, hmem ζ⟩, ⟨0, by norm_num⟩) with hd
  have hdc : Continuous d :=
    ((ι.continuous.comp continuous_subtype_val).subtype_mk _).prodMk continuous_const
  set f := (H.isFlow.timeDiffeo (-c)).toHomeomorph
  have hlev : ∀ p, f (m.collar (p, c)) = m.collar (p, 0) := fun p =>
    (m.flow_collar p c (-c)).trans (by rw [neg_add_cancel])
  set F₀ : C(closedBall (0 : ℂ) 1, M.carrier) :=
    ⟨fun ζ => f (B.slab ⟨q, hq⟩ c (d ζ)),
      f.continuous.comp ((B.continuous_slab ⟨q, hq⟩).comp hdc)⟩ with hF₀
  have hF₀A : range F₀ ⊆ closure m.lowSide \ range K := by
    rintro _ ⟨ζ, rfl⟩
    refine ⟨?_, fun hK => ?_⟩
    · rw [← Bridge.sideBelow_zero, m.sideBelow_eq 0]
      have h := B.slab_mem_sideBelow hc' ⟨q, hq⟩ (d ζ)
      rw [m.sideBelow_eq c] at h
      show H.flow (-c) (B.slab ⟨q, hq⟩ c (d ζ)) ∈ H.flow (-0) ⁻¹' _
      simpa [H.isFlow.map_zero] using h
    · obtain ⟨s, hs⟩ := hK
      obtain ⟨s', hs'⟩ := hc.flow_mem c s
      refine slab_notMem_range m hc B ⟨q, hq⟩ c (w := d ζ) rfl ⟨s', hs'.trans ?_⟩
      rw [hs]
      show H.flow c (H.flow (-c) _) = _
      rw [← H.isFlow.map_add, add_neg_cancel, H.isFlow.map_zero]
  -- the rim
  set r : Circle → closedBall (0 : ℂ) 1 := fun u => ⟨u, circle_mem_closedBall u⟩
  have hrc : Continuous (F₀ ∘ r) :=
    F₀.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)
  have hF₀inj : IsEmbedding (F₀ ∘ r) := by
    refine (hrc.isClosedEmbedding fun u v e => Circle.ext ?_).isEmbedding
    have := (B.slab_injective ⟨q, hq⟩ hc' (f.injective e)).2
    exact ι.injective (congrArg (fun w : SlabDomain => (w.1 : EuclideanSpace ℝ (Fin 2))) this)
  have hrim : (fun p => m.collar (p, 0)) '' m.comingFrom q ⊆ range (F₀ ∘ r) := by
    rintro _ ⟨p, hp, rfl⟩
    have hp' : m.collar (p, c) ∈ (fun p => m.collar (p, c)) '' (B.core ⟨q, hq⟩).range :=
      mem_image_of_mem _ (B.range_core ⟨q, hq⟩ ▸ hp)
    rw [← B.image_slab_rim] at hp'
    obtain ⟨w, ⟨hw1, hw2⟩, hw⟩ := hp'
    have hn : ‖ι.symm (w.1 : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      rw [ι.symm.norm_map]; exact hw1
    refine ⟨⟨ι.symm w.1, mem_sphere_zero_iff_norm.2 hn⟩, ?_⟩
    show f (B.slab ⟨q, hq⟩ c (d _)) = m.collar (p, 0)
    rw [← hlev, ← hw]
    refine congrArg (fun w => f (B.slab ⟨q, hq⟩ c w)) (Prod.ext (Subtype.ext ?_)
      (Subtype.ext hw2.symm))
    exact ι.apply_symm_apply _
  refine exists_disc_of_range_eq hF₀inj
    ((m.isLocalDiffeomorph.contMDiff.continuous.comp (hγ.prodMk continuous_const)))
    (range_subset_iff.2 fun u => hrim (mem_image_of_mem _ (hγr (mem_range_self u))))
    ⟨F₀, hF₀A, fun ζ u h => ?_⟩
  exact congrArg F₀ (Subtype.ext h)

end FloerAnalysis.MOV

end
