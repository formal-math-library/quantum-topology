/-
Disc components of smooth disoriented surfaces.
-/
import Canon.ClarkMorrisonWalker.MoveThree
import Canon.Lemmas.Checks.DisorientedCobordism.Proofs.Components
import Canon.Lemmas.Surface.DiscRecognition

/-!
# Disc components of smooth disoriented surfaces

The boundary circles of a smooth disoriented surface are the circles of its two ends.  So a
component of the surface is a closed disc exactly when the component of the type has Euler
characteristic one and has one circle of the ends on its boundary.

## Main results

* `ClarkMorrisonWalker.SmoothCobordism.exists_boundaryCycle`: the circle of the ends on which a
  boundary point lies.
* `ClarkMorrisonWalker.SmoothCobordism.HasType.hasDiscOnCircle_iff`: disc components.
-/

open Set Function Topology Manifold Sum AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace ClarkMorrisonWalker

variable {S T : DisorientedSmoothing}

/-- The circle of the ends through a mark. -/
def EndMark.cycle : EndMark S T → S.EndCycle ⊕ T.EndCycle :=
  Sum.map (fun m => Quot.mk _ (inr m)) fun m => Quot.mk _ (inr m)

/-- An interval of the ends leads from mark to mark on one circle. -/
theorem EndInterval.cycle_start (i : EndInterval S T) : i.start.1.cycle = i.finish.1.cycle := by
  rcases i with x | x
  · exact congrArg inl (Quot.sound ⟨x, rfl, rfl⟩)
  · exact congrArg inr (Quot.sound ⟨x, rfl, rfl⟩)

namespace SmoothCobordism

variable {M : SmoothCobordism S T} {Y : DisorientedSurface S T}

variable (M) in
/-- **The boundary circles are the circles of the ends**: the circle on which a boundary point lies
does not change along the boundary. -/
theorem exists_boundaryCycle : ∃ g : (𝓡∂ 2).boundary M.carrier → S.EndCycle ⊕ T.EndCycle,
    IsLocallyConstant g ∧ (∀ m, g ⟨M.mark m, M.isBoundaryPoint_mark m⟩ = m.cycle) ∧
      ∀ c z, g ⟨M.circle c z, M.isBoundaryPoint_circle c z⟩ =
        Sum.map (fun c => Quot.mk _ (inl c)) (fun c => Quot.mk _ (inl c)) c := by
  let κ : S.Circle ⊕ T.Circle → S.EndCycle ⊕ T.EndCycle :=
    Sum.map (fun c => Quot.mk _ (inl c)) fun c => Quot.mk _ (inl c)
  let g (b : (𝓡∂ 2).boundary M.carrier) : S.EndCycle ⊕ T.EndCycle :=
    Sum.elim EndMark.cycle (Sum.elim (fun p => κ p.1) fun p => p.1.start.1.cycle)
      ((M.bijOn_boundary.equiv _).symm b).1
  have hg (u) : g ⟨_, M.bijOn_boundary.mapsTo (mem_univ u)⟩ =
      Sum.elim EndMark.cycle (Sum.elim (fun p => κ p.1) fun p => p.1.start.1.cycle) u :=
    congrArg (fun u : univ => Sum.elim EndMark.cycle (Sum.elim (fun p => κ p.1)
      fun p => p.1.start.1.cycle) u.1) (((M.bijOn_boundary.equiv _).symm_apply_eq).2
        (rfl : _ = M.bijOn_boundary.equiv _ ⟨u, mem_univ u⟩))
  have hgi (i : EndInterval S T) (t : Icc (0 : ℝ) 1) :
      g ⟨M.interval i t, M.isBoundaryPoint_interval i t.2⟩ = i.start.1.cycle := by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc t.2 with h | h | h
    · exact (congrArg g (Subtype.ext ((congrArg _ h).trans (M.interval_zero i)))).trans
        (hg (inl i.start.1))
    · exact (congrArg g (Subtype.ext ((congrArg _ h).trans (M.interval_one i)))).trans
        ((hg (inl i.finish.1)).trans i.cycle_start.symm)
    · exact hg (inr (inr (i, ⟨t, h⟩)))
  refine ⟨g, fun s => ?_, fun m => hg (inl m), fun c z => hg (inr (inl (c, z)))⟩
  -- the boundary is a finite union of closed pieces on which `g` is constant
  let K : (S.Circle ⊕ T.Circle) ⊕ EndInterval S T → Set ((𝓡∂ 2).boundary M.carrier) := Sum.elim
    (fun c => range fun z => ⟨M.circle c z, M.isBoundaryPoint_circle c z⟩)
    fun i => range fun t : Icc (0 : ℝ) 1 => ⟨M.interval i t, M.isBoundaryPoint_interval i t.2⟩
  have hK (j) : IsClosed (K j) := by
    rcases j with c | i
    · exact (isCompact_range ((M.contMDiff_circle c).continuous.subtype_mk _)).isClosed
    · exact (isCompact_range (((M.contMDiffOn_interval i).continuousOn.domRestrict).subtype_mk
        _)).isClosed
  have hgK (j) : ∀ b ∈ K j, g b = Sum.elim κ (fun i => i.start.1.cycle) j := by
    rcases j with c | i
    · rintro _ ⟨z, rfl⟩
      exact hg (inr (inl (c, z)))
    · rintro _ ⟨t, rfl⟩
      exact hgi i t
  have hcov (b) : ∃ j, b ∈ K j := by
    obtain ⟨u, rfl⟩ := (M.bijOn_boundary.equiv _).surjective b
    obtain ⟨m | ⟨c, z⟩ | ⟨i, t⟩, -⟩ := u
    · obtain ⟨i, h | h⟩ := exists_start_or_finish m true
      · exact ⟨inr i, 0, Subtype.ext ((M.interval_zero i).trans (by rw [h]; rfl))⟩
      · exact ⟨inr i, 1, Subtype.ext ((M.interval_one i).trans (by rw [h]; rfl))⟩
    · exact ⟨inl c, z, rfl⟩
    · exact ⟨inr i, ⟨t, Ioo_subset_Icc_self t.2⟩, rfl⟩
  have h : g ⁻¹' s = (⋃ j ∈ {j | Sum.elim κ (fun i => i.start.1.cycle) j ∉ s}, K j)ᶜ := by
    ext b
    rw [mem_compl_iff, mem_iUnion₂]
    constructor
    · rintro hb ⟨j, hj, hbj⟩
      exact hj (hgK j b hbj ▸ hb)
    · intro hb
      obtain ⟨j, hj⟩ := hcov b
      by_contra h
      exact hb ⟨j, fun hs => h (mem_preimage.2 (by rwa [hgK j b hj])), hj⟩
  rw [h]
  exact ((toFinite _).isClosed_biUnion fun j _ => hK j).isOpen_compl

/-- **Disc components.**  The type of a smooth disoriented surface has a disc on a circle of one of
its ends if and only if a component of the surface is a closed disc. -/
theorem HasType.hasDiscOnCircle_iff (h : M.HasType Y) : HasDiscOnCircle Y ↔
    ∃ x : M.carrier, Nonempty (connectedComponent x ≃ₜ Metric.closedBall (0 : ℂ) 1) := by
  obtain ⟨e, hm, hc, hχ⟩ := h.exists_componentEquiv
  obtain ⟨g, hg, hgm, hgc⟩ := M.exists_boundaryCycle
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) M.carrier
  have hsurj (c) : ∃ b, g b = c := by
    rcases c with c | c <;> obtain ⟨c | m, rfl⟩ := Quot.exists_rep c
    · exact ⟨_, hgc (inl c) 1⟩
    · exact ⟨_, hgm (inl m)⟩
    · exact ⟨_, hgc (inr c) 1⟩
    · exact ⟨_, hgm (inr m)⟩
  -- the component of the type at a boundary point
  have hend (b : (𝓡∂ 2).boundary M.carrier) :
      Sum.elim Y.lowerComp Y.upperComp (g b) = e (.mk b) := by
    have hmark (m) : Sum.elim Y.lowerComp Y.upperComp (g ⟨_, M.isBoundaryPoint_mark m⟩) =
        e (.mk (M.mark m)) := by
      rw [hgm, hm]
      cases m <;> rfl
    obtain ⟨b, hb⟩ := b
    obtain ⟨m | ⟨c, z⟩ | ⟨i, t⟩, -, rfl⟩ := M.bijOn_boundary.surjOn hb
    · exact hmark m
    · refine (congrArg _ (hgc c z)).trans (.trans ?_ (hc c z).symm)
      cases c <;> rfl
    · have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
      have hf := ((hg.comp (Sum.elim Y.lowerComp Y.upperComp)).prodMk
        ((IsLocallyConstant.of_discrete e).comp_continuous
          (ConnectedComponents.continuous_coe.comp continuous_subtype_val))).comp
        fun p => p.1 = p.2
      refine ((hf.comp_continuous ((M.contMDiffOn_interval i).continuousOn.domRestrict.subtype_mk
        fun t => M.isBoundaryPoint_interval i t.2)).apply_eq_of_preconnectedSpace
          ⟨t, Ioo_subset_Icc_self t.2⟩ 0).mpr ?_
      have h2 : (⟨M.interval i 0, M.isBoundaryPoint_interval i (by simp)⟩ :
          (𝓡∂ 2).boundary M.carrier) = ⟨_, M.isBoundaryPoint_mark i.start.1⟩ :=
        Subtype.ext (M.interval_zero i)
      exact (congrArg (fun b : (𝓡∂ 2).boundary M.carrier =>
        Sum.elim Y.lowerComp Y.upperComp (g b) = e (.mk b)) h2).mpr (hmark _)
  -- the component of the surface at a point
  let O (x : M.carrier) : TopologicalSpace.Opens M.carrier :=
    ⟨connectedComponent x, isOpen_connectedComponent⟩
  have hO (x) : CompactSpace (O x) :=
    isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have hO' (x) : ConnectedSpace (O x) :=
    isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  constructor
  · rintro ⟨k, hk, c, hck, -⟩
    obtain ⟨b, rfl⟩ := hsurj c
    refine ⟨b, (Surface.nonempty_homeomorph_closedBall_iff (S := O b)).2
      ⟨⟨⟨b, mem_connectedComponent⟩, b.2⟩, ?_⟩⟩
    exact (hχ b).symm.trans ((congrArg Y.componentEuler ((hend b).symm.trans hck)).trans hk)
  · rintro ⟨x, hx⟩
    obtain ⟨⟨b, hb⟩, h1⟩ := (Surface.nonempty_homeomorph_closedBall_iff (S := O x)).1 hx
    have := isConnected_iff_connectedSpace.1
      (Surface.isConnected_boundary_of_eulerCharacteristic_eq_one ⟨b, hb⟩ h1)
    refine ⟨e (.mk x), (hχ x).trans h1, g ⟨b, hb⟩,
      (hend ⟨b, hb⟩).trans (congrArg e (ConnectedComponents.coe_eq_coe'.2 b.2)), fun c hcx => ?_⟩
    obtain ⟨b', rfl⟩ := hsurj c
    have hb' := ConnectedComponents.coe_eq_coe'.1 (e.injective ((hend b').symm.trans hcx))
    have hj : Continuous fun z : (𝓡∂ 2).boundary (O x) =>
        (⟨z.1, z.2⟩ : (𝓡∂ 2).boundary M.carrier) :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    exact (hg.comp_continuous hj).apply_eq_of_preconnectedSpace ⟨⟨b', hb'⟩, b'.2⟩ ⟨b, hb⟩

end SmoothCobordism

end ClarkMorrisonWalker
