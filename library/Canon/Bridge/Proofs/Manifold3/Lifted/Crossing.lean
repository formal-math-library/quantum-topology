/-
Both ends of a lifted piece are seen near each of its points.
-/
import Canon.Bridge.Proofs.Manifold3.Lifted.Marking
import Canon.Bridge.Proofs.Manifold3.Lifted.Rim

/-!
# Crossing a lifted piece of the surface

The collar carries each point of a lifted piece of a two-sided surface to both of its sides, within
the boundary if the point is in the boundary.  So the closed region of a vertex is the closure of
its piece, and a connected set off a lifted piece does not reach both of its ends.

## Main results

* `Canon.TwoSidedCut.mem_closure_side`: both sides are near.
* `Canon.TwoSidedCut.mem_closure_boundary_side`: both sides are near in the boundary.
* `Canon.TwoSidedCut.closure_pieceSet_compl`: the closed region is the closure of the piece.
* `Canon.TwoSidedCut.disjoint_region_of_disjoint_pieceSet`: a set off a piece has one end of it.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Topology Filter TopManifold

namespace Canon.TwoSidedCut

variable {X W : Type} [TopologicalSpace X] [TopologicalSpace W] {p : W → X} (C : TwoSidedCut X)
  (hp : IsUniversalCover p) (w₀ : W) [LocallyPathConnectedSpace W]

/-- **Both sides are near**, along the fibre of the collar. -/
theorem mem_closure_side {z : W} (hz : p z ∈ C.surface) {e : Piece (p w₀) C.surface}
    (he : z ∈ hp.pieceSet w₀ e) {v : Piece (p w₀) C.surfaceᶜ}
    (hv : C.minus e = v ∨ C.plus e = v) :
    z ∈ closure {y | y ∈ hp.pieceSet w₀ v ∧ ∃ t, p y = C.collar (⟨p z, hz⟩, t)} := by
  obtain ⟨σ, hσ, hside⟩ : ∃ σ : ℝ, σ ≠ 0 ∧ ∀ y (hy : p y ∈ range C.collar),
      C.edgeOver hp w₀ y hy = e → 0 < σ * C.height y hy → y ∈ C.region hp w₀ v := by
    rcases hv with h | h
    · exact ⟨-1, by norm_num, fun y hy hye ht =>
        (C.mem_region_iff_of_mem_slab hp w₀ hy hye).2 (.inl ⟨by linarith, h⟩)⟩
    · exact ⟨1, one_ne_zero, fun y hy hye ht =>
        (C.mem_region_iff_of_mem_slab hp w₀ hy hye).2 (.inr ⟨by linarith, h⟩)⟩
  obtain ⟨φ, hzφ, hφ⟩ := hp.isCoveringMap.isLocalHomeomorph z
  refine mem_closure_iff_nhds.2 fun O hO => ?_
  set f : ℝ → X := fun t => C.collar (⟨p z, hz⟩, t)
  have hf : Continuous f := C.isOpenEmbedding.continuous.comp (by fun_prop)
  have hf0 : f 0 = φ z := (C.collar_zero _).trans (congrFun hφ z)
  have hft : f 0 ∈ φ.target := hf0 ▸ φ.map_source hzφ
  have hg : ContinuousAt (φ.symm ∘ f) 0 := (φ.continuousAt_symm hft).comp hf.continuousAt
  have hg0 : (φ.symm ∘ f) 0 = z := by rw [Function.comp_apply, hf0, φ.left_inv hzφ]
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), f t ∈ φ.target ∧ φ.symm (f t) ∈ O ∧
      φ.symm (f t) ∈ C.slab hp w₀ e := by
    refine (hf.continuousAt.eventually (φ.open_target.mem_nhds hft)).and
      ((hg.eventually ?_).and (hg.eventually ?_))
    · rw [hg0]; exact hO
    · rw [hg0]
      exact (C.isOpen_slab hp w₀ e).mem_nhds
        ⟨C.surface_subset_range hz, (C.edgeOver_of_mem hp w₀ hz).trans he.2⟩
  obtain ⟨t, ⟨htt, htO, hy, hye⟩, ht⟩ :
      ∃ t, (f t ∈ φ.target ∧ φ.symm (f t) ∈ O ∧ φ.symm (f t) ∈ C.slab hp w₀ e) ∧ 0 < σ * t := by
    have hs : Tendsto (fun s => σ⁻¹ * s) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      ((continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero σ⁻¹)).mono_left
        nhdsWithin_le_nhds
    obtain ⟨s, hs', hpos⟩ := ((hs.eventually hev).and self_mem_nhdsWithin).exists
    exact ⟨σ⁻¹ * s, hs', by rwa [← mul_assoc, mul_inv_cancel₀ hσ, one_mul]⟩
  have hp' : p (φ.symm (f t)) = C.collar (⟨p z, hz⟩, t) :=
    (congrFun hφ _).trans (φ.right_inv htt)
  have hheight : C.height _ hy = t :=
    congrArg Prod.snd (C.isOpenEmbedding.injective ((C.collar_coord ⟨_, hy⟩).trans hp') :
      C.coord ⟨_, hy⟩ = (⟨p z, hz⟩, t))
  have hS : p (φ.symm (f t)) ∉ C.surface := fun h => by
    rw [← C.height_eq_zero_iff hy, hheight] at h
    rw [h, mul_zero] at ht
    exact lt_irrefl 0 ht
  refine ⟨_, htO, ?_, t, hp'⟩
  rcases hside _ hy hye (by rwa [hheight]) with h | ⟨h, -⟩
  exacts [h, absurd h hS]

variable {C hp w₀}

/-- **Both sides are near in the boundary.** -/
theorem mem_closure_boundary_side (hS : IsTopologicalManifold 2 C.surface) {z : W}
    (hb : p z ∈ boundary 3 X) {e : Piece (p w₀) C.surface}
    (he : z ∈ hp.pieceSet w₀ e) {v : Piece (p w₀) C.surfaceᶜ}
    (hv : C.minus e = v ∨ C.plus e = v) :
    z ∈ closure (hp.pieceSet w₀ v ∩ p ⁻¹' boundary 3 X) := by
  refine closure_mono ?_ (C.mem_closure_side hp w₀ he.1 he hv)
  rintro y ⟨hy, t, hyt⟩
  refine ⟨hy, ?_⟩
  rw [mem_preimage, hyt]
  exact (C.collar_mem_boundary_iff_surface hS _ t).2 ((C.mem_boundary_iff hS ⟨p z, he.1⟩).1 hb)

variable (C hp w₀)

/-- **The closed region of a vertex is the closure of its piece.** -/
theorem closure_pieceSet_compl [T2Space X] (v : Piece (p w₀) C.surfaceᶜ) :
    closure (hp.pieceSet w₀ v) = C.region hp w₀ v := by
  refine (closure_minimal subset_union_left (C.isClosed_region hp w₀ v)).antisymm fun z hz => ?_
  rcases (C.mem_region_iff hp w₀).1 hz with ⟨h, hz'⟩ | ⟨e, he, hv⟩
  · exact subset_closure ⟨h, hz'⟩
  · exact closure_mono (fun y hy => hy.1) (C.mem_closure_side hp w₀ he.1 he hv)

omit [LocallyPathConnectedSpace W] in
/-- A point of a piece lies only in the regions of its ends. -/
theorem eq_end_of_mem_region {z : W} {e : Piece (p w₀) C.surface} (he : z ∈ hp.pieceSet w₀ e)
    {v : Piece (p w₀) C.surfaceᶜ} (hz : z ∈ C.region hp w₀ v) :
    C.minus e = v ∨ C.plus e = v := by
  rcases hz with ⟨h, -⟩ | ⟨h, hv⟩
  · exact absurd he.1 h
  · exact he.2 ▸ hv

/-- **A connected set off a piece has one end of it.** -/
theorem disjoint_region_of_disjoint_pieceSet [T2Space X] [PathConnectedSpace X]
    [LocallyPathConnectedSpace X]
    (hloc : ∀ x : X, ∃ N ∈ 𝓝 x, ∀ (a : X) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a))
    {U : Set W} (hU : IsPreconnected U) {e : Piece (p w₀) C.surface}
    (hd : Disjoint U (hp.pieceSet w₀ e)) :
    Disjoint U (C.region hp w₀ (C.minus e)) ∨ Disjoint U (C.region hp w₀ (C.plus e)) := by
  by_contra h
  rw [not_or, not_disjoint_iff, not_disjoint_iff] at h
  obtain ⟨z, hz, hze⟩ := (C.inter_pieceSet_nonempty_iff hp w₀ hloc hU e).2 h
  exact disjoint_left.1 hd hz hze

end Canon.TwoSidedCut

end
