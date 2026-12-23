/-
The ball of a handle of index zero.
-/
import Canon.Lemmas.BordismPresentation.Generation.Handle.Match
import Canon.Lemmas.Bordism.Collar
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Manifold3.BicollarProper

/-!
# The ball of a handle of index zero

In a handle of index zero the ball is open and closed; its open part consists of the interior
points and its sphere lies in the outgoing end, so that the ball holds whole lines of the collar
of that end.

## Main results

* `BordismPresentation.Handle.isInteriorPoint_ball_iff`: the interior points of the ball.
* `BordismPresentation.Handle.exists_outCollar_mem_ball`: a line of the outgoing collar in it.
* `BordismPresentation.Handle.exists_homeomorph_of_isCompl`: two such handles are homeomorphic
  relative to the incoming end, with any change of parameters of the balls.
-/

open scoped Manifold ContDiff unitInterval Topology
open Set Function Metric BordismB
open Manifold (halfLineMk halfLineCoord)

noncomputable section

namespace BordismPresentation.Handle

variable {L L' M' : ClosedOrientedManifold 2} {W : BordismB L L'}
  {c : L.carrier × I → W.carrier}
  {b : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → W.carrier}

/-- The ball is open and closed. -/
theorem isClopen_range_ball (hc : IsEndCylinder W c) (hb : Continuous b)
    (hcb : IsCompl (range c) (range b)) : IsClopen (range b) := by
  refine ⟨(isCompact_range hb).isClosed, ?_⟩
  rw [show range b = (range c)ᶜ from hcb.symm.eq_compl]
  exact (isCompact_range hc.continuous).isClosed.isOpen_compl

/-- The interior points of the ball are the points of the open ball. -/
theorem isInteriorPoint_ball_iff (hc : IsEndCylinder W c) (hb : Continuous b)
    (hbi : Injective b) (hcb : IsCompl (range c) (range b))
    (v : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (𝓡∂ 3).IsInteriorPoint (b v) ↔ ‖(v : EuclideanSpace ℝ (Fin 3))‖ < 1 := by
  constructor
  · intro hv
    obtain ⟨e, he⟩ := (Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph (𝓡∂ 3) (b v)).1 hv
    let β := ((hb.isClosedEmbedding hbi).isEmbedding.toHomeomorph).symm
    let s : Set (EuclideanSpace ℝ (Fin 3)) := e.target ∩ e.symm ⁻¹' range b
    have hs : IsOpen s := e.isOpen_inter_preimage_symm (isClopen_range_ball hc hb hcb).2
    classical
    let g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun y =>
      if h : e.symm y ∈ range b then (β ⟨e.symm y, h⟩ : EuclideanSpace ℝ (Fin 3)) else 0
    have hval : ∀ y (hy : y ∈ s), g y = (β ⟨e.symm y, hy.2⟩ : EuclideanSpace ℝ (Fin 3)) :=
      fun y hy => dif_pos hy.2
    have hgc : ContinuousOn g s := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine (continuous_subtype_val.comp (β.continuous.comp (Continuous.subtype_mk
        (e.continuousOn_symm.mono inter_subset_left).domRestrict fun y => y.2.2))).congr
          fun y => (hval y.1 y.2).symm
    have hgi : InjOn g s := fun y hy y' hy' h => by
      rw [hval y hy, hval y' hy'] at h
      exact e.symm.injOn hy.1 hy'.1 (congrArg Subtype.val (β.injective (Subtype.ext h)))
    have hvs : e (b v) ∈ s := ⟨e.map_source he, by
      show e.symm (e (b v)) ∈ range b
      rw [e.left_inv he]
      exact mem_range_self v⟩
    have hgv : g (e (b v)) = v := by
      rw [hval _ hvs]
      have h : (⟨e.symm (e (b v)), hvs.2⟩ : range b) =
          (hb.isClosedEmbedding hbi).isEmbedding.toHomeomorph v :=
        Subtype.ext (e.left_inv he)
      rw [h]
      exact congrArg Subtype.val (Homeomorph.symm_apply_apply _ v)
    have hsub : g '' s ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
      rintro _ ⟨y, hy, rfl⟩
      rw [hval y hy]
      exact (β _).2
    have := interior_maximal hsub (Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl hs hgc hgi)
      ⟨_, hvs, hgv⟩
    rwa [interior_closedBall _ one_ne_zero, mem_ball_zero_iff] at this
  · intro hv
    let f : EuclideanSpace ℝ (Fin 3) → W.carrier :=
      Function.extend Subtype.val b fun _ => b v
    have hf : ∀ y : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, f y = b y :=
      fun y => Subtype.val_injective.extend_apply _ _ y
    have hfc : ContinuousOn f (ball 0 1) := by
      refine ContinuousOn.mono ?_ ball_subset_closedBall
      rw [continuousOn_iff_continuous_domRestrict]
      exact hb.congr fun y => (hf y).symm
    have hfi : InjOn f (ball 0 1) := fun y hy y' hy' h => by
      have h' := h
      rw [hf ⟨y, ball_subset_closedBall hy⟩, hf ⟨y', ball_subset_closedBall hy'⟩] at h'
      exact congrArg Subtype.val (hbi h')
    have := Brouwer.isInteriorPoint_of_continuousOn_injOn (𝓡∂ 3) rfl isOpen_ball hfc hfi
      (mem_ball_zero_iff.2 hv)
    rwa [hf v] at this

/-- The ball holds a line of the collar of the outgoing end. -/
theorem exists_outCollar_mem_ball (hc : IsEndCylinder W c) (hb : Continuous b)
    (hbi : Injective b) (hcb : IsCompl (range c) (range b)) :
    ∃ y, ∀ t, W.outCollar (t, y) ∈ range b := by
  let v : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  have hv : b v ∈ (𝓡∂ 3).boundary W.carrier := by
    refine ((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint (x := b v)).2 fun h => ?_
    have := (isInteriorPoint_ball_iff hc hb hbi hcb v).1 h
    simp [v] at this
  rw [W.boundary_eq] at hv
  have h0 : ∀ p : EuclideanHalfSpace 1, p.1 0 = 0 → p = halfLineMk 0 := fun p hp =>
    Manifold.halfLine_ext (by rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl]; exact hp)
  rcases hv with ⟨⟨p, x⟩, hp, he⟩ | ⟨⟨p, y⟩, hp, he⟩
  · rw [h0 p hp] at he
    exact absurd ⟨(x, 0), (hc.apply_zero x).trans he⟩
      (Set.disjoint_right.1 hcb.disjoint (mem_range_self v))
  · refine ⟨y, fun t => ?_⟩
    have hpre : IsPreconnected (range fun t : EuclideanHalfSpace 1 => W.outCollar (t, y)) := by
      have : (range fun t : EuclideanHalfSpace 1 => W.outCollar (t, y)) =
          (fun s : ℝ => W.outCollar (halfLineMk s, y)) '' univ := by
        rw [image_univ]
        refine Subset.antisymm ?_ (range_comp_subset_range halfLineMk
          fun t => W.outCollar (t, y))
        rintro _ ⟨t, rfl⟩
        exact ⟨halfLineCoord t, by simp⟩
      rw [this]
      exact isPreconnected_univ.image _ ((W.isOpenEmbedding_outCollar.continuous.comp
        (Manifold.continuous_halfLineMk.prodMk continuous_const)).continuousOn)
    exact hpre.subset_isClopen (isClopen_range_ball hc hb hcb)
      ⟨_, ⟨p, rfl⟩, v, he.symm⟩ ⟨t, rfl⟩

/-- Two handles of index zero are homeomorphic relative to the incoming end by a map which
carries the one ball to the other by a given change of parameters. -/
theorem exists_homeomorph_of_isCompl {W' : BordismB L M'} {c' : L.carrier × I → W'.carrier}
    {b' : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → W'.carrier} (hc : IsEndCylinder W c)
    (hb : Continuous b) (hbi : Injective b) (hcb : IsCompl (range c) (range b))
    (hc' : IsEndCylinder W' c') (hb' : Continuous b') (hbi' : Injective b')
    (hcb' : IsCompl (range c') (range b'))
    (r : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ ψ : W.carrier ≃ₜ W'.carrier, (∀ x, ψ (W.inEnd x) = W'.inEnd x) ∧
      ∀ v, ψ (b v) = b' (r v) := by
  obtain ⟨ψ, h₁, h₂⟩ := exists_homeomorph_of_pieces hc.continuous hb hc'.continuous
    (hb'.comp r.continuous) hc.injective hbi hc'.injective (hbi'.comp r.injective)
    hcb.sup_eq_top (by rw [r.surjective.range_comp]; exact hcb'.sup_eq_top) fun p q =>
      iff_of_false (fun e => Set.disjoint_left.1 hcb.disjoint ⟨p, rfl⟩ ⟨q, e.symm⟩)
        fun e => Set.disjoint_left.1 hcb'.disjoint ⟨p, rfl⟩ ⟨r q, e.symm⟩
  exact ⟨ψ, fun x => by rw [← hc.apply_zero, h₁, hc'.apply_zero], h₂⟩

end BordismPresentation.Handle

end
