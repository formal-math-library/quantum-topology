/-
A closed four-dimensional bordism without two balls, as a bordism of the three-sphere to itself.
-/
import Canon.Bordism.StablyDiffeomorphic.Proofs.SurgeryMap
import Canon.Bordism.ProjectivePlaneStable.Proofs.Pieces

/-!
# Closed bordisms without two balls

A closed bordism without a positive and a negative ball is a bordism from the three-sphere to
itself.  For a connected one it does not depend on the two balls, by the disc theorem applied in
the bordism and then in its puncture.

## Main definitions

* `BordismB.IsTwicePunctured X K`: `K` is `X` without two balls.

## Main results

* `BordismB.IsTwicePunctured.equiv`: it does not depend on the balls.
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

/-- The bordism `K` of the three-sphere to itself is the closed bordism `X` without the open unit
balls of two disjoint balls, the incoming end bounding the positive one and the outgoing end the
negative one. -/
def IsTwicePunctured
    (X : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3))
    (K : BordismB (ClosedOrientedManifold.sphere 3) (ClosedOrientedManifold.sphere 3)) : Prop :=
  ∃ (i i' : EuclideanSpace ℝ (Fin 4) → X.carrier) (ι : K.carrier → X.carrier),
    X.IsBall i ∧ IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡∂ 4) ∞ i' ∧ Injective i' ∧
      (Manifold.Orientation.euclidean 4).Reverses X.orientation i' ∧
      Disjoint (i '' closedBall 0 1) (range i') ∧ IsDomain X.orientation K ι ∧
      range ι = (i '' ball 0 1 ∪ i' '' ball 0 1)ᶜ ∧
      (∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        ι (K.inEnd z) = i (z : EuclideanSpace ℝ (Fin 4))) ∧
      ∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        ι (K.outEnd z) = i' (z : EuclideanSpace ℝ (Fin 4))

/-- An embedding of four-space in the interior of a domain, orientations compared, lifts to it. -/
theorem IsDomain.exists_lift_embedding {M N : ClosedOrientedManifold 3} {X : Type}
    [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) 1 X]
    [T2Space X] {o : Manifold.Orientation (𝓡∂ 4) X} {W : BordismB M N} {ι : W.carrier → X}
    (h : IsDomain o W ι)
    {oE : Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4))}
    {b : EuclideanSpace ℝ (Fin 4) → X}
    (hb : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡∂ 4) ∞ b) (hbi : Injective b)
    (hbo : oE.Preserves o b) (hr : ∀ v, range ι ∈ 𝓝 (b v)) :
    ∃ a : EuclideanSpace ℝ (Fin 4) → W.carrier,
      IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡∂ 4) ∞ a ∧ Injective a ∧
      oE.Preserves W.orientation a ∧ ∀ v, ι (a v) = b v := by
  choose a ha using fun v => (mem_of_mem_nhds (hr v) : b v ∈ range ι)
  have hc : ι ∘ a = b := funext ha
  have had : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡∂ 4) ∞ a := fun v =>
    Manifold.isLocalDiffeomorphAt_of_comp_left h.1
      (h.isLocalDiffeomorphAt (by rw [ha]; exact hr v)) (by rw [hc]; exact hb v)
  refine ⟨a, had, fun v w e => hbi (by rw [← ha v, ← ha w, e]),
    Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun v => ?_, ha⟩
  refine Manifold.Orientation.PreservesAt.of_comp_left
    (Manifold.Orientation.preserves_iff_forall_preservesAt.1 h.2.2.2 (a v)) ?_
    (h.2.1.mdifferentiableAt (by simp)) ((had v).contMDiffAt.mdifferentiableAt (by simp))
  rw [hc]
  exact Manifold.Orientation.preserves_iff_forall_preservesAt.1 hbo v

variable {X : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3)}
  {K K' : BordismB (ClosedOrientedManifold.sphere 3) (ClosedOrientedManifold.sphere 3)}

/-- **A connected closed bordism without two balls does not depend on the balls.** -/
theorem IsTwicePunctured.equiv [ConnectedSpace X.carrier] (h : IsTwicePunctured X K)
    (h' : IsTwicePunctured X K') : K.Equiv K' := by
  obtain ⟨i, i', ι, hi, hd, hinj, ho, hdis, hι, hr, hin, hout⟩ := h
  obtain ⟨l, l', ι', hl, hd', hinj', ho', hdis', hι', hr', hin', hout'⟩ := h'
  obtain ⟨g, hg, hgi⟩ := hi.exists_move_eqOn hl
  have hgim : g '' (i '' closedBall 0 1) = l '' closedBall 0 1 := by
    rw [image_image]
    exact image_congr hgi
  have hgim' : g '' (i '' ball 0 1) = l '' ball 0 1 := by
    rw [image_image]
    exact image_congr fun v hv => hgi v (ball_subset_closedBall hv)
  have hgι : IsDomain X.orientation K (g ∘ ι) :=
    IsDomain.comp_left_on hι isOpen_univ (subset_univ _) g.injective.injOn fun x _ =>
      ⟨g.isLocalDiffeomorph x, Manifold.Orientation.preserves_iff_forall_preservesAt.1 hg.1 x⟩
  obtain ⟨V, hV⟩ := exists_isPuncture (by norm_num) hl
  have : ConnectedSpace V.carrier := hV.connectedSpace (by norm_num)
  obtain ⟨-, j, hj, hjr, hjin, -⟩ := hV
  have hcl : IsClosed (l '' closedBall 0 1) :=
    ((isCompact_closedBall 0 1).image hl.1.contMDiff.continuous).isClosed
  have key : ∀ b : EuclideanSpace ℝ (Fin 4) → X.carrier,
      IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡∂ 4) ∞ b → Injective b →
      (Manifold.Orientation.euclidean 4).Reverses X.orientation b →
      Disjoint (l '' closedBall 0 1) (range b) →
      ∃ a, IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡∂ 4) ∞ a ∧ Injective a ∧
        (Manifold.Orientation.euclidean 4).Reverses V.orientation a ∧
        ∀ v, j (a v) = b v := by
    intro b hb hbi hbo hbd
    obtain ⟨a, had, hai, hao, ha⟩ := hj.exists_lift_embedding
      (oE := -Manifold.Orientation.euclidean 4) hb hbi
      (Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun v =>
        Manifold.Orientation.preservesAt_neg_left_iff.2 (hbo v))
      (fun v => by
        rw [hjr]
        exact mem_of_superset
          (hcl.isOpen_compl.mem_nhds (disjoint_right.1 hbd (mem_range_self v)))
          (compl_subset_compl.2 (image_mono ball_subset_closedBall)))
    exact ⟨a, had, hai, fun v => Manifold.Orientation.preservesAt_neg_left_iff.1
      (Manifold.Orientation.preserves_iff_forall_preservesAt.1 hao v), ha⟩
  obtain ⟨a, ha, hai, hao, hae⟩ := key (g ∘ i')
    (fun v => IsLocalDiffeomorphAt.comp _ _ (hd v) (g.isLocalDiffeomorph _))
    (g.injective.comp hinj)
    (fun v => Manifold.Orientation.PreservesAt.comp
      (Manifold.Orientation.preservesAt_neg_neg_iff.2
        (Manifold.Orientation.preserves_iff_forall_preservesAt.1 hg.1 _)) (ho v)
      (g.contMDiff.mdifferentiableAt (by simp))
      ((hd v).contMDiffAt.mdifferentiableAt (by simp)))
    (by rw [range_comp, ← hgim]; exact (disjoint_image_iff g.injective).2 hdis)
  obtain ⟨a', ha', hai', hao', hae'⟩ := key l' hd' hinj' ho' hdis'
  obtain ⟨p, hp, hpa⟩ := exists_move_eqOn_of_reverses ha hai hao ha' hai' hao'
  obtain ⟨u, hu, hud⟩ := hj.exists_lift hgι (by
    rw [range_comp, hr, image_compl_eq (f := ⇑g) g.bijective, image_union, hgim', hjr]
    exact compl_subset_compl.2 subset_union_left)
  obtain ⟨u', hu', hud'⟩ := hj.exists_lift hι' (by
    rw [hr', hjr]
    exact compl_subset_compl.2 subset_union_left)
  have hpu : IsDomain V.orientation K (p ∘ u) :=
    IsDomain.comp_left_on hud isOpen_univ (subset_univ _) p.injective.injOn fun x _ =>
      ⟨p.isLocalDiffeomorph x, Manifold.Orientation.preserves_iff_forall_preservesAt.1 hp.1 x⟩
  have hjur : ∀ {b : EuclideanSpace ℝ (Fin 4) → X.carrier} {c : EuclideanSpace ℝ (Fin 4) → _},
      (∀ v, j (c v) = b v) → j '' (c '' ball 0 1)ᶜ = (l '' ball 0 1 ∪ b '' ball 0 1)ᶜ := by
    intro b c hc
    rw [image_compl_eq_range_sdiff_image hj.1, hjr, Set.sdiff_eq, compl_union, image_image]
    simp only [hc]
  refine hpu.equiv hud' ?_ (fun z => hj.1 ?_) fun z => hj.1 ?_
  · refine image_injective.2 hj.1 ?_
    have e : range u = (a '' ball 0 1)ᶜ := image_injective.2 hj.1 (by
      rw [← range_comp, show j ∘ u = g ∘ ι from funext hu, range_comp, hr,
        image_compl_eq (f := ⇑g) g.bijective, image_union, hgim', hjur hae, image_image]
      rfl)
    have e' : range u' = (a' '' ball 0 1)ᶜ := image_injective.2 hj.1 (by
      rw [← range_comp, show j ∘ u' = ι' from funext hu', hr', hjur hae'])
    rw [range_comp, e, e', image_compl_eq (f := ⇑p) p.bijective, image_image,
      image_congr fun v hv => hpa v (ball_subset_closedBall hv)]
  · have e : u (K.inEnd z) = V.inEnd z := hj.1
      (((hu _).trans (congrArg g (hin z))).trans
        ((hgi _ (sphere_subset_closedBall z.2)).trans (hjin z).symm))
    rw [comp_apply, e, hp.2 _ (inEnd_mem_boundary V z)]
    exact (hjin z).trans ((hin' z).symm.trans (hu' _).symm)
  · have e : u (K.outEnd z) = a z.val := hj.1
      (((hu _).trans (congrArg g (hout z))).trans (hae _).symm)
    rw [comp_apply, e, hpa _ (sphere_subset_closedBall z.2)]
    exact (hae' _).trans ((hout' z).symm.trans (hu' _).symm)

end BordismB
