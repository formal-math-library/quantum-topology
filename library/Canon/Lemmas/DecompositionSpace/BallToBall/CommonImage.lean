import Canon.Lemmas.DecompositionSpace.BallToBall.Ball

/-!
# Two spaces over a common image

The ball to ball theorem for spaces that are homeomorphic to a closed ball, and its form used to
compare two balls mapped onto one space: if one map is near a homeomorphism, relative to a closed
set, and the other has a null family of nondegenerate point inverses with nowhere dense singular
image, then a homeomorphism of the balls commutes with the maps over the closed set.
-/

open Set Metric Topology

namespace DecompositionSpace.BallToBall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X]

/-- The ball to ball theorem for a map between two compact metric spaces with given
homeomorphisms to the closed ball. -/
theorem exists_homeomorph_of_charts (e : X ≃ₜ closedBall (0 : E) 1)
    (e' : Y ≃ₜ closedBall (0 : E) 1) {f : X → Y} (hf : Continuous f)
    (hsurj : Function.Surjective f)
    (hbij : BijOn f (e ⁻¹' boundary E) (e' ⁻¹' boundary E))
    {C : Set Y} (hC : IsClosed C) (hbC : e' ⁻¹' boundary E ⊆ C) (hinj : InjOn f (f ⁻¹' C))
    (hnull : ∀ ε > (0 : ℝ), {y | (f ⁻¹' {y}).Nontrivial ∧ ε ≤ diam (f ⁻¹' {y})}.Finite)
    (hdense : interior (closure {y | (f ⁻¹' {y}).Nontrivial}) = ∅) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : X ≃ₜ Y, (∀ x, dist (h x) (f x) ≤ ε) ∧ ∀ x ∈ f ⁻¹' C, h x = f x := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have : CompactSpace (closedBall (0 : E) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  set g : closedBall (0 : E) 1 → closedBall (0 : E) 1 := e' ∘ f ∘ e.symm with hg
  have hpre : ∀ b, g ⁻¹' {b} = e '' (f ⁻¹' {e'.symm b}) := by
    intro b
    ext a
    constructor
    · intro ha
      refine ⟨e.symm a, ?_, e.apply_symm_apply a⟩
      show f (e.symm a) = e'.symm b
      rw [← show g a = b from ha]
      exact (e'.symm_apply_apply _).symm
    · rintro ⟨x, hx, rfl⟩
      show e' (f (e.symm (e x))) = b
      rw [e.symm_apply_apply, show f x = e'.symm b from hx, e'.apply_symm_apply]
  have hsv : singularValues g = e' '' {y | (f ⁻¹' {y}).Nontrivial} := by
    ext b
    rw [e'.image_eq_preimage_symm]
    have h : b ∈ singularValues g ↔ (g ⁻¹' {b}).Nontrivial :=
      ⟨fun ⟨x, x', hx, hx', hne⟩ => ⟨x, hx, x', hx', hne⟩,
        fun ⟨x, hx, x', hx', hne⟩ => ⟨x, x', hx, hx', hne⟩⟩
    rw [h, hpre]
    exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, _, ⟨x', hx', rfl⟩, hne⟩ =>
      ⟨x, hx, x', hx', fun he => hne (he ▸ rfl)⟩,
      fun ⟨x, hx, x', hx', hne⟩ => ⟨e x, mem_image_of_mem e hx, e x', mem_image_of_mem e hx',
        fun he => hne (e.injective he)⟩⟩
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous e'.symm.continuous) ε hε
  obtain ⟨k, hk, hkC⟩ := exists_homeomorph_ball_to_ball (f := g)
    (e'.continuous.comp (hf.comp e.symm.continuous))
    (e'.surjective.comp (hsurj.comp e.symm.surjective))
    ⟨fun a ha => hbij.mapsTo (by rwa [mem_preimage, e.apply_symm_apply]),
      fun a ha b hb h => e.symm.injective (hbij.injOn (by rwa [mem_preimage, e.apply_symm_apply])
        (by rwa [mem_preimage, e.apply_symm_apply]) (e'.injective h)),
      fun b hb => by
        obtain ⟨x, hx, hxb⟩ := hbij.surjOn (show e'.symm b ∈ e' ⁻¹' boundary E by
          rwa [mem_preimage, e'.apply_symm_apply])
        exact ⟨e x, hx, by
          show e' (f (e.symm (e x))) = b
          rw [e.symm_apply_apply, hxb, e'.apply_symm_apply]⟩⟩
    (C := e'.symm ⁻¹' C) (hC.preimage e'.symm.continuous)
    (fun b hb => hbC (by rwa [mem_preimage, e'.apply_symm_apply]))
    (fun a ha b hb h => by
      simp only [mem_preimage, g, Function.comp_apply, e'.symm_apply_apply] at ha hb
      exact e.symm.injective (hinj ha hb (e'.injective h)))
    (fun η hη => by
      obtain ⟨η', hη', himage⟩ :=
        exists_diam_image_lt isCompact_univ e.continuous.continuousOn hη
      refine ((hnull η' hη').image e').subset fun b hb => ?_
      obtain ⟨y, hy, rfl⟩ := hsv.subset hb.1
      refine ⟨y, ⟨hy, not_lt.1 fun hlt => ?_⟩, rfl⟩
      have := hb.2
      rw [hpre, e'.symm_apply_apply] at this
      exact absurd this (not_le.2 (himage _ (subset_univ _) hlt)))
    (by rw [hsv, ← e'.image_closure, ← e'.image_interior, hdense, image_empty])
    (half_pos hδ)
  refine ⟨(e.trans k).trans e'.symm, fun x => ?_, fun x hx => ?_⟩
  · have h1 : dist (k (e x)) (e' (f x)) ≤ δ / 2 := by
      have := hk (e x)
      rwa [show g (e x) = e' (f x) from congrArg (e' ∘ f) (e.symm_apply_apply x)] at this
    have h2 := hδ' (h1.trans_lt (half_lt_self hδ))
    rw [e'.symm_apply_apply] at h2
    exact h2.le
  · have h1 : g (e x) = e' (f x) := congrArg (e' ∘ f) (e.symm_apply_apply x)
    have h2 := hkC (e x) (show e'.symm (g (e x)) ∈ C by rwa [h1, e'.symm_apply_apply])
    show e'.symm (k (e x)) = f x
    rw [h2, h1, e'.symm_apply_apply]

/-- Two spaces homeomorphic to the ball over one space `Q`: if some homeomorphism agrees with
`α` over a closed set `C` containing the image of the boundary, and `β` is injective over `C`,
has null nondegenerate point inverses and nowhere dense singular image, then some homeomorphism
`h` of the spaces has `α (h x) = β x` wherever `β x` lies in `C`. -/
theorem exists_homeomorph_of_common_image {Q : Type*} [MetricSpace Q] [CompactSpace Q]
    (e : X ≃ₜ closedBall (0 : E) 1) (e' : Y ≃ₜ closedBall (0 : E) 1)
    {α : Y → Q} (hαs : Function.Surjective α) {C : Set Q} (hC : IsClosed C)
    (hbC : α '' (e' ⁻¹' boundary E) ⊆ C) {g : Y ≃ₜ Q} (hg : EqOn g α (α ⁻¹' C))
    {β : X → Q} (hβ : Continuous β) (hβs : Function.Surjective β)
    (hbij : BijOn β (e ⁻¹' boundary E) (α '' (e' ⁻¹' boundary E)))
    (hinj : InjOn β (β ⁻¹' C))
    (hnull : ∀ ε > (0 : ℝ), {q | (β ⁻¹' {q}).Nontrivial ∧ ε ≤ diam (β ⁻¹' {q})}.Finite)
    (hdense : interior (closure {q | (β ⁻¹' {q}).Nontrivial}) = ∅) :
    ∃ h : X ≃ₜ Y, ∀ x ∈ β ⁻¹' C, α (h x) = β x := by
  have hgimage : α '' (e' ⁻¹' boundary E) = (g.symm.trans e') ⁻¹' boundary E := by
    ext q
    constructor
    · rintro ⟨y, hy, rfl⟩
      show e' (g.symm (α y)) ∈ boundary E
      rw [← hg (show α y ∈ C from hbC ⟨y, hy, rfl⟩), g.symm_apply_apply]
      exact hy
    · intro hq
      exact ⟨g.symm q, hq, by
        rw [← hg (hbC ⟨g.symm q, hq, rfl⟩), g.apply_symm_apply]⟩
  obtain ⟨k, -, hk⟩ := exists_homeomorph_of_charts e (g.symm.trans e') hβ hβs
    (hgimage ▸ hbij) hC (hgimage ▸ hbC) hinj hnull hdense one_pos
  refine ⟨k.trans g.symm, fun x hx => ?_⟩
  obtain ⟨y, hy⟩ := hαs (β x)
  have h1 : g y = β x := (hg (show α y ∈ C from hy.symm ▸ hx)).trans hy
  show α (g.symm (k x)) = β x
  rw [hk x hx, ← h1, g.symm_apply_apply, h1, hy]

end DecompositionSpace.BallToBall
