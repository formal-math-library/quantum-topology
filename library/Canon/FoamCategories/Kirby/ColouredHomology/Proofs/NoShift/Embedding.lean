/-
The handlebody of three parallels inside the trace of the great circle with framing minus one.
-/
import Canon.Lemmas.Lasagna.CoreFilling.HandleMaps
import Canon.Lemmas.Lasagna.TwoHandle.InnerBall
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Kirby.ExoticTrace.Concordance.TraceEmbedding
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.NoShift.Parallels

/-!
# The embedding

The handlebody of the three parallels maps into the trace of the great circle with framing `-1`:
the identity on the 0-handle, and each handle thinned into the one of the trace at the place of
its parallel.

## Main results

* `FoamCat.KirbyColour.StatementNotions.exists_parallelsEmbedding`: the embedding.
-/

open Set Metric Function Filter
open scoped Topology ContDiff Manifold

noncomputable section

namespace FoamCat.KirbyColour.StatementNotions

open Lasagna

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin 3 → ℂ × ℂ → W}
  {W' : Type} [TopologicalSpace W'] [ChartedSpace (EuclideanHalfSpace 4) W']
  [IsManifold (𝓡∂ 4) ∞ W'] {o' : Manifold.Orientation (𝓡∂ 4) W'}
  {g' : EuclideanSpace ℝ (Fin 4) → W'} {η' : Fin 1 → ℂ × ℂ → W'}

/-- The parallels with none reversed. -/
abbrev plainTube : Knot.Tube (parallelsLink fun _ => false) := parallelsTube fun _ => false

/-- The thinning of the `j`-th handle. -/
def thin (j : Fin 3) (q : ℂ × ℂ) : ℂ × ℂ := (q.1, bump j q.2)

theorem thin_mem_handleDomain (j : Fin 3) {q : ℂ × ℂ} (hq : q ∈ handleDomain) :
    thin j q ∈ handleDomain :=
  ⟨hq.1, mem_ball_zero_iff.2 (norm_bump_lt_one j q.2)⟩

theorem thin_eq_thin {i j : Fin 3} {q q' : ℂ × ℂ} (h : thin i q = thin j q') : i = j ∧ q = q' :=
  ⟨(bump_eq_bump (congrArg Prod.snd h)).1,
    Prod.ext (congrArg Prod.fst h :) (bump_eq_bump (congrArg Prod.snd h)).2⟩

theorem isLocalDiffeomorphAt_thin (j : Fin 3) (q : ℂ × ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (thin j) q := by
  have hc : ContDiff ℝ ∞ (thin j) := contDiff_fst.prodMk ((contDiff_shift _ _).comp contDiff_snd)
  refine Kirby.ExoticTrace.isLocalDiffeomorphAt_of_bijective_fderiv_of_contDiffAt isOpen_univ
    (fun _ _ => hc.contDiffAt) (mem_univ q) ?_
  have hd : HasFDerivAt (thin j) ((ContinuousLinearMap.fst ℝ ℂ ℂ).prod
      ((fderiv ℝ (bump j) q.2).comp (ContinuousLinearMap.snd ℝ ℂ ℂ))) q :=
    hasFDerivAt_fst.prodMk
      (((contDiff_shift _ _).differentiable (by simp) q.2).hasFDerivAt.comp q hasFDerivAt_snd)
  rw [hd.fderiv]
  have hi : Injective ((ContinuousLinearMap.fst ℝ ℂ ℂ).prod
      ((fderiv ℝ (bump j) q.2).comp (ContinuousLinearMap.snd ℝ ℂ ℂ))) := fun u v e =>
    Prod.ext (congrArg Prod.fst e :) (fderiv_shift_injective _ _ _ (congrArg Prod.snd e :))
  exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩

/-- The points of a radial product of the small tubes are those of the great tube. -/
theorem plainTube_apply (j : Fin 3) (t : ℝ) (w : ℂ) :
    plainTube j (t, w) = baseTube 0 (t, bump j w) := rfl

/-- **The embedding.** -/
theorem exists_parallelsEmbedding (h : IsHandleMaps o plainTube g η)
    (H : HandleChart o g η plainTube) (h' : IsHandleMaps o' baseTube g' η')
    (H' : HandleChart o' g' η' baseTube) :
    ∃ f : W → W', InjOn f {x | (𝓡∂ 4).IsInteriorPoint x} ∧
      (∀ x, (𝓡∂ 4).IsInteriorPoint x → IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ f x ∧
        (𝓡∂ 4).IsInteriorPoint (f x) ∧ o.PreservesAt o' f x) ∧
      (∀ p, ‖p‖ < 1 → f (g p) = g' p) ∧
      ∀ j, ∀ q ∈ handleDomain, f (H j q) = H' 0 (thin j q) := by
  classical
  set D := ball (0 : EuclideanSpace ℝ (Fin 4)) 1
  let f : W → W' := fun x => if x ∈ g '' D then g' (invFunOn g D x) else
    if hx : ∃ j : Fin 3, ∃ q ∈ handleDomain, H j q = x then
      H' 0 (thin hx.choose hx.choose_spec.choose) else g' 0
  have hgi : InjOn g D := h.injOn_ball.mono ball_subset_closedBall
  have hgi' : InjOn g' D := h'.injOn_ball.mono ball_subset_closedBall
  have hball : ∀ p ∈ D, f (g p) = g' p := fun p hp => by
    simp only [f, if_pos (mem_image_of_mem g hp), hgi.leftInvOn_invFunOn hp]
  -- a chart meets the open 0-handle in its radial part
  have hrad : ∀ j, ∀ q ∈ handleDomain, 1 < ‖q.1‖ →
      ∃ p ∈ D, g p = H j q ∧ g' p = H' 0 (thin j q) := by
    intro j q hq h1
    refine ⟨(2 - ‖q.1‖) • (plainTube j (Complex.arg q.1, q.2) : EuclideanSpace ℝ (Fin 4)), ?_,
      (H.eq_radial' j q.1 q.2 h1.le (mem_ball_zero_iff.1 hq.1) (mem_ball_zero_iff.1 hq.2)).symm, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere, mul_one,
        Real.norm_of_nonneg (sub_nonneg.2 (mem_ball_zero_iff.1 hq.1).le)]
      linarith
    · rw [plainTube_apply]
      exact (H'.eq_radial' 0 q.1 (bump j q.2) h1.le (mem_ball_zero_iff.1 hq.1)
        (norm_bump_lt_one j q.2)).symm
  have hchart : ∀ j, ∀ q ∈ handleDomain, f (H j q) = H' 0 (thin j q) := by
    intro j q hq
    by_cases hb : H j q ∈ g '' D
    · obtain ⟨p, hp, e⟩ := hb
      rcases le_or_gt ‖q.1‖ 1 with h1 | h1
      · exact absurd ⟨p, hp, e⟩ (H.notMem_ball' j q.1 q.2 h1 (mem_ball_zero_iff.1 hq.2))
      obtain ⟨p', hp', e', e''⟩ := hrad j q hq h1
      rw [← e, hball p hp, hgi hp hp' (e.trans e'.symm), e'']
    · have hx : ∃ i : Fin 3, ∃ r ∈ handleDomain, H i r = H j q := ⟨j, q, hq, rfl⟩
      obtain ⟨e1, e2⟩ := H.injective' _ _ _ hx.choose_spec.choose_spec.1 q hq
        hx.choose_spec.choose_spec.2
      simp only [f, if_neg hb, dif_pos hx]
      rw [e2, e1]
  have hcases : ∀ x, (𝓡∂ 4).IsInteriorPoint x → (∃ p ∈ D, g p = x) ∨
      ∃ j, ∃ q ∈ handleDomain, ‖q.1‖ ≤ 1 ∧ H j q = x := by
    intro x hx
    rcases H.exists_of_isInteriorPoint' x hx with h | ⟨j, q, hq, rfl⟩
    · exact Or.inl h
    rcases le_or_gt ‖q.1‖ 1 with h1 | h1
    · exact Or.inr ⟨j, q, hq, h1, rfl⟩
    · obtain ⟨p, hp, e, -⟩ := hrad j q hq h1
      exact Or.inl ⟨p, hp, e⟩
  have hDo : IsOpen (handleDomain : Set (ℂ × ℂ)) := isOpen_ball.prod isOpen_ball
  -- local diffeomorphism
  have hloc : ∀ x, (𝓡∂ 4).IsInteriorPoint x →
      IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ f x := by
    intro x hx
    rcases hcases x hx with ⟨p, hp, rfl⟩ | ⟨j, q, hq, -, rfl⟩
    · refine Manifold.isLocalDiffeomorphAt_of_comp_right
        (h.isLocalDiffeomorphAt_ball (mem_ball_zero_iff.1 hp))
        (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
          (h'.isLocalDiffeomorphAt_ball (mem_ball_zero_iff.1 hp)) ?_)
      filter_upwards [isOpen_ball.mem_nhds hp] with v hv using (hball v hv).symm
    · refine Manifold.isLocalDiffeomorphAt_of_comp_right (H.isLocalDiffeomorphAt' j q hq) ?_
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (IsLocalDiffeomorphAt.comp (hf := isLocalDiffeomorphAt_thin j q)
          (hg := H'.isLocalDiffeomorphAt' 0 _ (thin_mem_handleDomain j hq))) ?_
      filter_upwards [hDo.mem_nhds hq] with y hy using (hchart j y hy).symm
  have hint : ∀ x, (𝓡∂ 4).IsInteriorPoint x → (𝓡∂ 4).IsInteriorPoint (f x) := fun x hx =>
    ((hloc x hx).mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv
      ((hloc x hx).mfderivToContinuousLinearEquiv (by simp)).surjective hx
  -- orientation
  have hor : ∀ x, (𝓡∂ 4).IsInteriorPoint x → o.PreservesAt o' f x := by
    have h0 : (0 : EuclideanSpace ℝ (Fin 4)) ∈ D := mem_ball_self one_pos
    have hg0 := h.isLocalDiffeomorphAt_ball (p := 0) (by simp)
    have hx0 : (𝓡∂ 4).IsInteriorPoint (g 0) :=
      (hg0.isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint
    have hpre : o.PreservesAt o' f (g 0) := by
      obtain ⟨φ, -, -, -, -, hg⟩ := h
      obtain ⟨φ', -, -, -, -, hg'⟩ := h'
      refine Manifold.Orientation.PreservesAt.of_comp_right (hg 0 h0) ?_
        ((hloc _ hx0).mdifferentiableAt (by simp)) (hg0.mdifferentiableAt (by simp))
      refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq (hg' 0 h0) ?_
      filter_upwards [isOpen_ball.mem_nhds h0] with v hv using (hball v hv).symm
    intro x hx
    -- the 0-handle and one chart are connected
    have hconn : ∀ j, IsPreconnected (g '' D ∪ H j '' handleDomain) := by
      intro j
      have hq : ((3 / 2 : ℂ), (0 : ℂ)) ∈ handleDomain :=
        ⟨mem_ball_zero_iff.2 (by norm_num), mem_ball_self one_pos⟩
      obtain ⟨p, hp, e, -⟩ := hrad j _ hq (by norm_num)
      exact IsPreconnected.union _ (mem_image_of_mem g hp) ⟨_, hq, e.symm⟩
        ((convex_ball _ _).isPreconnected.image _
          (h.continuousOn_ball.mono ball_subset_closedBall))
        (((convex_ball (0 : ℂ) 2).prod (convex_ball (0 : ℂ) 1)).isPreconnected.image _
          fun q hq => (H.isLocalDiffeomorphAt' j q hq).contMDiffAt.continuousAt.continuousWithinAt)
    obtain ⟨j, hj⟩ : ∃ j, x ∈ g '' D ∪ H j '' handleDomain := by
      rcases hcases x hx with ⟨p, hp, rfl⟩ | ⟨j, q, hq, -, rfl⟩
      · exact ⟨0, Or.inl (mem_image_of_mem g hp)⟩
      · exact ⟨j, Or.inr (mem_image_of_mem _ hq)⟩
    refine Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt
      (n := (∞ : WithTop ℕ∞)) (by simp) (hconn j) (fun y hy => hloc y ?_)
      (Or.inl (mem_image_of_mem g h0)) hpre hj
    rcases hy with ⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩
    · exact ((h.isLocalDiffeomorphAt_ball (mem_ball_zero_iff.1 hp)).isInteriorPoint_iff
        (by simp)).1 BoundarylessManifold.isInteriorPoint
    · exact H.isInteriorPoint' j q hq
  refine ⟨f, ?_, fun x hx => ⟨hloc x hx, hint x hx, hor x hx⟩,
    fun p hp => hball p (mem_ball_zero_iff.2 hp), hchart⟩
  -- injectivity
  have hne : ∀ p ∈ D, ∀ j, ∀ q ∈ handleDomain, ‖q.1‖ ≤ 1 → f (g p) ≠ f (H j q) := by
    intro p hp j q hq hq1 e
    rw [hball p hp, hchart j q hq] at e
    exact H'.notMem_ball' 0 q.1 (bump j q.2) hq1 (norm_bump_lt_one j q.2) ⟨p, hp, e⟩
  intro x hx y hy e
  rcases hcases x hx with ⟨p, hp, rfl⟩ | ⟨j, q, hq, hq1, rfl⟩ <;>
    rcases hcases y hy with ⟨p', hp', rfl⟩ | ⟨j', q', hq', hq1', rfl⟩
  · rw [hball p hp, hball p' hp'] at e
    rw [hgi' hp hp' e]
  · exact absurd e (hne p hp j' q' hq' hq1')
  · exact absurd e.symm (hne p' hp' j q hq hq1)
  · rw [hchart j q hq, hchart j' q' hq'] at e
    obtain ⟨rfl, rfl⟩ := thin_eq_thin
      (H'.injective' 0 0 _ (thin_mem_handleDomain j hq) _ (thin_mem_handleDomain j' hq') e).2
    rfl

end FoamCat.KirbyColour.StatementNotions

end
