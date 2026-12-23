import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Frames of smooth families of projections over a ball

The orthogonal projection onto the orthogonal complement of the kernel of a surjective linear map
depends smoothly on the map. A smooth family of projections over a closed ball carries a frame of
its image at the centre to smooth frames of all the images, by projecting along the radii in
finitely many steps.
-/

open Set Metric Function
open scoped ContDiff InnerProductSpace

namespace DiscEmbedding

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The projection onto the orthogonal complement of the kernel of a surjective linear map
depends smoothly on the map. -/
theorem contDiffWithinAt_starProjection_ker_orthogonal {E G : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [FiniteDimensional ℝ G] {n : WithTop ℕ∞} {R : X → E →L[ℝ] G} {s : Set X} {x : X}
    (hR : ContDiffWithinAt ℝ n R s x) (hx : x ∈ s) (hsurj : Surjective (R x)) :
    ContDiffWithinAt ℝ n (fun y => (LinearMap.ker (R y : E →ₗ[ℝ] G))ᗮ.starProjection) s x := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : CompleteSpace G := FiniteDimensional.complete ℝ G
  set adj : (E →L[ℝ] G) →L[ℝ] G →L[ℝ] E := LinearMap.toContinuousLinearMap
    { toFun := fun A => ContinuousLinearMap.adjoint A
      map_add' := fun A B => map_add _ A B
      map_smul' := fun c A => by simp } with hadj
  have hadj' : ∀ A, adj A = ContinuousLinearMap.adjoint A := fun A => rfl
  have hRR : ContDiffWithinAt ℝ n (fun y => (R y).comp (adj (R y))) s x :=
    hR.clm_comp (adj.contDiff.contDiffAt.comp_contDiffWithinAt x hR)
  -- the composite with the adjoint is invertible at `x`
  have hinj : Injective ((R x).comp (adj (R x))) := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    have h1 : adj (R x) z = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℝ), hadj', ContinuousLinearMap.adjoint_inner_left]
      rw [hadj'] at hz
      change R x (ContinuousLinearMap.adjoint (R x) z) = 0 at hz
      rw [hz, inner_zero_right]
    obtain ⟨v, rfl⟩ := hsurj z
    rw [← inner_self_eq_zero (𝕜 := ℝ), ← ContinuousLinearMap.adjoint_inner_left, ← hadj', h1,
      inner_zero_left]
  set e : G ≃L[ℝ] G :=
    (LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv with he
  have hex : ((R x).comp (adj (R x))) = (e : G →L[ℝ] G) := ContinuousLinearMap.ext fun z => rfl
  have hinv : ContDiffWithinAt ℝ n (fun y => ((R y).comp (adj (R y))).inverse) s x := by
    have h := contDiffAt_map_inverse (n := n) e
    rw [← hex] at h
    exact h.comp_contDiffWithinAt (f := fun y => (R y).comp (adj (R y))) x hRR
  refine ((adj.contDiff.contDiffAt.comp_contDiffWithinAt x hR).clm_comp
    (hinv.clm_comp hR)).congr_of_eventuallyEq_of_mem ?_ hx
  filter_upwards [hRR.continuousWithinAt.preimage_mem_nhdsWithin
    (ContinuousLinearEquiv.nhds e |> fun h => by rwa [hex])] with y hy
  obtain ⟨e', he'⟩ := hy
  refine ContinuousLinearMap.ext fun v => ?_
  have hy' : ((R y).comp (adj (R y))).IsInvertible := ⟨e', he'⟩
  simp only [ContinuousLinearMap.comp_apply, comp_apply]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw => ?_
  · refine fun k hk => ?_
    rw [LinearMap.mem_ker] at hk
    change R y k = 0 at hk
    rw [hadj', ContinuousLinearMap.adjoint_inner_right, hk, inner_zero_left]
  · refine hw _ ?_
    rw [LinearMap.mem_ker]
    have := hy'.self_apply_inverse (R y v)
    simp only [ContinuousLinearMap.comp_apply] at this
    show R y _ = 0
    rw [map_sub, this, sub_self]

/-- A smooth family of projections over the closed unit ball carries a linearly independent family
in the image at the centre to smooth families in the images. -/
theorem exists_frame_of_projection {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ProperSpace V] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} [Fintype ι]
    {n : WithTop ℕ∞} {P : V → E →L[ℝ] E} (hP : ContDiffOn ℝ n P (closedBall 0 1))
    (hidem : ∀ x ∈ closedBall (0 : V) 1, ∀ v, P x (P x v) = P x v) {a₀ : ι → E}
    (ha₀ : LinearIndependent ℝ a₀) (hfix : ∀ i, P 0 (a₀ i) = a₀ i) :
    ∃ a : ι → V → E, (∀ i, ContDiffOn ℝ n (a i) (closedBall 0 1)) ∧
      ∀ x ∈ closedBall (0 : V) 1, LinearIndependent ℝ (fun i => a i x) ∧
        ∀ i, P x (a i x) = a i x := by
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall (0 : V) 1).uniformContinuousOn_of_continuous hP.continuousOn) 1 one_pos
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNp : (0 : ℝ) < N := (by positivity : (0 : ℝ) < 1 / δ).trans hN
  have hp : ∀ k ≤ N, ∀ x ∈ closedBall (0 : V) 1,
      ((k : ℝ) / N) • x ∈ closedBall (0 : V) 1 := fun k hk x hx => by
    rw [mem_closedBall_zero_iff] at hx ⊢
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      ((div_le_one hNp).2 (Nat.cast_le.2 hk))).trans hx
  have key : ∀ k ≤ N, ∃ a : ι → V → E, (∀ i, ContDiffOn ℝ n (a i) (closedBall 0 1)) ∧
      ∀ x ∈ closedBall (0 : V) 1, LinearIndependent ℝ (fun i => a i x) ∧
        ∀ i, P (((k : ℝ) / N) • x) (a i x) = a i x := by
    intro k
    induction k with
    | zero =>
      exact fun _ => ⟨fun i _ => a₀ i, fun i => contDiffOn_const,
        fun x _ => ⟨ha₀, fun i => by simpa using hfix i⟩⟩
    | succ k ih =>
      intro hk
      obtain ⟨a, ha, h⟩ := ih (Nat.le_of_succ_le hk)
      refine ⟨fun i x => P ((((k + 1 : ℕ) : ℝ) / N) • x) (a i x),
        fun i => (hP.comp (contDiff_const_smul _).contDiffOn (hp (k + 1) hk)).clm_apply (ha i),
        fun x hx => ⟨?_, fun i => hidem _ (hp (k + 1) hk x hx) _⟩⟩
      obtain ⟨hli, hfx⟩ := h x hx
      rw [Fintype.linearIndependent_iff] at hli ⊢
      intro c hc i
      set w := ((k : ℝ) / N) • x with hw
      set w' := (((k + 1 : ℕ) : ℝ) / N) • x with hw'
      set v := ∑ i, c i • a i x with hv
      have h0 : P w' v = 0 := by simp only [hv, map_sum, map_smul]; exact hc
      have h1 : P w v = v := by simp only [hv, map_sum, map_smul, hfx]
      have hd : dist w w' < δ := by
        rw [hw, hw', dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
        have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.1 hx
        have he : |(k : ℝ) / N - ((k + 1 : ℕ) : ℝ) / N| = 1 / N := by
          rw [← sub_div, Nat.cast_succ, sub_add_cancel_left, abs_div, abs_neg, abs_one,
            abs_of_pos hNp]
        rw [he]
        calc 1 / (N : ℝ) * ‖x‖ ≤ 1 / N * 1 := mul_le_mul_of_nonneg_left hx1 (by positivity)
          _ < δ := by rw [mul_one, div_lt_iff₀ hNp]; rwa [div_lt_iff₀ hδ, mul_comm] at hN
      have h2 := hunif w (hp k (Nat.le_of_succ_le hk) x hx) w' (hp (k + 1) hk x hx) hd
      have h3 : ‖v‖ ≤ ‖P w - P w'‖ * ‖v‖ :=
        calc ‖v‖ = ‖(P w - P w') v‖ := by simp [h0, h1]
          _ ≤ _ := ContinuousLinearMap.le_opNorm _ _
      refine hli c ?_ i
      show v = 0
      by_contra hne
      rw [dist_eq_norm] at h2
      nlinarith [norm_pos_iff.2 hne]
  simpa [div_self hNp.ne'] using key N le_rfl

end DiscEmbedding
