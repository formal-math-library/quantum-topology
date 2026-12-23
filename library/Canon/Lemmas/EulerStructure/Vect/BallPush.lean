/-
Diffeomorphisms which are composed of pushes supported in balls.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import Mathlib.Topology.Homotopy.Path

/-!
# Pushes supported in balls

A diffeomorphism is a ball push relative to a set `A` if it is a composite of diffeomorphisms
each of which fixes `A` and is the identity off an embedded closed ball.  Such composites form a
group and are homotopic to the identity relative to `A`; so they do not change the homotopy class
of a path with ends in `A`.

## Main definitions and results

* `EulerVect.IsBallPush`: the composites.
* `EulerVect.IsBallPush.trans`, `EulerVect.IsBallPush.symm`: they form a group.
* `EulerVect.IsBallPush.homotopicRel`, `EulerVect.IsBallPush.path_map_homotopic`: the homotopies.
* `EulerVect.exists_openEmbedding_closedBall`: chart balls lie in embedded closed balls.
-/

open Set Metric Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace EulerVect

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M]

/-- A composite of diffeomorphisms fixing `A`, each the identity off an embedded closed ball. -/
inductive IsBallPush (A : Set M) : (M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) → Prop
  /-- The identity. -/
  | refl : IsBallPush A (Diffeomorph.refl 𝓘(ℝ, E) M ∞)
  /-- One more push. -/
  | step {k s : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M} (hk : IsBallPush A k) (φ : E → M)
      (hφ : IsOpenEmbedding φ) (hs : ∀ x ∉ φ '' closedBall 0 1, s x = x)
      (hA : ∀ a ∈ A, s a = a) : IsBallPush A (k.trans s)

namespace IsBallPush

variable {A B : Set M} {k l s : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M}

/-- One push. -/
theorem of_eqOn_compl (φ : E → M) (hφ : IsOpenEmbedding φ)
    (hs : ∀ x ∉ φ '' closedBall 0 1, s x = x) (hA : ∀ a ∈ A, s a = a) : IsBallPush A s := by
  have h : (Diffeomorph.refl 𝓘(ℝ, E) M ∞).trans s = s := Diffeomorph.ext fun x => rfl
  exact h ▸ IsBallPush.refl.step φ hφ hs hA

/-- A ball push relative to `A` fixes `A`. -/
theorem apply_eq (h : IsBallPush A k) {a : M} (ha : a ∈ A) : k a = a := by
  induction h with
  | refl => rfl
  | @step k s hk φ hφ hs hA ih =>
    show s (k a) = a
    rw [ih, hA a ha]

/-- A ball push relative to a set is one relative to its subsets. -/
theorem mono (h : IsBallPush A k) (hBA : B ⊆ A) : IsBallPush B k := by
  induction h with
  | refl => exact .refl
  | step hk φ hφ hs hA ih => exact ih.step φ hφ hs fun a ha => hA a (hBA ha)

/-- Composites of ball pushes are ball pushes. -/
theorem trans (hk : IsBallPush A k) (hl : IsBallPush A l) : IsBallPush A (k.trans l) := by
  induction hl with
  | refl => exact (Diffeomorph.ext fun x => rfl : k.trans (Diffeomorph.refl _ M ∞) = k) ▸ hk
  | @step l s hl φ hφ hs hA ih =>
    have h : k.trans (l.trans s) = (k.trans l).trans s := Diffeomorph.ext fun x => rfl
    exact h ▸ ih.step φ hφ hs hA

/-- The inverse of a ball push is one. -/
theorem symm (hk : IsBallPush A k) : IsBallPush A k.symm := by
  induction hk with
  | refl => exact (Diffeomorph.ext fun x => rfl :
      (Diffeomorph.refl 𝓘(ℝ, E) M ∞).symm = Diffeomorph.refl _ M ∞) ▸ IsBallPush.refl
  | @step k s hk φ hφ hs hA ih =>
    have h : (k.trans s).symm = s.symm.trans k.symm := Diffeomorph.ext fun x => rfl
    refine h ▸ (of_eqOn_compl φ hφ (fun x hx => ?_) fun a ha => ?_).trans ih
    · conv_lhs => rw [← hs x hx]
      exact s.symm_apply_apply x
    · conv_lhs => rw [← hA a ha]
      exact s.symm_apply_apply a

variable [T2Space M] [FiniteDimensional ℝ E]

/-- **A push supported in a ball is homotopic to the identity relative to its fixed points**: in
the coordinates of the ball go along straight lines. -/
theorem homotopicRel_of_eqOn_compl (φ : E → M) (hφ : IsOpenEmbedding φ)
    (hs : ∀ x ∉ φ '' closedBall 0 1, s x = x) (hA : ∀ a ∈ A, s a = a) :
    ContinuousMap.HomotopicRel (ContinuousMap.id M) ⟨s, s.continuous⟩ A := by
  classical
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have hB : IsClosed (φ '' closedBall 0 1) :=
    ((isCompact_closedBall 0 1).image hφ.continuous).isClosed
  obtain ⟨ψ, hψ⟩ : ∃ ψ : OpenPartialHomeomorph E M, ⇑ψ = φ ∧ ψ.source = univ :=
    ⟨hφ.toOpenPartialHomeomorph, rfl, rfl⟩
  have hψi : ∀ y, ψ.symm (φ y) = y := fun y => by
    rw [← hψ.1]
    exact ψ.left_inv (hψ.2 ▸ mem_univ y)
  have hψt : range φ ⊆ ψ.target := by
    rintro _ ⟨y, rfl⟩
    exact hψ.1 ▸ ψ.map_source (hψ.2 ▸ mem_univ y)
  have hsB : ∀ x ∈ φ '' closedBall 0 1, s x ∈ φ '' closedBall 0 1 := fun x hx => by
    by_contra h
    exact h ((s.injective (hs _ h)).symm ▸ hx)
  have hfix : ∀ x ∈ closure (φ '' closedBall 0 1)ᶜ, s x = x := fun x hx =>
    (isClosed_eq s.continuous continuous_id).closure_subset_iff.2 hs hx
  have hline : ∀ x ∈ φ '' closedBall 0 1, ∀ t : ℝ, s x = x →
      φ ((1 - t) • ψ.symm x + t • ψ.symm (s x)) = x := by
    rintro _ ⟨y, -, rfl⟩ t hx
    rw [hx, hψi, ← add_smul, sub_add_cancel, one_smul]
  let H : unitInterval × M → M := fun p => if p.2 ∈ φ '' closedBall 0 1 then
    φ ((1 - (p.1 : ℝ)) • ψ.symm p.2 + (p.1 : ℝ) • ψ.symm (s p.2)) else p.2
  have hpre : closure {p : unitInterval × M | p.2 ∈ φ '' closedBall 0 1} =
      {p | p.2 ∈ φ '' closedBall 0 1} := (hB.preimage continuous_snd).closure_eq
  have hH : Continuous H := by
    refine continuous_if (fun p hp => ?_) ?_ continuous_snd.continuousOn
    · have h1 : p.2 ∈ φ '' closedBall 0 1 := hpre.le (frontier_subset_closure hp)
      refine hline _ h1 _ (hfix _ ?_)
      have h2 : p ∈ closure {p : unitInterval × M | p.2 ∈ φ '' closedBall 0 1}ᶜ := by
        rw [closure_compl]
        exact hp.2
      exact closure_mono (Set.image_subset_iff.2 fun q hq => hq)
        (image_closure_subset_closure_image continuous_snd ⟨p, h2, rfl⟩)
    · rw [hpre]
      refine hφ.continuous.comp_continuousOn (((continuous_const.sub
        (continuous_subtype_val.comp continuous_fst)).continuousOn.smul
        (ψ.continuousOn_symm.comp continuous_snd.continuousOn fun p hp => ?_)).add
        ((continuous_subtype_val.comp continuous_fst).continuousOn.smul
        (ψ.continuousOn_symm.comp (s.continuous.comp continuous_snd).continuousOn fun p hp => ?_)))
      · exact hψt (image_subset_range _ _ hp)
      · exact hψt (image_subset_range _ _ (hsB _ hp))
  refine ⟨⟨⟨⟨H, hH⟩, fun x => ?_, fun x => ?_⟩, fun t x hx => ?_⟩⟩
  · show H (0, x) = x
    simp only [H]
    split_ifs with h
    · obtain ⟨y, -, rfl⟩ := h
      simp [hψi]
    · rfl
  · show H (1, x) = s x
    simp only [H]
    split_ifs with h
    · obtain ⟨y, -, hy⟩ := hsB x h
      simp [← hy, hψi]
    · exact (hs x h).symm
  · show H (t, x) = x
    simp only [H]
    split_ifs with h
    · exact hline x h _ (hA x hx)
    · rfl

/-- **Ball pushes are homotopic to the identity relative to the set they fix.** -/
theorem homotopicRel (hk : IsBallPush A k) :
    ContinuousMap.HomotopicRel (ContinuousMap.id M) ⟨k, k.continuous⟩ A := by
  induction hk with
  | refl => exact .refl _
  | @step k s hk φ hφ hs hA ih =>
    obtain ⟨F⟩ := ih
    obtain ⟨G⟩ := homotopicRel_of_eqOn_compl φ hφ hs hA
    refine ⟨⟨⟨⟨fun p => G (p.1, F p), G.continuous.comp (continuous_fst.prodMk F.continuous)⟩,
      fun x => ?_, fun x => ?_⟩, fun t x hx => ?_⟩⟩
    · show G (0, F (0, x)) = x
      simp
    · show G (1, F (1, x)) = s (k x)
      simp
    · show G (t, F (t, x)) = x
      rw [F.eq_fst t hx]
      exact G.eq_fst t hx

/-- A ball push does not change the homotopy class of a path with ends in the fixed set. -/
theorem path_map_homotopic (hk : IsBallPush A k) {a b : M} (ha : a ∈ A) (hb : b ∈ A)
    (γ : Path a b) :
    ((γ.map k.continuous).cast (hk.apply_eq ha).symm (hk.apply_eq hb).symm).Homotopic γ := by
  obtain ⟨F⟩ := hk.homotopicRel
  refine Path.Homotopic.symm ⟨⟨⟨⟨fun p => F (p.1, γ p.2),
    F.continuous.comp (continuous_fst.prodMk (γ.continuous.comp continuous_snd))⟩,
    fun x => ?_, fun x => ?_⟩, fun t x hx => ?_⟩⟩
  · show F (0, γ x) = γ x
    simp
  · show F (1, γ x) = k (γ x)
    simp
  · show F (t, γ x) = γ x
    refine F.eq_fst t ?_
    rcases hx with rfl | rfl
    · rwa [γ.source]
    · rwa [γ.target]

end IsBallPush

/-- A closed ball of half the radius of an open ball in a chart lies in an embedded closed ball
inside the chart ball. -/
theorem exists_openEmbedding_closedBall {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M] (p : M) {r : ℝ}
    (hr : 0 < r)
    (hrt : ball (extChartAt 𝓘(ℝ, E) p p) r ⊆ (extChartAt 𝓘(ℝ, E) p).target) :
    ∃ φ : E → M, IsOpenEmbedding φ ∧
      (extChartAt 𝓘(ℝ, E) p).symm '' closedBall (extChartAt 𝓘(ℝ, E) p p) (r / 2) ⊆
        φ '' closedBall 0 1 ∧
      range φ ⊆ (extChartAt 𝓘(ℝ, E) p).symm '' ball (extChartAt 𝓘(ℝ, E) p p) r := by
  set c := extChartAt 𝓘(ℝ, E) p
  set u := OpenPartialHomeomorph.univBall (E := E) (P := E) (c p) r
  have hu : u.target = ball (c p) r := OpenPartialHomeomorph.univBall_target (c p) hr
  let e := u.trans (chartAt E p).symm
  have hu' : ∀ y, u y ∈ c.target := fun y => hrt (hu ▸ u.map_source
    (by simp [u, OpenPartialHomeomorph.univBall_source]))
  have hes : e.source = univ := eq_univ_of_forall fun y =>
    ⟨by simp [u, OpenPartialHomeomorph.univBall_source], by simpa [c] using hu' y⟩
  have he : ∀ y, e y = c.symm (u y) := fun y => by simp [e, c]
  refine ⟨e, e.isOpenEmbedding hes, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    have hy' : y ∈ u.target := hu ▸ closedBall_subset_ball (half_lt_self hr) hy
    refine ⟨u.symm y, ?_, by rw [he, u.right_inv hy']⟩
    rw [mem_closedBall_zero_iff]
    by_contra hlt
    have hd : dist (u (u.symm y)) (c p) ≤ r / 2 := by rw [u.right_inv hy']; exact hy
    set z := u.symm y
    have hz : u z = r • (Real.sqrt (1 + ‖z‖ ^ 2))⁻¹ • z + c p := by
      simp [u, OpenPartialHomeomorph.univBall, hr, OpenPartialHomeomorph.univUnitBall]
    rw [hz, dist_eq_norm, add_sub_cancel_right, norm_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr, norm_inv, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at hd
    have h1 : Real.sqrt (1 + ‖z‖ ^ 2) < 2 * ‖z‖ := by
      rw [Real.sqrt_lt' (by linarith [not_le.1 hlt])]
      nlinarith [not_le.1 hlt]
    have h2 : 0 < Real.sqrt (1 + ‖z‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
    have h3 : (Real.sqrt (1 + ‖z‖ ^ 2))⁻¹ * ‖z‖ ≤ 1 / 2 := by
      nlinarith [hd]
    rw [inv_mul_le_iff₀ h2] at h3
    linarith
  · rintro _ ⟨y, rfl⟩
    exact ⟨u y, hu ▸ u.map_source (by simp [u, OpenPartialHomeomorph.univBall_source]),
      (he y).symm⟩

end EulerVect
