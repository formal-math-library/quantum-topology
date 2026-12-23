import Canon.Lemmas.Analysis.DiracSystem.OpenSet
import Canon.Lemmas.Analysis.LineTransport

/-!
# The flow of a field on an open set

The flow of a vector field that is smooth on an open set of a finite-dimensional space is defined
where the trajectory exists up to the given time.  These times and points form an open set, on which
the flow is smooth in both.  Near a trajectory it is the flow of the field cut off outside a
neighbourhood of the trajectory.

## Main definitions

* `SmoothFlow.IsTrajectory`: the trajectories of a field.
* `SmoothFlow.flow`: its flow.

## Main results

* `SmoothFlow.IsTrajectory.flow_eq`: trajectories are determined by their starting points.
* `SmoothFlow.IsTrajectory.exists_group`: the flow near a trajectory.
* `SmoothFlow.IsTrajectory.contDiffAt_flow`: the flow is smooth.
* `SmoothFlow.IsTrajectory.flow_flow`: it is a local group.
* `SmoothFlow.exists_isTrajectory`: there are trajectories for short times.
-/

open Set Filter Topology DiracSystem
open scoped ContDiff

noncomputable section

namespace SmoothFlow

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {X : A → A} {O : Set A}
  {γ δ : ℝ → A} {R S T : ℝ} {x : A}

/-- A trajectory of the field `X` in the set `O` from the time `0` to the time `T`, which may be
negative. -/
def IsTrajectory (O : Set A) (X : A → A) (T : ℝ) (γ : ℝ → A) : Prop :=
  ∀ t ∈ uIcc 0 T, γ t ∈ O ∧ HasDerivAt γ (X (γ t)) t

/-- The flow of the field `X` on the set `O`: the point at the time `t` of the trajectory from `x`,
and `x` if there is none. -/
def flow (O : Set A) (X : A → A) (t : ℝ) (x : A) : A :=
  LineTransport.endPoint O (fun y => .toSpanSingleton ℝ (X y)) x t

/-- The times up to `T` are the parts of `T`. -/
theorem mem_uIcc_zero_iff {t : ℝ} : t ∈ uIcc 0 T ↔ ∃ c ∈ Icc (0 : ℝ) 1, c * T = t := by
  have h := image_mul_const_uIcc T 0 1
  rw [zero_mul, one_mul, uIcc_of_le zero_le_one] at h
  rw [← h]
  rfl

namespace IsTrajectory

/-- Trajectories are continuous. -/
theorem continuousOn (h : IsTrajectory O X T γ) : ContinuousOn γ (uIcc 0 T) := fun t ht =>
  (h t ht).2.continuousAt.continuousWithinAt

/-- A trajectory up to an earlier time. -/
theorem mono (h : IsTrajectory O X T γ) (hS : S ∈ uIcc 0 T) : IsTrajectory O X S γ := fun t ht =>
  h t (uIcc_subset_uIcc_left hS ht)

/-- A part of a trajectory. -/
theorem shift (h : IsTrajectory O X T γ) (hS : S ∈ uIcc 0 T) (hR : S + R ∈ uIcc 0 T) :
    IsTrajectory O X R fun t => γ (S + t) := fun t ht => by
  have ht' : S + t ∈ uIcc (S + 0) (S + R) := image_const_add_uIcc S 0 R ▸ mem_image_of_mem _ ht
  rw [add_zero] at ht'
  have ht := h _ (uIcc_subset_uIcc hS hR ht')
  exact ⟨ht.1, ht.2.comp_const_add S t⟩

/-- A trajectory run at another speed. -/
theorem comp_mul {c : ℝ} (h : IsTrajectory O X (c * T) γ) :
    IsTrajectory O (fun x => c • X x) T fun t => γ (c * t) := fun t ht => by
  have ht : c * t ∈ uIcc 0 (c * T) := by
    obtain ⟨d, hd, rfl⟩ := mem_uIcc_zero_iff.1 ht
    exact mem_uIcc_zero_iff.2 ⟨d, hd, by ring⟩
  refine ⟨(h _ ht).1, ?_⟩
  simpa [Function.comp_def] using (h _ ht).2.scomp t ((hasDerivAt_id t).const_mul c)

/-- A trajectory run in the unit time. -/
theorem isCurve (h : IsTrajectory O X T γ) :
    LineTransport.IsCurve O (fun y => .toSpanSingleton ℝ (X y)) T fun s => γ (s * T) := by
  intro s hs
  have ht : s * T ∈ uIcc 0 T := mem_uIcc_zero_iff.2 ⟨s, hs, rfl⟩
  refine ⟨(h _ ht).1, ?_⟩
  simpa [Function.comp_def] using (h _ ht).2.scomp s ((hasDerivAt_id s).mul_const T)

variable [FiniteDimensional ℝ A]

/-- **Trajectories are determined by their starting points.** -/
theorem flow_eq (hO : IsOpen O) (hX : ContDiffOn ℝ ∞ X O) (h : IsTrajectory O X T γ) :
    flow O X T (γ 0) = γ T := by
  have hL : ContDiffOn ℝ ∞ (fun y => ContinuousLinearMap.toSpanSingleton ℝ (X y)) O :=
    (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := A)).contDiff.comp_contDiffOn hX
  exact (LineTransport.endPoint_eq hO hL h.isCurve (by rw [zero_mul])).trans
    (congrArg γ (one_mul T))

/-- Two trajectories from the same point agree. -/
theorem eqOn (hO : IsOpen O) (hX : ContDiffOn ℝ ∞ X O) (hγ : IsTrajectory O X T γ)
    (hδ : IsTrajectory O X T δ) (h0 : γ 0 = δ 0) : EqOn γ δ (uIcc 0 T) := fun t ht => by
  rw [← (hγ.mono ht).flow_eq hO hX, h0, (hδ.mono ht).flow_eq hO hX]

/-- **The flow near a trajectory.**  A one-parameter group of diffeomorphisms of the whole space
that is smooth also in the time gives all trajectories that start near that of `γ`, up to times near
`T`. -/
theorem exists_group (hO : IsOpen O) (hX : ContDiffOn ℝ ∞ X O) (h : IsTrajectory O X T γ) :
    ∃ Θ : ℝ → A → A, ContDiff ℝ ∞ (fun p : ℝ × A => Θ p.1 p.2) ∧ (∀ x, Θ 0 x = x) ∧
      (∀ s t x, Θ (s + t) x = Θ s (Θ t x)) ∧
        ∀ᶠ p : ℝ × A in 𝓝 (T, γ 0), IsTrajectory O X p.1 fun t => Θ t p.2 := by
  obtain ⟨χ, hχ, hc, hs, -, W, hW, hKW, h1⟩ :=
    exists_cutoff (isCompact_uIcc.image_of_continuousOn h.continuousOn) hO
      (image_subset_iff.2 fun t ht => (h t ht).1)
  have hv : ContDiff ℝ ∞ fun x => χ x • X x := contDiff_smul_of_contDiffOn hO hχ hs hX
  obtain ⟨Θ, hΘ, h0, hd, hadd, -⟩ := exists_contDiff_flow hv hc.smul_right
  have key : EqOn γ (fun t => Θ t (γ 0)) (uIcc 0 T) := eqOn (O := univ) isOpen_univ hv.contDiffOn
    (fun t ht => ⟨mem_univ _, (h t ht).2.congr_deriv (by
      rw [h1 _ (hKW (mem_image_of_mem γ ht)), one_smul])⟩) (fun t _ => ⟨mem_univ _, hd t _⟩)
        (h0 _).symm
  have hnear : ∀ᶠ p : ℝ × A in 𝓝 (T, γ 0), ∀ r ∈ Icc (0 : ℝ) 1, Θ (r * p.1) p.2 ∈ W := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun r hr => ?_
    have hc : Continuous fun q : (ℝ × A) × ℝ => Θ (q.2 * q.1.1) q.1.2 :=
      hΘ.continuous.comp ((continuous_snd.mul (continuous_fst.comp' continuous_fst)).prodMk
        (continuous_snd.comp' continuous_fst))
    refine hc.continuousAt.eventually_mem (hW.mem_nhds ?_)
    have hr : r * T ∈ uIcc 0 T := mem_uIcc_zero_iff.2 ⟨r, hr, rfl⟩
    exact (congrArg (· ∈ W) (key hr)).mp (hKW (mem_image_of_mem γ hr))
  refine ⟨Θ, hΘ, h0, hadd, hnear.mono fun p hp t ht => ?_⟩
  obtain ⟨r, hr, rfl⟩ := mem_uIcc_zero_iff.1 ht
  have h1' := h1 _ (hp r hr)
  refine ⟨hs (subset_tsupport _ ?_), (hd _ _).congr_deriv (by rw [h1', one_smul])⟩
  rw [Function.mem_support, h1']
  exact one_ne_zero

/-- The flow is smooth in the time and the point. -/
theorem contDiffAt_flow (hO : IsOpen O) (hX : ContDiffOn ℝ ∞ X O) (h : IsTrajectory O X T γ) :
    ContDiffAt ℝ ∞ (fun p : ℝ × A => flow O X p.1 p.2) (T, γ 0) := by
  obtain ⟨Θ, hΘ, h0, -, hev⟩ := h.exists_group hO hX
  refine hΘ.contDiffAt.congr_of_eventuallyEq (hev.mono fun p hp => ?_)
  exact (congrArg (flow O X p.1) (h0 p.2).symm).trans (hp.flow_eq hO hX)

/-- The times and points with a trajectory form an open set. -/
theorem eventually_exists (hO : IsOpen O) (hX : ContDiffOn ℝ ∞ X O) (h : IsTrajectory O X T γ) :
    ∀ᶠ p : ℝ × A in 𝓝 (T, γ 0), ∃ δ, δ 0 = p.2 ∧ IsTrajectory O X p.1 δ := by
  obtain ⟨Θ, -, h0, -, hev⟩ := h.exists_group hO hX
  exact hev.mono fun p hp => ⟨_, h0 p.2, hp⟩

/-- The flow is a local group. -/
theorem flow_flow (hO : IsOpen O) (hX : ContDiffOn ℝ ∞ X O) (h : IsTrajectory O X T γ)
    (hS : S ∈ uIcc 0 T) (hR : S + R ∈ uIcc 0 T) :
    flow O X R (flow O X S (γ 0)) = flow O X (S + R) (γ 0) := by
  rw [(h.mono hS).flow_eq hO hX, (h.mono hR).flow_eq hO hX, ← (h.shift hS hR).flow_eq hO hX,
    add_zero]

end IsTrajectory

/-- There are trajectories for short times. -/
theorem exists_isTrajectory [FiniteDimensional ℝ A] (hO : IsOpen O) (hX : ContDiffOn ℝ ∞ X O)
    (hx : x ∈ O) : ∃ γ, γ 0 = x ∧ IsTrajectory O X 0 γ := by
  obtain ⟨χ, hχ, hc, hs, -, W, hW, hKW, h1⟩ := exists_cutoff isCompact_singleton hO
    (singleton_subset_iff.2 hx)
  obtain ⟨Θ, -, h0, hd, -⟩ := exists_contDiff_flow (contDiff_smul_of_contDiffOn hO hχ hs hX)
    hc.smul_right
  refine ⟨fun t => Θ t x, h0 x, fun t ht => ?_⟩
  obtain rfl : t = 0 := by simpa using ht
  have h := hd 0 x
  rw [h0, h1 x (singleton_subset_iff.1 hKW), one_smul] at h
  exact ⟨(congrArg (· ∈ O) (h0 x)).mpr hx, h.congr_deriv (congrArg X (h0 x).symm)⟩

end SmoothFlow

end
