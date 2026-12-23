/-
Local parametrisations of the ends of a disoriented surface.
-/
import Canon.Lemmas.Checks.DisorientedCobordism.CoverPiece
import Canon.Lemmas.Checks.DisorientedCobordism.Glued.BoundaryCurve
import Canon.Lemmas.Checks.DisorientedCobordism.Glued.Ends
import Canon.Lemmas.Checks.DisorientedCobordism.Glued.Paste
import Canon.Lemmas.Manifold.LocalDiffeomorphAt

/-!
# Local parametrisations of the ends

Every point of an end lies on a curve along this end.  At a mark this is made of the two intervals
next to it, and it is smooth if both cross the seam with speed one.

## Main definitions

* `ClarkMorrisonWalker.EndPoint.curve`: the curve through a point of an end.
* `ClarkMorrisonWalker.SmoothCobordism.IsPlacedEnd`: an end, placed smoothly on the boundary.

## Main result

* `ClarkMorrisonWalker.SmoothCobordism.isPlacedEnd`.
-/

open Set Function Topology Manifold Sum Filter Module
open scoped Manifold ContDiff

noncomputable section

namespace ClarkMorrisonWalker

attribute [local instance] OpenClosedTFT.boundaryCurve OpenClosedTFT.isManifold_boundaryCurve

variable {T : DisorientedSmoothing}

/-- A curve through a point of an end.  Through a mark it runs from the side away from the fringe to
the side of the fringe. -/
def EndPoint.curve : EndPoint T → ℝ → EndPoint T
  | inl (inl a), s => if h : |s| ∈ Ioo (0 : ℝ) 1 then inr (inr ((a, decide (0 < s)), ⟨|s|, h⟩))
      else inl (inl a)
  | inl (inr a), s => if h : 1 - |s| ∈ Ioo (0 : ℝ) 1 then
      inr (inr (T.interval.symm (a, decide (0 < s)), ⟨1 - |s|, h⟩)) else inl (inr a)
  | inr (inl p), s => inr (inl (p.1, Circle.exp s))
  | inr (inr p), s => if h : s ∈ Ioo (0 : ℝ) 1 then inr (inr (p.1, ⟨s, h⟩)) else inr (inr p)

/-- The time at which the curve through a point of an end is at this point. -/
def EndPoint.time : EndPoint T → ℝ
  | inl _ => 0
  | inr (inl p) => (p.2 : ℂ).arg
  | inr (inr p) => p.2

theorem EndPoint.curve_time (p : EndPoint T) : p.curve p.time = p := by
  rcases p with (a | a) | (⟨c, z⟩ | ⟨i, t⟩)
  · simp [curve, time]
  · simp [curve, time]
  · simp [curve, time, Circle.exp_arg]
  · exact dif_pos t.2

namespace SmoothCobordism

variable {A B : DisorientedSmoothing} (M : SmoothCobordism A B)

variable {M}

/-- A function that defines a seam near a mark is neat there. -/
theorem isNeatAt_of_defines {φ : M.carrier → ℝ} {x : M.carrier} (hx : x ∈ M.seam)
    (hφ : M.disorientation.Defines φ x) : IsNeatAt φ x := by
  obtain ⟨U, hU, -, -, -, hfr, -⟩ := hφ
  exact Khovanov.DisorientedManifold.IsNeat.isNeatAt (d := M.disorientation)
    (fun _ h => exists_direction h) hx (hfr _ (mem_of_mem_nhds hU) hx)

/-- A curve along the boundary which crosses a seam with speed one is a local parametrisation of
the boundary. -/
theorem isLocalDiffeomorphAt_and_height {φ : M.carrier → ℝ} {m : EndMark A B}
    (hφ : M.disorientation.Defines φ (M.mark m)) {g : Bool → ℝ → M.carrier}
    (hg : ∀ b, Tendsto (g b) (𝓝[≥] 0) (𝓝 (M.mark m)))
    (hgφ : ∀ b, ∀ᶠ t in 𝓝[≥] (0 : ℝ), φ (g b t) = if b then t else -t)
    {σ : ℝ → (𝓡∂ 2).boundary M.carrier} (hσ : ∀ᶠ s in 𝓝 (0 : ℝ), (σ s).1 = g (decide (0 < s)) |s|)
    (hσ0 : (σ 0).1 = M.mark m) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ σ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℝ), φ (σ s).1 = s := by
  have h1 : Tendsto (fun s : ℝ => |s|) (𝓝 0) (𝓝[≥] 0) :=
    tendsto_nhdsWithin_iff.2
      ⟨continuous_abs.tendsto' _ _ abs_zero, .of_forall fun s => abs_nonneg s⟩
  have hc : ContinuousAt σ 0 := IsInducing.subtypeVal.continuousAt_iff.2 fun U hU => by
    rw [comp_apply, hσ0] at hU
    show ∀ᶠ s in 𝓝 (0 : ℝ), (σ s).1 ∈ U
    filter_upwards [hσ, h1.eventually (hg true hU), h1.eventually (hg false hU)] with s h2 h3 h4
    rw [h2]
    cases decide (0 < s)
    exacts [h4, h3]
  have hh : ∀ᶠ s in 𝓝 (0 : ℝ), φ (σ s).1 = s := by
    filter_upwards [hσ, h1.eventually (hgφ true), h1.eventually (hgφ false)] with s h2 h3 h4
    rw [h2]
    by_cases hs : 0 < s
    · simpa [hs, abs_of_pos hs] using h3
    · simpa [hs, abs_of_nonpos (not_lt.1 hs)] using h4
  have hd : IsLocalDiffeomorphAt (𝓡 1) 𝓘(ℝ, ℝ) ∞
      (fun b : (𝓡∂ 2).boundary M.carrier => φ b.1) (σ 0) := by
    refine IsNeatAt.isLocalDiffeomorphAt_boundary ?_ ?_
    · rw [hσ0]
      exact isNeatAt_of_defines (M.mark_mem_seam m) hφ
    · rw [hσ0]
      obtain ⟨U, hU, hs, -⟩ := hφ
      exact (eventually_mem_nhds_iff.2 hU).mono fun y hy => hs.contMDiffAt hy
  have h2 := hd.localInverse_isLocalDiffeomorphAt
  rw [hh.self_of_nhds] at h2
  refine ⟨isLocalDiffeomorphAt_congr_of_eventuallyEq h2 ?_, hh⟩
  filter_upwards [hh, hc.eventually hd.localInverse_eventuallyEq_left] with s h3 h4
  exact (congrArg hd.localInverse h3).symm.trans h4

/-- The map `f` places the end `T` on the boundary of a surface, as a smooth curve on which the
heights `φ` at the marks grow with speed one. -/
structure IsPlacedEnd (φ : T.Mark → M.carrier → ℝ)
    (f : EndPoint T → (𝓡∂ 2).boundary M.carrier) : Prop where
  injective : Injective f
  isLocalDiffeomorphAt : ∀ p : EndPoint T,
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun s => f (p.curve s)) p.time
  height : ∀ m, ∀ᶠ s in 𝓝 (0 : ℝ), φ m (f (EndPoint.curve (inl m) s)).1 = s

/-- **The ends of a disoriented surface are smooth curves** if the intervals cross the seams with
speed one. -/
theorem isPlacedEnd {φ : EndMark A B → M.carrier → ℝ}
    (hφ : ∀ m, M.disorientation.Defines (φ m) (M.mark m))
    (hτ : ∀ i, ∀ᶠ t in 𝓝[≥] (0 : ℝ),
      φ i.start.1 (M.interval i t) = (if i.start.2 then t else -t) ∧
        φ i.finish.1 (M.interval i (1 - t)) = (if i.finish.2 then t else -t))
    {km : T.Mark → EndMark A B} {kc : T.Circle → A.Circle ⊕ B.Circle}
    {ki : T.Source × Bool → EndInterval A B} (hs : ∀ i, (ki i).start = (km (inl i.1), i.2))
    (hf : ∀ i, (ki i).finish = (km (inr (T.interval i).1), (T.interval i).2))
    {f : EndPoint T → (𝓡∂ 2).boundary M.carrier} (hfj : Injective f)
    (hfm : ∀ m, (f (inl m)).1 = M.mark (km m))
    (hfc : ∀ c z, (f (inr (inl (c, z)))).1 = M.circle (kc c) z)
    (hfi : ∀ i t, (f (inr (inr (i, t)))).1 = M.interval (ki i) t) :
    M.IsPlacedEnd (fun m => φ (km m)) f := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have h0 : ∀ i, Tendsto (M.interval i) (𝓝[≥] 0) (𝓝 (M.mark i.start.1)) := fun i => by
    have h1 := (M.contMDiffOn_interval i).continuousOn 0 (left_mem_Icc.2 zero_le_one)
    rwa [ContinuousWithinAt, M.interval_zero, nhdsWithin_Icc_eq_nhdsGE one_pos] at h1
  have h1 : ∀ i, Tendsto (fun t => M.interval i (1 - t)) (𝓝[≥] 0) (𝓝 (M.mark i.finish.1)) :=
    fun i => by
    have h1 := (M.contMDiffOn_interval i).continuousOn 1 (right_mem_Icc.2 zero_le_one)
    rw [ContinuousWithinAt, M.interval_one, nhdsWithin_Icc_eq_nhdsLE one_pos] at h1
    refine h1.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact (continuous_const.sub continuous_id).continuousWithinAt.tendsto.trans (by simp)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_le_self _ (mem_Ici.1 ht)
  have hlt : ∀ᶠ s : ℝ in 𝓝 0, |s| < 1 :=
    continuous_abs.continuousAt.eventually_lt_const (by simp)
  have key : ∀ m, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun s => f (EndPoint.curve (inl m) s)) 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℝ), φ (km m) (f (EndPoint.curve (inl m) s)).1 = s := by
    rintro (a | a)
    · refine isLocalDiffeomorphAt_and_height (hφ (km (inl a)))
        (g := fun b t => M.interval (ki (a, b)) t) (fun b => ?_) (fun b => ?_)
        (hlt.mono fun s h => ?_) ?_
      · have h2 := h0 (ki (a, b))
        rwa [hs] at h2
      · have h2 := (hτ (ki (a, b))).mono fun t ht => ht.1
        simpa only [hs] using h2
      · rcases eq_or_ne s 0 with rfl | h2
        · refine (congrArg (fun q => (f q).1) (EndPoint.curve_time (inl (inl a)))).trans ?_
          rw [hfm, abs_zero, M.interval_zero, hs]
        · rw [EndPoint.curve, dif_pos ⟨abs_pos.2 h2, h⟩]
          exact hfi _ _
      · exact (congrArg (fun q => (f q).1) (EndPoint.curve_time (inl (inl a)))).trans (hfm _)
    · refine isLocalDiffeomorphAt_and_height (hφ (km (inr a)))
        (g := fun b t => M.interval (ki (T.interval.symm (a, b))) (1 - t)) (fun b => ?_)
        (fun b => ?_) (hlt.mono fun s h => ?_) ?_
      · have h2 := h1 (ki (T.interval.symm (a, b)))
        rwa [hf, Equiv.apply_symm_apply] at h2
      · have h2 := (hτ (ki (T.interval.symm (a, b)))).mono fun t ht => ht.2
        simpa only [hf, Equiv.apply_symm_apply] using h2
      · rcases eq_or_ne s 0 with rfl | h2
        · refine (congrArg (fun q => (f q).1) (EndPoint.curve_time (inl (inr a)))).trans ?_
          rw [hfm, abs_zero, sub_zero, M.interval_one, hf, Equiv.apply_symm_apply]
        · rw [EndPoint.curve, dif_pos ⟨sub_pos.2 h, sub_lt_self _ (abs_pos.2 h2)⟩]
          exact hfi _ _
      · exact (congrArg (fun q => (f q).1) (EndPoint.curve_time (inl (inr a)))).trans (hfm _)
  refine ⟨hfj, fun p => ?_, fun m => (key m).2⟩
  rcases p with m | (⟨c, z⟩ | ⟨i, t⟩)
  · exact (key m).1
  · have h2 : (fun s => (f (EndPoint.curve (inr (inl (c, z))) s)).1) =
        fun s => M.circle (kc c) (Circle.exp s) := funext fun s => hfc c _
    refine isLocalDiffeomorphAt_boundary_of_velocity (.of_forall fun s => ?_) ?_
    · rw [h2]
      exact ((M.contMDiff_circle _).comp contMDiff_circleExp).contMDiffAt
    · rw [h2]
      obtain ⟨_, e, -, he, -⟩ := M.directedAlong_circle (kc c) (z : ℂ).arg
      intro h3
      exact e.ne_zero 1 (he.trans h3)
  · have h2 : ∀ s ∈ Ioo (0 : ℝ) 1, (fun s => (f (EndPoint.curve (inr (inr (i, t))) s)).1) =ᶠ[𝓝 s]
        M.interval (ki i) := fun s hs => by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with s hs
      rw [EndPoint.curve, dif_pos hs]
      exact hfi i ⟨s, hs⟩
    refine isLocalDiffeomorphAt_boundary_of_velocity ?_ ?_
    · filter_upwards [Ioo_mem_nhds t.2.1 t.2.2] with s hs
      exact ((M.contMDiffOn_interval (ki i)).contMDiffAt
        (Icc_mem_nhds hs.1 hs.2)).congr_of_eventuallyEq (h2 s hs)
    · obtain ⟨_, e, -, he, -⟩ := M.directedAlong_interval (ki i) t t.2
      rw [curveVelocity, mfderivWithin_of_mem_nhds (Icc_mem_nhds t.2.1 t.2.2)] at he
      intro h3
      have h4 := (h2 t t.2).mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓡∂ 2)
      exact e.ne_zero 1 (he.trans ((DFunLike.congr_fun h4 (1 : ℝ)).symm.trans h3))

end SmoothCobordism

end ClarkMorrisonWalker
