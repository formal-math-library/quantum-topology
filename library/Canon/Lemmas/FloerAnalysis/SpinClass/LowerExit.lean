/-
The exit map of the lower handlebody is smooth and its derivative kills only the field.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.LowerFlow
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Smoothness of the exit map

The function increases with non-zero speed through the level, so by the implicit function theorem
the time at which the level is met is smooth, and so is the exit map.  Its derivative kills the
field and nothing else.

## Main results

* `FloerAnalysis.SpinClass.LowerFlow.contMDiffAt_exit`
* `FloerAnalysis.SpinClass.LowerFlow.eq_smul_field_of_mfderiv_exit`
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace FloerAnalysis.SpinClass.LowerFlow

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ} {w : ∀ q : M, TangentSpace (𝓡 3) q} (F : LowerFlow w g)

omit [T2Space M] in
/-- The flow at a fixed time is smooth. -/
theorem contMDiff_flow_at (t : ℝ) : ContMDiff (𝓡 3) (𝓡 3) ∞ (F.Θ t) :=
  F.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)

omit [T2Space M] in
/-- The time at which the level is met is smooth. -/
theorem contMDiffAt_time [T2Space M] {p : M} (hp : p ∈ F.crossing) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ F.time p := by
  set e := chartAt R3 p
  have hpe : p ∈ e.source := mem_chart_source R3 p
  set G : R3 × ℝ → ℝ := fun v => F.f (F.Θ v.2 (e.symm v.1)) with hG
  set u : R3 × ℝ := (e p, F.time p)
  have hsymm : ContMDiffAt (𝓡 3) (𝓡 3) ∞ e.symm (e p) :=
    (contMDiffOn_chart_symm (I := 𝓡 3)).contMDiffAt
      (e.open_target.mem_nhds (e.map_source hpe))
  have hcdf : ContDiffAt ℝ ∞ G u := by
    refine ContMDiffAt.contDiffAt ?_
    exact (F.f_smooth.contMDiffAt.comp u <| F.contMDiff.contMDiffAt.comp u <|
      (contDiffAt_snd.contMDiffAt).prodMk (hsymm.comp u contDiffAt_fst.contMDiffAt))
  have hGu : G u = F.c := by
    simp only [hG, u, e.left_inv hpe]
    exact F.exit_mem_level hp
  have hder : fderiv ℝ G u (0, 1) =
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F.f (F.exit p) (w (F.exit p))) := by
    have h1 : HasDerivAt (fun t => G (e p, t)) (fderiv ℝ G u (0, 1)) (F.time p) :=
      (hcdf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (F.time p)
        ((hasDerivAt_const _ (e p)).prodMk (hasDerivAt_id _))
    have h2 : HasDerivAt (fun t => G (e p, t))
        (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F.f (F.exit p) (w (F.exit p))) (F.time p) := by
      simp only [hG, e.left_inv hpe]
      exact hasDerivAt_comp F.mdifferentiable_f (F.integral p) (F.time p)
    exact h1.unique h2
  have hne : fderiv ℝ G u (0, 1) ≠ 0 := by
    rw [hder]
    exact (F.increasing _ (F.ne_zero_of_level (F.exit_mem_level hp))).ne'
  have if₂ : (fderiv ℝ G u ∘L .inr ℝ R3 ℝ).IsInvertible :=
    ⟨ContinuousLinearEquiv.smulLeft (Units.mk0 _ hne), by
      ext
      simp⟩
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hψ := hcdf.contDiffAt_implicitFunction hn if₂
  have hev : (fun x => F.time (e.symm x)) =ᶠ[𝓝 (e p)] hcdf.implicitFunction hn if₂ := by
    have hc : ContinuousAt (fun x => F.time (e.symm x)) (e p) := by
      refine ContinuousAt.comp (g := F.time) ?_ hsymm.continuousAt
      rw [e.left_inv hpe]
      exact F.continuousAt_time hp
    have hlim : Tendsto (fun x => (x, F.time (e.symm x))) (𝓝 (e p)) (𝓝 u) := by
      have h := ((continuousAt_id (x := e p)).prodMk hc).tendsto
      simpa only [u, id, e.left_inv hpe] using h
    filter_upwards [hlim.eventually (hcdf.eventually_apply_eq_iff_implicitFunction hn if₂),
      hsymm.continuousAt.preimage_mem_nhds
        (F.isOpen_crossing.mem_nhds (by rwa [e.left_inv hpe]))] with x hx hxc
    exact (hx.1 ((F.exit_mem_level hxc).trans hGu.symm)).symm
  refine ((hψ.congr_of_eventuallyEq hev).contMDiffAt.comp p
    ((contMDiffOn_chart (I := 𝓡 3)).contMDiffAt (e.open_source.mem_nhds hpe))).congr_of_eventuallyEq
    ?_
  filter_upwards [e.open_source.mem_nhds hpe] with q hq
  exact congrArg F.time (e.left_inv hq).symm

/-- The exit map is smooth. -/
theorem contMDiffAt_exit {p : M} (hp : p ∈ F.crossing) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ F.exit p :=
  F.contMDiff.contMDiffAt.comp p ((F.contMDiffAt_time hp).prodMk contMDiffAt_id)

/-- The derivative of the exit map is that of the flow and a multiple of the field. -/
theorem mfderiv_exit_apply {p : M} (hp : p ∈ F.crossing) (V : TangentSpace (𝓡 3) p) :
    (show TangentSpace (𝓡 3) (F.Θ (F.time p) p) from mfderiv (𝓡 3) (𝓡 3) F.exit p V) =
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F.time p V) • w (F.Θ (F.time p) p) +
        mfderiv (𝓡 3) (𝓡 3) (F.Θ (F.time p)) p V := by
  have ht := (F.contMDiffAt_time hp).mdifferentiableAt (by simp)
  have hΘ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) (fun z : ℝ × M => F.Θ z.1 z.2)
      (F.time p, p) :=
    F.contMDiff.mdifferentiable (by simp) _
  have h := HasMFDerivAt.comp (f := fun y => (F.time y, y)) p hΘ.hasMFDerivAt (ht.hasMFDerivAt.prodMk (hasMFDerivAt_id (I := 𝓡 3) p))
  rw [show mfderiv (𝓡 3) (𝓡 3) F.exit p = _ from h.mfderiv]
  refine (mfderiv_prod_eq_add_apply hΘ).trans ?_
  show mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => F.Θ t p) (F.time p) _ + _ = _
  rw [(F.integral p (F.time p)).mfderiv]
  rfl

/-- The derivative of the exit map kills the field. -/
theorem mfderiv_exit_field {p : M} (hp : p ∈ F.crossing) :
    mfderiv (𝓡 3) (𝓡 3) F.exit p (w p) = 0 := by
  have h := ((F.contMDiffAt_exit hp).mdifferentiableAt (by simp)).hasMFDerivAt
  rw [← F.flow_zero p] at h
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (F.exit ∘ fun t => F.Θ t p) 0 _ :=
    h.comp (0 : ℝ) (F.integral p 0)
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (F.exit ∘ fun t => F.Θ t p) 0
      (0 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) →L[ℝ] TangentSpace (𝓡 3) (F.exit p)) := by
    rw [show F.exit ∘ (fun t => F.Θ t p) = fun _ => F.exit p from funext (F.exit_flow hp)]
    exact hasMFDerivAt_const _ _
  have h3 := congrArg (fun L => L (1 : ℝ)) (hasMFDerivAt_unique h1 h2)
  have h4 : mfderiv (𝓡 3) (𝓡 3) F.exit (F.Θ 0 p) ((1 : ℝ) • w (F.Θ 0 p)) = 0 := h3
  rw [one_smul] at h4
  rwa [F.flow_zero] at h4

/-- The function stays constant along the derivative of the exit map. -/
theorem mfderiv_f_exit {p : M} (hp : p ∈ F.crossing) (V : TangentSpace (𝓡 3) p) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F.f (F.exit p) (mfderiv (𝓡 3) (𝓡 3) F.exit p V) = 0 := by
  have he := (F.contMDiffAt_exit hp).mdifferentiableAt (by simp)
  rw [← mfderiv_comp_apply p (F.mdifferentiable_f _) he]
  have hev : F.f ∘ F.exit =ᶠ[𝓝 p] fun _ => F.c :=
    mem_of_superset (F.isOpen_crossing.mem_nhds hp) fun q hq => F.exit_mem_level hq
  rw [hev.mfderiv_eq, mfderiv_const]
  rfl

omit [T2Space M] in
/-- The derivative of the flow at a fixed time is injective. -/
theorem mfderiv_flow_injective (t : ℝ) (p : M) :
    Injective (mfderiv (𝓡 3) (𝓡 3) (F.Θ t) p) := by
  have hd : ∀ s, MDifferentiable (𝓡 3) (𝓡 3) (F.Θ s) := fun s =>
    (F.contMDiff_flow_at s).mdifferentiable (by simp)
  have hid : F.Θ (-t) ∘ F.Θ t = id := funext fun q => F.flow_neg t q
  have h := mfderiv_comp p (hd (-t) _) (hd t p)
  rw [hid, mfderiv_id] at h
  exact fun V V' e =>
    (congrArg (fun L => L V) h).trans ((congrArg
      (mfderiv (𝓡 3) (𝓡 3) (F.Θ (-t)) (F.Θ t p)) e).trans (congrArg (fun L => L V') h).symm)

/-- The derivative of the exit map kills nothing but the field. -/
theorem eq_smul_field_of_mfderiv_exit {p : M} (hp : p ∈ F.crossing) {V : TangentSpace (𝓡 3) p}
    (hV : mfderiv (𝓡 3) (𝓡 3) F.exit p V = 0) : ∃ r : ℝ, V = r • w p := by
  have h := (F.mfderiv_exit_apply hp V).symm.trans hV
  refine ⟨-(show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F.time p V),
    F.mfderiv_flow_injective (F.time p) p ?_⟩
  rw [map_smul, mfderiv_flow_field (fun s => (F.contMDiff_flow_at s).mdifferentiable (by simp))
    F.flow_zero F.integral F.flow_add, neg_smul]
  exact eq_neg_of_add_eq_zero_right h

end FloerAnalysis.SpinClass.LowerFlow
