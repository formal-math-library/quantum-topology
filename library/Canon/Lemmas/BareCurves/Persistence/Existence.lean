/-
Holomorphic curves persist when the almost complex structures change.
-/
import Canon.Lemmas.BareCurves.CurveFamily.Solutions
import Canon.Lemmas.BareCurves.NearTangent
import Canon.Lemmas.BareCurves.Persistence.Linearisation
import Canon.Lemmas.BareCurves.Persistence.Parameters

/-!
# Holomorphic curves persist

## Main result

* `BareCurves.exists_curveFamily`: a holomorphic curve whose normal operator is onto lies in a
  smooth family of surfaces that are holomorphic for the structures near the given one, after a
  change of the complex structure of the surface in a given open set.
-/

open Filter Metric Set SkeinCount Topology
open scoped Manifold ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [CompleteSpace P] {J' : P → EndoField E X} {e₀ : P} {i : M → X} {u : S → X} {I : S → E →L[ℝ] E}

/-- **Curves persist.**  A holomorphic curve whose normal operator is onto lies in a smooth family
of surfaces that are holomorphic for the structures near the given one, after a change of the
complex structure of the surface in a given open set. -/
theorem exists_curveFamily (hJ : IsSmoothFamily J' e₀) (hu : IsBorderedCurve (J' e₀) i u)
    (hI : IsNormalRotation (J' e₀) u I) (hn : ∀ f ∈ normalForms (J' e₀) u I,
      ∃ w ∈ normalSections u i I, normalOperator (J' e₀) u I 0 w = f)
    {O : Set S} (hO : IsOpen O) (hne : ∀ p, (connectedComponent p ∩ O).Nonempty) :
    ∃ V ∈ 𝓝 e₀, ∃ w : P → S → X, w e₀ = u ∧
      ContMDiffOn (𝓘(ℝ, P).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun q : P × S => w q.1 q.2) (V ×ˢ univ) ∧
      ∀ e ∈ V, (∀ p, HasComplexPlaneAt (J' e) (w e) p) ∧
        MapsTo (w e) ((𝓡∂ 2).boundary S) (range i) ∧
        ∀ p ∉ O, ∀ v, curveDeriv (E := E) (w e) p (turn v) =
          structureAt (J' e) (w e p) (curveDeriv (w e) p v) := by
  obtain ⟨n, a, b, h1, h2, h3, h4, h5⟩ := exists_isSummand hu hu.isSubbundle_id
  have h : IsSummand (J' e₀) i u (fun _ => .id ℝ E) a b := ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨F, ρ, hF⟩ := h.exists_isAddition hu
  obtain ⟨m, μ, τ, hμτ, hs, d, y₀, z₀, hz₀, hk⟩ := h.exists_parameters hu hI hn hO hne
  obtain ⟨r, hr, hrρ, hC⟩ := hF.isCurveFamily hJ h hu (fun k => (hμτ k).1) (fun k => (hμτ k).2.1)
    fun k => (hμτ k).2.2.2
  obtain ⟨r', hr', y, z, hy, hz, hy0, hz0, -, hsol, -⟩ := exists_solutions hC (fun f hf => by
    obtain ⟨y, z, hz, hf⟩ := hs f hf
    exact ⟨y, z, hz, fun p v =>
      (linearTerm_familyForm hF hu h hC (fun k => (hμτ k).2.2.2) y z p v).trans (hf p v)⟩)
    y₀ z₀ hz₀ fun y z hz => by
      simp only [linearTerm_familyForm hF hu h hC (fun k => (hμτ k).2.2.2)]
      exact hk y z hz
  let T (e : P) : P × (Fin d → ℝ) := (e - e₀, 0)
  have hT : ContMDiff 𝓘(ℝ, P) 𝓘(ℝ, P × (Fin d → ℝ)) ∞ T :=
    ((contDiff_id.sub contDiff_const).prodMk contDiff_const).contMDiff
  have hT0 : T e₀ = 0 := by simp [T]
  let w (e : P) (p : S) : X := F p (z (T e) p)
  let V : Set P := {e | T e ∈ ball 0 r' ∧ (e - e₀, y (T e)) ∈ ball (0 : P × (Fin m → ℝ)) r ∧
    ∀ p, z (T e) p ∈ ball (0 : Fin n → ℂ) r}
  have hzs {e : P} (he : T e ∈ ball 0 r') (p : S) : ContMDiffAt (𝓘(ℝ, P).prod (𝓡∂ 2))
      𝓘(ℝ, Fin n → ℂ) ∞ (fun q : P × S => z (T q.1) q.2) (e, p) :=
    (hz.contMDiffAt (x := (T e, p)) (prod_mem_nhds (isOpen_ball.mem_nhds he) univ_mem)).comp (e, p)
      ((hT.contMDiffAt.comp (e, p) contMDiffAt_fst).prodMk contMDiffAt_snd)
  have hV : V ∈ 𝓝 e₀ := by
    have h1 : ∀ᶠ e in 𝓝 e₀, T e ∈ ball 0 r' :=
      hT.continuous.continuousAt.preimage_mem_nhds (hT0 ▸ ball_mem_nhds _ hr')
    have h2 : ContinuousAt (fun e => (e - e₀, y (T e))) e₀ :=
      (continuousAt_id.sub continuousAt_const).prodMk (ContinuousAt.comp (g := y)
        (hT0 ▸ (hy.contDiffAt (ball_mem_nhds _ hr')).continuousAt) hT.continuous.continuousAt)
    have h3 := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := e₀)
      (P := fun e p => z (T e) p ∈ ball (0 : Fin n → ℂ) r) fun p _ =>
        (hzs (hT0 ▸ mem_ball_self hr') p).continuousAt.eventually
          (isOpen_ball.mem_nhds (by simp [hT0, hz0, hr]))
    have h4 : ball (0 : P × (Fin m → ℝ)) r ∈ 𝓝 (e₀ - e₀, y (T e₀)) := by
      rw [hT0, hy0, sub_self]
      exact ball_mem_nhds _ hr
    filter_upwards [h1, h2.preimage_mem_nhds h4, h3] with e h1 h2 h3
    exact ⟨h1, h2, fun p => h3 p (mem_univ p)⟩
  have hws : ContMDiffOn (𝓘(ℝ, P).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun q : P × S => w q.1 q.2)
      (V ×ˢ univ) := by
    rintro ⟨e, p⟩ ⟨he, -⟩
    exact ((hF.contMDiffAt (ball_subset_ball hrρ (he.2.2 p))).comp (e, p)
      (contMDiffAt_snd.prodMk (hzs he.1 p))).contMDiffWithinAt
  have hw0 : w e₀ = u := funext fun p => by
    simp [w, hT0, hz0, hF.apply_zero]
  have heq {e : P} (he : e ∈ V) (p : S) (v : EuclideanSpace ℝ (Fin 2)) :
      curveDeriv (E := E) (w e) p v + structureAt (J' e) (w e p)
        (curveDeriv (w e) p (tilted (∑ k, y (T e) k • μ k p) v)) = 0 := by
    have hzp : z (T e) p ∈ ball (0 : Fin n → ℂ) ρ := ball_subset_ball hrρ (he.2.2 p)
    have h1 := (hsol (T e) he.1).2 p v
    have h2 := equation_of_pullback (hF.fibreDeriv_proj (fun p e => (h.apply_apply p e).1) hzp)
      (hF.eq_zero p _ hzp) (fun e => (h.apply_apply p e).2.2) (fun z => (h.proj_apply p z).2) h1
    have h3 (v) := curveDeriv_function ((hF.contMDiffAt hzp).mdifferentiableAt (by simp))
      ((hsol (T e) he.1).1.1.mdifferentiable (by simp) p) v
    have h4 : J' (e₀ + ((T e).1, y (T e)).1) = J' e := congrArg J' (add_sub_cancel e₀ e)
    rw [h4] at h2
    change curveDeriv (E := E) (fun q => F q (z (T e) q)) p v + structureAt (J' e) _
      (curveDeriv (fun q => F q (z (T e) q)) p _) = 0
    rw [h3, h3]
    exact h2
  have h6 := (tendsto_id.prodMk (hw0 ▸ tendsto_nearTangent hV hws)).eventually
    (eventually_hasComplexPlaneAt hJ hu.contMDiff hu.injective hu.isHolomorphic)
  obtain ⟨O', hO', hJc, -⟩ := hJ
  have h7 {e : P} (he : e ∈ V ∩ O') (p : S) (v : EuclideanSpace ℝ (Fin 2)) :
      structureAt (J' e) (w e p) (curveDeriv (w e) p v) =
        curveDeriv (E := E) (w e) p (tilted (∑ k, y (T e) k • μ k p) v) := by
    have h1 := congrArg (structureAt (J' e) (w e p)) (heq he.1 p v)
    rwa [map_add, map_zero, structureAt_structureAt (hJc e he.2), ← sub_eq_add_neg, sub_eq_zero]
      at h1
  refine ⟨V ∩ O' ∩ {e | _}, inter_mem (inter_mem hV hO') h6, w, hw0,
    hws.mono (prod_mono_left (inter_subset_left.trans inter_subset_left)), fun e he =>
      ⟨he.2 fun p v => ⟨_, (h7 he.1 p v).symm⟩, fun p hp => ?_, fun p hp v => ?_⟩⟩
  · exact hF.mem p hp _ (ball_subset_ball hrρ (he.1.1.2.2 p)) ((hsol _ he.1.1.1).1.2 p hp)
  · have h8 : ∑ k, y (T e) k • μ k p = 0 :=
      ContinuousLinearMap.ext fun v => by simp [(hμτ _).2.2.1 p hp]
    rw [h7 he.1, h8, tilted_zero]

end BareCurves
