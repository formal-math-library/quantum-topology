/-
The coordinates of the points near a closed orbit.
-/
import Canon.Lemmas.EmbeddedContact.Ends.WindingNumbers
import Canon.Lemmas.EmbeddedContact.Index.CylinderPoint

/-!
# The coordinates of points near a closed orbit

Coordinates near a closed orbit are functions of the point: an angle along the orbit, as a number of
absolute value one, and a complex number across it.  A motion takes the orbit for a short time to a
curve that turns round it as often as the velocity of the motion turns in the frame of the
coordinates.

## Main definitions

* `EmbeddedContact.IsTubeChart γ Ψ ρ N κ η`: the coordinates `κ` and `η` on the neighbourhood `N`.

## Main results

* `EmbeddedContact.IsOrbitTube.exists_isTubeChart`: they exist.
* `EmbeddedContact.IsTubeChart.eventually_hasWinding`: the turns of the moved orbit.
-/

open Filter Function Manifold3 Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {γ : ℝ → M} {Ψ : ℝ × ℂ → M} {ρ T : ℝ} {N : Set M} {κ η : M → ℂ}

variable (γ Ψ ρ N κ η) in
/-- On the neighbourhood `N` of the orbit `γ` the functions `κ` and `η` are the coordinates given by
`Ψ`: along the orbit, as a number of absolute value one, and across it. -/
structure IsTubeChart : Prop where
  pos : 0 < ρ
  injOn : InjOn (cylinderPoint Ψ) {q | q.1 ≠ 0 ∧ ‖q.2‖ < ρ}
  isOpen : IsOpen N
  range_subset : range γ ⊆ N
  continuousOn_angle : ContinuousOn κ N
  continuousOn : ContinuousOn η N
  contMDiffAt (t : ℝ) : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ η (γ t)
  ne_zero {y : M} : y ∈ N → κ y ≠ 0
  norm_lt {y : M} : y ∈ N → ‖η y‖ < ρ
  cylinderPoint_eq {y : M} : y ∈ N → ∀ s : ℝ, cylinderPoint Ψ (Real.exp s * κ y, η y) = (s, y)
  map_eq (θ : ℝ) {w : ℂ} : ‖w‖ < ρ →
    κ (Ψ (θ, w)) = Complex.exp (2 * π * θ * Complex.I) ∧ η (Ψ (θ, w)) = w

variable [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- **The coordinates near a closed orbit.** -/
theorem IsOrbitTube.exists_isTubeChart [T2Space M] (h : IsOrbitTube α γ T Ψ)
    (hγ : IsReebOrbit α γ T) : ∃ ρ N κ η, IsTubeChart γ Ψ ρ N κ η := by
  obtain ⟨ρ, e, N, hρ, he, hsource, hN, hγN, hNe⟩ := h.exists_openPartialHomeomorph hγ
  have hNe' {y : M} (hy : y ∈ N) : ((0 : ℝ), y) ∈ e.target := hNe ⟨mem_univ _, hy⟩
  have hsymm {y : M} (hy : y ∈ N) : (e.symm (0, y)).1 ≠ 0 ∧ ‖(e.symm (0, y)).2‖ < ρ := by
    have h1 := e.map_target (hNe' hy)
    rwa [hsource] at h1
  have hc : ContinuousOn (fun y => e.symm ((0 : ℝ), y)) N :=
    e.continuousOn_symm.comp (by fun_prop) fun y hy => hNe' hy
  have hΨ (θ : ℝ) {w : ℂ} (hw : ‖w‖ < ρ) :
      e.symm (0, Ψ (θ, w)) = (Complex.exp (2 * π * θ * Complex.I), w) := by
    have h1 : (Complex.exp (2 * π * θ * Complex.I), w) ∈ e.source := by
      rw [hsource]
      exact ⟨Complex.exp_ne_zero _, hw⟩
    rw [← e.left_inv h1, he, cylinderPoint_exp h.map_add_one]
    have h2 : logPoint Ψ (2 * π * θ * Complex.I, w) = (0, Ψ (θ, w)) := by
      have := Real.pi_ne_zero
      refine Prod.ext (by simp [logPoint]) (congrArg (fun x => Ψ (x, w)) ?_)
      simp
    rw [h2]
  refine ⟨ρ, N, fun y => (e.symm (0, y)).1, fun y => (e.symm (0, y)).2, hρ, ?_, hN, hγN,
    continuous_fst.comp_continuousOn hc, continuous_snd.comp_continuousOn hc, fun t => ?_,
    fun hy => (hsymm hy).1, fun hy => (hsymm hy).2, fun {y} hy s => ?_, fun θ w hw => ?_⟩
  · rw [← he, ← hsource]
    exact e.injOn
  · have hf := h.isLocalDiffeomorphAt (Complex.exp_ne_zero (2 * π * (t / T : ℝ) * Complex.I))
    let q : ℂ × ℂ := (Complex.exp (2 * π * (t / T : ℝ) * Complex.I), 0)
    have hq : q ∈ e.source := by
      rw [hsource]
      exact ⟨Complex.exp_ne_zero _, by simpa [q]⟩
    have hqt : cylinderPoint Ψ q = (0, γ t) := by
      have h1 := hΨ (t / T) (w := 0) (by simpa)
      rw [h.map_zero, mul_div_cancel₀ _ hγ.1.ne'] at h1
      rw [← he, show q = e.symm (0, γ t) from h1.symm, e.right_inv (hNe' (hγN (mem_range_self t)))]
    have h1 : e.symm =ᶠ[𝓝 (cylinderPoint Ψ q)] hf.localInverse := by
      have h2 : hf.localInverse (cylinderPoint Ψ q) = q := hf.localInverse_left_inv
        hf.localInverse_mem_target
      filter_upwards [hf.localInverse_eventuallyEq_right,
        hf.localInverse_contMDiffAt.continuousAt.eventually (h2.symm ▸ e.open_source.mem_nhds hq)]
        with x hx hx'
      rw [← e.left_inv hx', he]
      exact congrArg e.symm hx.symm
    have h2 := hf.localInverse_contMDiffAt.congr_of_eventuallyEq h1
    rw [hqt] at h2
    have h3 : ContDiff ℝ ∞ (Prod.snd : ℂ × ℂ → ℂ) := contDiff_snd
    exact h3.contMDiff.contMDiffAt.comp (γ t) (h2.comp (γ t) (contMDiffAt_const.prodMk
      contMDiffAt_id))
  · have h1 : cylinderPoint Ψ ((e.symm (0, y)).1, (e.symm (0, y)).2) = (0, y) := by
      rw [← he]
      exact e.right_inv (hNe' hy)
    rw [cylinderPoint_smul (Real.exp_pos s) (hsymm hy).1, h1, Real.log_exp, add_zero]
  · rw [hΨ θ hw]
    exact ⟨rfl, rfl⟩

/-- What holds for small times near each point of a closed orbit holds on the orbit. -/
theorem eventually_forall_orbit (hγ : IsReebOrbit α γ T) {p : ℝ → M → Prop}
    (hp : ∀ t, ∀ᶠ q : ℝ × ℝ in 𝓝 (0, t), p q.1 (γ q.2)) : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ t, p ε (γ t) := by
  filter_upwards [isCompact_Icc.eventually_forall_of_forall_eventually (K := Icc 0 T)
    (P := fun ε t => p ε (γ t)) fun t _ => hp t] with ε hε t
  obtain ⟨s, hs, hst⟩ := hγ.2.2.1.exists_mem_Ico₀ hγ.1 t
  rw [hst]
  exact hε s ⟨hs.1, hs.2.le⟩

namespace IsTubeChart

variable (h : IsTubeChart γ Ψ ρ N κ η)
include h

omit [IsManifold (𝓡 3) ∞ M] in
/-- The coordinates of the points of the orbit. -/
theorem map_orbit (hΨ : ∀ θ, Ψ (θ, 0) = γ (T * θ)) (hT : 0 < T) (t : ℝ) :
    κ (γ t) = Complex.exp (2 * π * (t / T : ℝ) * Complex.I) ∧ η (γ t) = 0 := by
  have h1 := h.map_eq (t / T) (w := 0) (by simpa using h.pos)
  rwa [hΨ, mul_div_cancel₀ _ hT.ne'] at h1

/-- The coordinate across the orbit has for its derivative the coordinate in the frame. -/
theorem mfderiv_eq {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
    {ψ : (x : M) → TangentSpace (𝓡 3) x} (hΨ : IsOrbitTube α γ T Ψ) (hT : 0 < T)
    (hψ : ∀ (θ : ℝ) (v : EuclideanSpace ℝ (Fin 3)), α (γ (T * θ)) (fun _ => v) = 0 →
      Ends.modelDeriv Ψ (θ, 0) (0, frameCoord α J ψ (γ (T * θ)) v) = v) (t : ℝ)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : α (γ t) (fun _ => v) = 0) :
    (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) η (γ t)) v =
      frameCoord α J ψ (γ t) v := by
  obtain ⟨θ, rfl⟩ : ∃ θ, T * θ = t := ⟨t / T, mul_div_cancel₀ _ hT.ne'⟩
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) η (γ (T * θ))
  have h1 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℂ) η (Ψ (θ, 0)) L := by
    rw [hΨ.map_zero]
    exact ((h.contMDiffAt _).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w : ℂ => η (Ψ (θ, w))) 0
      (L.comp ((Ends.modelDeriv Ψ (θ, 0)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ))) :=
    h1.comp (0 : ℂ) (((hΨ.contMDiff.mdifferentiable (by simp) _).hasMFDerivAt).comp (0 : ℂ)
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) θ (0 : ℂ)).hasMFDerivAt)
  have h3 : (fun w : ℂ => η (Ψ (θ, w))) =ᶠ[𝓝 0] id := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) h.pos] with w hw
    exact (h.map_eq θ (mem_ball_zero_iff.1 hw)).2
  have h4 := hasMFDerivAt_unique h2
    ((hasMFDerivAt_id (I := 𝓘(ℝ, ℂ)) (0 : ℂ)).congr_of_eventuallyEq h3)
  have h5 : L (Ends.modelDeriv Ψ (θ, 0) (0, frameCoord α J ψ (γ (T * θ)) v)) =
      frameCoord α J ψ (γ (T * θ)) v := DFunLike.congr_fun h4 (frameCoord α J ψ (γ (T * θ)) v)
  rwa [hψ θ v hv] at h5

variable {P : ℝ → M → M} {ψ' : (x : M) → TangentSpace (𝓡 3) x}

/-- A motion does not change the winding number along the orbit for small times. -/
theorem eventually_hasWinding_angle (hΨ : IsOrbitTube α γ T Ψ) (hγ : IsReebOrbit α γ T)
    (hP : IsMotion P ψ') : ∀ᶠ ε in 𝓝 (0 : ℝ), (∀ t, P ε (γ t) ∈ N) ∧
      Ends.HasWinding (fun t => κ (P ε (γ t))) T 1 := by
  have hγc : Continuous γ := hγ.2.1.1.continuous
  have hPc : Continuous fun q : ℝ × M => P q.1 q.2 := hP.contMDiff.continuous
  have hc : Continuous fun q : ℝ × ℝ => P q.1 (γ q.2) :=
    hPc.comp (continuous_fst.prodMk (hγc.comp continuous_snd))
  have hγN (t : ℝ) : γ t ∈ N := h.range_subset (mem_range_self t)
  have hκ (t : ℝ) := (h.map_orbit hΨ.map_zero hγ.1 t).1
  have hnorm (t : ℝ) : ‖κ (γ t)‖ = 1 := by
    rw [hκ, Complex.norm_exp]
    simp
  have hκc {X : Type} [TopologicalSpace X] {f : X → M} (hf : Continuous f) {x : X} (hx : f x ∈ N) :
      ContinuousAt (fun x => κ (f x)) x :=
    (h.continuousOn_angle.continuousAt (h.isOpen.mem_nhds hx)).comp (f := f) hf.continuousAt
  have h1 : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ t, P ε (γ t) ∈ N :=
    eventually_forall_orbit (p := fun ε y => P ε y ∈ N) hγ fun t =>
      (hc.tendsto (0, t)).eventually (h.isOpen.mem_nhds (by rw [hP.map_zero]; exact hγN t))
  have h2 : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ t, ‖κ (P ε (γ t)) - κ (γ t)‖ < 1 := by
    refine eventually_forall_orbit (p := fun ε y => ‖κ (P ε y) - κ y‖ < 1) hγ fun t => ?_
    have h3 := ((hκc hc (x := (0, t)) (by rw [hP.map_zero]; exact hγN t)).sub
      (hκc (hγc.comp continuous_snd) (x := (0, t)) (hγN t))).norm
    exact h3.eventually_lt continuousAt_const (by simp [hP.map_zero])
  filter_upwards [h1, h2] with ε hε hε'
  have h3 : Ends.HasWinding (fun t => κ (γ t)) T 1 := by
    refine ⟨fun t => h.ne_zero (hγN t), fun t => t / T, by fun_prop, fun t => ?_, by
      simp [div_self hγ.1.ne']⟩
    rw [hnorm, Complex.ofReal_one, one_mul]
    exact hκ t
  have hT : γ T = γ 0 := by simpa using hγ.2.2.1 0
  refine ⟨hε, h3.of_norm_sub_lt (continuous_iff_continuousAt.2 fun t => hκc hγc (hγN t))
    (congrArg κ hT) (continuous_iff_continuousAt.2 fun t => hκc (hPc.comp
      (continuous_const.prodMk hγc)) (hε t)) (congrArg (fun y => κ (P ε y)) hT) (r := 1)
        fun t => ?_⟩
  rw [hnorm, Complex.ofReal_one, one_mul, one_mul]
  exact hε' t

/-- **A motion moves the orbit in the direction of its velocity**: for small positive times the
coordinate across the orbit turns as often as the velocity does in the frame. -/
theorem eventually_hasWinding {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
    {o : Manifold.Orientation (𝓡 3) M} (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    {ψ : (x : M) → TangentSpace (𝓡 3) x} (hΨ : IsOrbitTube α γ T Ψ) (hγ : IsReebOrbit α γ T)
    (hΨψ : ∀ (θ : ℝ) (v : EuclideanSpace ℝ (Fin 3)), α (γ (T * θ)) (fun _ => v) = 0 →
      Ends.modelDeriv Ψ (θ, 0) (0, frameCoord α J ψ (γ (T * θ)) v) = v)
    (hψ : IsFrameOn α ψ (range γ))
    (hψc : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hP : IsMotion P ψ') (hψ' : IsFrameOn α ψ' (range γ)) {d : ℤ}
    (hd : Ends.HasWinding (fun t => frameCoord α J ψ (γ t) (ψ' (γ t))) T d) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Ends.HasWinding (fun t => η (P ε (γ t))) T d := by
  let g (t : ℝ) : ℂ := frameCoord α J ψ (γ t) (ψ' (γ t))
  have hγc : Continuous γ := hγ.2.1.1.continuous
  have hg : Continuous g := continuous_iff_continuousAt.2 fun t => continuousWithinAt_univ _ _ |>.1
    (continuousWithinAt_frameCoord (f := γ) hα hJ (hψc.continuous.comp hγc).continuousWithinAt
      (hP.contMDiff_field.continuous.comp hγc).continuousWithinAt (hψ _ (mem_range_self t)))
  have h1 : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ t, 0 < ε →
      ‖η (P ε (γ t)) - ε * frameCoord α J ψ (γ t) (ψ' (γ t))‖ <
        ε * ‖frameCoord α J ψ (γ t) (ψ' (γ t))‖ := by
    refine eventually_forall_orbit (p := fun ε y => 0 < ε →
      ‖η (P ε y) - ε * frameCoord α J ψ y (ψ' y)‖ < ε * ‖frameCoord α J ψ y (ψ' y)‖) hγ fun t => ?_
    let F (q : ℝ × ℝ) : ℂ := η (P q.1 (γ q.2))
    have hηt : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ η (P 0 (γ t)) := by
      rw [hP.map_zero]
      exact h.contMDiffAt t
    have hF : HasStrictFDerivAt F (fderiv ℝ F (0, t)) (0, t) := by
      have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ fun q : ℝ × ℝ => P q.1 (γ q.2) :=
        hP.contMDiff.comp (contDiff_fst.contMDiff.prodMk
          ((contMDiff_trajectory hα hγ.2.1).comp contDiff_snd.contMDiff))
      exact (hηt.comp (0, t) (h2 (0, t))).contDiffAt.hasStrictFDerivAt (by simp)
    have hF1 : fderiv ℝ F (0, t) (1, 0) = g t := by
      let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) η (γ t)
      have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun s => η (P s (γ t))) 0
          (L.comp ((ContinuousLinearMap.id ℝ ℝ).smulRight
            (show EuclideanSpace ℝ (Fin 3) from ψ' (γ t)))) := by
        have h3 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℂ) η (P 0 (γ t)) L := by
          rw [hP.map_zero]
          exact ((h.contMDiffAt t).mdifferentiableAt (by simp)).hasMFDerivAt
        exact h3.comp (0 : ℝ) (hP.hasMFDerivAt (γ t))
      have h3 := hF.hasFDerivAt.comp (0 : ℝ) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : ℝ) t)
      have h4 := DFunLike.congr_fun (hasMFDerivAt_unique h3.hasMFDerivAt h2) (1 : ℝ)
      have h5 : fderiv ℝ F (0, t) (1, 0) = L ((1 : ℝ) • ψ' (γ t)) := h4
      rw [one_smul] at h5
      exact h5.trans (h.mfderiv_eq hΨ hγ.1 hΨψ t (hψ' _ (mem_range_self t)).1)
    have hg0 : 0 < ‖g t‖ := norm_pos_iff.2 (hd.1 t)
    have h2 : Tendsto (fun q : ℝ × ℝ => (q, ((0 : ℝ), q.2))) (𝓝 (0, t)) (𝓝 ((0, t), (0, t))) :=
      Continuous.tendsto (by fun_prop) (0, t)
    filter_upwards [(hF.isLittleO.comp_tendsto h2).bound (show 0 < ‖g t‖ / 4 by linarith),
      ((hg.comp continuous_snd).sub continuous_const).norm.continuousAt.eventually_lt
        continuousAt_const (show ‖g t - g t‖ < ‖g t‖ / 4 by rw [sub_self, norm_zero]; linarith)]
      with q hq hq' hpos
    have h3 : q - (0, q.2) = q.1 • ((1 : ℝ), (0 : ℝ)) := Prod.ext (by simp) (by simp)
    have h4 : F (0, q.2) = 0 := by
      simp only [F, hP.map_zero, (h.map_orbit hΨ.map_zero hγ.1 q.2).2]
    have h5 : ‖q.1 • ((1 : ℝ), (0 : ℝ))‖ = q.1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (show 0 < q.1 from hpos)]
      simp [Prod.norm_def]
    simp only [comp_apply, h3, map_smul, hF1, h4, sub_zero, h5, Complex.real_smul] at hq
    have h6 : F q - q.1 * g q.2 = F q - q.1 * g t - q.1 * (g q.2 - g t) := by ring
    have h7 : ‖g t‖ - ‖g q.2 - g t‖ ≤ ‖g q.2‖ := by
      have h8 := norm_sub_le (g q.2) (g q.2 - g t)
      rw [sub_sub_cancel] at h8
      linarith
    have h8 := norm_sub_le (F q - q.1 * g t) (q.1 * (g q.2 - g t))
    rw [← h6, norm_mul (q.1 : ℂ), Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos] at h8
    have h9 : ‖g q.2 - g t‖ < ‖g t‖ / 4 := hq'
    show ‖F q - q.1 * g q.2‖ < q.1 * ‖g q.2‖
    nlinarith
  filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (h.eventually_hasWinding_angle hΨ hγ hP)] with ε hε hε0 hεN
  have hT : γ T = γ 0 := by simpa using hγ.2.2.1 0
  refine hd.of_norm_sub_lt hg (congrArg (fun y => frameCoord α J ψ y (ψ' y)) hT)
    (continuous_iff_continuousAt.2 fun t => ?_) (congrArg (fun y => η (P ε y)) hT) (r := ε)
      fun t => hε t hε0
  exact (h.continuousOn.continuousAt (h.isOpen.mem_nhds (hεN.1 t))).comp (f := fun t => P ε (γ t))
    (hP.contMDiff.continuous.comp (continuous_const.prodMk hγc)).continuousAt

end IsTubeChart

end EmbeddedContact
