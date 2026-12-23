import Canon.Lemmas.DiscEmbedding.Proofs.Bounding.CircleIsotopy
import Canon.Lemmas.DiscEmbedding.Proofs.Bounding.CircleTube
import Canon.Lemmas.Manifold.BallChart

/-!
# Embedded discs bounded by null-homotopic circles

In a four-manifold without boundary a germ of a tube `T` about an embedded circle which is null
homotopic in an open set `U` extends, up to one turn of the second plane, to an open embedding of
`ℂ × ℂ` into `U`.  The image of the unit disc of the first plane is an embedded disc bounded by
the circle, with the collar prescribed by `T` and with its framing correct up to one turn.

## Main results

* `DiscEmbedding.exists_planeChart_of_nullHomotopic`: the extension.
-/

open Set Function Filter Topology
open HandleCalculus.Wall
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

attribute [local instance] finrank_real_complex_fact'

theorem contMDiff_unitLoop : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ × ℂ) ∞ unitLoop :=
  (contMDiff_coe_sphere (E := ℂ) (m := ∞) (n := 1)).prodMk_space contMDiff_const

variable {n : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]

theorem contMDiff_comp_unitLoop {f : ℂ × ℂ → N}
    (hf : ∀ θ, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡 n) ∞ f (unitLoop θ)) :
    ContMDiff (𝓡 1) (𝓡 n) ∞ fun θ => f (unitLoop θ) := fun θ =>
  (hf θ).contMDiffAt.comp θ (contMDiff_unitLoop θ)

/-- A local diffeomorphism near the unit circle which is injective on it makes it an embedded
loop. -/
theorem isEmbeddedLoop_comp_unitLoop [IsManifold (𝓡 n) ∞ N] {f : ℂ × ℂ → N}
    (hf : ∀ θ, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡 n) ∞ f (unitLoop θ))
    (hi : Injective fun θ => f (unitLoop θ)) :
    IsEmbeddedLoop (𝓡 n) fun θ => f (unitLoop θ) := by
  refine ⟨hi, fun s => ?_⟩
  have hu : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ × ℂ) ∞ fun u : ℝ => unitLoop (Circle.exp u) :=
    contMDiff_unitLoop.comp contMDiff_circleExp
  have h : mfderiv 𝓘(ℝ) (𝓡 n) (fun u => f (unitLoop (Circle.exp u))) s =
      (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡 n) f (unitLoop (Circle.exp s))).comp
        (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ × ℂ) (fun u : ℝ => unitLoop (Circle.exp u)) s) :=
    mfderiv_comp s ((hf _).contMDiffAt.mdifferentiableAt (by simp))
      (hu.mdifferentiableAt (by simp))
  have hreg : Injective (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ × ℂ) (fun u : ℝ => unitLoop (Circle.exp u)) s) := by
    have hd : HasDerivAt (fun u : ℝ => unitLoop (Circle.exp u))
        (Complex.exp (s * Complex.I) * Complex.I, (0 : ℂ)) s := by
      have h1 : HasDerivAt (fun u : ℝ => Complex.exp (u * Complex.I))
          (Complex.exp (s * Complex.I) * Complex.I) s := by
        have := ((hasDerivAt_id s).ofReal_comp.mul_const Complex.I).cexp
        simpa using this
      exact (h1.congr_of_eventuallyEq (.of_forall fun u => by
        simp [Circle.coe_exp])).prodMk (hasDerivAt_const s (0 : ℂ))
    refine (injective_mfderiv_iff_deriv_ne_zero (z := unitLoop (Circle.exp s))
      (hu.mdifferentiableAt (by simp)) (by simp)).2 ?_
    rw [show (fun u : ℝ => extChartAt 𝓘(ℝ, ℂ × ℂ) (unitLoop (Circle.exp s))
      (unitLoop (Circle.exp u))) = fun u : ℝ => unitLoop (Circle.exp u) from
        funext fun u => by simp [chartAt_self_eq],
      hd.deriv]
    simp [Complex.exp_ne_zero]
  show Injective _
  rw [h]
  exact (((hf _).mfderivToContinuousLinearEquiv (by simp)).injective).comp hreg

/-- The inverse of an injective local diffeomorphism is one at each point of the range. -/
theorem isLocalDiffeomorphAt_invFun {f : ℂ × ℂ → N}
    (hf : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡 n) ∞ f) (hi : Injective f) (q : ℂ × ℂ) :
    IsLocalDiffeomorphAt (𝓡 n) 𝓘(ℝ, ℂ × ℂ) ∞ (invFun f) (f q) := by
  obtain ⟨Φ, hq, heq⟩ := hf q
  refine ⟨Φ.symm, ?_, fun y hy => ?_⟩
  · rw [heq hq]
    exact Φ.map_source' hq
  · have h2 : f (Φ.symm y) = y := (heq (Φ.map_target' hy)).trans (Φ.right_inv' hy)
    conv_lhs => rw [← h2, leftInverse_invFun hi]

/-- **Null-homotopic circles bound embedded discs with prescribed collar.** -/
theorem exists_planeChart_of_nullHomotopic {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) N] [IsManifold (𝓡 4) ∞ N] [T2Space N]
    [SigmaCompactSpace N] {T : ℂ × ℂ → N}
    (hT : ∀ θ, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡 4) ∞ T (unitLoop θ))
    (hTi : Injective fun θ => T (unitLoop θ)) {U : Set N} (hU : IsOpen U) {c : C(Circle, N)}
    (hc : ∀ θ, c θ = T (unitLoop θ)) {x₀ : N} (H : c.Homotopy (ContinuousMap.const Circle x₀))
    (hHU : ∀ x, H x ∈ U) :
    ∃ E : ℂ × ℂ → N, IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡 4) ∞ E ∧ Injective E ∧ range E ⊆ U ∧
      ((∀ θ, ∀ᶠ q in 𝓝 (unitLoop θ), T q = E q) ∨ ∃ k : ℤ, (k = 1 ∨ k = -1) ∧
        ∀ θ, ∀ᶠ q in 𝓝 (unitLoop θ), T q = E (turnPlane k q)) := by
  -- a small chart at the end of the homotopy
  have hx₀ : x₀ ∈ U := by simpa using hHU (1, 1)
  obtain ⟨i, hi, hii, hi0⟩ := Manifold.exists_ballChart (E := EuclideanSpace ℝ (Fin 4)) x₀
  obtain ⟨ε, hε, hεU⟩ : ∃ ε > 0, ∀ v : EuclideanSpace ℝ (Fin 4), ‖v‖ < ε → i v ∈ U := by
    obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 (hU.preimage hi.contMDiff.continuous) 0
      (show i 0 ∈ U by rwa [hi0])
    exact ⟨ε, hε, fun v hv => h (mem_ball_zero_iff.2 hv)⟩
  have hdim : Module.finrank ℝ (ℂ × ℂ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    simp [Complex.finrank_real_complex]
  let L : (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) := ContinuousLinearEquiv.ofFinrankEq hdim
  let E₀ : ℂ × ℂ → N := fun q => i (squash ε (L q))
  have hE₀ : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡 4) ∞ E₀ := fun q =>
    IsLocalDiffeomorphAt.comp (g := i) (f := fun q => squash ε (L q)) _ _
      (IsLocalDiffeomorphAt.comp (g := squash ε) (f := L) _ _
        (L.toDiffeomorph.isLocalDiffeomorph q) (isLocalDiffeomorph_squash hε _)) (hi _)
  have hE₀i : Injective E₀ := hii.comp ((injective_squash hε).comp L.injective)
  have hE₀U : ∀ q, E₀ q ∈ U := fun q => hεU _ (norm_squash_lt hε _)
  -- the circle in it is homotopic to the given one
  let c₁ : C(Circle, N) :=
    ⟨fun θ => E₀ (unitLoop θ), hE₀.contMDiff.continuous.comp continuous_unitLoop⟩
  let H₁ : c₁.Homotopy (ContinuousMap.const Circle x₀) :=
    { toFun := fun p => E₀ ((1 - (p.1 : ℝ)) • unitLoop p.2)
      continuous_toFun := hE₀.contMDiff.continuous.comp
        (((continuous_const.sub (continuous_subtype_val.comp continuous_fst))).smul
          (continuous_unitLoop.comp continuous_snd))
      map_zero_left := fun θ => by simp [c₁]
      map_one_left := fun θ => by simp [E₀, squash_zero, hi0] }
  have hinU : ∀ x, (H₁.trans H.symm) x ∈ U := fun x => by
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · exact hE₀U _
    · exact hHU _
  have hc' : (c : Circle → N) = fun θ => T (unitLoop θ) := funext hc
  obtain ⟨Φ, C, -, hCU, hΦ, hΦc⟩ := exists_diffeomorph_of_homotopy (by norm_num : 3 < 4)
    (c₀ := c₁) (c₁ := c) (contMDiff_comp_unitLoop fun θ => hE₀ _)
    (hc' ▸ contMDiff_comp_unitLoop hT)
    (isEmbeddedLoop_comp_unitLoop (fun θ => hE₀ _) fun a b h => Subtype.ext
      (Prod.ext_iff.1 (hE₀i h)).1)
    (hc' ▸ isEmbeddedLoop_comp_unitLoop hT hTi) (H₁.trans H.symm) hU hinU
  let E₁ : ℂ × ℂ → N := fun q => Φ (E₀ q)
  have hE₁ : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡 4) ∞ E₁ := fun q =>
    IsLocalDiffeomorphAt.comp (g := Φ) (f := E₀) _ _ (hE₀ q) (Φ.isLocalDiffeomorph _)
  have hE₁i : Injective E₁ := Φ.injective.comp hE₀i
  have hE₁U : ∀ q, E₁ q ∈ U := fun q => by
    by_contra h
    have h1 : Φ (Φ (E₀ q)) = Φ (E₀ q) := hΦ _ fun hC => h (hCU hC)
    exact h (show Φ (E₀ q) ∈ U by rw [Φ.injective h1]; exact hE₀U q)
  have hcirc : ∀ θ, E₁ (unitLoop θ) = T (unitLoop θ) := fun θ => (hΦc θ).trans (hc θ)
  -- compare the germs
  let g : ℂ × ℂ → ℂ × ℂ := fun q => invFun E₁ (T q)
  have hgfix : ∀ θ, g (unitLoop θ) = unitLoop θ := fun θ => by
    show invFun E₁ (T (unitLoop θ)) = _
    rw [← hcirc, leftInverse_invFun hE₁i]
  have hg : ∀ θ, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ g (unitLoop θ) := fun θ =>
    IsLocalDiffeomorphAt.comp (g := invFun E₁) (f := T) _ _ (hT θ)
      (by rw [← hcirc]; exact isLocalDiffeomorphAt_invFun hE₁ hE₁i _)
  have hrange : ∀ θ, ∀ᶠ q in 𝓝 (unitLoop θ), E₁ (g q) = T q := fun θ => by
    filter_upwards [(hT θ).contMDiffAt.continuousAt.preimage_mem_nhds
      (hE₁.isOpenMap.isOpen_range.mem_nhds ⟨_, hcirc θ⟩)] with q hq
    exact invFun_eq hq
  obtain ⟨ψ, hψ⟩ := exists_diffeomorph_of_circleGerm hg hgfix
  refine ⟨fun q => E₁ (ψ q), fun q =>
    IsLocalDiffeomorphAt.comp (g := E₁) (f := ψ) _ _ (ψ.isLocalDiffeomorph q) (hE₁ _),
    hE₁i.comp ψ.injective, range_subset_iff.2 fun q => hE₁U _, hψ.imp (fun h θ => ?_) ?_⟩
  · filter_upwards [h θ, hrange θ] with q h1 h2
    rw [← h2, h1]
  · rintro ⟨k, hk, h⟩
    refine ⟨k, hk, fun θ => ?_⟩
    filter_upwards [h θ, hrange θ] with q h1 h2
    rw [← h2, h1]

end DiscEmbedding
