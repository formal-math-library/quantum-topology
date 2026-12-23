/-
Vector fields tangent to a submanifold given by local equations.
-/
import Canon.Lemmas.Bordism.Higher.LocalEquation
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.ODE.Gronwall

/-!
# Curves of tangent fields stay in the submanifold

For a set `M` with local equations a vector `e` is tangent at `x` when the derivative of every
local equation of `M` at `x` kills it.  This file lifts linear data along a submersion to tangent
vectors that depend smoothly on the point, and shows that a curve whose velocity is tangent at
the points of `M` cannot leave `M`.

## Main results

* `HigherBord.IsSubmersiveOnAt.exists_tangent_lift_eq`: smooth tangent lifts near a point.
* `HigherBord.IsLocalEquation.eventually_mem_of_hasDerivAt`: the curves stay in `M`.
-/

open Filter Set Metric Topology
open scoped ContDiff NNReal

namespace HigherBord

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The vector `e` is tangent to `M` at `x`: the derivative of every local equation of `M` at
`x` kills it. -/
def IsTangent (M : Set E) (x e : E) : Prop :=
  ∀ (c : ℕ) (F : E → Fin c → ℝ), IsLocalEquation M x F → fderiv ℝ F x e = 0

variable [FiniteDimensional ℝ E] {M : Set E} {x₀ : E}

omit [FiniteDimensional ℝ E] in
/-- A local equation of `M` stays one at the nearby points where its derivative is onto. -/
theorem IsLocalEquation.eventually_isLocalEquation {c : ℕ} {F : E → Fin c → ℝ}
    (hF : IsLocalEquation M x₀ F) :
    ∀ᶠ y in 𝓝 x₀, Function.Surjective (fderiv ℝ F y) → IsLocalEquation M y F := by
  obtain ⟨hFs, -, U, hU, hxU, hMU⟩ := hF
  filter_upwards [hU.mem_nhds hxU] with y hy hsurj
  exact ⟨hFs, hsurj, U, hU, hy, hMU⟩

/-- The kernel of the derivative of one local equation at a point of `M` is tangent. -/
theorem IsLocalEquation.isTangent {c : ℕ} {F : E → Fin c → ℝ} {x e : E}
    (hF : IsLocalEquation M x F) (hx : x ∈ M) (he : fderiv ℝ F x e = 0) : IsTangent M x e := by
  intro c' G hG
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hk : e ∈ LinearMap.ker (fderiv ℝ F x : E →ₗ[ℝ] Fin c → ℝ) := by simpa using he
  rw [hF.ker_fderiv_eq hG hx] at hk
  simpa using hk

/-- Near a point where `P` maps the tangent space of `M` onto `T`, linear data in `T` lift to
tangent vectors, smoothly in the point, when `P` carries all tangent vectors into `T`; the lifts are
the values of a given linear map `h` wherever these are tangent and lift the data. -/
theorem IsSubmersiveOnAt.exists_tangent_lift_eq {d : ℕ} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [FiniteDimensional ℝ G] {S : Type*} [NormedAddCommGroup S]
    [NormedSpace ℝ S] [FiniteDimensional ℝ S] {P : E →L[ℝ] G} {T : Submodule ℝ G}
    (hP : IsSubmersiveOnAt d M (P : E →ₗ[ℝ] G) T x₀)
    (hT : ∀ y ∈ M, ∀ e, IsTangent M y e → P e ∈ T) {W : E → S →L[ℝ] G}
    (hW : ∀ᶠ y in 𝓝 x₀, ContDiffAt ℝ ∞ W y) (hWT : ∀ y v, W y v ∈ T) (h : S →L[ℝ] E) :
    ∃ L : E → S →L[ℝ] E, ∃ U : Set E, IsOpen U ∧ x₀ ∈ U ∧ ContDiffOn ℝ ∞ L U ∧
      ∀ y ∈ U, y ∈ M → ∀ v, IsTangent M y (L y v) ∧ P (L y v) = W y v ∧
        (IsTangent M y (h v) → P (h v) = W y v → L y v = h v) := by
  obtain ⟨-, c, F, -, hF, -, hPon⟩ := hP
  obtain ⟨q, hq⟩ := LinearMap.exists_extend (LinearMap.id : T →ₗ[ℝ] T)
  let π : G →L[ℝ] T := LinearMap.toContinuousLinearMap q
  have hπ : ∀ z : T, π z.1 = z := fun z ↦ LinearMap.congr_fun hq z
  -- the derivative of the equation together with the projection
  let A : E → E →L[ℝ] (Fin c → ℝ) × T := fun y ↦
    (ContinuousLinearMap.inl ℝ _ _).comp (fderiv ℝ F y) +
      (ContinuousLinearMap.inr ℝ _ _).comp (π.comp P)
  have hAs : ContDiff ℝ ∞ A :=
    (contDiff_const.clm_comp (hF.1.fderiv_right (m := ∞) le_rfl)).add contDiff_const
  have hA : Function.Surjective (A x₀) := by
    rintro ⟨a, b⟩
    obtain ⟨e₁, he₁⟩ := hF.2.1 a
    obtain ⟨e₂, he₂, hPe₂⟩ := hPon ((b - π (P e₁) : T) : G) (b - π (P e₁)).2
    refine ⟨e₁ + e₂, Prod.ext (by simp [A, he₁, he₂]) ?_⟩
    have : π (P e₂) = b - π (P e₁) := by
      rw [show P e₂ = ((b - π (P e₁) : T) : G) from hPe₂, hπ]
    simp [A, this]
  obtain ⟨R, hR⟩ := (A x₀).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hA)
  -- a right inverse nearby
  let H : E → ((Fin c → ℝ) × T) →L[ℝ] (Fin c → ℝ) × T := fun y ↦ (A y).comp R
  have hHs : ContDiff ℝ ∞ H := hAs.clm_comp contDiff_const
  have hH₀ : H x₀ = ((ContinuousLinearEquiv.refl ℝ ((Fin c → ℝ) × T) :
      ((Fin c → ℝ) × T) ≃L[ℝ] (Fin c → ℝ) × T) : _ →L[ℝ] _) := by
    simp only [H, hR]; rfl
  have : CompleteSpace ((Fin c → ℝ) × T) := FiniteDimensional.complete ℝ _
  have hIio : ∀ᶠ y in 𝓝 x₀, ∃ e : ((Fin c → ℝ) × T) ≃L[ℝ] (Fin c → ℝ) × T, ↑e = H y :=
    hHs.continuous.continuousAt.eventually (by
      rw [hH₀]; exact ContinuousLinearEquiv.nhds _)
  -- the part of `h` that is not tangent, or does not lift the data
  let D : E → S →L[ℝ] (Fin c → ℝ) × T := fun y ↦
    (A y).comp h - (ContinuousLinearMap.inr ℝ (Fin c → ℝ) T).comp (π.comp (W y))
  let L : E → S →L[ℝ] E := fun y ↦ h - R.comp ((H y).inverse.comp (D y))
  have hLs : ∀ᶠ y in 𝓝 x₀, ContDiffAt ℝ ∞ L y := by
    filter_upwards [hW, hIio] with y hWy ⟨e, he⟩
    refine contDiffAt_const.sub (contDiffAt_const.clm_comp (ContDiffAt.clm_comp ?_
      ((hAs.contDiffAt.clm_comp contDiffAt_const).sub
        (contDiffAt_const.clm_comp (contDiffAt_const.clm_comp hWy)))))
    refine ContDiffAt.comp (g := ContinuousLinearMap.inverse) y ?_ hHs.contDiffAt
    rw [← he]
    exact contDiffAt_map_inverse e
  obtain ⟨U₁, hU₁s, hU₁⟩ :=
    _root_.eventually_nhds_iff.1 (hLs.and (hIio.and hF.eventually_isLocalEquation))
  refine ⟨L, U₁, hU₁.1, hU₁.2, fun y hy ↦ (hU₁s y hy).1.contDiffWithinAt, fun y hy hyM v ↦ ?_⟩
  obtain ⟨-, ⟨e, he⟩, hFy⟩ := hU₁s y hy
  have hAL : A y (L y v) = (0, π (W y v)) := by
    have hinv : A y (R ((H y).inverse (D y v))) = D y v := by
      change H y ((H y).inverse (D y v)) = _
      rw [← he, ContinuousLinearMap.inverse_equiv]
      exact e.apply_symm_apply _
    change A y (h v - R ((H y).inverse (D y v))) = _
    rw [map_sub, hinv]
    change A y (h v) - (A y (h v) - (0, π (W y v))) = _
    exact sub_sub_cancel _ _
  have hsurj : Function.Surjective (fderiv ℝ F y) := fun a ↦ by
    obtain ⟨z, hz⟩ := e.surjective (a, 0)
    refine ⟨R z, ?_⟩
    have := congrArg Prod.fst ((congrArg (fun m ↦ m z) he).symm.trans hz)
    simpa [H, A] using this
  have htan : IsTangent M y (L y v) :=
    (hFy hsurj).isTangent hyM (by simpa [A] using congrArg Prod.fst hAL)
  refine ⟨htan, ?_, fun ht hPh ↦ ?_⟩
  · have h1 := hπ ⟨P (L y v), hT y hyM _ htan⟩
    have h2 := hπ ⟨W y v, hWT y v⟩
    have h3 : π (P (L y v)) = π (W y v) := by simpa [A] using congrArg Prod.snd hAL
    exact congrArg Subtype.val (h1.symm.trans (h3.trans h2))
  · have hD : D y v = 0 := by
      have h0 : fderiv ℝ F y (h v) = 0 := ht c F (hFy hsurj)
      simp [D, A, h0, hPh]
    change h v - R ((H y).inverse (D y v)) = h v
    rw [hD, map_zero, map_zero, sub_zero]

/-- Near a point where `P` maps the tangent space of `M` onto `T`, linear data in `T` lift to
tangent vectors, smoothly in the point, when `P` carries all tangent vectors into `T`. -/
theorem IsSubmersiveOnAt.exists_tangent_lift {d : ℕ} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [FiniteDimensional ℝ G] {S : Type*} [NormedAddCommGroup S]
    [NormedSpace ℝ S] [FiniteDimensional ℝ S] {P : E →L[ℝ] G} {T : Submodule ℝ G}
    (hP : IsSubmersiveOnAt d M (P : E →ₗ[ℝ] G) T x₀)
    (hT : ∀ y ∈ M, ∀ e, IsTangent M y e → P e ∈ T) {W : E → S →L[ℝ] G}
    (hW : ∀ᶠ y in 𝓝 x₀, ContDiffAt ℝ ∞ W y) (hWT : ∀ y v, W y v ∈ T) :
    ∃ L : E → S →L[ℝ] E, ∃ U : Set E, IsOpen U ∧ x₀ ∈ U ∧ ContDiffOn ℝ ∞ L U ∧
      ∀ y ∈ U, y ∈ M → ∀ v, IsTangent M y (L y v) ∧ P (L y v) = W y v := by
  obtain ⟨L, U, hU, hxU, hLs, hL⟩ := hP.exists_tangent_lift_eq hT hW hWT 0
  exact ⟨L, U, hU, hxU, hLs, fun y hy hyM v ↦ ⟨(hL y hy hyM v).1, (hL y hy hyM v).2.1⟩⟩

/-- A function that vanishes on `M` near a point of `M` is bounded by a multiple of a local
equation of `M` there. -/
theorem IsLocalEquation.exists_norm_le {c : ℕ} {F : E → Fin c → ℝ}
    (hF : IsLocalEquation M x₀ F) (hx₀ : x₀ ∈ M) {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {g : E → G} (hg : ContDiffAt ℝ 1 g x₀)
    (hg0 : ∀ᶠ y in 𝓝 x₀, y ∈ M → g y = 0) :
    ∃ C : ℝ≥0, ∀ᶠ y in 𝓝 x₀, ‖g y‖ ≤ C * ‖F y‖ := by
  have hFx := hF.apply_eq_zero hx₀
  obtain ⟨hFs, hsurj, U, hU, hxU, hMU⟩ := hF
  obtain ⟨s, hs⟩ := (fderiv ℝ F x₀).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hsurj)
  have hs' : ∀ y, fderiv ℝ F x₀ (s y) = y := fun y ↦ congrArg (fun m ↦ m y) hs
  let Φ : E → E := fun e ↦ e + s (F e - fderiv ℝ F x₀ (e - x₀))
  have hΦs : ContDiff ℝ ∞ Φ :=
    contDiff_id.add (s.contDiff.comp
      (hFs.sub ((fderiv ℝ F x₀).contDiff.comp (contDiff_id.sub contDiff_const))))
  have hΦd : HasFDerivAt Φ
      ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) x₀ := by
    have h := (hasFDerivAt_id x₀).add (s.hasFDerivAt.comp x₀
      ((hFs.differentiable (by simp) x₀).hasFDerivAt.sub
        ((fderiv ℝ F x₀).hasFDerivAt.comp x₀ ((hasFDerivAt_id x₀).sub_const x₀))))
    convert h using 1
    · ext e
      simp [Φ]
    · ext e
      simp
  have hn : (1 : WithTop ℕ∞) ≠ 0 := one_ne_zero
  have h1 : ContDiffAt ℝ 1 Φ x₀ := (hΦs.of_le (by simp)).contDiffAt
  let P := h1.toOpenPartialHomeomorph Φ hΦd hn
  have hxs : x₀ ∈ P.source := h1.mem_toOpenPartialHomeomorph_source hΦd hn
  have hΦx : Φ x₀ = x₀ := by simp [Φ, hFx]
  have hPx : P.symm x₀ = x₀ := by
    conv_lhs => rw [← hΦx]
    exact P.left_inv hxs
  have hinv : ContDiffAt ℝ 1 P.symm x₀ := by
    have h := h1.to_localInverse hΦd hn
    rwa [hΦx] at h
  obtain ⟨K, A, hA, hK⟩ := hinv.exists_lipschitzOnWith
  obtain ⟨K', B, hB, hK'⟩ := hg.exists_lipschitzOnWith
  -- the point of `M` beside a point
  let q : E → E := fun y ↦ P y - s (fderiv ℝ F x₀ (P y - x₀))
  have hqc : ContinuousAt q x₀ := by
    have hPc : ContinuousAt Φ x₀ := hΦs.continuous.continuousAt
    exact hPc.sub ((s.continuous.comp (fderiv ℝ F x₀).continuous).continuousAt.comp
      (hPc.sub continuousAt_const))
  have hqx : q x₀ = x₀ := by
    change Φ x₀ - s (fderiv ℝ F x₀ (Φ x₀ - x₀)) = x₀
    simp [hΦx]
  have hxt : x₀ ∈ P.target := hΦx ▸ P.map_source hxs
  have hP : ContinuousAt P.symm x₀ := P.continuousAt_symm hxt
  have hy₀ : Tendsto (fun y ↦ P.symm (q y)) (𝓝 x₀) (𝓝 x₀) := by
    have h := hP.tendsto.comp (hqx ▸ hqc.tendsto)
    rwa [hPx] at h
  refine ⟨K' * K * ‖s‖₊, ?_⟩
  filter_upwards [hB, hy₀ hB, P.open_source.mem_nhds hxs, (hqx ▸ hqc.tendsto) hA,
    (hΦx ▸ hΦs.continuous.continuousAt.tendsto) hA,
    (hqx ▸ hqc.tendsto) (P.open_target.mem_nhds hxt),
    hy₀ (hU.mem_nhds hxU), hy₀ hg0] with y hyB hy₀B hys hqA hPA hqt hy₀U hy₀g
  have hLΦ : ∀ e, fderiv ℝ F x₀ (Φ e - x₀) = F e := fun e ↦ by
    rw [show Φ e - x₀ = (e - x₀) + s (F e - fderiv ℝ F x₀ (e - x₀)) by simp only [Φ]; abel,
      map_add, hs']
    abel
  have hF0 : F (P.symm (q y)) = 0 := by
    rw [← hLΦ, show Φ (P.symm (q y)) = q y from P.right_inv hqt]
    change fderiv ℝ F x₀ (P y - s (fderiv ℝ F x₀ (P y - x₀)) - x₀) = 0
    rw [sub_right_comm, map_sub, hs', sub_self]
  have hmem : P.symm (q y) ∈ M := ((Set.ext_iff.1 hMU _).2 ⟨hF0, hy₀U⟩).1
  have hd : dist y (P.symm (q y)) ≤ K * (‖s‖ * ‖F y‖) := by
    have h := hK.dist_le_mul (P y) hPA (q y) hqA
    rw [P.left_inv hys] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
    rw [dist_eq_norm, show P y - q y = s (F y) by
      change P y - (P y - s (fderiv ℝ F x₀ (Φ y - x₀))) = _
      rw [hLΦ, sub_sub_cancel]]
    exact s.le_opNorm _
  have h := hK'.dist_le_mul y hyB _ hy₀B
  rw [hy₀g hmem, dist_zero_right] at h
  refine h.trans ((mul_le_mul_of_nonneg_left hd K'.coe_nonneg).trans_eq ?_)
  push_cast
  ring

/-- A curve through a point of `M` whose velocity is, near that point, the value of a smooth
field tangent at the points of `M` stays in `M` for a short time. -/
theorem IsLocalEquation.eventually_mem_of_hasDerivAt {c : ℕ} {F : E → Fin c → ℝ} {γ : ℝ → E}
    {t₀ : ℝ} (hF : IsLocalEquation M (γ t₀) F) (ht₀ : γ t₀ ∈ M) {X : E → E}
    (hX : ContDiffAt ℝ 1 X (γ t₀)) (htan : ∀ᶠ y in 𝓝 (γ t₀), y ∈ M → IsTangent M y (X y))
    (hγ : ∀ᶠ t in 𝓝 t₀, HasDerivAt γ (X (γ t)) t) :
    ∀ᶠ t in 𝓝[≥] t₀, γ t ∈ M := by
  have hsurj : ∀ᶠ y in 𝓝 (γ t₀), Function.Surjective (fderiv ℝ F y) := by
    have hc : Continuous (fderiv ℝ F) := hF.1.continuous_fderiv (by simp)
    obtain ⟨s, hs⟩ := (fderiv ℝ F (γ t₀)).exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr hF.2.1)
    have h1 : ∀ᶠ m in 𝓝 ((fderiv ℝ F (γ t₀)).comp s),
        ∃ e : (Fin c → ℝ) ≃L[ℝ] Fin c → ℝ, ↑e = m := by
      rw [hs]
      exact ContinuousLinearEquiv.nhds (ContinuousLinearEquiv.refl ℝ _)
    have hm : ContinuousAt (fun y ↦ (fderiv ℝ F y).comp s) (γ t₀) :=
      (hc.clm_comp continuous_const).continuousAt
    have he := hm.eventually h1
    filter_upwards [he] with y ⟨e, he⟩ a
    obtain ⟨b, hb⟩ := e.surjective a
    exact ⟨s b, (congrArg (fun m ↦ m b) he).symm.trans hb⟩
  have hg0 : ∀ᶠ y in 𝓝 (γ t₀), y ∈ M → fderiv ℝ F y (X y) = 0 := by
    filter_upwards [hF.eventually_isLocalEquation, htan, hsurj] with y h1 h2 h3 hy
    exact h2 hy c F (h1 h3)
  obtain ⟨C, hC⟩ := hF.exists_norm_le ht₀
    (g := fun y ↦ fderiv ℝ F y (X y))
    ((((hF.1.of_le (by norm_cast : (2 : WithTop ℕ∞) ≤ ∞)).fderiv_right (m := 1) le_rfl).contDiffAt
      ).clm_apply hX) hg0
  have hFd : Differentiable ℝ F := hF.1.differentiable (by simp)
  have hF₀ : F (γ t₀) = 0 := hF.apply_eq_zero ht₀
  obtain ⟨-, -, U, hU, hxU, hMU⟩ := hF
  have hc : ContinuousAt γ t₀ := (hγ.self_of_nhds).continuousAt
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    ((hc.tendsto.eventually (hC.and (hU.mem_nhds hxU))).and hγ)
  filter_upwards [Icc_mem_nhdsGE (by linarith : t₀ < t₀ + ε / 2)] with t ht
  have hin : ∀ τ ∈ Icc t₀ (t₀ + ε / 2), (‖fderiv ℝ F (γ τ) (X (γ τ))‖ ≤ C * ‖F (γ τ)‖ ∧
      γ τ ∈ U) ∧ HasDerivAt γ (X (γ τ)) τ := fun τ hτ ↦
    hball (by rw [Real.dist_eq, abs_of_nonneg (by linarith [hτ.1])]; linarith [hτ.2])
  have hd : ∀ τ ∈ Icc t₀ (t₀ + ε / 2),
      HasDerivAt (F ∘ γ) (fderiv ℝ F (γ τ) (X (γ τ))) τ := fun τ hτ ↦
    (hFd (γ τ)).hasFDerivAt.comp_hasDerivAt τ (hin τ hτ).2
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0) (K := C) (ε := 0)
    (fun τ hτ ↦ (hd τ hτ).continuousAt.continuousWithinAt)
    (fun τ hτ ↦ (hd τ (Ico_subset_Icc_self hτ)).hasDerivWithinAt) (by simp [hF₀])
    (fun τ hτ ↦ by simpa using (hin τ (Ico_subset_Icc_self hτ)).1.1) t ht
  rw [gronwallBound_ε0_δ0, norm_le_zero_iff] at h
  exact ((Set.ext_iff.1 hMU _).2 ⟨h, (hin t ht).1.2⟩).1

end HigherBord
