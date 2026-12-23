/-
The derivative of the complex structure of the normal planes of a complex surface.
-/
import Canon.Lemmas.EmbeddedContact.Regularity.SmallImage
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Derivatives of the complex structure of normal planes

A function `F` on the plane has a graph in `ℂ × ℂ`, and linear structures `S` along it give maps `j`
of the normal planes of the graph. If the graph is complex for `S`, then up to terms that are small
near the end of a surface the derivative of `j` is a complex linear function.

## Main results

* `EmbeddedContact.tendsto_turn_fderiv`: the derivative of `j`.
* `EmbeddedContact.tendsto_fderiv_graph`: the derivative of a function along the graph.
-/

open Complex Filter Metric Topology

namespace EmbeddedContact

/-- The derivative of the complex structure `j` of the normal planes of a complex surface. -/
private theorem turn_fderiv_eq {S : ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {L : ℂ → ℂ →L[ℝ] ℂ} {ζ : ℂ}
    {S' : ℂ →L[ℝ] ℂ × ℂ →L[ℝ] ℂ × ℂ} {L' : ℂ →L[ℝ] ℂ →L[ℝ] ℂ} (hS : HasFDerivAt S S' ζ)
    (hL : HasFDerivAt L L' ζ) (h : ∀ᶠ ζ in 𝓝 ζ, (S ζ (1, L ζ 1)).2 = L ζ (S ζ (1, L ζ 1)).1)
    {w : ℂ} {D : ℂ →L[ℝ] ℂ}
    (hD : HasFDerivAt (fun ζ => (S ζ (0, w)).2 - L ζ (S ζ (0, w)).1) D ζ) (y : ℂ) :
    let q : ℂ × ℂ →L[ℝ] ℂ := .snd ℝ ℂ ℂ - (L ζ).comp (.fst ℝ ℂ ℂ)
    let j : ℂ →L[ℝ] ℂ := q.comp ((S ζ).comp (.inr ℝ ℂ ℂ))
    let a := (S ζ (0, w)).1
    let b := (S ζ (1, L ζ 1)).1
    j (D y) - D (y * b) = j (q (S' y (0, w))) - q (S' (y * b) (0, w)) +
      q (S' (y * a) (1, L ζ 1)) + j (L' (y * a) 1 - L' y a) + (L' (y * b) a - L' (y * a) b) := by
  intro q j a b
  have h1 := hS.clm_apply (hasFDerivAt_const ((0, w) : ℂ × ℂ) ζ)
  have hD' (x : ℂ) : D x = q (S' x (0, w)) - L' x a := by
    rw [hD.unique (h1.snd.sub (hL.clm_apply h1.fst))]
    simp [q, a]
    ring
  have h2 := hS.clm_apply ((hasFDerivAt_const (1 : ℂ) ζ).prodMk
    (hL.clm_apply (hasFDerivAt_const (1 : ℂ) ζ)))
  have h3 := (h2.snd.sub (hL.clm_apply h2.fst)).unique
    ((hasFDerivAt_const (0 : ℂ) ζ).congr_of_eventuallyEq (h.mono fun ζ h => sub_eq_zero.2 h))
  have h4 : q (S' (y * a) (1, L ζ 1)) + j (L' (y * a) 1) - L' (y * a) b = 0 := by
    have h4 := DFunLike.congr_fun h3 (y * a)
    simp at h4
    simp [q, j, b]
    linear_combination h4
  rw [hD', hD', map_sub, map_sub]
  linear_combination -h4

/-- **The complex structure of the normal planes.** The graph of `F` is complex for the structures
`S` along it, and `j` is the complex structure of its normal planes. When `F` and the derivative of
`S` are small, the derivative of `j` is nearly complex linear. -/
theorem tendsto_turn_fderiv {F y : ℂ → ℂ} {S : ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {𝓕 : Filter ℂ}
    (h : ∀ᶠ ζ in 𝓕, ContDiffAt ℝ 2 F ζ ∧ DifferentiableAt ℝ y ζ ∧ DifferentiableAt ℝ S ζ ∧
      ∀ᶠ ζ in 𝓝 ζ, let L (a : ℂ) := fderiv ℝ F ζ (y ζ * a)
        (S ζ (1, L 1)).2 = L (S ζ (1, L 1)).1)
    (hF : Tendsto (fderiv ℝ F) 𝓕 (𝓝 0)) {y₀ : ℂ} (hy : Tendsto y 𝓕 (𝓝 y₀)) {y₁ : ℂ →L[ℝ] ℂ}
    (hy' : Tendsto (fderiv ℝ y) 𝓕 (𝓝 y₁)) (hS : Tendsto S 𝓕 (𝓝 (I • .id ℝ (ℂ × ℂ))))
    (hS' : Tendsto (fderiv ℝ S) 𝓕 (𝓝 0)) (w : ℂ) :
    let L ζ (a : ℂ) := fderiv ℝ F ζ (y ζ * a)
    let j ζ (a : ℂ) := (S ζ (0, a)).2 - L ζ (S ζ (0, a)).1
    let D ζ := fderiv ℝ (fun ζ => j ζ w) ζ
    Tendsto (fun ζ => j ζ (D ζ (y ζ)) - D ζ (y ζ * (S ζ (1, L ζ 1)).1)) 𝓕 (𝓝 0) := by
  intro L j D
  let Φ (S : ℂ × ℂ →L[ℝ] ℂ × ℂ) (S' : ℂ →L[ℝ] ℂ × ℂ →L[ℝ] ℂ × ℂ) (F' : ℂ →L[ℝ] ℂ) (y : ℂ)
      (y' : ℂ →L[ℝ] ℂ) : ℂ :=
    let L (a : ℂ) := F' (y * a)
    let q (a : ℂ × ℂ) := a.2 - L a.1
    let j (u : ℂ) := q (S (0, u))
    let a := (S (0, w)).1
    let b := (S (1, L 1)).1
    j (q (S' y (0, w))) - q (S' (y * b) (0, w)) + q (S' (y * a) (1, L 1)) +
      j (F' (y' (y * a) - y' y * a)) + F' (y' (y * b) * a - y' (y * a) * b)
  have hΦ {P : Type} [TopologicalSpace P] {S : P → ℂ × ℂ →L[ℝ] ℂ × ℂ}
      {S' : P → ℂ →L[ℝ] ℂ × ℂ →L[ℝ] ℂ × ℂ} {F' y' : P → ℂ →L[ℝ] ℂ} {y : P → ℂ} (hS : Continuous S)
      (hS' : Continuous S') (hF : Continuous F') (hy : Continuous y) (hy' : Continuous y') :
      Continuous fun x => Φ (S x) (S' x) (F' x) (y x) (y' x) := by
    simp only [Φ]
    fun_prop
  have h0 : Φ (I • .id ℝ (ℂ × ℂ)) 0 0 y₀ y₁ = 0 := by
    simp [Φ]
  have h1 := ((hΦ continuous_fst continuous_snd.fst continuous_snd.snd.fst
    continuous_snd.snd.snd.fst continuous_snd.snd.snd.snd).tendsto _).comp
      (hS.prodMk_nhds (hS'.prodMk_nhds (hF.prodMk_nhds (hy.prodMk_nhds hy'))))
  rw [h0] at h1
  refine h1.congr' ?_
  filter_upwards [h] with ζ ⟨hF, hy, hS, hL⟩
  set F₂ := fderiv ℝ (fderiv ℝ F) ζ
  have hF₂ : HasFDerivAt (fderiv ℝ F) F₂ ζ :=
    ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨L', hL', hL₁⟩ : ∃ L' : ℂ →L[ℝ] ℂ →L[ℝ] ℂ,
      (∀ a c, L' a c = F₂ a (y ζ * c) + fderiv ℝ F ζ (fderiv ℝ y ζ a * c)) ∧
        HasFDerivAt (fun ζ => (fderiv ℝ F ζ).comp (y ζ • .id ℝ ℂ)) L' ζ := by
    have h2 := hF₂.clm_comp (hy.hasFDerivAt.smul_const (ContinuousLinearMap.id ℝ ℂ))
    refine ⟨_, fun a c => ?_, h2⟩
    simp [add_comm]
  have hD : HasFDerivAt (fun ζ => j ζ w) (D ζ) ζ := by
    have h2 := hS.hasFDerivAt.clm_apply (hasFDerivAt_const ((0, w) : ℂ × ℂ) ζ)
    exact (h2.snd.sub (hL₁.clm_apply h2.fst)).differentiableAt.hasFDerivAt
  have h2 (a b : ℂ) : fderiv ℝ F ζ (fderiv ℝ y ζ (y ζ * b) * a - fderiv ℝ y ζ (y ζ * a) * b) =
      L' (y ζ * b) a - L' (y ζ * a) b := by
    rw [hL', hL', (hF.isSymmSndFDerivAt (by simp)) (y ζ * a), map_sub]
    ring
  refine Eq.trans (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (congrArg (fun u => j ζ u) ?_))
    (h2 _ _)) (turn_fderiv_eq hS.hasFDerivAt hL₁ hL hD (y ζ)).symm
  simpa using h2 1 (S ζ (0, w)).1

/-- **Derivatives along a graph.** The function `N` on `U` has a Lipschitz continuous derivative and
tends to a constant on the discs about the points `(ζ, 0)`. Then its derivative along the graph of
`F` tends to zero if `F` does so with its derivative. -/
theorem tendsto_fderiv_graph {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {N : ℂ × ℂ → W}
    {F : ℂ → ℂ} {𝓕 : Filter ℂ} {N₀ : W} {U : Set (ℂ × ℂ)} {ρ C : ℝ} (hρ : 0 < ρ) (hC : 0 ≤ C)
    (hN : ∀ x ∈ U, DifferentiableAt ℝ N x ∧ ‖fderiv ℝ N x‖ ≤ C ∧
      ∀ y ∈ U, ‖fderiv ℝ N x - fderiv ℝ N y‖ ≤ C * ‖x - y‖)
    (hU : ∀ᶠ ζ in 𝓕, ball (ζ, 0) ρ ⊆ U)
    (h0 : ∀ ε > 0, ∀ᶠ ζ in 𝓕, ∀ x : ℂ, ‖x‖ < ρ → ‖N (ζ + x, 0) - N₀‖ ≤ ε)
    (hF : Tendsto F 𝓕 (𝓝 0)) (hF' : Tendsto (fderiv ℝ F) 𝓕 (𝓝 0))
    (hFd : ∀ᶠ ζ in 𝓕, DifferentiableAt ℝ F ζ) :
    Tendsto (fderiv ℝ fun ζ => N (ζ, F ζ)) 𝓕 (𝓝 0) := by
  have h1 : Tendsto (fun ζ => (fderiv ℝ N (ζ, 0)).comp (.inl ℝ ℂ ℂ)) 𝓕 (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨t, ht, htρ, htC⟩ : ∃ t > 0, t < ρ ∧ C * t < ε / 2 := by
      obtain ⟨t, ht, h⟩ := exists_pos_mul_lt (half_pos hε) C
      exact ⟨min t (ρ / 2), by positivity, (min_le_right _ _).trans_lt (half_lt_self hρ),
        (mul_le_mul_of_nonneg_left (min_le_left _ _) hC).trans_lt h⟩
    filter_upwards [hU, h0 (ε / 8 * t) (by positivity)] with ζ hζ hζ0
    have hx {x : ℂ} (hx : x ∈ closedBall (0 : ℂ) t) : ‖x‖ < ρ :=
      (mem_closedBall_zero_iff.1 hx).trans_lt htρ
    have hxU {x : ℂ} (hxt : x ∈ closedBall (0 : ℂ) t) : (ζ + x, 0) ∈ U := hζ (by
      rw [mem_ball, dist_eq_norm]
      simpa using hx hxt)
    have hd {x : ℂ} (hx : x ∈ closedBall (0 : ℂ) t) : HasFDerivAt (fun x => N (ζ + x, 0))
        ((fderiv ℝ N (ζ + x, 0)).comp (.inl ℝ ℂ ℂ)) x :=
      (hN _ (hxU hx)).1.hasFDerivAt.comp x
        (((hasFDerivAt_id x).const_add ζ).prodMk (hasFDerivAt_const (0 : ℂ) x))
    have h2 := HolomorphicCurve.norm_fderiv_zero_le (u := fun x => N (ζ + x, 0)) (η := C * t)
      (δ := ε / 4 * t) ht (fun x hx => (hd hx).differentiableAt) (fun x hx => ?_) fun x hx' => ?_
    · rw [(hd (mem_closedBall_self ht.le)).fderiv, add_zero, mul_div_cancel_right₀ _ ht.ne'] at h2
      rw [dist_zero_right]
      linarith
    · have h3 := mem_closedBall_self (x := (0 : ℂ)) ht.le
      rw [(hd hx).fderiv, (hd h3).fderiv, ← ContinuousLinearMap.sub_comp]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_of_le_one_right
        (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ ℂ ℂ)).trans
          (((hN _ (hxU hx)).2.2 _ (hxU h3)).trans ?_))
      gcongr
      simpa using hx
    · refine (norm_sub_le_norm_sub_add_norm_sub _ N₀ _).trans ?_
      rw [norm_sub_rev N₀]
      linarith [hζ0 x (hx hx'), hζ0 0 (by simpa)]
  have h2 : Tendsto (fun ζ => ‖(fderiv ℝ N (ζ, 0)).comp (.inl ℝ ℂ ℂ)‖ + C * ‖F ζ‖ +
      C * ‖fderiv ℝ F ζ‖) 𝓕 (𝓝 0) := by
    simpa using (h1.norm.add (hF.norm.const_mul C)).add (hF'.norm.const_mul C)
  refine squeeze_zero_norm' ?_ h2
  filter_upwards [hU, hFd, hF.eventually (ball_mem_nhds 0 hρ)] with ζ hζ hFζ hFρ
  have h3 : (ζ, F ζ) ∈ U := hζ (by simpa [mem_ball, dist_eq_norm] using hFρ)
  have h4 : (ζ, 0) ∈ U := hζ (mem_ball_self hρ)
  obtain ⟨h5, h6, h7⟩ := hN _ h3
  have h8 : HasFDerivAt (fun ζ => N (ζ, F ζ)) _ ζ :=
    h5.hasFDerivAt.comp ζ ((hasFDerivAt_id ζ).prodMk hFζ.hasFDerivAt)
  have h9 : (fderiv ℝ N (ζ, F ζ)).comp ((ContinuousLinearMap.id ℝ ℂ).prod (fderiv ℝ F ζ)) =
      (fderiv ℝ N (ζ, 0)).comp (.inl ℝ ℂ ℂ) +
        (fderiv ℝ N (ζ, F ζ) - fderiv ℝ N (ζ, 0)).comp (.inl ℝ ℂ ℂ) +
          (fderiv ℝ N (ζ, F ζ)).comp ((ContinuousLinearMap.inr ℝ ℂ ℂ).comp (fderiv ℝ F ζ)) := by
    refine ContinuousLinearMap.ext fun x => ?_
    have h10 : (x, fderiv ℝ F ζ x) = (x, 0) + (0, fderiv ℝ F ζ x) := by simp
    simp [h10, -Prod.mk_add_mk]
  rw [h8.fderiv, h9]
  refine norm_add₃_le.trans (add_le_add (add_le_add le_rfl ?_) ?_)
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_of_le_one_right
      (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ ℂ ℂ)).trans ((h7 _ h4).trans_eq ?_))
    simp
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul h6
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
        (ContinuousLinearMap.norm_inr_le_one ℝ ℂ ℂ))) (norm_nonneg _) hC)

end EmbeddedContact
