import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Coordinates in which a critical point has a form of given signs

Near a critical point of a function, coordinates with given differential there turn the second
derivative into its value at the point, so they keep it in any open set of forms.  For a form
which is negative on a subspace of dimension `k` and positive on the kernel of `k` linear
functions, linear coordinates extend these functions so that the form is negative on the first
`k` axes and positive on the others.

## Main results

* `CobordismGeneral.Sites.exists_linearEquiv_signs`: the linear coordinates.
* `CobordismGeneral.Sites.exists_chart_secondDeriv_mem`: the coordinates near the point.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral.Sites

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **Linear coordinates with given signs.** A form negative on a subspace of dimension `k` and
positive on the common kernel of `k` linear functions `τ` has coordinates whose first `k` values
are `τ` and in which it is negative on the first `k` axes and positive on the others. -/
theorem exists_linearEquiv_signs {n k : ℕ} (hk : k ≤ n) (hn : Module.finrank ℝ E = n)
    (B : E →L[ℝ] E →L[ℝ] ℝ) (τ : E →L[ℝ] Fin k → ℝ) {N : Submodule ℝ E}
    (hN : Module.finrank ℝ N = k) (hneg : ∀ u ∈ N, u ≠ 0 → B u u < 0)
    (hpos : ∀ u, τ u = 0 → u ≠ 0 → 0 < B u u) :
    ∃ e : E ≃L[ℝ] (Fin n → ℝ), (∀ u i, e u (Fin.castLE hk i) = τ u i) ∧
      (∀ v : Fin n → ℝ, (∀ i : Fin n, k ≤ (i : ℕ) → v i = 0) → v ≠ 0 →
        B (e.symm v) (e.symm v) < 0) ∧
      ∀ v : Fin n → ℝ, (∀ i : Fin n, (i : ℕ) < k → v i = 0) → v ≠ 0 →
        0 < B (e.symm v) (e.symm v) := by
  -- the functions are coordinates on the negative subspace
  let τN : N →ₗ[ℝ] Fin k → ℝ := τ.toLinearMap.comp N.subtype
  have hτN : Function.Injective τN := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    by_contra h
    have h' : (u : E) ≠ 0 := fun e ↦ h (Subtype.ext e)
    exact lt_asymm (hneg u u.2 h') (hpos u hu h')
  let ν : N ≃ₗ[ℝ] Fin k → ℝ :=
    LinearMap.linearEquivOfInjective τN hτN (by rw [hN, Module.finrank_fin_fun])
  -- the kernel has the other coordinates
  have hsurj : LinearMap.range τ.toLinearMap = ⊤ := LinearMap.range_eq_top.2 fun w ↦
    ⟨ν.symm w, (ν.apply_symm_apply w :)⟩
  have hker : Module.finrank ℝ (LinearMap.ker τ.toLinearMap) = n - k := by
    have h := τ.toLinearMap.finrank_range_add_finrank_ker
    rw [hsurj, finrank_top, Module.finrank_fin_fun, hn] at h
    omega
  let β : (Fin (n - k) → ℝ) ≃ₗ[ℝ] LinearMap.ker τ.toLinearMap :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hker, Module.finrank_fin_fun])
  let tail : Fin (n - k) → Fin n := fun i ↦ ⟨k + i, by omega⟩
  let g : (Fin n → ℝ) →ₗ[ℝ] E :=
    N.subtype.comp (ν.symm.toLinearMap.comp (LinearMap.funLeft ℝ ℝ (Fin.castLE hk))) +
      (LinearMap.ker τ.toLinearMap).subtype.comp (β.toLinearMap.comp (LinearMap.funLeft ℝ ℝ tail))
  have hg : ∀ v, g v = (ν.symm (v ∘ Fin.castLE hk) : E) + (β (v ∘ tail) : E) := fun _ ↦ rfl
  have hgτ : ∀ v i, τ (g v) i = v (Fin.castLE hk i) := fun v i ↦ by
    have h0 : τ (β (v ∘ tail) : E) = 0 := (β (v ∘ tail)).2
    rw [hg, map_add, h0, add_zero]
    exact congrFun (ν.apply_symm_apply (v ∘ Fin.castLE hk)) i
  have htail : ∀ v : Fin n → ℝ, ∀ i : Fin n, ∀ hi : k ≤ (i : ℕ),
      v i = (v ∘ tail) ⟨i - k, by omega⟩ := fun v i hi ↦
    congrArg v (Fin.ext (by simp [tail]; omega))
  have hinj : Function.Injective g := (injective_iff_map_eq_zero g).2 fun v hv ↦ by
    have h1 : v ∘ Fin.castLE hk = 0 := funext fun i ↦ by
      simpa [hgτ v i] using congrArg (fun u ↦ τ u i) hv
    have h2 : v ∘ tail = 0 := by
      have : (β (v ∘ tail) : E) = 0 := by simpa [hg, h1] using hv
      exact β.map_eq_zero_iff.1 (Subtype.ext this)
    funext i
    rcases lt_or_ge (i : ℕ) k with hi | hi
    · exact congrFun h1 ⟨i, hi⟩
    · rw [htail v i hi, h2]
      rfl
  let e : (Fin n → ℝ) ≃ₗ[ℝ] E :=
    LinearMap.linearEquivOfInjective g hinj (by rw [Module.finrank_fin_fun, hn])
  refine ⟨e.symm.toContinuousLinearEquiv, fun u i ↦ ?_, fun v hv hv0 ↦ ?_, fun v hv hv0 ↦ ?_⟩
  · exact (hgτ (e.symm u) i).symm.trans (congrArg (fun w ↦ τ w i) (e.apply_symm_apply u))
  · have hne : g v ≠ 0 := fun h ↦ hv0 (hinj (h.trans g.map_zero.symm))
    have h2 : v ∘ tail = 0 := funext fun i ↦ hv _ (Nat.le_add_right k i)
    change B (g v) (g v) < 0
    refine hneg _ ?_ hne
    rw [hg, h2, map_zero, Submodule.coe_zero, add_zero]
    exact (ν.symm _).2
  · have hne : g v ≠ 0 := fun h ↦ hv0 (hinj (h.trans g.map_zero.symm))
    change 0 < B (g v) (g v)
    refine hpos _ (funext fun i ↦ ?_) hne
    rw [hgτ]
    exact hv _ i.2

/-- **Coordinates near a critical point.** Coordinates `ψ` with invertible differential `e` at a
critical point of `f` have near it an inverse in which the second derivative of `f` stays in any
open set of forms containing its value read through `e`. -/
theorem exists_chart_secondDeriv_mem {f : E → ℝ} {ψ : E → G} {x₀ : E} (e : E ≃L[ℝ] G)
    {O : Set E} (hO : IsOpen O) (hx₀ : x₀ ∈ O) (hf : ContDiffOn ℝ ∞ f O)
    (hψ : ContDiffOn ℝ ∞ ψ O) (hψ₀ : fderiv ℝ ψ x₀ = e) (hcrit : fderiv ℝ f x₀ = 0)
    {S : Set (G →L[ℝ] G →L[ℝ] ℝ)} (hS : IsOpen S)
    (hmem : ∀ B : G →L[ℝ] G →L[ℝ] ℝ,
      (∀ v w, B v w = fderiv ℝ (fderiv ℝ f) x₀ (e.symm v) (e.symm w)) → B ∈ S) :
    ∃ (r : ℝ) (φ : G → E), 0 < r ∧ ContDiffOn ℝ ∞ φ (Metric.ball (ψ x₀) r) ∧
      φ (ψ x₀) = x₀ ∧ MapsTo φ (Metric.ball (ψ x₀) r) O ∧
      (∀ y ∈ Metric.ball (ψ x₀) r, ψ (φ y) = y) ∧ IsOpen (φ '' Metric.ball (ψ x₀) r) ∧
      (∀ y ∈ Metric.ball (ψ x₀) r, Function.Injective (fderiv ℝ φ y)) ∧
      ∀ y ∈ Metric.ball (ψ x₀) r, fderiv ℝ (fderiv ℝ (f ∘ φ)) y ∈ S := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hψat := hψ.contDiffAt (hO.mem_nhds hx₀)
  have hfat := hf.contDiffAt (hO.mem_nhds hx₀)
  have hd : HasFDerivAt ψ (e : E →L[ℝ] G) x₀ :=
    hψ₀ ▸ (hψat.differentiableAt (by simp)).hasFDerivAt
  let Θ := hψat.toOpenPartialHomeomorph ψ hd (by simp)
  have hsrc : x₀ ∈ Θ.source := hψat.mem_toOpenPartialHomeomorph_source hd (by simp)
  have hΘ : (Θ : E → G) = ψ := rfl
  have hy₀ : ψ x₀ ∈ Θ.target := hψat.image_mem_toOpenPartialHomeomorph_target hd (by simp)
  have hφ₀ : Θ.symm (ψ x₀) = x₀ := hΘ ▸ Θ.left_inv hsrc
  have hφat : ContDiffAt ℝ ∞ Θ.symm (ψ x₀) := hψat.to_localInverse hd (by simp)
  -- the set on which all conditions hold
  have hdφ : fderiv ℝ Θ.symm (ψ x₀) = (e.symm : G →L[ℝ] E) :=
    ((hψat.hasStrictFDerivAt' hd (by simp)).to_localInverse).hasFDerivAt.fderiv
  have hO' : ∀ᶠ y in 𝓝 (ψ x₀), Θ.symm y ∈ O :=
    hφat.continuousAt.preimage_mem_nhds (hO.mem_nhds (hφ₀.symm ▸ hx₀))
  have hat : ∀ᶠ y in 𝓝 (ψ x₀), ContDiffAt ℝ ∞ Θ.symm y := by
    have hde : ∀ᶠ x in 𝓝 x₀, fderiv ℝ ψ x ∈ range ((↑) : (E ≃L[ℝ] G) → E →L[ℝ] G) :=
      (hψat.continuousAt_fderiv (by simp)).preimage_mem_nhds
        (ContinuousLinearEquiv.isOpen.mem_nhds ⟨e, hψ₀.symm⟩)
    filter_upwards [Θ.open_target.mem_nhds hy₀, hO',
      (show Tendsto Θ.symm (𝓝 (ψ x₀)) (𝓝 x₀) by
        simpa only [ContinuousAt, hφ₀] using hφat.continuousAt).eventually hde]
      with y hy hyO ⟨e', he'⟩
    exact Θ.contDiffAt_symm hy
      (hΘ ▸ he' ▸ ((hψ.contDiffAt (hO.mem_nhds hyO)).differentiableAt (by simp)).hasFDerivAt)
      (hΘ ▸ hψ.contDiffAt (hO.mem_nhds hyO))
  have hcomp : ContDiffAt ℝ ∞ (f ∘ Θ.symm) (ψ x₀) := by
    refine ContDiffAt.comp _ ?_ hφat
    rwa [hφ₀]
  have hform : ∀ᶠ y in 𝓝 (ψ x₀), fderiv ℝ (fderiv ℝ (f ∘ Θ.symm)) y ∈ S := by
    refine ((hcomp.fderiv_right (m := ∞) (by simp)).continuousAt_fderiv
      (by simp)).preimage_mem_nhds (hS.mem_nhds (hmem _ fun v w ↦ ?_))
    have hev : fderiv ℝ (f ∘ Θ.symm) =ᶠ[𝓝 (ψ x₀)]
        fun y ↦ (fderiv ℝ f (Θ.symm y)).comp (fderiv ℝ Θ.symm y) := by
      filter_upwards [hat, hO'] with y hy hyO
      exact fderiv_comp y ((hf.contDiffAt (hO.mem_nhds hyO)).differentiableAt (by simp))
        (hy.differentiableAt (by simp))
    have h1 := ((hfat.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
    rw [← hφ₀] at h1
    have h2 := ((hφat.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
    have h3 : HasFDerivAt (fun y ↦ (fderiv ℝ f (Θ.symm y)).comp (fderiv ℝ Θ.symm y)) _ (ψ x₀) :=
      (h1.comp (ψ x₀) (hφat.differentiableAt (by simp)).hasFDerivAt).clm_comp h2
    rw [hev.fderiv_eq, h3.fderiv]
    simp [hφ₀, hcrit, hdφ]
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((Θ.open_target.eventually_mem hy₀).and (hO'.and (hat.and hform)))
  refine ⟨r, Θ.symm, hr, fun y hy ↦ ((hball y hy).2.2.1).contDiffWithinAt, hφ₀,
    fun y hy ↦ (hball y hy).2.1, fun y hy ↦ ?_,
    Θ.isOpen_image_symm_of_subset_target Metric.isOpen_ball fun y hy ↦ (hball y hy).1,
    fun y hy ↦ ?_, fun y hy ↦ (hball y hy).2.2.2⟩
  · exact hΘ ▸ Θ.right_inv (hball y hy).1
  · obtain ⟨hyT, hyO, hys, -⟩ := hball y hy
    have h : fderiv ℝ (ψ ∘ Θ.symm) y = ContinuousLinearMap.id ℝ G := by
      have : ψ ∘ Θ.symm =ᶠ[𝓝 y] id :=
        eventually_of_mem (Θ.open_target.mem_nhds hyT) fun z hz ↦
          (show ψ (Θ.symm z) = id z from hΘ ▸ Θ.right_inv hz)
      rw [this.fderiv_eq, fderiv_id]
    rw [fderiv_comp y ((hψ.contDiffAt (hO.mem_nhds hyO)).differentiableAt (by simp))
      (hys.differentiableAt (by simp))] at h
    exact Function.Injective.of_comp (f := fderiv ℝ ψ (Θ.symm y)) fun a b hab ↦ by
      simpa using (DFunLike.congr_fun h a).symm.trans (hab.trans (DFunLike.congr_fun h b))

end CobordismGeneral.Sites
