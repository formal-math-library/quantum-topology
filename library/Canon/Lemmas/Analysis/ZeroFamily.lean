/-
Lemmas only: the zeros of a smooth map are a smooth family.
-/
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# The zeros of a map with onto derivative

## Main result

* `exists_contDiffOn_zeros`: near a zero where the derivative is onto the zeros are a smooth family
  over a ball of `ℝ ^ d`.
-/

open Filter Function Metric Set Topology
open scoped ContDiff

/-- **The zeros of a smooth map** near a zero where the derivative is onto are a smooth family over a
ball, with injective derivatives. -/
theorem exists_contDiffOn_zeros {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {H : V → W} {ρ : ℝ}
    (hρ : 0 < ρ) (hH : ContDiffOn ℝ ∞ H (ball 0 ρ)) (h0 : H 0 = 0)
    (hs : Surjective (fderiv ℝ H 0)) :
    ∃ (d : ℕ) (r : ℝ) (φ : (Fin d → ℝ) → V), 0 < r ∧ ContDiffOn ℝ ∞ φ (ball 0 r) ∧ φ 0 = 0 ∧
      MapsTo φ (ball 0 r) (ball 0 ρ) ∧ InjOn φ (ball 0 r) ∧
      (∀ z ∈ ball 0 r, H (φ z) = 0 ∧ Injective (fderiv ℝ φ z) ∧
        ∀ v, fderiv ℝ H (φ z) v = 0 → ∃ c, fderiv ℝ φ z c = v) ∧
      ∀ z ∈ ball 0 r, ∀ O ∈ 𝓝 z, ∀ᶠ x in 𝓝 (φ z), H x = 0 → ∃ c ∈ O, φ c = x := by
  have : FiniteDimensional ℝ W := Module.Finite.of_surjective (fderiv ℝ H 0).toLinearMap hs
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  let K := (fderiv ℝ H 0).ker
  obtain ⟨π', hπ'⟩ := K.subtype.exists_leftInverse_of_injective K.ker_subtype
  let π : V →L[ℝ] K := π'.toContinuousLinearMap
  have hπ (k : K) : π k = k := congrArg (fun L : K →ₗ[ℝ] K => L k) hπ'
  let G (x : V) : W × K := (H x, π x)
  have hG : ContDiffOn ℝ ∞ G (ball 0 ρ) := hH.prodMk π.contDiff.contDiffOn
  have hGd {x : V} (hx : x ∈ ball 0 ρ) (v : V) : fderiv ℝ G x v = (fderiv ℝ H x v, π v) := by
    have h1 := ((hH.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    rw [(h1.prodMk π.hasFDerivAt).fderiv]
    rfl
  have h0ρ : (0 : V) ∈ ball 0 ρ := mem_ball_self hρ
  have hb : Bijective (fderiv ℝ G 0) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun v hv => ?_, fun w => ?_⟩
    · rw [hGd h0ρ] at hv
      have h1 : v ∈ K := congrArg Prod.fst hv
      exact (congrArg Subtype.val (hπ ⟨v, h1⟩)).symm.trans
        (congrArg Subtype.val (congrArg Prod.snd hv))
    · obtain ⟨v, hv⟩ := hs w.1
      refine ⟨v - π v + w.2, ?_⟩
      have h1 (k : K) : fderiv ℝ H 0 k = 0 := k.2
      rw [hGd h0ρ, map_add, map_sub, map_add, map_sub, hπ, hπ, h1, h1, sub_self, zero_add,
        sub_zero, add_zero, hv]
  -- the derivative of `G` is invertible on an open set
  let U : Set V := ball 0 ρ ∩ fderiv ℝ G ⁻¹' range ((↑) : (V ≃L[ℝ] W × K) → V →L[ℝ] W × K)
  have hU : IsOpen U := (hG.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).isOpen_inter_preimage
    isOpen_ball (ContinuousLinearEquiv.isOpen (𝕜 := ℝ))
  let D₀ : V ≃L[ℝ] W × K :=
    (LinearEquiv.ofBijective (fderiv ℝ G 0).toLinearMap hb).toContinuousLinearEquiv
  have h0U : (0 : V) ∈ U := ⟨h0ρ, D₀, ContinuousLinearMap.ext fun v => rfl⟩
  have hGs {x : V} (hx : x ∈ ball 0 ρ) : ContDiffAt ℝ ∞ G x :=
    hG.contDiffAt (isOpen_ball.mem_nhds hx)
  have hGD {x : V} (hx : x ∈ ball 0 ρ) : HasFDerivAt G (fderiv ℝ G x) x :=
    ((hGs hx).differentiableAt (by simp)).hasFDerivAt
  let e := ((hGs h0ρ).toOpenPartialHomeomorph G (f' := D₀) (hGD h0ρ) (by simp)).restrOpen U hU
  have he (x : V) : e x = G x := rfl
  have heU {x : V} (hx : x ∈ e.source) : x ∈ U := hx.2
  have h0e : (0 : V) ∈ e.source := ⟨(hGs h0ρ).mem_toOpenPartialHomeomorph_source _ _, h0U⟩
  have hG0 : G 0 = 0 := Prod.ext h0 (map_zero π)
  have hes {a : W × K} (ha : a ∈ e.target) : ContDiffAt ℝ ∞ e.symm a := by
    obtain ⟨h1, D, hD⟩ := heU (e.map_target ha)
    exact e.contDiffAt_symm ha (f₀' := D) (hD ▸ hGD h1) (hGs h1)
  -- the zeros
  let L : (Fin (Module.finrank ℝ K) → ℝ) ≃L[ℝ] K := .ofFinrankEq (by simp)
  let ι (z : Fin (Module.finrank ℝ K) → ℝ) : W × K := (0, L z)
  have hι : ContDiff ℝ ∞ ι := contDiff_const.prodMk L.contDiff
  have hι0 : ι 0 = 0 := Prod.ext rfl (map_zero L)
  have h0t : ι 0 ∈ e.target := by
    rw [hι0, ← hG0]
    exact e.map_source h0e
  obtain ⟨r, hr, hrt⟩ := Metric.isOpen_iff.1 (e.open_target.preimage hι.continuous) 0 h0t
  let φ (z : Fin (Module.finrank ℝ K) → ℝ) : V := e.symm (ι z)
  have hGφ {z} (hz : z ∈ ball 0 r) : G (φ z) = ι z := e.right_inv (hrt hz)
  have hφU {z} (hz : z ∈ ball 0 r) : φ z ∈ U := heU (e.map_target (hrt hz))
  have hφs {z} (hz : z ∈ ball 0 r) : ContDiffAt ℝ ∞ φ z := (hes (hrt hz)).comp z hι.contDiffAt
  have hφD {z} (hz : z ∈ ball 0 r) (c) : fderiv ℝ G (φ z) (fderiv ℝ φ z c) = (0, L c) := by
    have h1 := (hGD (hφU hz).1).comp z ((hφs hz).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (G ∘ φ) ((0 : _ →L[ℝ] W).prod (L : _ →L[ℝ] K)) z :=
      ((hasFDerivAt_const 0 z).prodMk L.hasFDerivAt).congr_of_eventuallyEq (by
        filter_upwards [isOpen_ball.mem_nhds hz] with c hc using hGφ hc)
    exact congrArg (fun D : _ →L[ℝ] W × K => D c) (h1.unique h2)
  have hLπ {x : V} (hx : x ∈ e.source) (h : H x = 0) : φ (L.symm (π x)) = x := by
    have h1 : ι (L.symm (π x)) = e x := Prod.ext h.symm (L.apply_symm_apply _)
    exact (congrArg e.symm h1).trans (e.left_inv hx)
  have hπφ {z} (hz : z ∈ ball 0 r) : L.symm (π (φ z)) = z :=
    (congrArg (fun a : W × K => L.symm a.2) (hGφ hz)).trans (L.symm_apply_apply z)
  refine ⟨_, r, φ, hr, fun z hz => (hφs hz).contDiffWithinAt, ?_, fun z hz => (hφU hz).1,
    fun z hz z' hz' h => ?_, fun z hz => ⟨congrArg Prod.fst (hGφ hz), ?_, fun v hv => ?_⟩,
      fun z hz O hO => ?_⟩
  · exact (congrArg e.symm (hι0.trans hG0.symm)).trans (e.left_inv h0e)
  · rw [← hπφ hz, h, hπφ hz']
  · refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
    have h1 := hφD hz c
    rw [hc, map_zero] at h1
    exact L.map_eq_zero_iff.1 (congrArg Prod.snd h1).symm
  · obtain ⟨-, D, hD⟩ := hφU hz
    refine ⟨L.symm (π v), D.injective ?_⟩
    have h1 : fderiv ℝ G (φ z) v = (0, L (L.symm (π v))) := by
      rw [hGd (hφU hz).1, hv, L.apply_symm_apply]
    have h2 := (hφD hz (L.symm (π v))).trans h1.symm
    rw [← hD] at h2
    exact h2
  · have h1 : Tendsto (fun x => L.symm (π x)) (𝓝 (φ z)) (𝓝 z) := by
      have h2 := (L.symm.continuous.comp π.continuous).tendsto (φ z)
      rwa [Function.comp_apply, hπφ hz] at h2
    filter_upwards [e.open_source.mem_nhds (e.map_target (hrt hz)), h1 hO] with x hx hxO h
    exact ⟨_, hxO, hLπ hx h⟩
