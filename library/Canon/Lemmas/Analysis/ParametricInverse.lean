import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Inverses that depend smoothly on a parameter

## Main results

* `exists_contDiffAt_inverse_fst`: a smooth map with an invertible derivative in the first variable
  has an inverse in this variable, which depends smoothly on the second one.
-/

open Filter Function Topology
open scoped ContDiff

variable {A V F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F]

/-- Near a point at which its derivative in the first variable is invertible, a smooth map has an
inverse in this variable, which depends smoothly on the second one. -/
theorem exists_contDiffAt_inverse_fst {Φ : A × V → F} {x : A × V}
    (hΦ : ∀ᶠ v in 𝓝 x, ContDiffAt ℝ ∞ Φ v) (hb : Bijective fun a => fderiv ℝ Φ x (a, 0)) :
    ∃ κ : F × V → A, (∀ᶠ w in 𝓝 (Φ x, x.2), ContDiffAt ℝ ∞ κ w) ∧
      (∀ᶠ w in 𝓝 (Φ x, x.2), Φ (κ w, w.2) = w.1) ∧ ∀ᶠ y in 𝓝 x, κ (Φ y, y.2) = y.1 := by
  let G : A × V → F × V := fun y => (Φ y, y.2)
  have hG : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ G y := hΦ.mono fun y hy => hy.prodMk contDiffAt_snd
  let L : A × V →L[ℝ] F × V := (fderiv ℝ Φ x).prod (.snd ℝ A V)
  have hd : HasFDerivAt G L x := (hΦ.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.prodMk
    hasFDerivAt_snd
  have hsplit : ∀ y : A × V, fderiv ℝ Φ x y = fderiv ℝ Φ x (y.1, 0) + fderiv ℝ Φ x (0, y.2) :=
    fun y => by rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have hL : Bijective L := by
    refine ⟨(injective_iff_map_eq_zero L).2 fun y hy => ?_, fun w => ?_⟩
    · have h2 : y.2 = 0 := congrArg Prod.snd hy
      have h1 : fderiv ℝ Φ x (y.1, 0) = fderiv ℝ Φ x (0, 0) := by
        have := (hsplit y).symm.trans (congrArg Prod.fst hy)
        rw [h2, ← Prod.zero_eq_mk, map_zero, add_zero] at this
        rw [this, ← Prod.zero_eq_mk, map_zero]
        rfl
      exact Prod.ext (hb.1 h1) h2
    · obtain ⟨a, ha⟩ := hb.2 (w.1 - fderiv ℝ Φ x (0, w.2))
      refine ⟨(a, w.2), Prod.ext ?_ rfl⟩
      exact (hsplit _).trans ((congrArg (· + _) ha).trans (sub_add_cancel _ _))
  let e₀ : (A × V) ≃L[ℝ] F × V := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.2 hL.1)
    (LinearMap.range_eq_top.2 hL.2)
  have hd : HasFDerivAt G (e₀ : (A × V) →L[ℝ] F × V) x := hd
  let e := hG.self_of_nhds.toOpenPartialHomeomorph G hd (by simp)
  have hxe : x ∈ e.source := hG.self_of_nhds.mem_toOpenPartialHomeomorph_source hd (by simp)
  have he : ∀ y, e y = G y := fun _ => rfl
  have hinv : ∀ᶠ y in 𝓝 x, ∃ f : (A × V) ≃L[ℝ] F × V,
      HasFDerivAt G (f : (A × V) →L[ℝ] F × V) y := by
    have hc : ContinuousAt (fderiv ℝ G) x :=
      (hG.self_of_nhds.fderiv_right (m := 0) (by simp)).continuousAt
    have hn := e₀.nhds
    rw [← hd.fderiv] at hn
    filter_upwards [hc hn, hG] with y hy hy'
    obtain ⟨f, hf⟩ := hy
    exact ⟨f, hf ▸ (hy'.differentiableAt (by simp)).hasFDerivAt⟩
  have hsymm : Tendsto e.symm (𝓝 (G x)) (𝓝 x) := by
    have := e.symm.continuousAt (e.map_source hxe)
    rwa [ContinuousAt, e.left_inv hxe] at this
  have ht : e.target ∈ 𝓝 (G x) := e.open_target.mem_nhds (e.map_source hxe)
  refine ⟨fun w => (e.symm w).1, ?_, ?_, ?_⟩
  · filter_upwards [ht, hsymm.eventually hinv, hsymm.eventually hG] with w hw ⟨f, hf⟩ hw'
    exact (e.contDiffAt_symm hw hf hw').fst
  · filter_upwards [ht] with w hw
    have h := e.right_inv hw
    rw [he] at h
    have h2 : (e.symm w).2 = w.2 := congrArg Prod.snd h
    rw [← h2]
    exact congrArg Prod.fst h
  · filter_upwards [e.open_source.mem_nhds hxe] with y hy
    exact congrArg Prod.fst (e.left_inv hy)
