/-
Normal forms of two fold surfaces that cross, and of a fold surface that meets a Morse arc.
-/
import Canon.Lemmas.ComplementaryLemmas.GenericMap.FlagChart
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Normal forms of crossings of two folds

The coordinates of the target `ℝ² × I` are those that keep the projections `ℝ² × I → ℝ × I → I`
and all orientations (`GenericMap.IsFlagChartAt`). In such coordinates

* two smooth graphs `y₀ = gᵢ(y₁, y₂)` that cross with different slopes in the time slice are `0`
  and `u` (`exists_isFlagChartAt_crossing`);
* two graphs that touch in the time slice, with different slopes in the direction of time and
  different curvatures in the slice, are `0` and `u ^ 2 + v` or `0` and `u ^ 2 - v`
  (`exists_isFlagChartAt_inversion`): the two crossings die or are born;
* a graph that passes through the Morse arc of the fold surface `y₁ = ± y₀ ^ 2` is `v` or `-v`
  (`exists_isFlagChartAt_morseFold`): the fold passes the Morse point to the right or to the left.
-/

open Set Filter
open scoped ContDiff Topology

namespace ComplementaryLemmas.FoldGraphic

open GenericMap

/-- The graph coordinates: `y₀ - g (y₁, y₂)` and `(y₁ - p₁, y₂ - p₂)` are smooth. -/
theorem contDiff_graphCoordinates {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (p : Fin 3 → ℝ) :
    ContDiff ℝ ∞ (fun y : Fin 3 → ℝ => y 0 - G (y 1, y 2)) ∧
      ContDiff ℝ ∞ fun y : Fin 3 → ℝ => (y 1 - p 1, y 2 - p 2) :=
  ⟨(contDiff_apply ℝ ℝ 0).sub (hG.comp ((contDiff_apply ℝ ℝ 1).prodMk (contDiff_apply ℝ ℝ 2))),
    ((contDiff_apply ℝ ℝ 1).sub contDiff_const).prodMk
      ((contDiff_apply ℝ ℝ 2).sub contDiff_const)⟩

/-- **Normal form of a crossing of two folds** with different slopes in the time slice: in
coordinates that keep the projections and the orientations the two graphs, listed in the order of
their slopes, are `0` and `u`. -/
theorem exists_isFlagChartAt_crossing {p : Fin 3 → ℝ} {g g' : ℝ × ℝ → ℝ}
    (hg : ∀ᶠ q in 𝓝 (p 1, p 2), ContDiffAt ℝ ∞ g q)
    (hg' : ∀ᶠ q in 𝓝 (p 1, p 2), ContDiffAt ℝ ∞ g' q) (hp : g (p 1, p 2) = p 0)
    (hp' : g' (p 1, p 2) = p 0)
    (slope : fderiv ℝ g (p 1, p 2) (1, 0) < fderiv ℝ g' (p 1, p 2) (1, 0)) :
    ∃ ψ : (Fin 3 → ℝ) → Fin 3 → ℝ, IsFlagChartAt ψ p ∧ ψ p = 0 ∧ ∀ᶠ y in 𝓝 p,
      (y 0 = g (y 1, y 2) ↔ ψ y 0 = 0) ∧ (y 0 = g' (y 1, y 2) ↔ ψ y 0 = ψ y 1) := by
  obtain ⟨G, hG, hGe⟩ := exists_contDiff_eventuallyEq hg
  obtain ⟨G', hG', hGe'⟩ := exists_contDiff_eventuallyEq hg'
  have hGp : G (p 1, p 2) = p 0 := hGe.self_of_nhds.trans hp
  have hGp' : G' (p 1, p 2) = p 0 := hGe'.self_of_nhds.trans hp'
  rw [← hGe.fderiv_eq, ← hGe'.fderiv_eq] at slope
  have hq : ContDiff ℝ ∞ fun y : Fin 3 → ℝ => (y 1, y 2) :=
    (contDiff_apply ℝ ℝ 1).prodMk (contDiff_apply ℝ ℝ 2)
  let ψ : (Fin 3 → ℝ) → Fin 3 → ℝ := fun y =>
    ![y 0 - G (y 1, y 2), G' (y 1, y 2) - G (y 1, y 2), y 2 - p 2]
  have hψs : ContDiff ℝ ∞ ψ := by
    refine contDiff_pi.2 fun i => ?_
    fin_cases i
    · exact (contDiff_apply ℝ ℝ 0).sub (hG.comp hq)
    · exact (hG'.comp hq).sub (hG.comp hq)
    · exact (contDiff_apply ℝ ℝ 2).sub contDiff_const
  have hψd : DifferentiableAt ℝ ψ p := hψs.differentiable (by simp) p
  have hpos : ∀ i : Fin 3, 0 < fderiv ℝ ψ p (Pi.single i 1) i := by
    intro i
    fin_cases i
    · have e : (fun s : ℝ => ψ (p + s • Pi.single 0 1) 0) = fun s => s := by
        funext s
        simp [ψ, hGp]
      have hd := hasDerivAt_id' (0 : ℝ)
      rw [← e] at hd
      exact one_pos.trans_eq (fderiv_apply_eq hψd hd).symm
    · have e : (fun s : ℝ => ψ (p + s • Pi.single 1 1) 1) =
          fun s => G' (p 1 + s, p 2) - G (p 1 + s, p 2) := by
        funext s
        simp [ψ]
      have hl : HasDerivAt (fun s : ℝ => (p 1 + s, p 2)) (1, 0) 0 :=
        ((hasDerivAt_id (0 : ℝ)).const_add (p 1)).prodMk (hasDerivAt_const _ _)
      have h1 : HasFDerivAt (fun q => G' q - G q)
          (fderiv ℝ G' (p 1, p 2) - fderiv ℝ G (p 1, p 2)) (p 1 + 0, p 2) := by
        rw [add_zero]
        exact (hG'.differentiable (by simp) _).hasFDerivAt.fun_sub
          (hG.differentiable (by simp) _).hasFDerivAt
      have hd : HasDerivAt (fun s : ℝ => G' (p 1 + s, p 2) - G (p 1 + s, p 2))
          (fderiv ℝ G' (p 1, p 2) (1, 0) - fderiv ℝ G (p 1, p 2) (1, 0)) 0 :=
        HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (p 1 + s, p 2)) (0 : ℝ) h1 hl
      rw [← e] at hd
      exact (sub_pos.2 slope).trans_eq (fderiv_apply_eq hψd hd).symm
    · have e : (fun s : ℝ => ψ (p + s • Pi.single 2 1) 2) = fun s => s := by
        funext s
        simp [ψ]
      have hd := hasDerivAt_id' (0 : ℝ)
      rw [← e] at hd
      exact one_pos.trans_eq (fderiv_apply_eq hψd hd).symm
  refine ⟨ψ, isFlagChartAt_of_pos (Eventually.of_forall fun y => hψs.contDiffAt)
    (fun y y' h => ?_) (fun y y' h h' => ?_) hpos, ?_, ?_⟩
  · show y 2 - p 2 = y' 2 - p 2
    rw [h]
  · show G' (y 1, y 2) - G (y 1, y 2) = G' (y' 1, y' 2) - G (y' 1, y' 2)
    rw [h, h']
  · ext i
    fin_cases i <;> simp [ψ, hGp, hGp']
  · have tq : Tendsto (fun y : Fin 3 → ℝ => (y 1, y 2)) (𝓝 p) (𝓝 (p 1, p 2)) :=
      hq.continuous.tendsto p
    filter_upwards [tq.eventually hGe, tq.eventually hGe'] with y e e'
    rw [← e, ← e']
    show _ ∧ (_ ↔ y 0 - G (y 1, y 2) = G' (y 1, y 2) - G (y 1, y 2))
    exact ⟨sub_eq_zero.symm, sub_left_inj.symm⟩

/-- **Normal form of a crossing inversion.** Two folds touch in the time slice, the second one
being above the first one there to second order, and they have different slopes in the direction of
time. In coordinates that keep the projections and the orientations they are `0` and
`u ^ 2 + v` or `u ^ 2 - v`, with the sign of the difference of the slopes. -/
theorem exists_isFlagChartAt_inversion {p : Fin 3 → ℝ} {g g' : ℝ × ℝ → ℝ}
    (hg : ∀ᶠ q in 𝓝 (p 1, p 2), ContDiffAt ℝ ∞ g q)
    (hg' : ∀ᶠ q in 𝓝 (p 1, p 2), ContDiffAt ℝ ∞ g' q) (hp : g (p 1, p 2) = p 0)
    (hp' : g' (p 1, p 2) = p 0)
    (touch : fderiv ℝ g (p 1, p 2) (1, 0) = fderiv ℝ g' (p 1, p 2) (1, 0))
    (above : 0 < iteratedDeriv 2 (fun s => g' (p 1 + s, p 2) - g (p 1 + s, p 2)) 0)
    (time : fderiv ℝ g (p 1, p 2) (0, 1) ≠ fderiv ℝ g' (p 1, p 2) (0, 1)) :
    ∃ (σ : ℤˣ) (ψ : (Fin 3 → ℝ) → Fin 3 → ℝ), IsFlagChartAt ψ p ∧ ψ p = 0 ∧
      0 < ((σ : ℤ) : ℝ) * (fderiv ℝ g' (p 1, p 2) (0, 1) - fderiv ℝ g (p 1, p 2) (0, 1)) ∧
      ∀ᶠ y in 𝓝 p, (y 0 = g (y 1, y 2) ↔ ψ y 0 = 0) ∧
        (y 0 = g' (y 1, y 2) ↔ ψ y 0 = ψ y 1 ^ 2 + ((σ : ℤ) : ℝ) * ψ y 2) := by
  obtain ⟨G, hG, hGe⟩ := exists_contDiff_eventuallyEq hg
  obtain ⟨G', hG', hGe'⟩ := exists_contDiff_eventuallyEq hg'
  have hGp : G (p 1, p 2) = p 0 := hGe.self_of_nhds.trans hp
  have hGp' : G' (p 1, p 2) = p 0 := hGe'.self_of_nhds.trans hp'
  rw [← hGe.fderiv_eq, ← hGe'.fderiv_eq] at touch time ⊢
  have hline : Tendsto (fun s : ℝ => (p 1 + s, p 2)) (𝓝 0) (𝓝 (p 1, p 2)) := by
    have : Continuous fun s : ℝ => (p 1 + s, p 2) := by fun_prop
    simpa using this.tendsto 0
  -- the difference of the graphs, centred at the point
  let k : ℝ × ℝ → ℝ := fun z => G' ((p 1, p 2) + z) - G ((p 1, p 2) + z)
  have hsh {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ fun z => F ((p 1, p 2) + z) :=
    hF.comp (contDiff_const.add contDiff_id)
  have hk : ContDiff ℝ ∞ k := (hsh hG').sub (hsh hG)
  have k0 : k 0 = 0 := by simp [k, hGp, hGp']
  have hshd {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) :
      HasFDerivAt (fun z => F ((p 1, p 2) + z)) (fderiv ℝ F (p 1, p 2)) 0 := by
    have h1 : HasFDerivAt F (fderiv ℝ F (p 1, p 2)) ((p 1, p 2) + 0) := by
      rw [add_zero]
      exact (hF.differentiable (by simp) _).hasFDerivAt
    exact h1.comp (0 : ℝ × ℝ) ((hasFDerivAt_id (0 : ℝ × ℝ)).const_add (p 1, p 2))
  have dk : fderiv ℝ k 0 = fderiv ℝ G' (p 1, p 2) - fderiv ℝ G (p 1, p 2) :=
    ((hshd hG').sub (hshd hG)).fderiv
  obtain ⟨α, β, hα, hβ, ek, eα, eβ⟩ := exists_eq_mul_add_mul hk k0
  have eα0 : α 0 = 0 := by
    rw [eα, dk]
    exact sub_eq_zero.2 touch.symm
  have eβ0 : β 0 = fderiv ℝ G' (p 1, p 2) (0, 1) - fderiv ℝ G (p 1, p 2) (0, 1) := by
    rw [eβ, dk]
    rfl
  have hβ0 : β 0 ≠ 0 := by
    rw [eβ0]
    exact sub_ne_zero.2 time.symm
  obtain ⟨γ, δ, hγ, hδ, eα', -, -⟩ := exists_eq_mul_add_mul hα eα0
  -- the second difference is twice the coefficient of the square
  have hγ0 : 0 < γ 0 := by
    have h1 : (fun s => g' (p 1 + s, p 2) - g (p 1 + s, p 2)) =ᶠ[𝓝 0]
        fun s => γ (s, 0) * s ^ 2 := by
      filter_upwards [hline.eventually hGe, hline.eventually hGe'] with s e e'
      have e1 : G' (p 1 + s, p 2) - G (p 1 + s, p 2) = k (s, 0) := by simp [k]
      rw [← e, ← e', e1, ek, eα']
      ring
    have hm : ContDiff ℝ ∞ fun s : ℝ => γ (s, 0) := hγ.comp (contDiff_id.prodMk contDiff_const)
    have hm1 : Differentiable ℝ fun s : ℝ => γ (s, 0) := hm.differentiable (by simp)
    have hm2 : Differentiable ℝ (deriv fun s : ℝ => γ (s, 0)) :=
      ((contDiff_infty_iff_deriv.1 hm).2).differentiable (by simp)
    have h2 : deriv (fun s : ℝ => γ (s, 0) * s ^ 2) =
        fun s => deriv (fun s : ℝ => γ (s, 0)) s * s ^ 2 + γ (s, 0) * (2 * s) := by
      funext s
      refine ((hm1 s).hasDerivAt.fun_mul ?_).deriv
      simpa using (hasDerivAt_id s).fun_pow 2
    have h3 : HasDerivAt (fun s : ℝ => deriv (fun s : ℝ => γ (s, 0)) s * s ^ 2 +
        γ (s, 0) * (2 * s)) (γ (0, 0) * 2) 0 := by
      have a1 := (hm2 0).hasDerivAt.fun_mul ((hasDerivAt_id (0 : ℝ)).fun_pow 2)
      have a2 := (hm1 0).hasDerivAt.fun_mul ((hasDerivAt_id (0 : ℝ)).const_mul 2)
      simpa using a1.fun_add a2
    rw [h1.iteratedDeriv_eq, iteratedDeriv_succ, iteratedDeriv_one, h2, h3.deriv] at above
    have : (0 : ℝ × ℝ) = (0, 0) := rfl
    rw [this]
    linarith
  obtain ⟨σ, hσ⟩ : ∃ σ : ℤˣ, 0 < ((σ : ℤ) : ℝ) * β 0 := by
    rcases lt_or_gt_of_ne hβ0 with h | h
    · exact ⟨-1, by simpa using h⟩
    · exact ⟨1, by simpa using h⟩
  refine ⟨σ, ?_⟩
  rw [eβ0] at hσ
  generalize ((σ : ℤ) : ℝ) = s at hσ ⊢
  have hσ' : 0 < s / β 0 := by
    rw [← eβ0] at hσ
    have : s / β 0 = s * β 0 / β 0 ^ 2 := by field_simp
    rw [this]
    positivity
  let A : ℝ × ℝ → ℝ := fun z => s / (β z + δ z * z.1)
  let U : ℝ × ℝ → ℝ := fun z => z.1 * √(A z * γ z)
  have A0 : A 0 = s / β 0 := by simp [A]
  have hden : ContDiff ℝ ∞ fun z : ℝ × ℝ => β z + δ z * z.1 := hβ.add (hδ.mul contDiff_fst)
  have hne : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), β z + δ z * z.1 ≠ 0 :=
    hden.continuous.continuousAt.eventually_ne (by simpa using hβ0)
  have hA : ∀ z : ℝ × ℝ, β z + δ z * z.1 ≠ 0 → ContDiffAt ℝ ∞ A z := fun z hz =>
    contDiff_const.contDiffAt.div hden.contDiffAt hz
  have hA0 : ContDiffAt ℝ ∞ A 0 := hA 0 (by simpa using hβ0)
  have hApos : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), 0 < A z :=
    hA0.continuousAt.eventually (lt_mem_nhds (hσ'.trans_eq A0.symm))
  have hγpos : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), 0 < γ z :=
    hγ.continuous.continuousAt.eventually (lt_mem_nhds hγ0)
  have hU : ∀ z : ℝ × ℝ, β z + δ z * z.1 ≠ 0 → 0 < A z → 0 < γ z → ContDiffAt ℝ ∞ U z :=
    fun z hz h1 h2 => contDiff_fst.contDiffAt.mul
      (((hA z hz).mul hγ.contDiffAt).sqrt (mul_pos h1 h2).ne')
  obtain ⟨hx, hz⟩ := contDiff_graphCoordinates hG p
  set x : (Fin 3 → ℝ) → ℝ := fun y => y 0 - G (y 1, y 2) with hxdef
  set z : (Fin 3 → ℝ) → ℝ × ℝ := fun y => (y 1 - p 1, y 2 - p 2) with hzdef
  have zp : z p = 0 := by simp [z]
  have xp : x p = 0 := by simp [x, hGp]
  have hzt : Tendsto z (𝓝 p) (𝓝 0) := by
    have := hz.continuous.tendsto p
    rwa [zp] at this
  let ψ : (Fin 3 → ℝ) → Fin 3 → ℝ := fun y => ![x y * A (z y), U (z y), y 2 - p 2]
  have hψs : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ ψ y := by
    filter_upwards [hzt.eventually hne, hzt.eventually hApos, hzt.eventually hγpos] with y h1 h2 h3
    refine contDiffAt_pi.2 fun i => ?_
    fin_cases i
    · exact hx.contDiffAt.mul ((hA _ h1).comp y hz.contDiffAt)
    · exact (hU _ h1 h2 h3).comp y hz.contDiffAt
    · exact ((contDiff_apply ℝ ℝ 2).sub contDiff_const).contDiffAt
  have hψd : DifferentiableAt ℝ ψ p := hψs.self_of_nhds.differentiableAt (by simp)
  have hpos : ∀ i : Fin 3, 0 < fderiv ℝ ψ p (Pi.single i 1) i := by
    intro i
    fin_cases i
    · have e : (fun r : ℝ => ψ (p + r • Pi.single 0 1) 0) = fun r => r * A 0 := by
        funext r
        have ez : z (p + r • Pi.single 0 1) = 0 := by simp [z]
        have ex : x (p + r • Pi.single 0 1) = r := by simp [x, hGp]
        show x _ * A (z _) = _
        rw [ez, ex]
      have hd : HasDerivAt (fun r : ℝ => r * A 0) (A 0) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (A 0)
      rw [← e] at hd
      exact (hσ'.trans_eq A0.symm).trans_eq (fderiv_apply_eq hψd hd).symm
    · have e : (fun r : ℝ => ψ (p + r • Pi.single 1 1) 1) =
          fun r => r * √(A (r, 0) * γ (r, 0)) := by
        funext r
        have ez : z (p + r • Pi.single 1 1) = (r, 0) := by simp [z]
        show U (z _) = _
        rw [ez]
      have hl : HasDerivAt (fun r : ℝ => (r, (0 : ℝ))) (1, 0) 0 :=
        (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const _ _)
      have hq : DifferentiableAt ℝ (fun w => √(A w * γ w)) ((0 : ℝ), (0 : ℝ)) :=
        ((hA0.mul hγ.contDiffAt).sqrt (mul_pos (hσ'.trans_eq A0.symm) hγ0).ne').differentiableAt
          (by simp)
      have hl2 := HasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => (r, (0 : ℝ))) (0 : ℝ)
        hq.hasFDerivAt hl
      have hd : HasDerivAt (fun r : ℝ => r * √(A (r, 0) * γ (r, 0))) √(A (0, 0) * γ (0, 0)) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).fun_mul hl2
      rw [← e] at hd
      exact (Real.sqrt_pos.2 (mul_pos (hσ'.trans_eq A0.symm) hγ0)).trans_eq
        (fderiv_apply_eq hψd hd).symm
    · have e : (fun r : ℝ => ψ (p + r • Pi.single 2 1) 2) = fun r => r := by
        funext r
        simp [ψ]
      have hd := hasDerivAt_id' (0 : ℝ)
      rw [← e] at hd
      exact one_pos.trans_eq (fderiv_apply_eq hψd hd).symm
  refine ⟨ψ, isFlagChartAt_of_pos hψs (fun y y' h => ?_) (fun y y' h h' => ?_) hpos, ?_, hσ, ?_⟩
  · show y 2 - p 2 = y' 2 - p 2
    rw [h]
  · show U (z y) = U (z y')
    have : z y = z y' := by simp [z, h, h']
    rw [this]
  · ext i
    fin_cases i
    · show x p * _ = 0
      rw [xp, zero_mul]
    · show U (z p) = 0
      rw [zp]
      exact zero_mul _
    · exact sub_self _
  · have tq : Tendsto (fun y : Fin 3 → ℝ => (y 1, y 2)) (𝓝 p) (𝓝 (p 1, p 2)) :=
      ((continuous_apply 1).prodMk (continuous_apply 2)).tendsto p
    filter_upwards [hzt.eventually hne, hzt.eventually hApos, hzt.eventually hγpos,
      tq.eventually hGe, tq.eventually hGe'] with y h1 h2 h3 e e'
    have ekz : k (z y) = G' (y 1, y 2) - G (y 1, y 2) := by simp [k, z]
    have e0 : ψ y 0 = x y * A (z y) := rfl
    have e1 : ψ y 1 ^ 2 = (z y).1 ^ 2 * (A (z y) * γ (z y)) := by
      show ((z y).1 * √(A (z y) * γ (z y))) ^ 2 = _
      rw [mul_pow, Real.sq_sqrt (mul_pos h2 h3).le]
    have e2 : ψ y 2 = (z y).2 := rfl
    have eA : A (z y) * (β (z y) + δ (z y) * (z y).1) = s := div_mul_cancel₀ _ h1
    rw [← e, ← e']
    constructor
    · rw [e0, mul_eq_zero, or_iff_left h2.ne', ← sub_eq_zero]
    · have h : ψ y 0 - (ψ y 1 ^ 2 + s * ψ y 2) = (x y - k (z y)) * A (z y) := by
        rw [e0, e1, e2, ek, eα']
        linear_combination (z y).2 * eA
      rw [← sub_eq_zero (a := ψ y 0), h, mul_eq_zero, or_iff_left h2.ne', ekz, ← sub_eq_zero]
      simp [x]

/-- **Normal form of a fold meeting a Morse arc.** Near the origin let one fold surface be
`y₁ = ε y₀ ^ 2`, that of a Morse arc along the axis of time, and another one the graph of `g`,
transverse to the arc. In coordinates that keep the projections, the orientations and the first
surface with its two sides, the second one is `v` or `-v`. -/
theorem exists_isFlagChartAt_morseFold {g : ℝ × ℝ → ℝ}
    (hg : ∀ᶠ q in 𝓝 0, ContDiffAt ℝ ∞ g q) (g0 : g 0 = 0) (hd : fderiv ℝ g 0 (0, 1) ≠ 0) (ε : ℤˣ) :
    ∃ (σ : ℤˣ) (ψ : (Fin 3 → ℝ) → Fin 3 → ℝ), IsFlagChartAt ψ 0 ∧ ψ 0 = 0 ∧ ∀ᶠ y in 𝓝 0,
      (y 1 = ((ε : ℤ) : ℝ) * y 0 ^ 2 ↔ ψ y 1 = ((ε : ℤ) : ℝ) * ψ y 0 ^ 2) ∧
        (y 1 = ((ε : ℤ) : ℝ) * y 0 ^ 2 → ∃ r > 0, ψ y 0 = r * y 0) ∧
        (y 0 = g (y 1, y 2) ↔ ψ y 0 = ((σ : ℤ) : ℝ) * ψ y 2) := by
  obtain ⟨G, hG, hGe⟩ := exists_contDiff_eventuallyEq hg
  have hG0 : G 0 = 0 := hGe.self_of_nhds.trans g0
  rw [← hGe.fderiv_eq] at hd
  obtain ⟨G₁, G₂, hG₁, hG₂, eG, -, eG₂⟩ := exists_eq_mul_add_mul hG hG0
  rw [← eG₂] at hd
  obtain ⟨σ, hσ⟩ : ∃ σ : ℤˣ, 0 < ((σ : ℤ) : ℝ) / G₂ 0 := by
    rcases lt_or_gt_of_ne hd with h | h
    · exact ⟨-1, by simpa using div_pos_of_neg_of_neg (by norm_num : (-1 : ℝ) < 0) h⟩
    · exact ⟨1, by simpa using h⟩
  generalize hε : ((ε : ℤ) : ℝ) = e
  generalize hσ' : ((σ : ℤ) : ℝ) = s at hσ ⊢
  let l : ℝ × ℝ → ℝ := fun z => s * (1 - e * G₁ z * G z) / G₂ z
  let n : ℝ × ℝ → ℝ := fun z => -(s * G₁ z) / G₂ z
  have l0 : l 0 = s / G₂ 0 := by simp [l, hG0]
  let z : (Fin 3 → ℝ) → ℝ × ℝ := fun y => (y 1, y 2)
  have hz : ContDiff ℝ ∞ z := (contDiff_apply ℝ ℝ 1).prodMk (contDiff_apply ℝ ℝ 2)
  have hzt : Tendsto z (𝓝 0) (𝓝 0) := hz.continuous.tendsto 0
  let ψ : (Fin 3 → ℝ) → Fin 3 → ℝ := fun y =>
    ![l (z y) * y 0 + (y 1 - e * y 0 ^ 2) * n (z y), l (z y) ^ 2 * y 1, y 2]
  have hne : ∀ᶠ w in 𝓝 (0 : ℝ × ℝ), G₂ w ≠ 0 := hG₂.continuous.continuousAt.eventually_ne hd
  have hln : ∀ w, G₂ w ≠ 0 → ContDiffAt ℝ ∞ l w ∧ ContDiffAt ℝ ∞ n w := fun w hw =>
    ⟨(contDiff_const.mul (contDiff_const.sub
      ((contDiff_const.mul hG₁).mul hG))).contDiffAt.div hG₂.contDiffAt hw,
      (contDiff_const.mul hG₁).neg.contDiffAt.div hG₂.contDiffAt hw⟩
  have hψs : ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ∞ ψ y := by
    filter_upwards [hzt.eventually hne] with y hy
    have hl : ContDiffAt ℝ ∞ (fun y => l (z y)) y := (hln _ hy).1.comp y hz.contDiffAt
    have hn : ContDiffAt ℝ ∞ (fun y => n (z y)) y := (hln _ hy).2.comp y hz.contDiffAt
    have c (i : Fin 3) : ContDiffAt ℝ ∞ (fun y : Fin 3 → ℝ => y i) y :=
      (contDiff_apply ℝ ℝ i).contDiffAt
    refine contDiffAt_pi.2 fun i => ?_
    fin_cases i
    · exact (hl.mul (c 0)).add (((c 1).sub (contDiffAt_const.mul ((c 0).pow 2))).mul hn)
    · exact (hl.pow 2).mul (c 1)
    · exact c 2
  have hψd : DifferentiableAt ℝ ψ 0 := hψs.self_of_nhds.differentiableAt (by simp)
  have hpos : ∀ i : Fin 3, 0 < fderiv ℝ ψ 0 (Pi.single i 1) i := by
    intro i
    fin_cases i
    · have e' : (fun r : ℝ => ψ (0 + r • Pi.single 0 1) 0) =
          fun r => l 0 * r + (0 - e * r ^ 2) * n 0 := by
        funext r
        have ez : z (0 + r • Pi.single 0 1) = 0 := by simp [z]
        show l (z _) * _ + _ * n (z _) = _
        rw [ez]
        simp
      have hd' : HasDerivAt (fun r : ℝ => l 0 * r + (0 - e * r ^ 2) * n 0) (l 0) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (l 0)).fun_add
          (((hasDerivAt_const (0 : ℝ) (0 : ℝ)).fun_sub
            (((hasDerivAt_id (0 : ℝ)).fun_pow 2).const_mul e)).mul_const (n 0))
      rw [← e'] at hd'
      exact (hσ.trans_eq l0.symm).trans_eq (fderiv_apply_eq hψd hd').symm
    · have e' : (fun r : ℝ => ψ (0 + r • Pi.single 1 1) 1) = fun r => l (r, 0) ^ 2 * r := by
        funext r
        have ez : z (0 + r • Pi.single 1 1) = (r, 0) := by simp [z]
        show l (z _) ^ 2 * _ = _
        rw [ez]
        simp
      have hl1 : HasDerivAt (fun r : ℝ => (r, (0 : ℝ))) (1, 0) 0 :=
        (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const _ _)
      have hl2 := HasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => (r, (0 : ℝ))) (0 : ℝ)
        ((hln 0 hd).1.differentiableAt (by simp)).hasFDerivAt hl1
      have hd' : HasDerivAt (fun r : ℝ => l (r, 0) ^ 2 * r) (l (0, 0) ^ 2) 0 := by
        simpa using (hl2.fun_pow 2).fun_mul (hasDerivAt_id (0 : ℝ))
      rw [← e'] at hd'
      have : 0 < l (0, 0) := hσ.trans_eq l0.symm
      exact (pow_pos this 2).trans_eq (fderiv_apply_eq hψd hd').symm
    · have e' : (fun r : ℝ => ψ (0 + r • Pi.single 2 1) 2) = fun r => r := by
        funext r
        show (0 + r • Pi.single 2 1 : Fin 3 → ℝ) 2 = r
        simp
      have hd' := hasDerivAt_id' (0 : ℝ)
      rw [← e'] at hd'
      exact one_pos.trans_eq (fderiv_apply_eq hψd hd').symm
  refine ⟨σ, ψ, isFlagChartAt_of_pos hψs (fun y y' h => h) (fun y y' h h' => ?_) hpos, ?_, ?_⟩
  · show l (z y) ^ 2 * y 1 = l (z y') ^ 2 * y' 1
    have : z y = z y' := Prod.ext h h'
    rw [this, h]
  · ext i
    fin_cases i <;> simp [ψ]
  rw [hσ']
  have tl : Tendsto (fun y => l (z y)) (𝓝 0) (𝓝 (l 0)) :=
    (hln 0 hd).1.continuousAt.tendsto.comp hzt
  have tn : Tendsto (fun y => n (z y)) (𝓝 0) (𝓝 (n 0)) :=
    (hln 0 hd).2.continuousAt.tendsto.comp hzt
  have tG : Tendsto (fun y => G (z y)) (𝓝 0) (𝓝 0) := by
    have := (hG.continuous.tendsto 0).comp hzt
    rwa [hG0] at this
  have ty (i : Fin 3) : Tendsto (fun y : Fin 3 → ℝ => y i) (𝓝 0) (𝓝 0) :=
    (continuous_apply i).tendsto 0
  have hl0 : 0 < l 0 := hσ.trans_eq l0.symm
  have f1 : ∀ᶠ y in 𝓝 (0 : Fin 3 → ℝ), 0 < l (z y) ^ 2 - 2 * e * l (z y) * y 0 * n (z y) -
      e * (y 1 - e * y 0 ^ 2) * n (z y) ^ 2 := by
    refine (((tl.pow 2).sub (((tl.const_mul (2 * e)).mul (ty 0)).mul tn)).sub
      ((((ty 1).sub (((ty 0).pow 2).const_mul e)).const_mul e).mul (tn.pow 2))).eventually
        (lt_mem_nhds ?_)
    simpa using pow_pos hl0 2
  have f2 : ∀ᶠ y in 𝓝 (0 : Fin 3 → ℝ), 0 < l (z y) - e * n (z y) * (y 0 + G (z y)) := by
    refine (tl.sub ((tn.const_mul e).mul ((ty 0).add tG))).eventually (lt_mem_nhds ?_)
    simpa using hl0
  filter_upwards [f1, f2, hzt.eventually hne, hzt.eventually hGe, tl.eventually (lt_mem_nhds hl0)]
    with y f1 f2 hy hGy hly
  have e0 : ψ y 0 = l (z y) * y 0 + (y 1 - e * y 0 ^ 2) * n (z y) := rfl
  have e1 : ψ y 1 = l (z y) ^ 2 * y 1 := rfl
  have e2 : ψ y 2 = y 2 := rfl
  refine ⟨?_, fun h => ⟨l (z y), hly, by rw [e0, h, sub_self, zero_mul, add_zero]⟩, ?_⟩
  · have h : ψ y 1 - e * ψ y 0 ^ 2 = (y 1 - e * y 0 ^ 2) * (l (z y) ^ 2 -
        2 * e * l (z y) * y 0 * n (z y) - e * (y 1 - e * y 0 ^ 2) * n (z y) ^ 2) := by
      rw [e0, e1]
      ring
    rw [← sub_eq_zero, ← sub_eq_zero (a := ψ y 1), h, mul_eq_zero, or_iff_left f1.ne']
  · have ht : s * y 2 = l (z y) * G (z y) + (y 1 - e * G (z y) ^ 2) * n (z y) := by
      have eGy : G (z y) = G₁ (z y) * y 1 + G₂ (z y) * y 2 := eG (z y)
      simp only [l, n]
      field_simp
      linear_combination -s * eGy
    have h : ψ y 0 - s * ψ y 2 = (y 0 - G (z y)) * (l (z y) - e * n (z y) * (y 0 + G (z y))) := by
      rw [e0, e2, ht]
      ring
    rw [← hGy, ← sub_eq_zero, ← sub_eq_zero (a := ψ y 0), h, mul_eq_zero, or_iff_left f2.ne']

end ComplementaryLemmas.FoldGraphic
