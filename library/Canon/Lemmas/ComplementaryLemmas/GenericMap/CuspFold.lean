/-
Normal form of a fold surface that crosses an arc of cusps.
-/
import Canon.Lemmas.ComplementaryLemmas.GenericMap.FlagChart
import Canon.Lemmas.FurtherTheory.Faithful.Charts.ImplicitKernel
import Canon.Lemmas.Geometry.Manifold.CuspNormalForm

/-!
# The normal form of a fold that crosses an arc of cusps

The values of a line of cusps form the surface `27 y₀ ^ 2 ± 4 y₁ ^ 3 = 0`, whose edge is the axis of
time. Let a smooth graph `y₀ = g(y₁, y₂)` pass through the edge, transversely to it and to the
direction of the cusps in the time slice. In coordinates that keep the projections
`ℝ² × I → ℝ × I → I`, the orientations and the surface of cusps, the graph is `± u ± v`.

* `ComplementaryLemmas.FoldGraphic.exists_isFlagChartAt_cuspFold`: this normal form.
* `ComplementaryLemmas.FoldGraphic.exists_cusp_scaling`: the equation behind it. The coordinates multiply
  `y₁` by the square and `y₀` by the cube of a unit `l`, up to a multiple of the equation of the
  surface.
-/

open Set Filter
open scoped ContDiff Topology Manifold

namespace ComplementaryLemmas.FoldGraphic

open GenericMap

/-- Let `G = G₁ z₁ + G₂ z₂` have derivatives of the signs `s` and `t` at the origin. Then there are
a positive function `l`, a function `n` and a number `κ > 0` such that
`l ^ 3 G + (27 G ^ 2 + 4 e z₁ ^ 3) n` is `s l ^ 2 z₁ + t κ z₂` near the origin. -/
theorem exists_cusp_scaling {G₁ G₂ : ℝ × ℝ → ℝ} (h₁ : ContDiff ℝ ∞ G₁) (h₂ : ContDiff ℝ ∞ G₂)
    {s t : ℝ} (hs : s ^ 2 = 1) (ht : t ^ 2 = 1) (hs₁ : 0 < s * G₁ 0) (ht₂ : 0 < t * G₂ 0) (e : ℝ) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ l n : ℝ × ℝ → ℝ, 0 < l 0 ∧ ∀ᶠ z in 𝓝 0,
      ContDiffAt ℝ ∞ l z ∧ ContDiffAt ℝ ∞ n z ∧
      l z ^ 3 * (G₁ z * z.1 + G₂ z * z.2) +
        (27 * (G₁ z * z.1 + G₂ z * z.2) ^ 2 + 4 * e * z.1 ^ 3) * n z =
          s * (l z ^ 2 * z.1) + t * (κ * z.2) := by
  have hG₂ : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), G₂ z ≠ 0 :=
    h₂.continuous.continuousAt.eventually_ne fun h => by simp [h] at ht₂
  obtain ⟨H, hH, hHe⟩ := exists_contDiff_eventuallyEq (f := fun z => (G₂ z)⁻¹) (x := 0)
    (hG₂.mono fun z hz => h₂.contDiffAt.inv hz)
  have hHG : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), G₂ z * H z = 1 := by
    filter_upwards [hG₂, hHe] with z h h'
    rw [h']
    exact mul_inv_cancel₀ h
  set m := (s * G₁ 0)⁻¹ with hm
  have hm0 : 0 < m := inv_pos.2 hs₁
  set κ := t * G₂ 0 * m ^ 3 with hκ
  have hκ0 : 0 < κ := by positivity
  have hmG : m * (s * G₁ 0) = 1 := inv_mul_cancel₀ hs₁.ne'
  let a : ℝ × ℝ → ℝ := fun z => s * t * κ * G₁ z * H z
  let b : ℝ × ℝ → ℝ := fun z => t * κ * H z
  have ha : ContDiff ℝ ∞ a := (contDiff_const.mul h₁).mul hH
  have hb : ContDiff ℝ ∞ b := contDiff_const.mul hH
  have a0 : a 0 = m ^ 2 := by
    simp only [a, hκ]
    linear_combination s * G₁ 0 * m ^ 3 * ht + s * t ^ 2 * m ^ 3 * G₁ 0 * hHG.self_of_nhds +
      m ^ 2 * hmG
  have b0 : b 0 = m ^ 3 := by
    simp only [b, hκ]
    linear_combination m ^ 3 * ht + t ^ 2 * m ^ 3 * hHG.self_of_nhds
  obtain ⟨E₁, E₂, hE₁, hE₂, hD, -, -⟩ := exists_eq_mul_add_mul (f := fun z => a z ^ 3 - b z ^ 2)
    ((ha.pow 3).sub (hb.pow 2)) (by rw [a0, b0]; ring)
  let D₁ : ℝ × ℝ → ℝ := fun z => E₁ z - E₂ z * G₁ z * H z
  let D₂ : ℝ × ℝ → ℝ := fun z => E₂ z * H z
  let G : ℝ × ℝ → ℝ := fun z => G₁ z * z.1 + G₂ z * z.2
  have hG : ContDiff ℝ ∞ G := by fun_prop
  have hD₁ : ContDiff ℝ ∞ D₁ := by fun_prop
  have hD₂ : ContDiff ℝ ∞ D₂ := by fun_prop
  let X : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p => 4 * e * p.1.1 ^ 2 * p.2.2 + G p.1 * p.2.1
  let Y : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p => p.1.1 * p.2.1 - 27 * G p.1 * p.2.2
  let W : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p =>
    s * (3 * a p.1 ^ 2 + 3 * a p.1 * (s * X p) + (s * X p) ^ 2)
  let V : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p => 2 * b p.1 + Y p
  let f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ := fun p =>
    (D₁ p.1 + 4 * e * p.1.1 * p.2.2 * W p - p.2.1 * V p,
      D₂ p.1 + p.2.1 * W p + 27 * p.2.2 * V p)
  have hf : ContDiff ℝ ∞ f := by fun_prop
  let r₀ : ℝ := D₁ 0 / (2 * m ^ 3)
  let n₀ : ℝ := -(D₂ 0 + r₀ * (3 * s * m ^ 4)) / (54 * m ^ 3)
  have hfv : ∀ v : ℝ × ℝ, f (0, v) = (D₁ 0 - v.1 * (2 * m ^ 3),
      D₂ 0 + v.1 * (3 * s * m ^ 4) + v.2 * (54 * m ^ 3)) := by
    intro v
    have hG0 : G 0 = 0 := by simp [G]
    ext
    · simp [f, V, Y, hG0, b0]
    · simp only [f, V, Y, W, X, hG0, a0, b0, Prod.fst_zero]
      ring
  have hf0 : f (0, (r₀, n₀)) = 0 := by
    rw [hfv]
    ext
    · simp only [r₀, Prod.fst_zero]
      field_simp
      ring
    · simp only [n₀, Prod.snd_zero]
      field_simp
      ring
  have hinv : (fderiv ℝ f (0, (r₀, n₀)) ∘L .inr ℝ (ℝ × ℝ) (ℝ × ℝ)).IsInvertible := by
    have e1 : HasFDerivAt (fun v => f (0, v)) (fderiv ℝ f (0, (r₀, n₀)) ∘L .inr ℝ (ℝ × ℝ) (ℝ × ℝ))
        (r₀, n₀) :=
      (hf.differentiable (by simp) _).hasFDerivAt.comp (r₀, n₀) (hasFDerivAt_prodMk_right _ _)
    have e2 : HasFDerivAt (fun v => f (0, v)) (.prod (-((2 * m ^ 3) • .fst ℝ ℝ ℝ))
        ((3 * s * m ^ 4) • .fst ℝ ℝ ℝ + (54 * m ^ 3) • .snd ℝ ℝ ℝ)) (r₀, n₀) := by
      simp only [hfv]
      exact ((hasFDerivAt_fst.mul_const _).const_sub _).prodMk
        (((hasFDerivAt_fst.mul_const _).const_add _).add (hasFDerivAt_snd.mul_const _))
    rw [e1.unique e2]
    refine ⟨(LinearEquiv.ofInjectiveEndo (ContinuousLinearMap.toLinearMap (.prod
      (-((2 * m ^ 3) • .fst ℝ ℝ ℝ)) ((3 * s * m ^ 4) • .fst ℝ ℝ ℝ + (54 * m ^ 3) • .snd ℝ ℝ ℝ)))
      ((injective_iff_map_eq_zero _).2 fun v hv => ?_)).toContinuousLinearEquiv, by ext <;> rfl⟩
    have h1 : v.1 = 0 := by simpa [hm0.ne'] using congrArg Prod.fst hv
    have h2 : v.2 = 0 := by simpa [hm0.ne', h1] using congrArg Prod.snd hv
    exact Prod.ext h1 h2
  obtain ⟨φ, -, hφ⟩ := FurtherTheory.Faithful.exists_smooth_implicit (u := (0, (r₀, n₀)))
    (.of_forall fun v => hf.contDiffAt) hinv
  have hφ0 : ContDiffAt ℝ ∞ φ 0 := hφ.self_of_nhds.1
  let l : ℝ × ℝ → ℝ := fun z => (b z + Y (z, φ z)) / (a z + s * X (z, φ z))
  have hX : ContDiff ℝ ∞ X := by fun_prop
  have hY : ContDiff ℝ ∞ Y := by fun_prop
  have X0 : X (0, φ 0) = 0 := by simp [X, G]
  have Y0 : Y (0, φ 0) = 0 := by simp [Y, G]
  have hXs : ∀ z, ContDiffAt ℝ ∞ φ z → ContDiffAt ℝ ∞ (fun z => a z + s * X (z, φ z)) z :=
    fun z hz => by fun_prop
  have hYs : ∀ z, ContDiffAt ℝ ∞ φ z → ContDiffAt ℝ ∞ (fun z => b z + Y (z, φ z)) z :=
    fun z hz => by fun_prop
  have hXp : ∀ᶠ z in 𝓝 0, 0 < a z + s * X (z, φ z) := by
    refine (hXs 0 hφ0).continuousAt.eventually (lt_mem_nhds ?_)
    simp only [X0, a0, mul_zero, add_zero]
    positivity
  refine ⟨κ, hκ0, l, fun z => (φ z).2, ?_, ?_⟩
  · simp only [l, X0, Y0, a0, b0, mul_zero, add_zero]
    positivity
  filter_upwards [hφ, hXp, hHG] with z ⟨h1, h2, _⟩ h3 h4
  refine ⟨(hYs z h1).div (hXs z h1) h3.ne', h1.snd, ?_⟩
  rw [hf0] at h2
  have k1 : D₁ z + 4 * e * z.1 * (φ z).2 * W (z, φ z) - (φ z).1 * V (z, φ z) = 0 :=
    congrArg Prod.fst h2
  have k2 : D₂ z + (φ z).1 * W (z, φ z) + 27 * (φ z).2 * V (z, φ z) = 0 := congrArg Prod.snd h2
  have k3 : (a z + s * X (z, φ z)) ^ 3 = (b z + Y (z, φ z)) ^ 2 := by
    simp only [W, V, D₁, D₂] at k1 k2
    have k0 := hD z
    generalize a z = A at *
    generalize b z = B at *
    simp only [X, Y, G] at *
    linear_combination k0 + z.1 * k1 + (G₁ z * z.1 + G₂ z * z.2) * k2 - E₂ z * z.2 * h4
  have l2 : l z ^ 2 = a z + s * X (z, φ z) := by
    simp only [l]
    rw [div_pow, ← k3]
    field_simp
  have l3 : l z ^ 3 = b z + Y (z, φ z) := by
    rw [pow_succ, l2]
    exact mul_div_cancel₀ _ h3.ne'
  rw [l2, l3]
  simp only [X, Y, a, b, G]
  linear_combination t * κ * z.2 * h4 - (t * κ * G₁ z * H z + 4 * e * z.1 ^ 2 * (φ z).2 +
    (G₁ z * z.1 + G₂ z * z.2) * (φ z).1) * z.1 * hs

/-- **Normal form of a fold meeting an arc of cusps.** Near the origin let one fold surface be that
of a line of cusps in normal form, and another one the graph of `g`, transverse to the line and to
the direction of the cusps in the time slice. In coordinates that keep the projections, the
orientations and the first surface with its labels, the second one is `± u ± v`. -/
theorem exists_isFlagChartAt_cuspFold {g : ℝ × ℝ → ℝ}
    (hg : ∀ᶠ q in 𝓝 0, ContDiffAt ℝ ∞ g q) (g0 : g 0 = 0) (h₁ : fderiv ℝ g 0 (1, 0) ≠ 0)
    (h₂ : fderiv ℝ g 0 (0, 1) ≠ 0) (ε : ℤˣ) :
    ∃ (σ τ : ℤˣ) (ψ : (Fin 3 → ℝ) → Fin 3 → ℝ), IsFlagChartAt ψ 0 ∧ ψ 0 = 0 ∧ ∀ᶠ y in 𝓝 0,
      (y ∈ Manifold.graphic 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (SingularityType.cusp.normalForm ε) ↔
        ψ y ∈ Manifold.graphic 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ)
          (SingularityType.cusp.normalForm ε)) ∧
      (∀ δ, y ∈ foldGraphic (SingularityType.cusp.normalForm ε) δ ↔
        ψ y ∈ foldGraphic (SingularityType.cusp.normalForm ε) δ) ∧
      (y 0 = g (y 1, y 2) ↔ ψ y 0 = ((σ : ℤ) : ℝ) * ψ y 1 + ((τ : ℤ) : ℝ) * ψ y 2) := by
  obtain ⟨G, hG, hGe⟩ := exists_contDiff_eventuallyEq hg
  have hG0 : G 0 = 0 := hGe.self_of_nhds.trans g0
  rw [← hGe.fderiv_eq] at h₁ h₂
  obtain ⟨G₁, G₂, hG₁, hG₂, eG, eG₁, eG₂⟩ := exists_eq_mul_add_mul hG hG0
  rw [← eG₁] at h₁
  rw [← eG₂] at h₂
  have hsign : ∀ x : ℝ, x ≠ 0 → ∃ σ : ℤˣ, 0 < ((σ : ℤ) : ℝ) * x := fun x hx => by
    rcases lt_or_gt_of_ne hx with h | h
    exacts [⟨-1, by simpa using h⟩, ⟨1, by simpa using h⟩]
  obtain ⟨σ, hσ⟩ := hsign _ h₁
  obtain ⟨τ, hτ⟩ := hsign _ h₂
  have hε := CuspForm.units_sq ε
  obtain ⟨κ, hκ, l, n, hl0, hln⟩ := exists_cusp_scaling hG₁ hG₂ (CuspForm.units_sq σ)
    (CuspForm.units_sq τ) hσ hτ ((ε : ℤ) : ℝ)
  rw [CuspForm.normalForm_cusp, CuspForm.graphic_cuspF _ hε]
  simp only [CuspForm.foldGraphic_cuspF _ hε]
  generalize ((ε : ℤ) : ℝ) = e at *
  refine ⟨σ, τ, ?_⟩
  generalize ((σ : ℤ) : ℝ) = s at *
  generalize ((τ : ℤ) : ℝ) = t at *
  let z : (Fin 3 → ℝ) → ℝ × ℝ := fun y => (y 1, y 2)
  have hz : ContDiff ℝ ∞ z := (contDiff_apply ℝ ℝ 1).prodMk (contDiff_apply ℝ ℝ 2)
  have hzt : Tendsto z (𝓝 0) (𝓝 0) := hz.continuous.tendsto 0
  let Δ : (Fin 3 → ℝ) → ℝ := fun y => 27 * y 0 ^ 2 + 4 * e * y 1 ^ 3
  have hΔ : ContDiff ℝ ∞ Δ := by fun_prop
  let ψ : (Fin 3 → ℝ) → Fin 3 → ℝ := fun y =>
    ![l (z y) ^ 3 * y 0 + Δ y * n (z y), l (z y) ^ 2 * y 1, κ * y 2]
  obtain ⟨hl, hn, -⟩ := hln.self_of_nhds
  have hψs : ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ∞ ψ y := by
    filter_upwards [hzt.eventually hln] with y ⟨hl, hn, _⟩
    have hl : ContDiffAt ℝ ∞ (fun y => l (z y)) y := hl.comp y hz.contDiffAt
    have hn : ContDiffAt ℝ ∞ (fun y => n (z y)) y := hn.comp y hz.contDiffAt
    refine contDiffAt_pi.2 fun i => ?_
    fin_cases i
    · show ContDiffAt ℝ ∞ (fun y => l (z y) ^ 3 * y 0 + Δ y * n (z y)) y
      fun_prop
    · show ContDiffAt ℝ ∞ (fun y => l (z y) ^ 2 * y 1) y
      fun_prop
    · show ContDiffAt ℝ ∞ (fun y => κ * y 2) y
      fun_prop
  have hψd : DifferentiableAt ℝ ψ 0 := hψs.self_of_nhds.differentiableAt (by simp)
  have hpos : ∀ i : Fin 3, 0 < fderiv ℝ ψ 0 (Pi.single i 1) i := by
    intro i
    fin_cases i
    · have e' : (fun r : ℝ => ψ (0 + r • Pi.single 0 1) 0) =
          fun r => l 0 ^ 3 * r + 27 * r ^ 2 * n 0 := by
        funext r
        have ez : z (0 + r • Pi.single 0 1) = 0 := by simp [z]
        show l (z _) ^ 3 * _ + _ * n (z _) = _
        rw [ez]
        simp [Δ]
      have hd' : HasDerivAt (fun r : ℝ => l 0 ^ 3 * r + 27 * r ^ 2 * n 0) (l 0 ^ 3) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (l 0 ^ 3)).fun_add
          ((((hasDerivAt_id (0 : ℝ)).fun_pow 2).const_mul 27).mul_const (n 0))
      rw [← e'] at hd'
      exact (pow_pos hl0 3).trans_eq (fderiv_apply_eq hψd hd').symm
    · have e' : (fun r : ℝ => ψ (0 + r • Pi.single 1 1) 1) = fun r => l (r, 0) ^ 2 * r := by
        funext r
        have ez : z (0 + r • Pi.single 1 1) = (r, 0) := by simp [z]
        show l (z _) ^ 2 * _ = _
        rw [ez]
        simp
      have hl1 : HasDerivAt (fun r : ℝ => (r, (0 : ℝ))) (1, 0) 0 :=
        (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const _ _)
      have hl2 := HasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => (r, (0 : ℝ))) (0 : ℝ)
        (hl.differentiableAt (by simp)).hasFDerivAt hl1
      have hd' : HasDerivAt (fun r : ℝ => l (r, 0) ^ 2 * r) (l (0, 0) ^ 2) 0 := by
        simpa using (hl2.fun_pow 2).fun_mul (hasDerivAt_id (0 : ℝ))
      rw [← e'] at hd'
      exact (pow_pos hl0 2).trans_eq (fderiv_apply_eq hψd hd').symm
    · have e' : (fun r : ℝ => ψ (0 + r • Pi.single 2 1) 2) = fun r => κ * r := by
        funext r
        show κ * (0 + r • Pi.single 2 1 : Fin 3 → ℝ) 2 = κ * r
        simp
      have hd' : HasDerivAt (fun r : ℝ => κ * r) κ 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul κ
      rw [← e'] at hd'
      exact hκ.trans_eq (fderiv_apply_eq hψd hd').symm
  refine ⟨ψ, isFlagChartAt_of_pos hψs (fun y y' h => ?_) (fun y y' h h' => ?_) hpos, ?_, ?_⟩
  · show κ * y 2 = κ * y' 2
    rw [h]
  · show l (z y) ^ 2 * y 1 = l (z y') ^ 2 * y' 1
    have : z y = z y' := Prod.ext h h'
    rw [this, h]
  · ext i
    fin_cases i <;> simp [ψ, Δ]
  have tl : Tendsto (fun y => l (z y)) (𝓝 0) (𝓝 (l 0)) := hl.continuousAt.tendsto.comp hzt
  have tn : Tendsto (fun y => n (z y)) (𝓝 0) (𝓝 (n 0)) := hn.continuousAt.tendsto.comp hzt
  have tG : Tendsto (fun y => G (z y)) (𝓝 0) (𝓝 0) := by
    have := (hG.continuous.tendsto 0).comp hzt
    rwa [hG0] at this
  have t0 : Tendsto (fun y : Fin 3 → ℝ => y 0) (𝓝 0) (𝓝 0) := (continuous_apply 0).tendsto 0
  have tΔ : Tendsto Δ (𝓝 0) (𝓝 0) := hΔ.continuous.tendsto' 0 0 (by simp [Δ])
  have f1 : ∀ᶠ y in 𝓝 (0 : Fin 3 → ℝ), 0 < l (z y) ^ 6 + 54 * l (z y) ^ 3 * y 0 * n (z y) +
      27 * Δ y * n (z y) ^ 2 := by
    refine (((tl.pow 6).add ((((tl.pow 3).const_mul 54).mul t0).mul tn)).add
      ((tΔ.const_mul 27).mul (tn.pow 2))).eventually (lt_mem_nhds ?_)
    simpa using pow_pos hl0 6
  have f2 : ∀ᶠ y in 𝓝 (0 : Fin 3 → ℝ), 0 < l (z y) ^ 3 + 27 * (y 0 + G (z y)) * n (z y) := by
    refine ((tl.pow 3).add (((t0.add tG).const_mul 27).mul tn)).eventually (lt_mem_nhds ?_)
    simpa using pow_pos hl0 3
  filter_upwards [f1, f2, tl.eventually (lt_mem_nhds hl0), hzt.eventually hln,
    hzt.eventually hGe] with y f1 f2 hl ⟨_, _, hy⟩ hGy
  have e0 : ψ y 0 = l (z y) ^ 3 * y 0 + Δ y * n (z y) := rfl
  have e1 : ψ y 1 = l (z y) ^ 2 * y 1 := rfl
  have e2 : ψ y 2 = κ * y 2 := rfl
  have key : ∀ r, (y 0 = -2 * r ^ 3 ∧ y 1 = -3 * e * r ^ 2) ↔
      ψ y 0 = -2 * (l (z y) * r) ^ 3 ∧ ψ y 1 = -3 * e * (l (z y) * r) ^ 2 := by
    intro r
    constructor
    · rintro ⟨h0, h1⟩
      have hΔ0 : Δ y = 0 := by
        simp only [Δ, h0, h1]
        linear_combination -108 * r ^ 6 * (e ^ 2 + 1) * hε
      rw [e0, e1, hΔ0, h0, h1]
      constructor <;> ring
    · rintro ⟨h0, h1⟩
      have hΔ0 : Δ y = 0 := by
        have h : 27 * ψ y 0 ^ 2 + 4 * e * ψ y 1 ^ 3 = Δ y * (l (z y) ^ 6 +
            54 * l (z y) ^ 3 * y 0 * n (z y) + 27 * Δ y * n (z y) ^ 2) := by
          rw [e0, e1]
          simp only [Δ]
          ring
        refine (mul_eq_zero.1 (h.symm.trans ?_)).resolve_right f1.ne'
        rw [h0, h1]
        linear_combination -108 * (l (z y) * r) ^ 6 * (e ^ 2 + 1) * hε
      rw [e0, hΔ0] at h0
      rw [e1] at h1
      exact ⟨mul_left_cancel₀ (pow_pos hl 3).ne' (by linear_combination h0),
        mul_left_cancel₀ (pow_pos hl 2).ne' (by linear_combination h1)⟩
  have key' : ∀ P : ℝ → Prop, (∀ r, P r ↔ P (l (z y) * r)) →
      ((∃ r, P r ∧ y 0 = -2 * r ^ 3 ∧ y 1 = -3 * e * r ^ 2) ↔
        ∃ r, P r ∧ ψ y 0 = -2 * r ^ 3 ∧ ψ y 1 = -3 * e * r ^ 2) := by
    refine fun P hP => ⟨fun ⟨r, h, h'⟩ => ⟨l (z y) * r, (hP r).1 h, (key r).1 h'⟩, fun ⟨r, h⟩ => ?_⟩
    obtain ⟨r, rfl⟩ : ∃ r', r = l (z y) * r' := ⟨r / l (z y), (mul_div_cancel₀ _ hl.ne').symm⟩
    exact ⟨r, (hP r).2 h.1, (key r).2 h.2⟩
  refine ⟨by simpa using key' (fun _ => True) (by simp), fun δ =>
    key' (0 < ((δ : ℤ) : ℝ) * ·) fun r => ?_, ?_⟩
  · rw [mul_left_comm, mul_pos_iff_of_pos_left hl]
  · have h : ψ y 0 - (s * ψ y 1 + t * ψ y 2) =
        (y 0 - G (z y)) * (l (z y) ^ 3 + 27 * (y 0 + G (z y)) * n (z y)) := by
      rw [← eG] at hy
      rw [e0, e1, e2]
      simp only [Δ]
      linear_combination hy
    rw [← hGy, ← sub_eq_zero, ← sub_eq_zero (a := ψ y 0), h, mul_eq_zero, or_iff_left f2.ne']

end ComplementaryLemmas.FoldGraphic
