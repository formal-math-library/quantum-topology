/-
Normal form of three fold surfaces that cross in general position.
-/
import Canon.Lemmas.ComplementaryLemmas.GenericMap.FlagChart

/-!
# The normal form of a triple crossing of folds

Three smooth graphs `y₀ = gᵢ(y₁, y₂)` in `ℝ² × I` pass through one point. They are in general
position there when their slopes `∂gᵢ/∂y₁` inside the time slice are pairwise different and their
tangent planes have only the zero vector in common.

`ComplementaryLemmas.FoldGraphic.exists_isFlagChartAt_tripleCrossing` shows that there are then
coordinates of the target, compatible with the projections `ℝ² × I → ℝ × I → I` and with all
orientations, in which the graphs are `0`, `u` and `c * u ± v`, where the graphs are listed in the
order of their slopes and `c > 1` is the quotient `(s₂ - s₀) / (s₁ - s₀)` of the differences of the
slopes.
-/

open Set Filter
open scoped ContDiff Topology

namespace ComplementaryLemmas.FoldGraphic

open GenericMap

/-- Three functions of the plane, the first of them zero, in general position at the origin: with
`k` and `h` the other two, `c` the quotient of their slopes and `w = h - c k`, a multiple of the
second coordinate `z₂` by a positive unit is a combination of `w` and `h (h - k)`. -/
theorem exists_time_eq_combination {k h : ℝ × ℝ → ℝ} (hk : ContDiff ℝ ∞ k) (hh : ContDiff ℝ ∞ h)
    (k0 : k 0 = 0) (h0 : h 0 = 0) {a c d : ℝ} (ha : fderiv ℝ k 0 (1, 0) = a) (ha' : a ≠ 0)
    (hc : fderiv ℝ h 0 (1, 0) = c * a) (hc0 : c ≠ 0) (hc1 : c ≠ 1)
    (hd : fderiv ℝ h 0 (0, 1) - c * fderiv ℝ k 0 (0, 1) = d) (hd' : d ≠ 0) :
    ∃ B P : ℝ × ℝ → ℝ, (∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ B z ∧ ContDiffAt ℝ ∞ P z ∧
      SignType.sign d * z.2 = (h z - c * k z) * B z + h z * (h z - k z) * P z) ∧ 0 < B 0 := by
  have hw : ContDiff ℝ ∞ fun z => h z - c * k z := hh.sub (contDiff_const.mul hk)
  have dk : DifferentiableAt ℝ k 0 := hk.differentiable (by simp) _
  have dh : DifferentiableAt ℝ h 0 := hh.differentiable (by simp) _
  have hwd (v : ℝ × ℝ) : fderiv ℝ (fun z => h z - c * k z) 0 v =
      fderiv ℝ h 0 v - c * fderiv ℝ k 0 v := by
    rw [fderiv_fun_sub dh (dk.const_mul c), fderiv_const_mul dk]
    rfl
  obtain ⟨α₁, β₁, hα₁, hβ₁, ek, eα₁, eβ₁⟩ := exists_eq_mul_add_mul hk k0
  obtain ⟨α₂, β₂, hα₂, hβ₂, ew, eα₂, eβ₂⟩ := exists_eq_mul_add_mul hw (by simp [k0, h0])
  rw [hwd, ha, hc, sub_self] at eα₂
  rw [hwd, hd] at eβ₂
  rw [ha] at eα₁
  obtain ⟨γ, δ, hγ, hδ, eα, -, -⟩ := exists_eq_mul_add_mul hα₂ eα₂
  let D : ℝ × ℝ → ℝ := fun z => α₁ z * β₂ z - α₂ z * β₁ z
  have hD : ContDiff ℝ ∞ D := (hα₁.mul hβ₂).sub (hα₂.mul hβ₁)
  have hD0 : D 0 = a * d := by simp [D, eα₁, eα₂, eβ₂]
  have hcc : c * (c - 1) ≠ 0 := mul_ne_zero hc0 (sub_ne_zero.2 hc1)
  let P₀ : ℝ × ℝ → ℝ := fun z => (δ z * α₂ z - γ z * β₂ z) / (c * (c - 1))
  let B₀ : ℝ × ℝ → ℝ := fun z => D z * α₁ z + k z * γ z * β₁ z - k z * δ z * α₁ z -
    P₀ z * (h z - c * k z + (2 * c - 1) * k z)
  have hP₀ : ContDiff ℝ ∞ P₀ := ((hδ.mul hα₂).sub (hγ.mul hβ₂)).div_const _
  have hB₀ : ContDiff ℝ ∞ B₀ := (((hD.mul hα₁).add ((hk.mul hγ).mul hβ₁)).sub
    ((hk.mul hδ).mul hα₁)).sub (hP₀.mul (hw.add (contDiff_const.mul hk)))
  let σ : ℝ := SignType.sign d
  have hne : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), D z ≠ 0 :=
    hD.continuous.continuousAt.eventually_ne (by rw [hD0]; exact mul_ne_zero ha' hd')
  refine ⟨fun z => σ * B₀ z / D z ^ 2, fun z => σ * P₀ z / D z ^ 2, ?_, ?_⟩
  · filter_upwards [hne] with z hz
    have hz2 : D z ^ 2 ≠ 0 := pow_ne_zero 2 hz
    refine ⟨(contDiff_const.mul hB₀).contDiffAt.div (hD.pow 2).contDiffAt hz2,
      (contDiff_const.mul hP₀).contDiffAt.div (hD.pow 2).contDiffAt hz2, ?_⟩
    have key : D z ^ 2 * z.2 = (h z - c * k z) * B₀ z + h z * (h z - k z) * P₀ z := by
      have e1 := ek z
      have e2 := ew z
      have e3 := eα z
      have eP : P₀ z * (c * (c - 1)) = δ z * α₂ z - γ z * β₂ z := div_mul_cancel₀ _ hcc
      -- Cramer's rule for the two coordinates
      have c2 : D z * z.2 = α₁ z * (h z - c * k z) - α₂ z * k z := by
        linear_combination -α₁ z * e2 + α₂ z * e1
      have c1 : D z * z.1 = β₂ z * k z - β₁ z * (h z - c * k z) := by
        linear_combination β₁ z * e2 - β₂ z * e1
      have hB : B₀ z = D z * α₁ z + k z * γ z * β₁ z - k z * δ z * α₁ z -
        P₀ z * (h z - c * k z + (2 * c - 1) * k z) := rfl
      linear_combination D z * c2 - k z * D z * e3 - k z * γ z * c1 - k z * δ z * c2 -
        (h z - c * k z) * hB - k z ^ 2 * eP
    rw [mul_div_assoc', mul_div_assoc', ← add_div, eq_div_iff hz2]
    linear_combination σ * key
  · have hB00 : B₀ 0 = a * d * a := by
      simp [B₀, k0, h0, hD0, eα₁]
    have hσ : 0 < σ * d := by
      simp only [σ]
      rcases lt_or_gt_of_ne hd' with hlt | hgt
      · simp [sign_neg hlt, hlt]
      · simp [sign_pos hgt, hgt]
    show 0 < σ * B₀ 0 / D 0 ^ 2
    rw [hB00, hD0]
    refine div_pos ?_ (by positivity)
    have : σ * (a * d * a) = σ * d * a ^ 2 := by ring
    rw [this]
    positivity

/-- **Normal form of a triple crossing of folds.** Three smooth graphs `y₀ = gᵢ(y₁, y₂)` through a
point, listed in the order of their slopes in the time slice and with tangent planes that have only
the zero vector in common, become `0`, `u` and `c * u ± v` in coordinates of the target that keep
the projections `ℝ² × I → ℝ × I → I` and all orientations. The parameter `c > 1` is the quotient of
the differences of the slopes. -/
theorem exists_isFlagChartAt_tripleCrossing {p : Fin 3 → ℝ} {g : Fin 3 → ℝ × ℝ → ℝ}
    (hg : ∀ i, ∀ᶠ q in 𝓝 (p 1, p 2), ContDiffAt ℝ ∞ (g i) q) (hp : ∀ i, g i (p 1, p 2) = p 0)
    (slope : StrictMono fun i => fderiv ℝ (g i) (p 1, p 2) (1, 0))
    (general : ∀ v : Fin 3 → ℝ, (∀ i, v 0 = fderiv ℝ (g i) (p 1, p 2) (v 1, v 2)) → v = 0) :
    ∃ (c : ℝ) (ε : ℤˣ) (ψ : (Fin 3 → ℝ) → Fin 3 → ℝ), 1 < c ∧
      c * (fderiv ℝ (g 1) (p 1, p 2) (1, 0) - fderiv ℝ (g 0) (p 1, p 2) (1, 0)) =
        fderiv ℝ (g 2) (p 1, p 2) (1, 0) - fderiv ℝ (g 0) (p 1, p 2) (1, 0) ∧
      IsFlagChartAt ψ p ∧ ψ p = 0 ∧ ∀ᶠ y in 𝓝 p,
        (y 0 = g 0 (y 1, y 2) ↔ ψ y 0 = 0) ∧ (y 0 = g 1 (y 1, y 2) ↔ ψ y 0 = ψ y 1) ∧
        (y 0 = g 2 (y 1, y 2) ↔ ψ y 0 = c * ψ y 1 + ((ε : ℤ) : ℝ) * ψ y 2) := by
  choose G hG hGe using fun i => exists_contDiff_eventuallyEq (hg i)
  have hGp : ∀ i, G i (p 1, p 2) = p 0 := fun i => (hGe i).self_of_nhds.trans (hp i)
  have hGd : ∀ i, fderiv ℝ (G i) (p 1, p 2) = fderiv ℝ (g i) (p 1, p 2) := fun i =>
    (hGe i).fderiv_eq
  simp only [← hGd] at slope general ⊢
  set L : Fin 3 → ℝ × ℝ →L[ℝ] ℝ := fun i => fderiv ℝ (G i) (p 1, p 2) with hL
  -- the differences of the graphs, centred at the point
  let k : ℝ × ℝ → ℝ := fun z => G 1 ((p 1, p 2) + z) - G 0 ((p 1, p 2) + z)
  let h : ℝ × ℝ → ℝ := fun z => G 2 ((p 1, p 2) + z) - G 0 ((p 1, p 2) + z)
  have hsh (i : Fin 3) : ContDiff ℝ ∞ fun z => G i ((p 1, p 2) + z) :=
    (hG i).comp (contDiff_const.add contDiff_id)
  have hk : ContDiff ℝ ∞ k := (hsh 1).sub (hsh 0)
  have hh : ContDiff ℝ ∞ h := (hsh 2).sub (hsh 0)
  have k0 : k 0 = 0 := by simp [k, hGp]
  have h0 : h 0 = 0 := by simp [h, hGp]
  have hshd (i : Fin 3) : HasFDerivAt (fun z => G i ((p 1, p 2) + z)) (L i) 0 := by
    have h1 : HasFDerivAt (G i) (L i) ((p 1, p 2) + 0) := by
      rw [add_zero]
      exact ((hG i).differentiable (by simp) _).hasFDerivAt
    exact h1.comp (0 : ℝ × ℝ) ((hasFDerivAt_id (0 : ℝ × ℝ)).const_add (p 1, p 2))
  have dk : fderiv ℝ k 0 = L 1 - L 0 := ((hshd 1).sub (hshd 0)).fderiv
  have dh : fderiv ℝ h 0 = L 2 - L 0 := ((hshd 2).sub (hshd 0)).fderiv
  have s01 : L 0 (1, 0) < L 1 (1, 0) := slope (show (0 : Fin 3) < 1 by decide)
  have s12 : L 1 (1, 0) < L 2 (1, 0) := slope (show (1 : Fin 3) < 2 by decide)
  set a : ℝ := L 1 (1, 0) - L 0 (1, 0) with ha
  have ha0 : 0 < a := sub_pos.2 s01
  set c : ℝ := (L 2 (1, 0) - L 0 (1, 0)) / a with hc
  have hca : c * a = L 2 (1, 0) - L 0 (1, 0) := div_mul_cancel₀ _ ha0.ne'
  have hc1 : 1 < c := (one_lt_div ha0).2 (by rw [ha]; linarith)
  set d : ℝ := fderiv ℝ h 0 (0, 1) - c * fderiv ℝ k 0 (0, 1) with hd
  have hd0 : d ≠ 0 := by
    intro hd0
    have hlin (i : Fin 3) (s t : ℝ) : L i (s, t) = s * L i (1, 0) + t * L i (0, 1) := by
      rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
      simp
    let s : ℝ := -(L 1 (0, 1) - L 0 (0, 1)) / a
    have hsa : s * a = -(L 1 (0, 1) - L 0 (0, 1)) := div_mul_cancel₀ _ ha0.ne'
    have hv := general ![L 0 (s, 1), s, 1] fun i => by
      have e1 : fderiv ℝ k 0 (0, 1) = L 1 (0, 1) - L 0 (0, 1) := by rw [dk]; rfl
      have e2 : fderiv ℝ h 0 (0, 1) = L 2 (0, 1) - L 0 (0, 1) := by rw [dh]; rfl
      rw [e1, e2, hd0] at hd
      fin_cases i
      · rfl
      · show L 0 (s, 1) = L 1 (s, 1)
        rw [hlin 0, hlin 1]
        linear_combination -hsa + s * ha
      · show L 0 (s, 1) = L 2 (s, 1)
        rw [hlin 0, hlin 2]
        linear_combination s * hca - c * hsa + hd
    have := congrFun hv 2
    simp at this
  obtain ⟨B, P, hBP, hB0⟩ := exists_time_eq_combination hk hh k0 h0 (a := a) (c := c) (d := d)
    (by rw [dk]; rfl) ha0.ne' (by rw [dh, hca]; rfl) (by linarith) hc1.ne' rfl hd0
  obtain ⟨ε, hε⟩ : ∃ ε : ℤˣ, ((ε : ℤ) : ℝ) = SignType.sign d := by
    rcases lt_or_gt_of_ne hd0 with hlt | hgt
    · exact ⟨-1, by simp [sign_neg hlt]⟩
    · exact ⟨1, by simp [sign_pos hgt]⟩
  -- the coordinates
  let z : (Fin 3 → ℝ) → ℝ × ℝ := fun y => (y 1 - p 1, y 2 - p 2)
  let x : (Fin 3 → ℝ) → ℝ := fun y => y 0 - G 0 (y 1, y 2)
  have hz : ContDiff ℝ ∞ z := ((contDiff_apply ℝ ℝ 1).sub contDiff_const).prodMk
    ((contDiff_apply ℝ ℝ 2).sub contDiff_const)
  have hx : ContDiff ℝ ∞ x := (contDiff_apply ℝ ℝ 0).sub
    ((hG 0).comp ((contDiff_apply ℝ ℝ 1).prodMk (contDiff_apply ℝ ℝ 2)))
  have zp : z p = 0 := by simp [z]
  have xp : x p = 0 := by simp [x, hGp]
  have hzt : Tendsto z (𝓝 p) (𝓝 0) := by
    have := hz.continuous.tendsto p
    rwa [zp] at this
  have hxt : Tendsto x (𝓝 p) (𝓝 0) := by
    have := hx.continuous.tendsto p
    rwa [xp] at this
  let ψ : (Fin 3 → ℝ) → Fin 3 → ℝ := fun y =>
    ![x y * (B (z y) + (x y - k (z y)) * P (z y)), k (z y) * B (z y), y 2 - p 2]
  have hψs : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ ψ y := by
    filter_upwards [hzt.eventually hBP] with y hy
    have hB : ContDiffAt ℝ ∞ (fun y => B (z y)) y := hy.1.comp y hz.contDiffAt
    have hP : ContDiffAt ℝ ∞ (fun y => P (z y)) y := hy.2.1.comp y hz.contDiffAt
    have hkz : ContDiffAt ℝ ∞ (fun y => k (z y)) y := (hk.comp hz).contDiffAt
    refine contDiffAt_pi.2 fun i => ?_
    fin_cases i
    · exact hx.contDiffAt.mul (hB.add ((hx.contDiffAt.sub hkz).mul hP))
    · exact hkz.mul hB
    · exact ((contDiff_apply ℝ ℝ 2).sub contDiff_const).contDiffAt
  have hψd : DifferentiableAt ℝ ψ p := hψs.self_of_nhds.differentiableAt (by simp)
  have hψp : ψ p = 0 := by
    ext i
    fin_cases i
    · show x p * _ = 0
      rw [xp, zero_mul]
    · show k (z p) * _ = 0
      rw [zp, k0, zero_mul]
    · show p 2 - p 2 = 0
      exact sub_self _
  have hB' : ContinuousAt B 0 := hBP.self_of_nhds.1.continuousAt
  have hP' : ContinuousAt P 0 := hBP.self_of_nhds.2.1.continuousAt
  have hpos : ∀ i : Fin 3, 0 < fderiv ℝ ψ p (Pi.single i 1) i := by
    intro i
    fin_cases i
    · have e : (fun s : ℝ => ψ (p + s • Pi.single 0 1) 0) = fun s => s * (B 0 + s * P 0) := by
        funext s
        have ez : z (p + s • Pi.single 0 1) = 0 := by simp [z]
        have ex : x (p + s • Pi.single 0 1) = s := by simp [x, hGp]
        show x _ * (B (z _) + (x _ - k (z _)) * P (z _)) = _
        rw [ez, ex, k0, sub_zero]
      have hd : HasDerivAt (fun s : ℝ => s * (B 0 + s * P 0)) (B 0) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).fun_mul
          (((hasDerivAt_id (0 : ℝ)).mul_const (P 0)).const_add (B 0))
      rw [← e] at hd
      exact hB0.trans_eq (fderiv_apply_eq hψd hd).symm
    · have e : (fun s : ℝ => ψ (p + s • Pi.single 1 1) 1) = fun s => k (s, 0) * B (s, 0) := by
        funext s
        have ez : z (p + s • Pi.single 1 1) = (s, 0) := by simp [z]
        show k (z _) * B (z _) = _
        rw [ez]
      have hl : HasDerivAt (fun s : ℝ => (s, (0 : ℝ))) (1, 0) 0 :=
        (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const _ _)
      have hk' : HasDerivAt (fun s : ℝ => k (s, 0)) a 0 := by
        have h1 : HasFDerivAt k (L 1 - L 0) ((0 : ℝ), (0 : ℝ)) := (hshd 1).sub (hshd 0)
        exact HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, (0 : ℝ))) (0 : ℝ) h1 hl
      have hB1 : DifferentiableAt ℝ B ((0 : ℝ), (0 : ℝ)) :=
        hBP.self_of_nhds.1.differentiableAt (by simp)
      have hB2 := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, (0 : ℝ))) (0 : ℝ)
        hB1.hasFDerivAt hl
      have hd : HasDerivAt (fun s : ℝ => k (s, 0) * B (s, 0)) (a * B (0, 0)) 0 := by
        have k00 : k ((0 : ℝ), (0 : ℝ)) = 0 := k0
        simpa [k00] using hk'.fun_mul hB2
      rw [← e] at hd
      exact (mul_pos ha0 hB0).trans_eq (fderiv_apply_eq hψd hd).symm
    · have e : (fun s : ℝ => ψ (p + s • Pi.single 2 1) 2) = fun s => s := by
        funext s
        show (p + s • Pi.single 2 1 : Fin 3 → ℝ) 2 - p 2 = s
        simp
      have hd := hasDerivAt_id' (0 : ℝ)
      rw [← e] at hd
      exact one_pos.trans_eq (fderiv_apply_eq hψd hd).symm
  have hchart : IsFlagChartAt ψ p := by
    refine isFlagChartAt_of_pos hψs (fun y y' e => ?_) (fun y y' e e' => ?_) hpos
    · show y 2 - p 2 = y' 2 - p 2
      rw [e]
    · show k (z y) * B (z y) = k (z y') * B (z y')
      have : z y = z y' := by simp [z, e, e']
      rw [this]
  refine ⟨c, ε, ψ, hc1, hca, hchart, hψp, ?_⟩
  -- near the point the three factors are positive
  have tB : Tendsto (fun y => B (z y)) (𝓝 p) (𝓝 (B 0)) := hB'.tendsto.comp hzt
  have tP : Tendsto (fun y => P (z y)) (𝓝 p) (𝓝 (P 0)) := hP'.tendsto.comp hzt
  have tk : Tendsto (fun y => k (z y)) (𝓝 p) (𝓝 0) := by
    have := (hk.continuous.tendsto 0).comp hzt
    rwa [k0] at this
  have th : Tendsto (fun y => h (z y)) (𝓝 p) (𝓝 0) := by
    have := (hh.continuous.tendsto 0).comp hzt
    rwa [h0] at this
  have f0 : ∀ᶠ y in 𝓝 p, 0 < B (z y) + (x y - k (z y)) * P (z y) := by
    refine (tB.add ((hxt.sub tk).mul tP)).eventually (lt_mem_nhds ?_)
    simpa using hB0
  have f1 : ∀ᶠ y in 𝓝 p, 0 < B (z y) + x y * P (z y) := by
    refine (tB.add (hxt.mul tP)).eventually (lt_mem_nhds ?_)
    simpa using hB0
  have f2 : ∀ᶠ y in 𝓝 p, 0 < B (z y) + (x y + h (z y) - k (z y)) * P (z y) := by
    refine (tB.add (((hxt.add th).sub tk).mul tP)).eventually (lt_mem_nhds ?_)
    simpa using hB0
  have tq : Tendsto (fun y : Fin 3 → ℝ => (y 1, y 2)) (𝓝 p) (𝓝 (p 1, p 2)) :=
    ((continuous_apply 1).prodMk (continuous_apply 2)).tendsto p
  filter_upwards [f0, f1, f2, hzt.eventually hBP, tq.eventually (hGe 0), tq.eventually (hGe 1),
    tq.eventually (hGe 2)] with y f0 f1 f2 hy e0 e1 e2
  have ek : k (z y) = G 1 (y 1, y 2) - G 0 (y 1, y 2) := by simp [k, z]
  have eh : h (z y) = G 2 (y 1, y 2) - G 0 (y 1, y 2) := by simp [h, z]
  have ey0 : ψ y 0 = x y * (B (z y) + (x y - k (z y)) * P (z y)) := rfl
  have ey1 : ψ y 1 = k (z y) * B (z y) := rfl
  have ey2 : ψ y 2 = (z y).2 := rfl
  rw [← e0, ← e1, ← e2]
  refine ⟨?_, ?_, ?_⟩
  · rw [ey0, mul_eq_zero, or_iff_left f0.ne', ← sub_eq_zero]
  · have e : ψ y 0 - ψ y 1 = (x y - k (z y)) * (B (z y) + x y * P (z y)) := by
      rw [ey0, ey1]
      ring
    rw [← sub_eq_zero (a := ψ y 0), e, mul_eq_zero, or_iff_left f1.ne', ek, ← sub_eq_zero]
    simp [x]
  · have e : ψ y 0 - (c * ψ y 1 + ((ε : ℤ) : ℝ) * ψ y 2) =
        (x y - h (z y)) * (B (z y) + (x y + h (z y) - k (z y)) * P (z y)) := by
      rw [ey0, ey1, ey2, hε, hy.2.2]
      ring
    rw [← sub_eq_zero (a := ψ y 0), e, mul_eq_zero, or_iff_left f2.ne', eh, ← sub_eq_zero]
    simp [x]

end ComplementaryLemmas.FoldGraphic
