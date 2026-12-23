import Canon.CobordismLow.DimensionTwo.Proofs.Framed.Normal
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.OpenClasses
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Critical

/-!
# Framed critical points in boxes along the second vector of the frame

In coordinates of a member in which the second vector of the frame is `∂_v` and the first one is
`α ∂_x + β ∂_v` with `α ≠ 0`, a critical point is framed exactly when the second and third
derivatives of the last time in these coordinates, with the values of the label on `∂_x` and
`∂_v`, are framed.  Being framed does not depend on the chart.

## Main results

* `CobordismLow.DimensionTwo.Framed.criticalData_congr`: independence of the chart.
* `CobordismLow.DimensionTwo.Framed.CriticalData.isFramed_shear_iff`: changes of the first vector.
* `CobordismLow.DimensionTwo.Framed.isFramed_criticalData_box`: framed points in a box.
-/

open Set Filter Canon.Bordism
open CobordismLow.Opens (value)
open scoped ContDiff Topology

noncomputable section

namespace CobordismLow.DimensionTwo.Framed

variable {m N : ℕ} {k : Fin 2 → ℕ} {b : SimplexCategory}
  {x : StructuredFamily (fieldStructure labelType) m k b} {c c' : ℝ × ℝ → Ambient 2}

/-- **Independence of the chart.** Two frame charts at a critical point agree on a condition which
reads the cubic term only on the kernel. -/
theorem criticalData_congr {Q : CriticalData → Prop} (hQ : IsKernelDetermined Q)
    (p : x.family.total)
    (hc : IsFrameChart (fibre x.family.total p.1.2) p.1.1 (value x p).1 c)
    (hc' : IsFrameChart (fibre x.family.total p.1.2) p.1.1 (value x p).1 c')
    (hcrit : fderiv ℝ (fun ξ ↦ (c ξ).2 1) 0 = 0) :
    Q (criticalData c (value x p).2) ↔ Q (criticalData c' (value x p).2) := by
  obtain ⟨X, c₀, -, hp, -, -, -, h⟩ := exists_frameCharts x p
  have hcrit' : fderiv ℝ (fun ξ ↦ (c' ξ).2 1) 0 = 0 :=
    (Slices.fderiv_lastTime_eq_zero_iff hc').2 ((Slices.fderiv_lastTime_eq_zero_iff hc).1 hcrit)
  have key : ∀ c₁, IsFrameChart (fibre x.family.total p.1.2) p.1.1 (value x p).1 c₁ →
      fderiv ℝ (fun ξ ↦ (c₁ ξ).2 1) 0 = 0 →
      (Q (criticalData (c₀ ⟨p, hp⟩) (value x p).2) ↔ Q (criticalData c₁ (value x p).2)) :=
    fun c₁ h₁ h₁' ↦ ⟨(h ⟨p, hp⟩ c₁ h₁ h₁' hQ).2,
      not_imp_not.1 (h ⟨p, hp⟩ c₁ h₁ h₁' hQ.not).2⟩
  exact (key c hc hcrit).symm.trans (key c' hc' hcrit')

/-- **A change of the first vector.** Data in a frame `(α e₁ + β e₂, e₂)` are framed exactly
when those in the frame `(e₁, e₂)` are. -/
theorem CriticalData.isFramed_shear_iff {J J' : CriticalData} {α β : ℝ} (hα : α ≠ 0)
    (ha : J'.hessVV = J.hessVV) (hb : J'.hessXV = α * J.hessXV + β * J.hessVV)
    (hc : J'.hessXX = α ^ 2 * J.hessXX + 2 * α * β * J.hessXV + β ^ 2 * J.hessVV)
    (hg : J'.label.2 = J.label.2) (hh : J'.label.1 = α * J.label.1 + β * J.label.2)
    (hT : J'.cubic (0, 1) = J.cubic (0, 1))
    (hP : J'.cubic J'.normalVector = α ^ 3 * J.cubic J.normalVector) :
    J'.IsFramed ↔ J.IsFramed := by
  have h2 : 0 < α ^ 2 := by positivity
  have h4 : 0 < α ^ 4 := by positivity
  have hd : J'.det = α ^ 2 * J.det := by
    simp only [det, ha, hb, hc]
    ring
  have hL : J'.normalLabel = α * J.normalLabel := by
    simp only [normalLabel, ha, hb, hg, hh]
    ring
  have hLP : J'.normalLabel * J'.cubic J'.normalVector =
      α ^ 4 * (J.normalLabel * J.cubic J.normalVector) := by
    rw [hL, hP]
    ring
  have hx : J.det = 0 → J.hessVV = 0 → J'.hessXX = α ^ 2 * J.hessXX := fun hd₀ ha₀ ↦ by
    have hb₀ : J.hessXV = 0 := by simpa [det, ha₀] using hd₀
    simp [hc, ha₀, hb₀]
  have hbirth : J'.IsBirthZeroOne ↔ J.IsBirthZeroOne := by
    simp only [IsBirthZeroOne, hd, mul_eq_zero, h2.ne', false_or, ha, hLP,
      mul_pos_iff_of_pos_left h4, hg, hT]
    refine and_congr_right fun hd₀ ↦ or_congr Iff.rfl (and_congr_right fun ha₀ ↦ ?_)
    rw [hx hd₀ ha₀, mul_pos_iff_of_pos_left h2]
  simp only [IsFramed, hbirth, IsMinimum, IsSaddle, IsMaximum, IsBirthOneTwo, hLP,
    mul_pos_iff_of_pos_left h4]
  simp only [ha, hg, hd, hL, mul_pos_iff_of_pos_left h2, mul_neg_iff, h2, h2.not_gt, true_and,
    false_and, or_false, ne_eq, hα, mul_eq_zero, h2.ne', false_or]

/-- The data of the last time in a box at a point, with the values of a label on the two
coordinate vectors. -/
def boxData {P : Type*} (ψ : (ℝ × ℝ) × P → Coords N) (y : (ℝ × ℝ) × P) (lab : ℝ × ℝ) :
    CriticalData :=
  ofJet (fibreDeriv (fibreDeriv fun q ↦ (ψ q).2 1) y,
    fibreDeriv (fibreDeriv (fibreDeriv fun q ↦ (ψ q).2 1)) y, fibreDeriv (fun q ↦ (ψ q).2 0) y, lab)

/-- **Framed points in boxes.** In coordinates of a member in which the second vector of the frame
is `∂_v` and the first `α ∂_x + β ∂_v`, any frame chart at a critical point has the Hessian
`∂_v ∂_v` on the second vector, and is framed exactly when the data in the coordinates are, for
the label with the same covector. -/
theorem isFramed_criticalData_box {P : Type*} [TopologicalSpace P]
    {ψ : (ℝ × ℝ) × P → Coords N} {O : Set ((ℝ × ℝ) × P)} (hO : IsOpen O)
    (hψ : IsSmoothAlongFibres ψ O) {y : (ℝ × ℝ) × P} (hy : y ∈ O) (p : x.family.total)
    (hp : inclLinear 2 N (ψ y) = p.1.1)
    (hS : ∀ e, (e, y.2) ∈ O → inclLinear 2 N (ψ (e, y.2)) ∈ fibre x.family.total p.1.2)
    {α β : ℝ} (hα : α ≠ 0)
    (hv₀ : inclLinear 2 N (fibreDeriv ψ y (α, β)) = (value x p).1 0)
    (hv₁ : inclLinear 2 N (fibreDeriv ψ y (0, 1)) = (value x p).1 1)
    (hc : IsFrameChart (fibre x.family.total p.1.2) p.1.1 (value x p).1 c)
    (hcrit : fderiv ℝ (fun ξ ↦ (c ξ).2 1) 0 = 0) :
    let J := boxData ψ y (((value x p).2.1 - β * (value x p).2.2) / α, (value x p).2.2)
    (criticalData c (value x p).2).hessVV = J.hessVV ∧
      ((criticalData c (value x p).2).IsFramed ↔ J.IsFramed) := by
  intro J
  let u : Fin 2 → ℝ × ℝ := ![(α, β), (0, 1)]
  let c₀ := planeChart ψ y u
  have hc₀ : IsFrameChart (fibre x.family.total p.1.2) p.1.1 (value x p).1 c₀ :=
    hp ▸ isFrameChart_planeChart hψ hO hy hS (Fin.forall_fin_two.2 ⟨hv₀, hv₁⟩)
  have hcrit₀ : fderiv ℝ (fun ξ ↦ (c₀ ξ).2 1) 0 = 0 :=
    (Slices.fderiv_lastTime_eq_zero_iff hc₀).2 ((Slices.fderiv_lastTime_eq_zero_iff hc).1 hcrit)
  -- the last time in the box is critical at the point
  let G : ℝ × ℝ → ℝ := fun e ↦ (ψ (e, y.2)).2 1
  let A : ℝ × ℝ → ℝ × ℝ := fun ξ ↦ y.1 + frameMap u ξ
  have hA0 : A 0 = y.1 := by simp [A]
  have hG : ContDiffAt ℝ 3 G (A 0) := by
    rw [hA0]
    exact (contDiffAt_pi.1 (hψ.1 y hy).snd 1).of_le (WithTop.coe_le_coe.2 le_top)
  have hAd : ∀ ξ, HasFDerivAt A (frameMap u) ξ := fun ξ ↦
    (frameMap u).hasFDerivAt.const_add y.1
  have hAc : ContDiffAt ℝ 3 A 0 :=
    (contDiff_const.add (frameMap u).contDiff).contDiffAt
  have hsurj : Function.Surjective (frameMap u) := fun w ↦
    ⟨(w.1 / α, w.2 - w.1 / α * β), by
      simp [frameMap_apply, u, div_mul_cancel₀ _ hα]⟩
  have hG0 : fderiv ℝ G (A 0) = 0 := ContinuousLinearMap.ext fun w ↦ by
    obtain ⟨v, rfl⟩ := hsurj w
    have h := DFunLike.congr_fun (((hG.differentiableAt (by simp)).hasFDerivAt.comp 0
      (hAd 0)).fderiv.symm.trans hcrit₀) v
    exact h
  have hhess : ∀ v w, (criticalData c₀ (value x p).2).hessian v w =
      J.hessian (frameMap u v) (frameMap u w) := fun v w ↦ by
    rw [criticalData_eq_ofJet hc₀.contDiffAt_snd]
    change fderiv ℝ (fderiv ℝ (G ∘ A)) 0 v w = _
    rw [fderiv_fderiv_comp_of_fderiv_eq_zero hG hAc hG0, (hAd 0).fderiv, hA0]
    rfl
  have hline : ∀ v, (criticalData c₀ (value x p).2).cubic v = J.cubic (frameMap u v) := fun v ↦ by
    change iteratedDeriv 3 (G ∘ fun r : ℝ ↦ A (r • v)) 0 = _
    have hz : A ((0 : ℝ) • v) = y.1 := by rw [zero_smul, hA0]
    have hd : deriv (fun r : ℝ ↦ A (r • v)) = fun _ ↦ frameMap u v := funext fun r ↦
      ((hAd (r • v)).comp_hasDerivAt r
        (by simpa using (hasDerivAt_id r).smul_const v : HasDerivAt (fun r : ℝ ↦ r • v) v r)).deriv
    rw [iteratedDeriv_three_comp (t := G) (γ := fun r : ℝ ↦ A (r • v)) (by rwa [hz, ← hA0])
      (ContDiffAt.comp (g := A) 0 (by rwa [zero_smul]) (contDiffAt_id.smul contDiffAt_const)),
      hz, hd]
    simp
    rfl
  have he₁ : frameMap u ((0 : ℝ), 1) = ((0 : ℝ), 1) := by simp [frameMap_apply, u]
  have he₀ : frameMap u ((1 : ℝ), 0) = (α, β) := by simp [frameMap_apply, u]
  have hJ : ∀ v w : ℝ × ℝ, J.hessian v w = v.1 * w.1 * J.hessXX +
      (v.1 * w.2 + v.2 * w.1) * J.hessXV + v.2 * w.2 * J.hessVV := fun v w ↦ by
    have hsymm := (((hA0 ▸ hG : ContDiffAt ℝ 3 G y.1).of_le (m := 2)
      (by norm_num)).isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)
    obtain ⟨v₁, v₂⟩ := v
    obtain ⟨w₁, w₂⟩ := w
    change fderiv ℝ (fderiv ℝ G) y.1 (v₁, v₂) (w₁, w₂) =
      v₁ * w₁ * fderiv ℝ (fderiv ℝ G) y.1 (1, 0) (1, 0) +
        (v₁ * w₂ + v₂ * w₁) * fderiv ℝ (fderiv ℝ G) y.1 (1, 0) (0, 1) +
          v₂ * w₂ * fderiv ℝ (fderiv ℝ G) y.1 (0, 1) (0, 1)
    rw [show (v₁, v₂) = v₁ • ((1 : ℝ), (0 : ℝ)) + v₂ • ((0 : ℝ), (1 : ℝ)) by simp,
      show (w₁, w₂) = w₁ • ((1 : ℝ), (0 : ℝ)) + w₂ • ((0 : ℝ), (1 : ℝ)) by simp]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hsymm]
    ring
  have hcube : ∀ (r : ℝ) (v : ℝ × ℝ), J.cubic (r • v) = r ^ 3 * J.cubic v := fun r v ↦ by
    simp only [J, boxData, ofJet, map_smul, smul_apply, smul_eq_mul]
    ring
  have hvv : (criticalData c₀ (value x p).2).hessVV = J.hessVV := by
    rw [CriticalData.hessVV, hhess, he₁]
    rfl
  have hxv : (criticalData c₀ (value x p).2).hessXV = α * J.hessXV + β * J.hessVV := by
    rw [CriticalData.hessXV, hhess, he₁, he₀, hJ]
    ring
  refine ⟨Iff.mp (criticalData_congr (Q := fun K ↦ K.hessVV = J.hessVV)
    (fun z z' _ h₁ _ _ h ↦ by
      simpa [ofJet, CriticalData.hessVV, h₁] using h) p hc₀ hc hcrit₀) hvv,
    (criticalData_congr isOpenCondition_isFramed.isKernelDetermined p hc₀ hc hcrit₀).symm.trans
      (CriticalData.isFramed_shear_iff hα hvv hxv ?_ rfl ?_ ?_ ?_)⟩
  · rw [CriticalData.hessXX, hhess, he₀, hJ]
    ring
  · change (value x p).2.1 =
      α * (((value x p).2.1 - β * (value x p).2.2) / α) + β * (value x p).2.2
    rw [mul_div_cancel₀ _ hα]
    ring
  · rw [hline, he₁]
  · have hn : frameMap u (criticalData c₀ (value x p).2).normalVector = α • J.normalVector := by
      simp only [CriticalData.normalVector, hvv, hxv, frameMap_apply, u]
      ext <;> simp <;> ring
    rw [hline, hn, hcube]

end CobordismLow.DimensionTwo.Framed
