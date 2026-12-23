/-
The count of the curves in the standard tube is diagonal.
-/
import Canon.Lemmas.BareCurves.Tube.ModelDiagrams
import Canon.Lemmas.BareCurves.Tube.ModelSum
import Canon.Lemmas.BareCurves.Tube.SmallCount

/-!
# The count of the tube is diagonal

A path of almost complex structures of the model around the standard tube moves a simple curve from
the fibre that sees the first diagram to the fibre that sees the second one.  The value of a
function of the curves that sees both does not change along the path.  So the coefficients of the
count for two different diagrams vanish.

## Main result

* `BareCurves.IsTubeCount.apply_eq_zero`: the coefficients of the count for pairs of different
  diagrams vanish.
-/

open AlgebraicTopology Filter Manifold Set SkeinCount Topology
open Homfly hiding thickening
open scoped ContDiff LaurentSeries PowerSeries

noncomputable section

namespace BareCurves

variable {closes : C(Circle, OrientedFrameBundle (thickeningOrientation tubeRegion)) → Prop}
  {Ψ : YoungDiagram → YoungDiagram → ℚ⸨X⸩}

/-- **A relation for the count**, from a path of almost complex structures of the model. -/
private theorem IsTubeCount.exists_mul_eq (hΨ : IsTubeCount closes Ψ) (hcl : IsSpinTest closes)
    {k : ℕ} (hk : 1 ≤ k) : ∃ (e : YoungDiagram → ℚ⸨X⸩) (a b d : ℚ⸨X⸩), Function.Injective e ∧
      a ≠ 0 ∧ ∀ μ ν : YoungDiagram, μ.card ≤ k → ν.card = μ.card →
        a * e μ * Ψ μ ν = (b * e ν + d) * Ψ μ ν := by
  obtain ⟨e, c, he, hc, hT⟩ := exists_isCurveValue_diagrams hk
  obtain ⟨closes', hcl', hp⟩ := exists_isOpenPart_model hcl
  obtain ⟨σ, hσ⟩ := exists_isProductForm (U := modelSpace) (fun z hz => hz)
    (c := (2 * Real.pi * Real.log 2)⁻¹) (c' := √2 / (4 * Real.pi)) (by positivity) (by positivity)
  obtain ⟨h0, x, hx, y, hy, h1⟩ := modelPoints_eq
  -- the simple curves
  have hx0 : range (fun _ : Fin 1 => (1 : ℝ)) = modelPoints 0 := by simp [h0]
  have hx1 : range ![2, x, y] = modelPoints 1 := by
    rw [h1, Matrix.range_cons, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty,
      union_empty]
    rfl
  have hinj : Function.Injective ![2, x, y] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith [hx.1, hx.2, hy.1, hy.2]
  choose v δ hv using fun q : Fin 1 =>
    exists_modelCurve_piece (.inl rfl) (hx0.le ⟨q, rfl⟩) hσ hcl'
  choose w ε hw using fun q : Fin 3 =>
    exists_modelCurve_piece (.inr rfl) (hx1.le ⟨q, rfl⟩) hσ hcl'
  refine ⟨e, (δ 0 : ℤ) * c 0 (v 0), (ε 0 : ℤ) * c 1 (w 0), (ε 1 : ℤ) * c 1 (w 1) +
    (ε 2 : ℤ) * c 1 (w 2), he, mul_ne_zero ?_ (hc _ _), fun μ ν hμ hν => ?_⟩
  · obtain h2 | h2 := Int.units_eq_one_or (δ 0) <;> simp [h2]
  obtain ⟨T, N, hT1, hT2, hT3⟩ := hT μ ν hμ hν
  have h2 {t : ℝ} (ht : t = 0 ∨ t = 1) {m : ℕ} {x : Fin m → ℝ} (hx : Function.Injective x)
      (hx' : range x = modelPoints t) {v : Fin m → BareMap (range modelBrane)} {δ : Fin m → ℤˣ}
      (hv : ∀ q, (v q).IsHolomorphic (fun _ => modelStructure t) ∧ IsClean (Fin 3 → ℂ) (v q) ∧
        HasSignFor (modelStructure t) modelBrane closes' (v q).toFun (δ q) ∧
        range (v q).toFun = modelPiece (x q) (modelSlope t (x q)) ∧
        v q ∈ BareMap.reduced (range modelBrane) ∧ area (v q) σ = √2 ∧
        ∀ w : BareMap (range modelBrane), w.IsHolomorphic (fun _ => modelStructure t) →
          (∀ p, w.toFun p ∈ modelPiece (x q) (modelSlope t (x q))) → area w σ = √2 →
            w.IsIsomorphic (v q)) (j : ℤ) :
      ∀ᶠ n in atBot, ∀ y, IsValueIn closes' σ (modelStructure t) modelBrane modelBox (μ.card + √2) n
        (fun u => (T (t, u)).coeff j) y → y = ((∑ q, ((δ q : ℤ) : ℚ⸨X⸩) *
          (c t (v q) * if x q = 1 then e μ else if x q = 2 then e ν else 1)) * Ψ μ ν).coeff j := by
    obtain ⟨σ', ψ, hσ', h'⟩ := hp t _ _ σ hσ
    exact IsTubeCount.eventually_eq_sum ht hx hx' hσ hcl' (fun q => ⟨(hv q).1, (hv q).2.1,
      (hv q).2.2.1, (hv q).2.2.2.1, (hv q).2.2.2.2.2⟩) hcl hΨ hσ' h' hν (f := fun u => T (t, u))
      (hT1 (fun _ => t) contDiff_const) (fun u => hT2 (t, u)) (fun q u β β' hu hu' hβ χ hχ =>
        hT3 ht (hx'.le ⟨q, rfl⟩) (hv q).1 (hv q).2.1 (hv q).2.2.2.1 (hv q).2.2.2.2.1 h' hu hu' hβ χ
          hχ) j
  have h3 := isAdmissiblePath_model hσ hcl' (τ := fun t => t) contDiff_id
  let z₀ : modelSpace := ⟨![1, 0, 0], by simp [modelSpace]⟩
  have hbox : modelBox.Nonempty := ⟨z₀, ⟨by norm_num [z₀], by norm_num [z₀]⟩, by simp [z₀],
    by simp [z₀]⟩
  obtain ⟨m₀, -⟩ := mem_range_modelBrane (z := z₀).2 (.inl (by simp [z₀]))
  have : Nonempty (thickening modelRegion) := ⟨m₀⟩
  have : Nonempty modelSpace := ⟨z₀⟩
  ext j
  obtain ⟨n, hn0, hn1, hn⟩ := ((h2 (.inl rfl) (Function.injective_of_subsingleton _) hx0 hv j).and
    ((h2 (.inr rfl) hinj hx1 hw j).and (eventually_le_atBot (N - j)))).exists
  obtain ⟨y₀, hy₀⟩ := exists_isValueIn (a := μ.card + √2) (n := n) h3
    (isSmoothRetract_of_isSmoothEmbedding (.of_opens modelSpace))
    (isSmoothRetract_of_isLagrangianEmbedding (.of_opens modelSpace) h3.isLagrangianEmbedding)
    isOpen_modelBox hbox isCompact_closure_modelBox
    (isCompact_closedBox (a := 1 / 4) (b := 8) (c := 5) (by norm_num))
    (fun z hz => ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2.1],
      by linarith [hz.2.2]⟩) (fun t _ u hu _ _ _ p => norm_le_of_isHolomorphic_model hu p)
    (T := fun q => (T q).coeff j) (fun τ hτ =>
      ((hT1 τ hτ).map (HahnSeries.coeff.addMonoidHom j)).isCurveValueIn _) fun q hq =>
        hT2 q j (by omega)
  have h4 := (hn0 y₀ (hy₀ 0 ⟨le_rfl, zero_le_one⟩)).symm.trans
    (hn1 y₀ (hy₀ 1 ⟨zero_le_one, le_rfl⟩))
  have h5 : x ≠ 1 ∧ x ≠ 2 ∧ y ≠ 1 ∧ y ≠ 2 := ⟨by linarith [hx.2], by linarith [hx.2],
    by linarith [hy.1], by linarith [hy.1]⟩
  simp only [Fin.sum_univ_three, Fin.sum_univ_one, Matrix.cons_val, h5, if_true, if_false,
    show (2 : ℝ) ≠ 1 by norm_num, mul_one] at h4
  rw [mul_assoc _ (c 0 _)]
  refine h4.trans (congrArg (fun z => HahnSeries.coeff z j) ?_)
  ring

/-- **The count of the tube is diagonal.** -/
theorem IsTubeCount.apply_eq_zero (hΨ : IsTubeCount closes Ψ) (hcl : IsSpinTest closes)
    {μ ν : YoungDiagram} (hc : μ.card = ν.card) (hne : μ ≠ ν) : Ψ μ ν = 0 := by
  obtain ⟨e, a, b, d, he, ha, h⟩ := hΨ.exists_mul_eq hcl (le_max_left 1 μ.card)
  obtain ⟨δ, hδ⟩ := hΨ.exists_apply_eq hcl
  let β : YoungDiagram := YoungDiagram.ofRowLens [1] (by decide)
  have hβ : β.card = 1 := by decide
  have h0 := h ⊥ ⊥ (by simp) rfl
  have h1 := h β β (hβ.trans_le (le_max_left _ _)) rfl
  rw [hΨ.apply_bot hcl, mul_one, mul_one] at h0
  rw [hδ β hβ] at h1
  have hδ0 : ((δ : ℤ) : ℚ⸨X⸩) ≠ 0 := by obtain h2 | h2 := Int.units_eq_one_or δ <;> simp [h2]
  replace h1 := mul_right_cancel₀ hδ0 h1
  have hβ' : e β ≠ e ⊥ := he.ne fun h2 => by simp [h2] at hβ
  have hab : a = b := mul_right_cancel₀ (sub_ne_zero.2 hβ') (by linear_combination h1 - h0)
  obtain rfl := hab
  have hd : d = 0 := by linear_combination -h0
  have h2 := h μ ν (le_max_right _ _) hc.symm
  by_contra h3
  refine hne (he (mul_left_cancel₀ ha (mul_right_cancel₀ h3 ?_)))
  rw [h2, hd, add_zero]

end BareCurves
