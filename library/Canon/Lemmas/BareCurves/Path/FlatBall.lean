/-
A definite area near a point where the almost complex structure is flat.
-/
import Canon.Lemmas.BareCurves.Path.PhaseSlope

/-!
# A definite area where the structure is flat

In coordinates in which the almost complex structure turns the base of the cotangent bundle of
three-space into its fibres, with the slope `κ |y|`, a curve through a point with the covector `y`
has an area of at least `c |y| / κ`.

## Main result

* `BareCurves.exists_forall_mul_norm_le_area`
-/

open KnotContact Manifold Set SkeinCount
open FurtherProofs.OoguriVafa (partialDeriv)
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- The symplectic form is bounded by the scaled lengths. -/
theorem phaseForm_le {t : ℝ} (ht : t ≠ 0) (v w : Phase) :
    phaseForm ![v, w] ≤ ‖phaseScale t w‖ ^ 2 + ‖phaseScale t v‖ ^ 2 := by
  have h : phaseForm ![phaseScale t v, phaseScale t w] = phaseForm ![v, w] := by
    rw [phaseForm_apply, phaseForm_apply, liouvillePairing, liouvillePairing]
    simp only [phaseScale, ContinuousLinearMap.prod_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', inner_smul_left, inner_smul_right,
      conj_trivial]
    field_simp
  rw [← h, phaseForm_apply, liouvillePairing]
  generalize phaseScale t v = a
  generalize phaseScale t w = b
  have h1 := (real_inner_le_norm a.2 b.1).trans
    (mul_le_mul (norm_snd_le a) (norm_fst_le b) (norm_nonneg _) (norm_nonneg _))
  have h2 := (neg_le_abs _).trans ((abs_real_inner_le_norm b.2 a.1).trans
    (mul_le_mul (norm_snd_le b) (norm_fst_le a) (norm_nonneg _) (norm_nonneg _)))
  linarith [two_mul_le_add_sq ‖a‖ ‖b‖]

/-- **A structure near one that is flat** in the coordinates `D`, on a line. -/
theorem sq_norm_phaseScale_add_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : E [⋀^Fin 2]→L[ℝ] ℝ} {A A' : E →L[ℝ] E} {D : E →L[ℝ] Phase} {f t : ℝ} (hf : 0 < f)
    (ht : 0 < t) (h1 : t ^ 2 ≤ 2 * f) (h2 : f ≤ 2 * t ^ 2) (hA : ∀ v, A (A v) = -v)
    (hα : ∀ v, 0 ≤ α ![v, A v]) (hD : ∀ v, D (A v) = slopeStructure f (D v))
    (h : ∀ v v', |α ![v, v'] - phaseForm ![D v, D v']| ≤
      1 / 10 * √(α ![v, A v]) * √(α ![v', A v'])) {v : E}
    (hA' : α ![(A' - A) v, A ((A' - A) v)] ≤ (1 / 10) ^ 2 * α ![v, A v]) :
    ‖phaseScale t (D (A' v))‖ ^ 2 + ‖phaseScale t (D v)‖ ^ 2 ≤ 22 * phaseForm ![D v, D (A' v)] ∧
      phaseForm ![D v, D (A' v)] ≤ 22 * α ![v, A' v] := by
  let β : E [⋀^Fin 2]→L[ℝ] ℝ := phaseForm.compContinuousLinearMap D
  have hβ (v w : E) : β ![v, w] = phaseForm ![D v, D w] :=
    congrArg phaseForm (funext fun i => by fin_cases i <;> rfl)
  have hβA (v : E) : β ![v, A v] = phaseForm ![D v, slopeStructure f (D v)] := by rw [hβ, hD]
  have hβ0 (v : E) : 0 ≤ β ![v, A v] := by
    rw [hβA, phaseForm_apply_slopeStructure]
    positivity
  have hβ1 (v w : E) : |β ![v, w]| ≤ 1 * √(β ![v, A v]) * √(β ![w, A w]) := by
    rw [one_mul]
    exact abs_apply_two_le_of_invariant hA (fun v w => by
      rw [hβ, hβ, hD, hD, phaseForm_slopeStructure hf.ne']) hβ0 v w
  have hS (v : E) : ‖((phaseScale t).comp D) v‖ ^ 2 ≤ 2 * β ![v, A v] :=
    (sq_norm_phaseScale_apply_le hf ht h1 h2 (D v)).trans_eq (by rw [hβA])
  -- the two forms on complex lines
  have h3 (v : E) : |α ![v, A v] - β ![v, A v]| ≤ 1 / 10 * α ![v, A v] := by
    have h4 : α ![A v, A (A v)] = α ![v, A v] := by
      rw [hA, apply_two_neg, apply_two_swap, neg_neg]
    have h5 := h v (A v)
    rwa [h4, mul_assoc, Real.mul_self_sqrt (hα v), ← hβ] at h5
  obtain ⟨h4, h5⟩ := sq_norm_add_sq_norm_le (f := β) (D := (phaseScale t).comp D) (A' := A')
    (M := 1) (N := 2) (ε := 1 / 5) hA hβ1 hS (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hβ0 (v := v) (by
      have h6 := abs_le.1 (h3 ((A' - A) v))
      have h7 := abs_le.1 (h3 v)
      linarith [hα v])
  obtain ⟨-, h6⟩ := sq_norm_add_sq_norm_le (f := α) (D := (phaseScale t).comp D) (A' := A')
    (M := 6 / 5) (N := 11 / 5) (ε := 1 / 10) hA (fun v w => by
      have h7 : √(β ![v, A v]) * √(β ![w, A w]) ≤ 11 / 10 * √(α ![v, A v]) * √(α ![w, A w]) := by
        have h8 (v : E) : β ![v, A v] ≤ 11 / 10 * α ![v, A v] := by linarith [abs_le.1 (h3 v)]
        calc _ ≤ √(11 / 10 * α ![v, A v]) * √(11 / 10 * α ![w, A w]) := by
              gcongr
              · exact h8 v
              · exact h8 w
          _ = √(11 / 10) * √(11 / 10) * √(α ![v, A v]) * √(α ![w, A w]) := by
              rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num)]
              ring
          _ = _ := by rw [Real.mul_self_sqrt (by norm_num)]
      have h9 := abs_sub_abs_le_abs_sub (α ![v, w]) (β ![v, w])
      have h10 := h v w
      have h11 := hβ1 v w
      rw [← hβ] at h10
      linarith)
    (fun v => (hS v).trans (by linarith [(abs_le.1 (h3 v)).1])) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hα hA'
  rw [hβ] at h4 h5
  exact ⟨h5.trans (by linarith), (phaseForm_le ht.ne' _ _).trans (h6.trans_eq (by norm_num))⟩

/-! ### The area of a curve -/

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (X : Type) [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

variable {E X} in
/-- The density of the area of a holomorphic curve. -/
theorem areaDensity_eq_of_isHolomorphic (σ : SymplecticForm 𝓘(ℝ, E) X) {L : Set X} {u : BareMap L}
    {J' : u.carrier → EndoField E X} (hu : u.IsHolomorphic J') (q : u.carrier) :
    areaDensity σ u q = σ.toFun (u.toFun q) ![mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun q
      (EuclideanSpace.single 1 (1 : ℝ)), J' q (u.toFun q) (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun q
        (EuclideanSpace.single 1 (1 : ℝ)))] := by
  rw [← hu.2 q]
  exact congrArg (σ.toFun (u.toFun q)) (funext fun i => by fin_cases i <;> rfl)

/-- **A definite area where the structure is flat**, with the slope `κ |y|`: the area of a curve
through a point with the covector `y` is at least `c |y| / κ`. -/
theorem exists_forall_mul_norm_le_area : ∃ c > 0, ∀ (σ : SymplecticForm 𝓘(ℝ, E) X)
    (J : EndoField E X) (L : Set X) (u : BareMap L) (J' : u.carrier → EndoField E X) (O : Set X)
    (ψ : X → Phase) (κ : ℝ) (p : u.carrier), 0 < κ → IsOpen O → u.toFun p ∈ O →
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Phase) ∞ ψ O → InjOn ψ O → (ψ (u.toFun p)).2 ≠ 0 →
    IsClosed {x | x ∈ O ∧ ‖(ψ x).1 - (ψ (u.toFun p)).1‖ ≤ 1 / (4 * κ) ∧
      ‖(ψ x).2 - (ψ (u.toFun p)).2‖ ≤ ‖(ψ (u.toFun p)).2‖ / 4} →
    (∀ x ∈ O, ‖(ψ x).1 - (ψ (u.toFun p)).1‖ < 1 / (2 * κ) ∧
      ‖(ψ x).2 - (ψ (u.toFun p)).2‖ < ‖(ψ (u.toFun p)).2‖ / 2) → Disjoint O L →
    u.IsHolomorphic J' → (∀ q, 0 ≤ areaDensity σ u q) →
    (∀ x ∈ O, (∀ v, J x (J x v) = -v) ∧ (∀ v, 0 ≤ σ.toFun x ![v, J x v]) ∧
      (∀ v, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Phase) ψ x (J x v) : Phase) =
        slopeStructure (κ * ‖(ψ x).2‖) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Phase) ψ x v)) ∧
      ∀ v v', |σ.toFun x ![v, v'] - phaseForm ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Phase) ψ x v,
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Phase) ψ x v']| ≤
        1 / 10 * √(σ.toFun x ![v, J x v]) * √(σ.toFun x ![v', J x v'])) →
    (∀ q, u.toFun q ∈ O → IsWithin σ J (1 / 10) (u.toFun q) (J' q (u.toFun q)) (J (u.toFun q))) →
    c * ‖(ψ (u.toFun p)).2‖ ≤ κ * area u σ := by
  obtain ⟨c, hc, hcE⟩ := exists_forall_mul_sq_le_phase E X (C := 22) (by norm_num)
  refine ⟨c / 16, by positivity, fun σ J L u J' O ψ κ p hκ hO hp hψ hi hp0 hcl hO2 hOL hu hd hJ
    hJ' => ?_⟩
  obtain ⟨y, hy⟩ : ∃ y, y = ‖(ψ (u.toFun p)).2‖ := ⟨_, rfl⟩
  have hy0 : 0 < y := hy ▸ norm_pos_iff.2 hp0
  rw [← hy] at hcl hO2 ⊢
  obtain ⟨t, ht, ht2⟩ : ∃ t > 0, t ^ 2 = κ * y :=
    ⟨√(κ * y), Real.sqrt_pos.2 (by positivity), Real.sq_sqrt (by positivity)⟩
  obtain ⟨r, hr⟩ : ∃ r, r = t / (4 * κ) := ⟨_, rfl⟩
  have hr0 : 0 < r := hr ▸ by positivity
  have hr' : r = t⁻¹ * (y / 4) := by
    rw [hr, div_eq_iff (by positivity)]
    field_simp
    linarith
  have hS (v : Phase) : ‖phaseScale t v‖ = max (t * ‖v.1‖) (t⁻¹ * ‖v.2‖) := by
    have h2 := norm_smul t v.1
    have h3 := norm_smul t⁻¹ v.2
    rw [Real.norm_of_nonneg ht.le] at h2
    rw [Real.norm_of_nonneg (inv_nonneg.2 ht.le)] at h3
    exact congrArg₂ max h2 h3
  have h1 := hcE σ L u O ψ 0 t r p ht hr0 hO hp hψ hi (fun x hx => ?_) ?_ hu.1 hd
    (fun q hq v w hv hw => ?_) contDiff_const (fun q _ v w => ?_)
    fun x hx hxL => absurd hxL (disjoint_left.1 hOL hx)
  · rw [hr, div_pow, ht2] at h1
    rw [← div_le_iff₀' hκ]
    refine Eq.trans_le ?_ h1
    field_simp
    ring
  · rw [hS]
    refine max_lt ((mul_lt_mul_of_pos_left (hO2 x hx).1 ht).trans_eq ?_)
      ((mul_lt_mul_of_pos_left (hO2 x hx).2 (inv_pos.2 ht)).trans_eq ?_)
    · rw [hr]
      field_simp
      ring
    · rw [hr']
      ring
  · convert hcl using 3 with x
    refine and_congr_right fun _ => ?_
    rw [hS, max_le_iff]
    refine and_congr ?_ ?_
    · rw [hr, div_eq_mul_one_div, mul_le_mul_iff_right₀ ht]
      rfl
    · rw [hr', mul_le_mul_iff_right₀ (inv_pos.2 ht)]
      rfl
  · obtain ⟨hA, hσ, hD, hσ'⟩ := hJ _ hq
    have hψq : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Phase) ψ (u.toFun q) :=
      (hψ.contMDiffAt (hO.mem_nhds hq)).mdifferentiableAt (by simp)
    have h2 (j : Fin 2) : partialDeriv (ψ ∘ u.toFun) j q =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Phase) ψ (u.toFun q)
          (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun q (EuclideanSpace.single j (1 : ℝ))) :=
      DFunLike.congr_fun (hψq.hasMFDerivAt.comp q
        ((hu.1 q).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv _
    have h3 := (hO2 _ hq).2
    have h4 := norm_sub_norm_le (ψ (u.toFun p)).2 (ψ (u.toFun q)).2
    have h5 := norm_sub_norm_le (ψ (u.toFun q)).2 (ψ (u.toFun p)).2
    rw [norm_sub_rev, ← hy] at h4
    rw [← hy] at h5
    rw [hv, hw, areaDensity_eq_of_isHolomorphic σ hu, h2, h2, hu.2 q]
    exact sq_norm_phaseScale_add_le (E := E) (α := σ.toFun (u.toFun q)) (A := J (u.toFun q))
      (A' := J' q (u.toFun q)) (D := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Phase) ψ (u.toFun q))
      (f := κ * ‖(ψ (u.toFun q)).2‖) (mul_pos hκ (by linarith)) ht (by rw [ht2]; nlinarith)
      (by rw [ht2]; nlinarith) hA hσ hD hσ' (hJ' q hq
        (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun q (EuclideanSpace.single 1 (1 : ℝ))))
  · have h2 : fderiv ℝ (fderiv ℝ (0 : Phase → ℝ)) q = 0 := by simp
    rw [h2]
    simp only [zero_apply, abs_zero]
    positivity

end BareCurves
