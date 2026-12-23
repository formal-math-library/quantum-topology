/-
The energy of the curves in the resolved conifold, where the almost complex structure is flat.
-/
import Canon.Lemmas.BareCurves.Path.FlatStructure

/-!
# The energy in the flat part

Let the symplectic form be the sum of the form of the cone and a small multiple of a bounded form.
Where the almost complex structure is flat, it is near the form of the cone and bounds the energy.

## Main results

* `BareCurves.IsCutArea.exists_forall_flat`: the bounds in the flat part.
* `BareCurves.IsRestriction.abs_area_sub_le`: the area of a tame map is near the integral of the
  form of the cone.
* `BareCurves.IsCutArea.exists_forall_abs_area_sub_le`: so are the areas of curves in the flat part.
-/

open ConifoldTransition KnotContact Manifold Set SkeinCount
open ConifoldTransition.ResolvedConifoldTest (coneForm)
open FurtherProofs.OoguriVafa
open StatementNotions.CurveArea (isSmoothForm_and_extDeriv_eq_zero)
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {e : X → Coord}
  {F : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
  {τ : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ} {κ h : ℝ}

/-- Where the structure is flat, the forms are near that of the cone, and they bound the energy. -/
theorem IsCutArea.exists_forall_flat (hτ : IsCutArea τ F)
    (he : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Coord) ∞ e) (hr : range e = resolvedConifold)
    (hκ : 0 < κ) (hh : 0 < h) (R : ℝ) : ∃ C ≥ 0, ∃ a₀ > (0 : ℝ), ∀ a ∈ Ioc 0 a₀,
    ∀ (σ : SymplecticForm 𝓘(ℝ, E) X) (J : EndoField E X),
      IsRestriction e σ (fun x => coneForm + a • τ x) →
      IsFlatOn e J κ {q | ‖q.1‖ ≤ R ∧ h ≤ ‖q.2‖} → ∀ q : Phase, ‖q.1‖ ≤ R → h ≤ ‖q.2‖ → ∀ x,
        e x = flatPoint q → (∀ v v', |σ.toFun x ![v, v'] -
          coneForm ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v']| ≤
            1 / 10 * √(σ.toFun x ![v, J x v]) * √(σ.toFun x ![v', J x v'])) ∧
        (∀ v v', |σ.toFun x ![v, v']| ≤
          2 * √(σ.toFun x ![v, J x v]) * √(σ.toFun x ![v', J x v'])) ∧
        (∀ v, ‖(show Coord from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v)‖ ^ 2 ≤
          C * σ.toFun x ![v, J x v]) ∧ ∀ v, J x (J x v) = -v := by
  obtain ⟨B, hB⟩ := hτ.exists_le
  obtain ⟨C, hC, hCq⟩ := exists_forall_sq_norm_fderiv_flatPoint_le hκ hh R
  refine ⟨2 * C, by positivity, (11 * (|B| * C + 1))⁻¹, by positivity,
    fun a ha σ J hσ hJ q hq hqh x hx => ?_⟩
  have h0 : q.2 ≠ 0 := norm_pos_iff.1 (hh.trans_le hqh)
  have hs : 0 < κ * ‖q.2‖ := mul_pos hκ (hh.trans_le hqh)
  have hT (v : TangentSpace 𝓘(ℝ, E) x) :
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v : Coord) ∈ resolvedConifoldTangent (e x) :=
    (range_mfderiv_eq he hr x).le (mem_range_self v)
  have hex (v : TangentSpace 𝓘(ℝ, E) x) :
      ∃ w, fderiv ℝ flatPoint q w = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v := by
    have h1 := hT v
    rw [hx] at h1
    exact (range_fderiv_flatPoint h0).ge h1
  choose W hW using hex
  have hWJ (v) : W (J x v) = slopeStructure (κ * ‖q.2‖) (W v) := injective_fderiv_flatPoint h0
    ((hW _).trans (hJ q ⟨hq, hqh⟩ x hx (W v) v (hW v).symm))
  let P (v : TangentSpace 𝓘(ℝ, E) x) : ℝ := phaseForm ![W v, W (J x v)]
  have hP0 (w : Phase) : 0 ≤ phaseForm ![w, slopeStructure (κ * ‖q.2‖) w] := by
    rw [phaseForm_apply_slopeStructure]
    positivity
  have hP (v) : phaseForm ![W v, slopeStructure (κ * ‖q.2‖) (W v)] = P v :=
    congrArg (fun w => phaseForm ![W v, w]) (hWJ v).symm
  have hPJ (v) : P (J x v) = P v := by
    rw [← hP, hWJ, phaseForm_slopeStructure hs.ne', hP]
  have h1 (v v') : |phaseForm ![W v, W v']| ≤ √(P v) * √(P v') := by
    rw [← hP, ← hP]
    exact abs_apply_two_le_of_invariant (slopeStructure_slopeStructure hs.ne')
      (phaseForm_slopeStructure hs.ne') hP0 _ _
  have hc (v v') : coneForm ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v,
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v'] = phaseForm ![W v, W v'] := by
    rw [← coneForm_flatPoint h0, hW, hW]
  have hn (v) : ‖(show Coord from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v)‖ ≤ √C * √(P v) := by
    rw [← Real.sqrt_mul hC, ← hP]
    refine (congrArg norm (hW v)).symm.trans_le (Real.le_sqrt_of_sq_le (hCq q hq hqh _))
  have h2 (v v') : |σ.toFun x ![v, v'] - phaseForm ![W v, W v']| ≤
      1 / 11 * √(P v) * √(P v') := by
    have h3 : 11 * a * (|B| * C) ≤ 1 := by
      have h4 := mul_le_mul_of_nonneg_right ha.2 (show 0 ≤ 11 * (|B| * C + 1) by positivity)
      rw [inv_mul_cancel₀ (by positivity)] at h4
      linarith [ha.1]
    have h4 : σ.toFun x ![v, v'] - phaseForm ![W v, W v'] = a * τ (e x)
        ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v'] := by
      rw [hσ, ← hc]
      exact add_sub_cancel_left _ _
    rw [h4, abs_mul, abs_of_pos ha.1]
    calc a * |τ (e x) ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v']|
        ≤ a * (|B| * (√C * √(P v)) * (√C * √(P v'))) := by
          refine mul_le_mul_of_nonneg_left ((hB _ (hr ▸ mem_range_self x) _ (hT v) _
            (hT v')).trans ?_) ha.1.le
          exact mul_le_mul (mul_le_mul (le_abs_self B) (hn v) (norm_nonneg _) (abs_nonneg B))
            (hn v') (norm_nonneg _) (by positivity)
      _ = a * (|B| * C) * (√(P v) * √(P v')) := by
          linear_combination a * |B| * √(P v) * √(P v') * Real.mul_self_sqrt hC
      _ ≤ 1 / 11 * √(P v) * √(P v') := by
          rw [mul_assoc (1 / 11)]
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h3 (v) : P v ≤ 11 / 10 * σ.toFun x ![v, J x v] := by
    have h4 := (abs_le.1 (h2 v (J x v))).1
    rw [hPJ, mul_assoc, Real.mul_self_sqrt (hP v ▸ hP0 _)] at h4
    have h5 : phaseForm ![W v, W (J x v)] = P v := rfl
    linarith
  have h4 (v v') : √(P v) * √(P v') ≤
      11 / 10 * (√(σ.toFun x ![v, J x v]) * √(σ.toFun x ![v', J x v'])) := by
    have h5 := mul_le_mul (Real.sqrt_le_sqrt (h3 v)) (Real.sqrt_le_sqrt (h3 v'))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num), mul_mul_mul_comm,
      Real.mul_self_sqrt (by norm_num)] at h5
    exact h5
  have h5 (v v') : |σ.toFun x ![v, v'] - phaseForm ![W v, W v']| ≤
      1 / 10 * √(σ.toFun x ![v, J x v]) * √(σ.toFun x ![v', J x v']) := by
    have := h2 v v'
    have := h4 v v'
    linarith
  refine ⟨fun v v' => hc v v' ▸ h5 v v', fun v v' => ?_, fun v => ?_, fun v => ?_⟩
  · have h6 := abs_add_le (σ.toFun x ![v, v'] - phaseForm ![W v, W v']) (phaseForm ![W v, W v'])
    rw [sub_add_cancel] at h6
    have h7 : 0 ≤ √(σ.toFun x ![v, J x v]) * √(σ.toFun x ![v', J x v']) := by positivity
    linarith [h5 v v', h1 v v', h4 v v']
  · have h6 := pow_le_pow_left₀ (norm_nonneg _) (hn v) 2
    rw [mul_pow, Real.sq_sqrt hC, Real.sq_sqrt (hP v ▸ hP0 _)] at h6
    refine h6.trans ((mul_le_mul_of_nonneg_left (h3 v) hC).trans ?_)
    linarith [mul_nonneg hC ((hP v ▸ hP0 (W v)).trans (h3 v))]
  · refine he.isImmersion.injective_mfderiv (by simp) x ?_
    rw [← hW, hWJ, hWJ, slopeStructure_slopeStructure hs.ne', map_neg, hW]
    exact (map_neg _ _).symm

omit [FiniteDimensional ℝ E] in
/-- Tame maps have a non-negative area. -/
theorem IsTameMap.area_nonneg {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {w : X → V}
    {σ : SymplecticForm 𝓘(ℝ, E) X} {L : Set X} {u : BareMap L} {C : ℝ} (hu : IsTameMap σ u w C) :
    0 ≤ area u σ := by
  have hs := (isSmoothForm_and_extDeriv_eq_zero σ).1.pullback hu.contMDiff |>.continuousInCharts
  have h1 := integral_le_integral (α := fun p => (0 : ℝ) • pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, E) u.toFun
    σ.toFun p) (fun c v => (hs c v).const_smul (0 : ℝ)) hs fun p =>
      (zero_mul (areaDensity σ u p)).trans_le (hu.density_nonneg p)
  rwa [integral_const_smul, zero_mul] at h1

/-- The area of a tame map is near that of the form of the cone. -/
theorem IsRestriction.abs_area_sub_le (he : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Coord) ∞ e)
    (hr : range e = resolvedConifold) {B : ℝ}
    (hB : ∀ x ∈ resolvedConifold, ∀ v ∈ resolvedConifoldTangent x,
      ∀ w ∈ resolvedConifoldTangent x, |τ x ![v, w]| ≤ B * ‖v‖ * ‖w‖)
    {a : ℝ} (ha : 0 ≤ a) {σ : SymplecticForm 𝓘(ℝ, E) X}
    (hσ : IsRestriction e σ fun x => coneForm + a • τ x) {L : Set X} {u : BareMap L} {C : ℝ}
    (hu : IsTameMap σ u e C) : |area u σ - integral (𝓡∂ 2) (BorderedRiemannSurface.orientation _)
      (pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, Coord) (fun p => e (u.toFun p)) fun _ => coneForm)| ≤
        a * (|B| * C) * area u σ := by
  have hs := (isSmoothForm_and_extDeriv_eq_zero σ).1.pullback hu.contMDiff |>.continuousInCharts
  have hc : ContinuousInCharts (𝓡∂ 2)
      (pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, Coord) (fun p => e (u.toFun p)) fun _ => coneForm) :=
    (((isSmoothForm_self_iff fun _ : Coord => coneForm).2
      contDiff_const).pullback (he.contMDiff.comp hu.contMDiff)).continuousInCharts
  have h2 (r : ℝ) : ContinuousInCharts (𝓡∂ 2) fun p => r • pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, E) u.toFun
      σ.toFun p := fun c v => (hs c v).const_smul r
  obtain ⟨s, hs'⟩ : ∃ s, s = a * (|B| * C) := ⟨_, rfl⟩
  have key (p) : |areaDensity σ u p - density (pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, Coord)
      (fun p => e (u.toFun p)) fun _ => coneForm) p| ≤ s * areaDensity σ u p := by
    let D (j : Fin 2) : Coord := partialDeriv (e ∘ u.toFun) j p
    have h3 (j : Fin 2) : D j = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e (u.toFun p)
        (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single j (1 : ℝ))) :=
      DFunLike.congr_fun (mfderiv_comp p ((he.contMDiff _).mdifferentiableAt (by simp))
        ((hu.contMDiff _).mdifferentiableAt (by simp))) _
    have h4 : density (pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, Coord) (fun p => e (u.toFun p))
        fun _ => coneForm) p = coneForm ![D 1, D 0] :=
      congrArg coneForm (funext fun j => by fin_cases j <;> rfl)
    have h5 : areaDensity σ u p = coneForm ![D 1, D 0] + a * τ (e (u.toFun p)) ![D 1, D 0] := by
      rw [h3, h3]
      refine Eq.trans ?_ (hσ (u.toFun p) _ _)
      exact congrArg (σ.toFun (u.toFun p)) (funext fun j => by fin_cases j <;> rfl)
    have hT (j) : D j ∈ resolvedConifoldTangent (e (u.toFun p)) :=
      h3 j ▸ (range_mfderiv_eq he hr _).le (mem_range_self _)
    have h6 := hB _ (hr ▸ mem_range_self (u.toFun p)) _ (hT 1) _ (hT 0)
    have h7 : ‖D 0‖ ^ 2 + ‖D 1‖ ^ 2 ≤ C * areaDensity σ u p := hu.sq_norm_le p
    have h8 : |τ (e (u.toFun p)) ![D 1, D 0]| ≤ |B| * (C * areaDensity σ u p) := by
      refine h6.trans ?_
      rw [mul_assoc]
      exact mul_le_mul (le_abs_self B) (by nlinarith [sq_nonneg (‖D 0‖ - ‖D 1‖)]) (by positivity)
        (abs_nonneg B)
    rw [h4, h5, add_sub_cancel_left, ← h5, abs_mul, abs_of_nonneg ha, hs', mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left h8 ha
  have h3 := integral_le_integral (h2 (1 - s)) hc fun p => by
    have h4 := (abs_le.1 (key p)).2
    show (1 - s) * areaDensity σ u p ≤ _
    linarith
  have h4 := integral_le_integral hc (h2 (1 + s)) fun p => by
    have h4 := (abs_le.1 (key p)).1
    show _ ≤ (1 + s) * areaDensity σ u p
    linarith
  rw [integral_const_smul] at h3 h4
  rw [← hs', abs_le]
  constructor <;> rw [area] <;> linarith

/-- **Curves in the flat part** for structures near a flat one: the area is near the integral of the
form of the cone. -/
theorem IsCutArea.exists_forall_abs_area_sub_le (hτ : IsCutArea τ F)
    (he : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Coord) ∞ e) (hr : range e = resolvedConifold)
    (hκ : 0 < κ) (hh : 0 < h) (R : ℝ) : ∃ C ≥ 0, ∃ a₀ > (0 : ℝ), ∀ a ∈ Ioc 0 a₀,
    ∀ (σ : SymplecticForm 𝓘(ℝ, E) X) (J : EndoField E X),
      IsRestriction e σ (fun x => coneForm + a • τ x) → σ.IsTamed J →
      IsFlatOn e J κ {q | ‖q.1‖ ≤ R ∧ h ≤ ‖q.2‖} →
      ∀ {L : Set X} (u : BareMap L) (J' : u.carrier → EndoField E X),
        (∀ p, IsWithin σ J (1 / 10) (u.toFun p) (J' p (u.toFun p)) (J (u.toFun p))) →
        u.IsHolomorphic J' →
        (∀ p, ∃ q : Phase, ‖q.1‖ ≤ R ∧ h ≤ ‖q.2‖ ∧ e (u.toFun p) = flatPoint q) →
          ∀ I : ℝ, integral (𝓡∂ 2) (BorderedRiemannSurface.orientation u.carrier)
            (pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, Coord) (fun p => e (u.toFun p)) fun _ => coneForm) = I →
              0 ≤ I ∧ |area u σ - I| ≤ a * C * I := by
  obtain ⟨C, hC, a₁, ha₁, hflat⟩ := hτ.exists_forall_flat he hr hκ hh R
  obtain ⟨B, hB⟩ := hτ.exists_le
  obtain ⟨s, hs⟩ : ∃ s, s = |B| * (10 * C) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := hs ▸ by positivity
  refine ⟨2 * s, by positivity, min a₁ (2 * (s + 1))⁻¹, lt_min ha₁ (by positivity),
    fun a ha σ J hσ ht hJ L u J' hJ' hu hq I hI => ?_⟩
  have key (p : u.carrier) : 0 ≤ areaDensity σ u p ∧
      ‖partialDeriv (e ∘ u.toFun) 0 p‖ ^ 2 + ‖partialDeriv (e ∘ u.toFun) 1 p‖ ^ 2 ≤
        10 * C * areaDensity σ u p := by
    obtain ⟨q, hq1, hq2, hq⟩ := hq p
    obtain ⟨-, h1, h2, h3⟩ :=
      hflat a ⟨ha.1, ha.2.trans (min_le_left _ _)⟩ σ J hσ hJ q hq1 hq2 _ hq
    let v : TangentSpace 𝓘(ℝ, E) (u.toFun p) :=
      mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single 1 (1 : ℝ))
    have h4 : areaDensity σ u p = σ.toFun (u.toFun p) ![v, J' p (u.toFun p) v] := by
      rw [← hu.2 p]
      exact congrArg (σ.toFun (u.toFun p)) (funext fun i => by fin_cases i <;> rfl)
    have h5 (j : Fin 2) : partialDeriv (e ∘ u.toFun) j p =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e (u.toFun p)
          (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single j (1 : ℝ))) :=
      DFunLike.congr_fun (mfderiv_comp p ((he.contMDiff _).mdifferentiableAt (by simp))
        ((hu.1 _).mdifferentiableAt (by simp))) _
    rw [h4, h5, h5, hu.2 p]
    exact sq_norm_add_sq_norm_le (E := E) (V := Coord) (f := σ.toFun (u.toFun p))
      (D := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e (u.toFun p)) (A := J (u.toFun p))
      (A' := J' p (u.toFun p)) h3 h1 h2 hC two_pos.le (by norm_num) (by norm_num) (by norm_num)
      (apply_nonneg_of_isTamed σ ht _) (hJ' p v)
  have huC : IsTameMap σ u e (10 * C) := ⟨hu.1, fun p => (key p).1, fun p => (key p).2⟩
  have h1 := hσ.abs_area_sub_le he hr hB ha.1.le huC
  have h2 : 0 ≤ area u σ := huC.area_nonneg
  have h3 : a * s ≤ 1 / 2 := by
    have h4 := mul_le_mul_of_nonneg_right (ha.2.trans (min_le_right _ _))
      (show 0 ≤ 2 * (s + 1) by positivity)
    rw [inv_mul_cancel₀ (by positivity)] at h4
    linarith [ha.1]
  rw [← hs, hI] at h1
  have h4 : area u σ ≤ 2 * I := by
    have := mul_le_mul_of_nonneg_right h3 h2
    linarith [(abs_le.1 h1).2]
  refine ⟨by linarith, h1.trans ?_⟩
  have := mul_le_mul_of_nonneg_left h4 (mul_nonneg ha.1.le hs0)
  linarith

end BareCurves
