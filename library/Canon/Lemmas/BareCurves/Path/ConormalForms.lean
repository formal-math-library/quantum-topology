/-
The forms of the resolved conifold between a Kähler form and the form of the cone.
-/
import Canon.Lemmas.BareCurves.Path.ConeEnergy

/-!
# Forms between a Kähler form and the form of the cone

The Kähler form of the resolved conifold moves to the form of the cone.  This vanishes on the zero
section, so we add a small multiple of the area form of the line, cut off near the shifted conormal
of a knot.  All these forms bound the energy of complex curves, and a deformation of the shifted
conormal stays Lagrangian.

## Main definitions and results

* `BareCurves.blendedForm β τ b c`: the forms.
* `BareCurves.exists_forall_energy`: they bound the energy.
* `Supplements.IsTorusDeformation.blendedForm`: the deformation for these forms.
-/

open ConifoldTransition Manifold Set SkeinCount
open ConifoldTransition.ResolvedConifoldTest (areaForm areaForm_apply coneForm coneForm_apply
  coneForm_conifoldMap standardForm standardForm_isKahlerForm)
open Supplements (IsTorusDeformation)
open scoped ContDiff

noncomputable section

namespace BareCurves

section Forms

variable {x u v : Coord}

/-- The area form of the line is invariant under the complex structure. -/
theorem areaForm_complexStructure_complexStructure (hu : u ∈ resolvedConifoldTangent x)
    (hv : v ∈ resolvedConifoldTangent x) :
    areaForm x ![complexStructure x u, complexStructure x v] = areaForm x ![u, v] := by
  have h1 := ((standardForm_isKahlerForm 1 one_pos).2 x hu.1).2.1 u hu v hv
  simp only [standardForm, ContinuousAlternatingMap.add_apply, one_smul] at h1
  rw [coneForm_map_complexStructure] at h1
  exact add_left_cancel h1

/-- The area form of the line on a complex line. -/
theorem areaForm_complexStructure (hv : v ∈ resolvedConifoldTangent x) :
    areaForm x ![v, complexStructure x v] = v.1 ⬝ᵥ v.1 := by
  have h3 := hv.1.1
  have h4 := hv.2.1
  simp only [dotProduct, Fin.sum_univ_three] at h3 h4
  simp only [areaForm_apply, complexStructure, cross_apply, dotProduct, Fin.sum_univ_three,
    Matrix.cons_val]
  linear_combination (v.1 0 ^ 2 + v.1 1 ^ 2 + v.1 2 ^ 2) * h3 -
    (x.1 0 * v.1 0 + x.1 1 * v.1 1 + x.1 2 * v.1 2) * h4

end Forms

/-- **The forms** between `β` and the form of the cone, with a multiple of `τ`. -/
def blendedForm (β τ : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ) (b c : ℝ) (x : Coord) :
    Coord [⋀^Fin 2]→L[ℝ] ℝ :=
  (1 - b) • β x + b • coneForm + c • τ x

/-- The values of the blended forms. -/
theorem blendedForm_apply (β τ : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ) (b c : ℝ) (x u v : Coord) :
    blendedForm β τ b c x ![u, v] =
      (1 - b) * β x ![u, v] + b * coneForm ![u, v] + c * τ x ![u, v] :=
  rfl

/-- **The blended forms bound the energy** of complex curves, with constants that do not depend on
the time. -/
theorem exists_forall_energy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {β τ : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ} (hβ : IsKahlerForm β) {m : ℝ} (hm : 0 < m)
    (hβm : ∀ x ∈ resolvedConifold, ∀ u ∈ resolvedConifoldTangent x,
      ‖u‖ ^ 2 ≤ m * β x ![u, complexStructure x u])
    {F : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} (hτ : IsCutArea τ F) :
    ∃ a₀ > 0, ∀ a ∈ Ioc 0 a₀, ∀ κ > 0, ∃ M > 0, ∀ b ∈ Icc (0 : ℝ) 1, ∀ c ∈ Icc (0 : ℝ) 1,
      κ ≤ 1 - b + min b c → ∀ x ∈ resolvedConifold, ∀ (D : E →L[ℝ] Coord) (A : E →L[ℝ] E),
        (∀ v, A (A v) = -v) → (∀ v, D v ∈ resolvedConifoldTangent x) →
          (∀ v, D (A v) = complexStructure x (D v)) →
            (∀ v w, |blendedForm β τ b (a * c) x ![D v, D w]| ≤
              M * √(blendedForm β τ b (a * c) x ![D v, D (A v)]) *
                √(blendedForm β τ b (a * c) x ![D w, D (A w)])) ∧
            ∀ v, ‖D v‖ ^ 2 ≤ M * blendedForm β τ b (a * c) x ![D v, D (A v)] := by
  obtain ⟨r, hr, hτr⟩ := hτ.eq_areaForm
  obtain ⟨B, hB⟩ := hτ.exists_le
  have hB0 : 0 ≤ max B 0 := le_max_right _ _
  set C := max m (max 2 (4 / r)) with hC
  have hC0 : 0 < C := hm.trans_le (le_max_left _ _)
  refine ⟨1 / (2 * (max B 0 + 1) * C), by positivity, fun a ha κ hκ => ?_⟩
  set L := max m (max 2 (1 / a)) with hL
  have hL0 : 0 < L := hm.trans_le (le_max_left _ _)
  refine ⟨max 3 (max (2 * C) (2 * (L / κ))), by positivity,
    fun b hb c hc hbc x hx D A hA hD hDA => ?_⟩
  have hβ' := hβ.2 x hx
  have happ (f : Coord [⋀^Fin 2]→L[ℝ] ℝ) (v w : E) :
      f.compContinuousLinearMap D ![v, w] = f ![D v, D w] := by
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    refine congrArg _ (funext fun i => ?_)
    fin_cases i <;> rfl
  -- all values on complex lines
  have h1 : ∀ v, 0 ≤ β x ![D v, complexStructure x (D v)] := fun v =>
    nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (hβm x hx _ (hD v))) hm
  have h2 : ∀ v, 0 ≤ coneForm ![D v, complexStructure x (D v)] := fun v => by
    rw [coneForm_complexStructure]
    exact level_nonneg _
  have h3 : ∀ v, 0 ≤ areaForm x ![D v, complexStructure x (D v)] := fun v => by
    rw [areaForm_complexStructure (hD v)]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hM : ∀ {t : ℝ}, 0 ≤ t → 3 * t ≤ max 3 (max (2 * C) (2 * (L / κ))) * t := fun ht =>
    mul_le_mul_of_nonneg_right (le_max_left _ _) ht
  rcases lt_or_ge (level x) r with hxr | hxr
  · -- near the zero section the form is invariant
    let f : E [⋀^Fin 2]→L[ℝ] ℝ :=
      ((1 - b) • β x + b • coneForm + (a * c) • areaForm x).compContinuousLinearMap D
    have hf : ∀ v w, f ![v, w] = (1 - b) * β x ![D v, D w] + b * coneForm ![D v, D w] +
        a * c * areaForm x ![D v, D w] := fun v w => happ _ v w
    have hfg : ∀ v w, blendedForm β τ b (a * c) x ![D v, D w] = f ![v, w] := fun v w => by
      rw [hf, blendedForm_apply, hτr x hx hxr _ (hD v) _ (hD w)]
    have hfi : ∀ v w, f ![A v, A w] = f ![v, w] := fun v w => by
      rw [hf, hf, hDA, hDA, hβ'.2.1 _ (hD v) _ (hD w), coneForm_map_complexStructure,
        areaForm_complexStructure_complexStructure (hD v) (hD w)]
    have hf0 : ∀ v, 0 ≤ f ![v, A v] := fun v => by
      rw [hf, hDA]
      exact add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.2 hb.2) (h1 v)) (mul_nonneg hb.1 (h2 v)))
        (mul_nonneg (mul_nonneg ha.1.le hc.1) (h3 v))
    have hfD : ∀ v, ‖D v‖ ^ 2 ≤ L / κ * f ![v, A v] := fun v => by
      have h4 : ‖D v‖ ^ 2 ≤ L * β x ![D v, complexStructure x (D v)] :=
        (hβm x hx _ (hD v)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (h1 v))
      have h5 : ‖D v‖ ^ 2 ≤ L * (coneForm ![D v, complexStructure x (D v)] +
          a * areaForm x ![D v, complexStructure x (D v)]) :=
        (sq_norm_le_standardForm ha.1 (hD v)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (add_nonneg (h2 v) (mul_nonneg ha.1.le (h3 v))))
      have h6 : 0 ≤ min b c := le_min hb.1 hc.1
      rw [hf, hDA, div_mul_eq_mul_div, le_div_iff₀ hκ]
      calc ‖D v‖ ^ 2 * κ ≤ ‖D v‖ ^ 2 * (1 - b + min b c) := by gcongr
        _ = (1 - b) * ‖D v‖ ^ 2 + min b c * ‖D v‖ ^ 2 := by ring
        _ ≤ (1 - b) * (L * β x ![D v, complexStructure x (D v)]) +
            min b c * (L * (coneForm ![D v, complexStructure x (D v)] +
              a * areaForm x ![D v, complexStructure x (D v)])) :=
          add_le_add (mul_le_mul_of_nonneg_left h4 (sub_nonneg.2 hb.2))
            (mul_le_mul_of_nonneg_left h5 h6)
        _ = L * ((1 - b) * β x ![D v, complexStructure x (D v)] +
            min b c * coneForm ![D v, complexStructure x (D v)] +
              a * min b c * areaForm x ![D v, complexStructure x (D v)]) := by ring
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl
            (mul_le_mul_of_nonneg_right (min_le_left _ _) (h2 v)))
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) ha.1.le)
                (h3 v))) hL0.le
    obtain ⟨-, h5, h6⟩ := energy_of_abs_sub_le (g := f) hA hfi le_rfl (by positivity : 0 ≤ L / κ)
      (by simp) hfD hf0 (fun v w => by simp)
    refine ⟨fun v w => ?_, fun v => ?_⟩
    · rw [hfg, hfg, hfg]
      refine (h5 v w).trans ?_
      rw [mul_assoc, mul_assoc]
      exact hM (by positivity)
    · rw [hfg]
      exact (h6 v).trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
        (hf0 v))
  · -- far out the form is near an invariant one
    let f : E [⋀^Fin 2]→L[ℝ] ℝ := ((1 - b) • β x + b • coneForm).compContinuousLinearMap D
    have hf : ∀ v w, f ![v, w] = (1 - b) * β x ![D v, D w] + b * coneForm ![D v, D w] :=
      fun v w => happ _ v w
    let g : E [⋀^Fin 2]→L[ℝ] ℝ := (blendedForm β τ b (a * c) x).compContinuousLinearMap D
    have hg : ∀ v w, g ![v, w] = blendedForm β τ b (a * c) x ![D v, D w] := fun v w => happ _ v w
    have hfi : ∀ v w, f ![A v, A w] = f ![v, w] := fun v w => by
      rw [hf, hf, hDA, hDA, hβ'.2.1 _ (hD v) _ (hD w), coneForm_map_complexStructure]
    have hf0 : ∀ v, 0 ≤ f ![v, A v] := fun v => by
      rw [hf, hDA]
      exact add_nonneg (mul_nonneg (sub_nonneg.2 hb.2) (h1 v)) (mul_nonneg hb.1 (h2 v))
    have hfD : ∀ v, ‖D v‖ ^ 2 ≤ C * f ![v, A v] := fun v => by
      have h4 : ‖D v‖ ^ 2 ≤ C * β x ![D v, complexStructure x (D v)] :=
        (hβm x hx _ (hD v)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (h1 v))
      have h5 : ‖D v‖ ^ 2 ≤ C * coneForm ![D v, complexStructure x (D v)] :=
        (sq_norm_le_coneForm hr hxr (hD v)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (h2 v))
      rw [hf, hDA]
      calc ‖D v‖ ^ 2 = (1 - b) * ‖D v‖ ^ 2 + b * ‖D v‖ ^ 2 := by ring
        _ ≤ (1 - b) * (C * β x ![D v, complexStructure x (D v)]) +
            b * (C * coneForm ![D v, complexStructure x (D v)]) :=
          add_le_add (mul_le_mul_of_nonneg_left h4 (sub_nonneg.2 hb.2))
            (mul_le_mul_of_nonneg_left h5 hb.1)
        _ = _ := by ring
    have hB' : a * max B 0 * C ≤ 1 / 2 := by
      have h4 := ha.2
      rw [le_div_iff₀ (by positivity)] at h4
      nlinarith [mul_pos ha.1 hC0]
    obtain ⟨h4, h5, h6⟩ := energy_of_abs_sub_le (g := g) hA hfi (mul_nonneg ha.1.le hB0) hC0.le hB'
      hfD hf0 (fun v w => by
        rw [hf, hg, blendedForm_apply, add_sub_cancel_left, abs_mul,
          abs_of_nonneg (mul_nonneg ha.1.le hc.1), mul_assoc, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ ha.1.le
        calc c * |τ x ![D v, D w]| ≤ 1 * |τ x ![D v, D w]| :=
              mul_le_mul_of_nonneg_right hc.2 (abs_nonneg _)
          _ ≤ B * ‖D v‖ * ‖D w‖ := (one_mul _).trans_le (hB x hx _ (hD v) _ (hD w))
          _ ≤ _ := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have hg0 : ∀ v, 0 ≤ g ![v, A v] := fun v => by linarith [h4 v, hf0 v]
    refine ⟨fun v w => ?_, fun v => ?_⟩
    · rw [← hg, ← hg, ← hg]
      refine (h5 v w).trans ?_
      rw [mul_assoc, mul_assoc]
      exact hM (by positivity)
    · rw [← hg]
      exact (h6 v).trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
        (hg0 v))

variable {β τ : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ}

/-- The blended forms are smooth and closed on the resolved conifold. -/
theorem contDiffAt_blendedForm (hβ : IsKahlerForm β)
    {F : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} (hτ : IsCutArea τ F)
    (b c : ℝ) {x : Coord} (hx : x ∈ resolvedConifold) :
    ContDiffAt ℝ ∞ (blendedForm β τ b c) x ∧ ∀ u ∈ resolvedConifoldTangent x,
      ∀ v ∈ resolvedConifoldTangent x, ∀ w ∈ resolvedConifoldTangent x,
        _root_.extDeriv (blendedForm β τ b c) x ![u, v, w] = 0 := by
  have h1 : ContDiffAt ℝ ∞ β x := hβ.1.contDiffAt
  have h2 := hτ.contDiffAt x hx
  refine ⟨((h1.const_smul (1 - b)).add contDiffAt_const).add (h2.const_smul c),
    fun u hu v hv w hw => ?_⟩
  have h3 : blendedForm β τ b c = (1 - b) • β + (fun _ => b • coneForm) + c • τ := rfl
  have h4 : _root_.extDeriv (fun _ : Coord => b • coneForm) x = 0 := by
    rw [_root_.extDeriv, fderiv_const_apply]
    exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ Coord ℝ)
  rw [h3, extDeriv_add (((h1.differentiableAt (by simp)).const_smul _).add (by fun_prop))
    ((h2.differentiableAt (by simp)).const_smul _), extDeriv_add
      ((h1.differentiableAt (by simp)).const_smul _) (by fun_prop), _root_.extDeriv_smul,
        _root_.extDeriv_smul, h4]
  simp [(hβ.2 x hx).1 u hu v hv w hw, hτ.extDeriv_eq x hx u hu v hv w hw]

/-- The discrepancy of the blended forms on tangent vectors. -/
theorem conifoldDiscrepancy_blendedForm (β τ : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ) (b c : ℝ)
    {a u v : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} (ha : a ∈ cotangentSphere)
    (hp : a.2 ≠ 0) (hu : u ∈ cotangentSphereTangent a) (hv : v ∈ cotangentSphereTangent a) :
    conifoldDiscrepancy (blendedForm β τ b c) a ![u, v] =
      (1 - b) * conifoldDiscrepancy β a ![u, v] +
        c * τ (conifoldMap a) ![fderiv ℝ conifoldMap a u, fderiv ℝ conifoldMap a v] := by
  rw [conifoldDiscrepancy_tangent _ ha hp hu hv, conifoldDiscrepancy_tangent _ ha hp hu hv,
    blendedForm_apply, coneForm_conifoldMap a u v ha hp hu hv]
  ring

/-- Whether an immersion is Lagrangian depends only on the form on tangent vectors. -/
theorem isLagrangianImmersion_congr {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : V → Set V} {η η' : V → V [⋀^Fin 2]→L[ℝ] ℝ} {i : ℝ × ℂ → V}
    (h : IsLagrangianImmersion T η i)
    (hη : ∀ x, ∀ v ∈ T (i x), ∀ w ∈ T (i x), η' (i x) ![v, w] = η (i x) ![v, w]) :
    IsLagrangianImmersion T η' i := by
  refine ⟨h.1, fun x => ⟨(h.2 x).1, fun w => ?_⟩⟩
  rw [← (h.2 x).2 w]
  exact and_congr_right fun hw => forall_congr' fun u => by
    rw [hη x _ (h.fderiv_mem x u) w hw]

variable {γ : ℝ → EuclideanSpace ℝ (Fin 4)} {δ : ℝ} {C : ℕ → ℝ}
  {F : ℝ → ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}

/-- **A part of a deformation** is a deformation for the blended form if this has no multiple of `τ`
while the tori are not near the first one. -/
theorem _root_.Supplements.IsTorusDeformation.blendedForm
    (h : IsTorusDeformation β γ δ C F) {b c : ℝ}
    (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ≠ 0 → ∀ u ∈ Icc (0 : ℝ) 1, u ≤ 1 - b → ∀ x,
      ∀ v ∈ resolvedConifoldTangent (conifoldMap (F u x)),
        ∀ v' ∈ resolvedConifoldTangent (conifoldMap (F u x)),
          τ (conifoldMap (F u x)) ![v, v'] = 0) :
    IsTorusDeformation (blendedForm β τ b c) γ δ C fun u => F (u * (1 - b)) := by
  have hu : ∀ u ∈ Icc (0 : ℝ) 1, u * (1 - b) ∈ Icc (0 : ℝ) 1 ∧ u * (1 - b) ≤ 1 - b := by
    intro u hu
    have h1 : 0 ≤ 1 - b := sub_nonneg.2 hb.2
    have h2 : u * (1 - b) ≤ 1 - b := mul_le_of_le_one_left h1 hu.2
    exact ⟨⟨mul_nonneg hu.1 h1, h2.trans (by linarith [hb.1])⟩, h2⟩
  refine ⟨h.rate_pos, h.contDiff.comp ((contDiff_fst.mul contDiff_const).prodMk contDiff_snd), ?_,
    fun u h' => h.isProperSolidTorus _ (hu u h').1, fun u h' => h.mem_cotangentSphere _ (hu u h').1,
    fun u h' => ?_, fun k u h' => ?_⟩
  · simpa using h.isShiftedConormal
  · refine isLagrangianImmersion_congr (h.isLagrangianImmersion _ (hu u h').1)
      fun x v hv v' hv' => ?_
    obtain ⟨h1, h2⟩ := h.mem_cotangentSphere _ (hu u h').1 x
    have h3 : c * τ (conifoldMap (F (u * (1 - b)) x)) ![fderiv ℝ conifoldMap (F (u * (1 - b)) x) v,
        fderiv ℝ conifoldMap (F (u * (1 - b)) x) v'] = 0 := by
      rcases eq_or_ne c 0 with rfl | hc0
      · exact zero_mul _
      · rw [hc hc0 _ (hu u h').1 (hu u h').2 x _ (fderiv_conifoldMap_mem h1 h2 hv) _
          (fderiv_conifoldMap_mem h1 h2 hv'), mul_zero]
    simp only [Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    rw [conifoldDiscrepancy_blendedForm β τ b c h1 h2 hv hv', h3]
    ring
  · simpa using h.norm_le k _ (hu u h').1

end BareCurves

end
