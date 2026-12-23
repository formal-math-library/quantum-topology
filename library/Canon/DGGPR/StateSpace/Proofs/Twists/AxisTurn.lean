/-
A turn of space about a curve in the middle plane.
-/
import Canon.Lemmas.RibbonGraph.DiagramMap
import Canon.DGGPR.Proofs.Local.ChartDiffeo
import Canon.Lemmas.RibbonGraph.SmoothStep

/-!
# Turns about a curve

The curve `u ↦ (X u, u - X u, 0)` meets each plane `x + y = u` once.  Turning these planes about
their points on the curve, by an angle depending on `u` near the curve and by none away from it,
is a diffeomorphism of space.

## Main definitions

* `FieldTheoryResults.DGGPR.axisTurn`: the turn.

## Main results

* `FieldTheoryResults.DGGPR.exists_axisTurnDiffeo`: it is a positive diffeomorphism with compact support.
* `FieldTheoryResults.DGGPR.fderiv_axisTurn`: its derivative along the curve.
-/

open scoped ContDiff Manifold Topology
open Set Filter RibbonGraphB

noncomputable section

namespace FieldTheoryResults.DGGPR

/-- The coordinates about the curve: the plane, the distance in the middle plane, the height. -/
def axisShear (X : ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (q.1 + q.2.1, q.1 - X (q.1 + q.2.1), q.2.2)

/-- The point with the given coordinates about the curve. -/
def axisPlace (X : ℝ → ℝ) (r : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (r.2.1 + X r.1, r.1 - r.2.1 - X r.1, r.2.2)

@[simp]
theorem axisPlace_axisShear (X : ℝ → ℝ) (q : ℝ × ℝ × ℝ) : axisPlace X (axisShear X q) = q := by
  refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp [axisPlace, axisShear]

@[simp]
theorem axisShear_axisPlace (X : ℝ → ℝ) (r : ℝ × ℝ × ℝ) : axisShear X (axisPlace X r) = r := by
  have : r.2.1 + X r.1 + (r.1 - r.2.1 - X r.1) = r.1 := by ring
  refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp [axisPlace, axisShear, this]

variable (ρ α : ℝ → ℝ) (δ : ℝ)

/-- The angle at the given coordinates: `α` of the plane near the curve, none away from it. -/
def axisAngle (r : ℝ × ℝ × ℝ) : ℝ :=
  α r.1 * (1 - smoothStep (δ ^ 2 / 2) (δ ^ 2) (r.2.1 ^ 2 + (ρ r.1 * r.2.2) ^ 2))

/-- The rotation of each plane, with the ratio `ρ` of its two axes. -/
def axisRotate (r : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (r.1, r.2.1 * Real.cos (axisAngle ρ α δ r) + ρ r.1 * r.2.2 * Real.sin (axisAngle ρ α δ r),
    r.2.2 * Real.cos (axisAngle ρ α δ r) - r.2.1 * Real.sin (axisAngle ρ α δ r) / ρ r.1)

/-- **The turn about the curve.** -/
def axisTurn (X : ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  axisPlace X (axisRotate ρ α δ (axisShear X q))

variable {ρ α δ}

theorem axisRotate_neg (hρ : ∀ u, 0 < ρ u) (r : ℝ × ℝ × ℝ) :
    axisRotate ρ (fun u => -α u) δ (axisRotate ρ α δ r) = r := by
  have h0 := (hρ r.1).ne'
  have hsc := Real.sin_sq_add_cos_sq (axisAngle ρ α δ r)
  have key : axisAngle ρ (fun u => -α u) δ (axisRotate ρ α δ r) = -axisAngle ρ α δ r := by
    have e : (axisRotate ρ α δ r).2.1 ^ 2 + (ρ r.1 * (axisRotate ρ α δ r).2.2) ^ 2 =
        r.2.1 ^ 2 + (ρ r.1 * r.2.2) ^ 2 := by
      simp only [axisRotate]
      field_simp
      linear_combination (r.2.1 ^ 2 + ρ r.1 ^ 2 * r.2.2 ^ 2) * hsc
    rw [axisAngle, show (axisRotate ρ α δ r).1 = r.1 from rfl, e, axisAngle]
    ring
  rw [axisRotate, key, Real.cos_neg, Real.sin_neg]
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp only [axisRotate] <;> field_simp
  · linear_combination r.2.1 * hsc
  · linear_combination ρ r.1 * r.2.2 * hsc

theorem axisTurn_neg (hρ : ∀ u, 0 < ρ u) (X : ℝ → ℝ) (q : ℝ × ℝ × ℝ) :
    axisTurn ρ (fun u => -α u) δ X (axisTurn ρ α δ X q) = q := by
  simp [axisTurn, axisRotate_neg hρ]

variable {X : ℝ → ℝ} (hX : ContDiff ℝ ∞ X) (hρs : ContDiff ℝ ∞ ρ) (hρ : ∀ u, 0 < ρ u)
  (hα : ContDiff ℝ ∞ α)

include hρs hα in
theorem contDiff_axisAngle : ContDiff ℝ ∞ (axisAngle ρ α δ) := by
  have h1 : ContDiff ℝ ∞ fun r : ℝ × ℝ × ℝ => r.2.1 ^ 2 + (ρ r.1 * r.2.2) ^ 2 :=
    (contDiff_snd.fst.pow 2).add (((hρs.comp contDiff_fst).mul contDiff_snd.snd).pow 2)
  exact (hα.comp contDiff_fst).mul (contDiff_const.sub ((contDiff_smoothStep _ _).comp h1))

include hX hρs hρ hα in
theorem contDiff_axisTurn : ContDiff ℝ ∞ (axisTurn ρ α δ X) := by
  have hS : ContDiff ℝ ∞ (axisShear X) :=
    (contDiff_fst.add contDiff_snd.fst).prodMk
      ((contDiff_fst.sub (hX.comp (contDiff_fst.add contDiff_snd.fst))).prodMk contDiff_snd.snd)
  have hP : ContDiff ℝ ∞ (axisPlace X) :=
    (contDiff_snd.fst.add (hX.comp contDiff_fst)).prodMk
      (((contDiff_fst.sub contDiff_snd.fst).sub (hX.comp contDiff_fst)).prodMk contDiff_snd.snd)
  have hA := contDiff_axisAngle (δ := δ) hρs hα
  have hc := Real.contDiff_cos.comp hA
  have hs := Real.contDiff_sin.comp hA
  have hr : ContDiff ℝ ∞ fun r : ℝ × ℝ × ℝ => ρ r.1 := hρs.comp contDiff_fst
  exact hP.comp ((contDiff_fst.prodMk (((contDiff_snd.fst.mul hc).add
    ((hr.mul contDiff_snd.snd).mul hs)).prodMk ((contDiff_snd.snd.mul hc).sub
      ((contDiff_snd.fst.mul hs).div hr fun r => (hρ r.1).ne')))).comp hS)

/-- The coordinates of the support. -/
def axisTube (ρ X : ℝ → ℝ) (lo hi δ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  (fun r : ℝ × ℝ × ℝ => axisPlace X (r.1, r.2.1, r.2.2 / ρ r.1)) ''
    (Icc lo hi ×ˢ {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 ≤ δ ^ 2})

include hX hρs hρ in
theorem isCompact_axisTube (lo hi : ℝ) : IsCompact (axisTube ρ X lo hi δ) := by
  refine (isCompact_Icc.prod (IsCompact.of_isClosed_subset
    ((isCompact_Icc (a := -|δ|) (b := |δ|)).prod (isCompact_Icc (a := -|δ|) (b := |δ|)))
    (isClosed_le (by fun_prop) continuous_const) (fun w hw => ⟨abs_le.1 ?_, abs_le.1 ?_⟩))).image ?_
  · exact sq_le_sq.1 (show w.1 ^ 2 ≤ δ ^ 2 by
      nlinarith [show w.1 ^ 2 + w.2 ^ 2 ≤ δ ^ 2 from hw, sq_nonneg w.2])
  · exact sq_le_sq.1 (show w.2 ^ 2 ≤ δ ^ 2 by
      nlinarith [show w.1 ^ 2 + w.2 ^ 2 ≤ δ ^ 2 from hw, sq_nonneg w.1])
  · have h1 : Continuous fun r : ℝ × ℝ × ℝ => X r.1 := hX.continuous.comp continuous_fst
    have h2 : Continuous fun r : ℝ × ℝ × ℝ => r.2.2 / ρ r.1 :=
      continuous_snd.snd.div (hρs.continuous.comp continuous_fst) fun r => (hρ r.1).ne'
    exact (continuous_snd.fst.add h1).prodMk
      (((continuous_fst.sub continuous_snd.fst).sub h1).prodMk h2)

include hρ in
/-- Outside the tube the turn is the identity. -/
theorem axisTurn_of_notMem {lo hi : ℝ} (hδ : δ ≠ 0) (hsupp : ∀ u ∉ Icc lo hi, α u = 0)
    {q : ℝ × ℝ × ℝ} (hq : q ∉ axisTube ρ X lo hi δ) : axisTurn ρ α δ X q = q := by
  set r := axisShear X q with hr
  have hA : axisAngle ρ α δ r = 0 := by
    by_contra hne
    refine hq ⟨(r.1, r.2.1, ρ r.1 * r.2.2), ⟨by_contra fun h => hne ?_, ?_⟩, ?_⟩
    · rw [axisAngle, hsupp _ h, zero_mul]
    · show r.2.1 ^ 2 + (ρ r.1 * r.2.2) ^ 2 ≤ δ ^ 2
      refine le_of_not_gt fun h => hne ?_
      rw [axisAngle, smoothStep_of_ge (by nlinarith [sq_pos_of_ne_zero hδ]) h.le]
      ring
    · simp [hr, mul_div_cancel_left₀ _ (hρ _).ne']
  rw [axisTurn, ← hr, axisRotate, hA]
  simp [hr]

include hX hρs hρ hα in
/-- **The turn is a positive diffeomorphism.** -/
theorem exists_axisTurnDiffeo {lo hi : ℝ} (hδ : δ ≠ 0) (hsupp : ∀ u ∉ Icc lo hi, α u = 0) :
    ∃ Φ : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ),
      (∀ q, Φ q = axisTurn ρ α δ X q) ∧
        ∀ q, 0 < det3 (fderiv ℝ Φ q (1, 0, 0)) (fderiv ℝ Φ q (0, 1, 0))
          (fderiv ℝ Φ q (0, 0, 1)) := by
  have hn : ContDiff ℝ ∞ fun u => -α u := hα.neg
  have hinv : ∀ q, axisTurn ρ α δ X (axisTurn ρ (fun u => -α u) δ X q) = q := fun q => by
    simpa using axisTurn_neg (α := fun u => -α u) (δ := δ) hρ X q
  let Φ : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ) :=
    { toFun := axisTurn ρ α δ X
      invFun := axisTurn ρ (fun u => -α u) δ X
      left_inv := axisTurn_neg hρ X
      right_inv := hinv
      contMDiff_toFun := (contDiff_axisTurn hX hρs hρ hα).contMDiff
      contMDiff_invFun := (contDiff_axisTurn hX hρs hρ hn).contMDiff }
  refine ⟨Φ, fun q => rfl, ?_⟩
  set F : ℝ × ℝ × ℝ → ℝ := fun q => det3 (fderiv ℝ Φ q (1, 0, 0)) (fderiv ℝ Φ q (0, 1, 0))
    (fderiv ℝ Φ q (0, 0, 1))
  have hd : Continuous (fderiv ℝ Φ) := Φ.contMDiff.contDiff.continuous_fderiv (by simp)
  have hF : Continuous F := by
    have hv : ∀ v, Continuous fun q => fderiv ℝ Φ q v := fun v =>
      hd.clm_apply continuous_const
    have := hv (1, 0, 0)
    have := hv (0, 1, 0)
    have := hv (0, 0, 1)
    simp only [F, det3]
    fun_prop
  have hne : ∀ q, F q ≠ 0 := fun q h => by
    have a := (Φ.contMDiff.contDiff.differentiable (by simp)) q
    have b := (Φ.symm.contMDiff.contDiff.differentiable (by simp)) (Φ q)
    have e : fderiv ℝ (Φ.symm ∘ Φ) q = ContinuousLinearMap.id ℝ _ := by
      rw [show (Φ.symm : ℝ × ℝ × ℝ → _) ∘ Φ = id from funext Φ.symm_apply_apply, fderiv_id]
    have hL := det3_map (fderiv ℝ Φ.symm (Φ q)) (fderiv ℝ Φ q (1, 0, 0))
      (fderiv ℝ Φ q (0, 1, 0)) (fderiv ℝ Φ q (0, 0, 1))
    rw [fderiv_comp q b a] at e
    have he : ∀ v, fderiv ℝ Φ.symm (Φ q) (fderiv ℝ Φ q v) = v := fun v => congrArg (fun L => L v) e
    rw [he, he, he, show det3 (fderiv ℝ Φ q (1, 0, 0)) (fderiv ℝ Φ q (0, 1, 0))
      (fderiv ℝ Φ q (0, 0, 1)) = 0 from h, mul_zero] at hL
    simp [det3] at hL
  obtain ⟨q₀, hq₀⟩ : ∃ q₀, Φ =ᶠ[𝓝 q₀] id := by
    have hK := isCompact_axisTube (δ := δ) hX hρs hρ lo hi
    obtain ⟨q₀, hq₀⟩ := hK.ne_univ |> (Set.ne_univ_iff_exists_notMem _).1
    exact ⟨q₀, eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hq₀)
      fun q hq => axisTurn_of_notMem hρ hδ hsupp hq⟩
  have h1 : F q₀ = 1 := by simp [F, hq₀.fderiv_eq, det3]
  intro q
  by_contra hle
  obtain ⟨p, -, hp⟩ := isPreconnected_univ.intermediate_value (mem_univ q) (mem_univ q₀)
    hF.continuousOn (show (0 : ℝ) ∈ Icc (F q) (F q₀) from ⟨not_lt.1 hle, by rw [h1]; norm_num⟩)
  exact hne p hp

include hX hρs hρ hα in
/-- The turn fixes the curve, and its derivative there turns the planes by `α`. -/
theorem fderiv_axisTurn (hδ : δ ≠ 0) (u : ℝ) (v : ℝ × ℝ × ℝ) :
    axisTurn ρ α δ X (X u, u - X u, 0) = (X u, u - X u, 0) ∧
    fderiv ℝ (axisTurn ρ α δ X) (X u, u - X u, 0) v =
      ((v.1 - deriv X u * (v.1 + v.2.1)) * Real.cos (α u) + ρ u * v.2.2 * Real.sin (α u) +
          deriv X u * (v.1 + v.2.1),
        v.1 + v.2.1 - ((v.1 - deriv X u * (v.1 + v.2.1)) * Real.cos (α u) +
          ρ u * v.2.2 * Real.sin (α u)) - deriv X u * (v.1 + v.2.1),
        v.2.2 * Real.cos (α u) -
          (v.1 - deriv X u * (v.1 + v.2.1)) * Real.sin (α u) / ρ u) := by
  have hu : X u + (u - X u) = u := by ring
  have hA0 : axisAngle ρ α δ (u, 0, 0) = α u := by
    simp [axisAngle, smoothStep_of_le (show δ ^ 2 / 2 < δ ^ 2 by nlinarith [sq_pos_of_ne_zero hδ])
      (show (0 : ℝ) ≤ δ ^ 2 / 2 by positivity)]
  refine ⟨by simp [axisTurn, axisShear, axisRotate, axisPlace], ?_⟩
  have h1 : HasDerivAt (fun t : ℝ => X u + t * v.1) v.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add (X u)
  have h2 : HasDerivAt (fun t : ℝ => u - X u + t * v.2.1) v.2.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2.1).const_add (u - X u)
  have h3 : HasDerivAt (fun t : ℝ => t * v.2.2) v.2.2 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const v.2.2
  have hl : HasDerivAt (fun t : ℝ => ((X u + t * v.1, u - X u + t * v.2.1, t * v.2.2) : ℝ × ℝ × ℝ))
      v 0 := h1.prodMk (h2.prodMk h3)
  have hu0 : u = X u + 0 * v.1 + (u - X u + 0 * v.2.1) := by ring
  have hx : HasDerivAt (fun t : ℝ => X u + t * v.1 + (u - X u + t * v.2.1)) (v.1 + v.2.1) 0 :=
    h1.add h2
  have hX' : HasDerivAt (fun t : ℝ => X (X u + t * v.1 + (u - X u + t * v.2.1)))
      (deriv X u * (v.1 + v.2.1)) 0 :=
    ((hX.differentiable (by simp) u).hasDerivAt).comp_of_eq 0 hx hu0
  have hb : HasDerivAt (fun t : ℝ => X u + t * v.1 - X (X u + t * v.1 + (u - X u + t * v.2.1)))
      (v.1 - deriv X u * (v.1 + v.2.1)) 0 := h1.sub hX'
  have hr : HasDerivAt (fun t : ℝ => ρ (X u + t * v.1 + (u - X u + t * v.2.1)))
      (deriv ρ u * (v.1 + v.2.1)) 0 :=
    ((hρs.differentiable (by simp) u).hasDerivAt).comp_of_eq 0 hx hu0
  set S : ℝ → ℝ × ℝ × ℝ := fun t =>
    axisShear X (X u + t * v.1, u - X u + t * v.2.1, t * v.2.2) with hS
  have hS' : HasDerivAt S (v.1 + v.2.1, v.1 - deriv X u * (v.1 + v.2.1), v.2.2) 0 :=
    hx.prodMk (hb.prodMk h3)
  have hang : HasDerivAt (fun t => axisAngle ρ α δ (S t)) _ 0 :=
    ((contDiff_axisAngle (δ := δ) hρs hα).differentiable (by simp)
      (S 0)).hasFDerivAt.comp_hasDerivAt 0 hS'
  have hb' := (hb.mul hang.cos).add ((hr.mul h3).mul hang.sin)
  have hz' := (h3.mul hang.cos).sub ((hb.mul hang.sin).div hr (by rw [← hu0]; exact (hρ u).ne'))
  have hT := (hb'.add hX').prodMk (((hx.sub hb').sub hX').prodMk hz')
  have hF := ((contDiff_axisTurn (δ := δ) hX hρs hρ hα).differentiable (by simp)
    (X u, u - X u, 0)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  have e0 : S 0 = (u, 0, 0) := by simp [hS, axisShear]
  refine (hF.unique (hT.congr_of_eventuallyEq (Eventually.of_forall fun t => rfl))).trans ?_
  simp only [Pi.mul_apply, e0, hA0, zero_mul, add_zero, mul_zero, zero_add]
  have hne := (hρ u).ne'
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [hu]
  field_simp

end FieldTheoryResults.DGGPR

end
