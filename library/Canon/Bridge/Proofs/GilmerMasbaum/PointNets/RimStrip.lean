/-
Strips of the surface along the rim and the collar over them.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.StandardPair.Sectors
import Canon.Other.Proofs.Lemmas.Manifold.Cylinder

/-!
# A strip along the rim and the collar over it

The standard collar read on a surface takes the depths over a strip of the surface about an
interval of the rim to coordinates of space: the axis of the strip with the depth gives the points
`(s y, y, 1/2)` of the rays, the radius falling strictly with the depth, and the third direction of
the strip can be chosen so that it points up there.

## Main definitions

* `GilmerMasbaum.stripCollar`: the collar over a strip.

## Main results

* `GilmerMasbaum.contDiff_rimRadius`, `GilmerMasbaum.deriv_rimRadius_neg`,
  `GilmerMasbaum.deriv_sectorHeight_neg`.
* `GilmerMasbaum.stripCollar_rim`: the collar over the axis.
* `GilmerMasbaum.exists_rimStrip`: the strip.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace GilmerMasbaum

open Canon (standardHandlebodyUnion openUnitInterval)
open Canon.HandlebodyProfile (Surface edge bump contDiff_bump)
open Canon.StandardPair (height contMDiff_height)
open Canon.BHMVPlanar (rimPoint)

variable {g : ℕ}

/-! ### The radius of a depth -/

/-- The radius is smooth in the depth. -/
theorem contDiff_rimRadius (g : ℕ) : ContDiff ℝ ∞ (rimRadius g) := by
  have h : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun w =>
      (Canon.StandardCollar.collar g (rimPoint g 0, height w) : EuclideanSpace ℝ (Fin 3)) :=
    contMDiff_subtype_val.comp ((Canon.StandardCollar.contMDiff_collar g).comp
      (contMDiff_const.prodMk contMDiff_height))
  exact (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp
    (contMDiff_iff_contDiff.1 h)

/-- The radius falls strictly with the depth, to first order. -/
theorem deriv_rimRadius_neg (g : ℕ) (w : ℝ) : deriv (rimRadius g) w < 0 := by
  have hle : deriv (rimRadius g) w ≤ 0 := Antitone.deriv_nonpos fun a b h => rimRadius_le h
  refine hle.lt_of_ne fun h0 => ?_
  have hr : HasDerivAt (rimRadius g) 0 w :=
    h0 ▸ ((contDiff_rimRadius g).differentiable (by simp) w).hasDerivAt
  have hL : Differentiable ℝ (rayLevel g) := by
    have hb := contDiff_bump.differentiable (n := ∞) (by simp)
    unfold rayLevel
    fun_prop
  have h1 : HasDerivAt (rayLevel g ∘ rimRadius g) 0 w := by
    simpa using (hL _).hasDerivAt.comp w hr
  have hs := Real.hasDerivAt_sigmoid (-w)
  have h2 : HasDerivAt (fun u => Canon.StandardCollar.level g * (1 - Real.sigmoid (-u)))
      (Canon.StandardCollar.level g * (Real.sigmoid (-w) * (1 - Real.sigmoid (-w)))) w := by
    have := (((hs.comp w (hasDerivAt_neg w)).const_sub 1).const_mul
      (Canon.StandardCollar.level g))
    refine this.congr_deriv ?_
    ring
  have he : rayLevel g ∘ rimRadius g =
      fun u => Canon.StandardCollar.level g * (1 - Real.sigmoid (-u)) :=
    funext fun u => (rimRadius_spec g u).2.2.2
  have := h1.unique (he ▸ h2)
  exact (mul_pos (Canon.StandardCollar.level_spec g).1 (mul_pos (Real.sigmoid_pos _)
    (sub_pos.2 (Real.sigmoid_lt_one _)))).ne this

/-- The crossing height falls strictly with the depth, to first order. -/
theorem deriv_sectorHeight_neg (g : ℕ) (s w : ℝ) :
    deriv (fun u => sectorHeight g u s) w < 0 := by
  simp only [sectorHeight, deriv_div_const]
  exact div_neg_of_neg_of_pos (deriv_rimRadius_neg g w) (sqrt_one_add_sq_pos s)

/-! ### The collar over a strip -/

variable {S : BordismB.ClosedOrientedManifold 2}
  (e : S.toOther.reverse.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Surface g)

/-- The collar over a strip: along the strip, with the depth reversed as the second coordinate. -/
def stripCollar (χ : EuclideanSpace ℝ (Fin 2) → S.carrier) (q : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  lineCollar (rimCollar e) (-(q 1), χ !₂[q 0, q 2])

variable {e} {χ : EuclideanSpace ℝ (Fin 2) → S.carrier}

/-- **The collar over the axis of a strip along the rim** is the rays. -/
theorem stripCollar_rim {s : ℝ} (hχ : e (χ !₂[s, 0]) = rimPoint g s) (y : ℝ) :
    stripCollar e χ !₂[s, y, 0] = rayPoint s (rimRadius g (-y)) := by
  simpa [stripCollar] using lineCollar_rimCollar e hχ (-y)

section

variable (he : Canon.IsOrientationPreserving S.toOther.reverse.orientation
    (Canon.StandardCollar.orientation g) e)

include he

/-- The collar over a strip is smooth. -/
theorem contDiff_stripCollar (hχ : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ χ) :
    ContDiff ℝ ∞ (stripCollar e χ) := by
  have h0 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun q : EuclideanSpace ℝ (Fin 3) => -(q 1) :=
    ((EuclideanSpace.proj (1 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.neg).contMDiff
  have h1 : ContMDiff (𝓡 3) (𝓡 2) ∞ fun q : EuclideanSpace ℝ (Fin 3) =>
      (!₂[q 0, q 2] : EuclideanSpace ℝ (Fin 2)) :=
    (contDiff_piLp' 2 fun i => by
      fin_cases i
      · exact (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
      · exact (EuclideanSpace.proj (2 : Fin 3) :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff).contMDiff
  exact contMDiff_iff_contDiff.1 ((contMDiff_lineCollar (isBoundaryCollar_rimCollar e he)).comp
    (h0.prodMk (hχ.contMDiff.comp h1)))

/-- The collar over a strip is immersed. -/
theorem injective_fderiv_stripCollar (hχ : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ χ)
    (q : EuclideanSpace ℝ (Fin 3)) : Injective (fderiv ℝ (stripCollar e χ) q) := by
  let k₀ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    -(EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
  let k₁ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi ![(EuclideanSpace.proj (0 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ), EuclideanSpace.proj (2 : Fin 3)])
  have hk : ∀ v, k₁ v = !₂[v 0, v 2] := fun v => by
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [k₁]
  have hf : stripCollar e χ = lineCollar (rimCollar e) ∘ fun v => (k₀ v, χ (k₁ v)) :=
    funext fun v => by simp [stripCollar, k₀, hk]
  have hl := isLocalDiffeomorph_lineCollar (isBoundaryCollar_rimCollar e he)
  have d0 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) k₀ q := k₀.contMDiff.mdifferentiableAt one_ne_zero
  have d1 : MDifferentiableAt (𝓡 3) (𝓡 2) (χ ∘ k₁) q :=
    (hχ.contMDiff.mdifferentiableAt (by simp)).comp q (k₁.contMDiff.mdifferentiableAt one_ne_zero)
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [← mfderiv_eq_fderiv, hf] at hv
  have hcomp := mfderiv_comp q (g := lineCollar (rimCollar e)) (f := fun v => (k₀ v, (χ ∘ k₁) v))
    ((contMDiff_lineCollar (isBoundaryCollar_rimCollar e he)).mdifferentiableAt (by simp))
    (d0.prodMk d1)
  have hv' := (hl _).mfderivToContinuousLinearEquiv (by simp) |>.injective
    (((DFunLike.congr_fun hcomp v).symm.trans hv).trans (map_zero _).symm)
  erw [mfderiv_prodMk d0 d1] at hv'
  obtain ⟨ha, hb⟩ := Prod.mk.inj hv'
  erw [mfderiv_eq_fderiv, k₀.fderiv] at ha
  erw [mfderiv_comp q (hχ.contMDiff.mdifferentiableAt (by simp))
    (k₁.contMDiff.mdifferentiableAt one_ne_zero)] at hb
  have hb' := (hχ _).mfderivToContinuousLinearEquiv (by simp) |>.injective
    (hb.trans (map_zero _).symm)
  erw [mfderiv_eq_fderiv, k₁.fderiv] at hb'
  have h1 : k₁ v = (0 : EuclideanSpace ℝ (Fin 2)) := hb'
  have h0 : k₀ v = 0 := ha
  rw [hk] at h1
  ext i
  fin_cases i
  · simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h1
  · simpa [k₀] using h0
  · simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) h1

/-- The derivative of the collar over a strip is invertible. -/
theorem det_fderiv_stripCollar_ne_zero (hχ : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ χ)
    (q : EuclideanSpace ℝ (Fin 3)) : (fderiv ℝ (stripCollar e χ) q).det ≠ 0 :=
  (LinearMap.isUnit_det _ (LinearMap.isUnit_iff_ker_eq_bot _ |>.2
    (LinearMap.ker_eq_bot.2 (injective_fderiv_stripCollar he hχ q)))).ne_zero

end

/-- The determinant of a continuous linear map of space in its coordinates. -/
theorem det_eq_det_coords (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
    L.det = (Matrix.of fun i j => L (EuclideanSpace.single j 1) i).det := by
  rw [ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  congr 1

/-- **The third direction over the axis.**  Where the collar over a strip has positive determinant
on the axis, which runs along the rim, the third direction of the strip points up. -/
theorem stripCollar_up (hC : ContDiff ℝ ∞ (stripCollar e χ)) {lo hi : ℝ}
    (hχ : ∀ s ∈ Ioo lo hi, e (χ !₂[s, 0]) = rimPoint g s) {s : ℝ} (hs : s ∈ Ioo lo hi) (y : ℝ)
    (hdet : 0 < (fderiv ℝ (stripCollar e χ) !₂[s, y, 0]).det) :
    0 < fderiv ℝ (stripCollar e χ) !₂[s, y, 0] (EuclideanSpace.single 2 1) 2 := by
  set q : EuclideanSpace ℝ (Fin 3) := !₂[s, y, 0] with hq
  set D := fderiv ℝ (stripCollar e χ) q with hD
  have hcol : ∀ (j k : Fin 3) (f : ℝ → ℝ) (d : ℝ),
      (∀ᶠ t in 𝓝 (0 : ℝ), stripCollar e χ (q + t • EuclideanSpace.single j (1 : ℝ)) k = f t) →
      HasDerivAt f d 0 → D (EuclideanSpace.single j 1) k = d := by
    intro j k f d hf hd
    have hL : HasDerivAt (fun t : ℝ => q + t • EuclideanSpace.single j (1 : ℝ))
        (EuclideanSpace.single j (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const _).const_add q
    have h := ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp
      (q + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ))
      ((hC.differentiable (by simp)) _).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hL
    have := h.unique (hd.congr_of_eventuallyEq hf)
    simpa [D] using this
  have he0 : ∀ t : ℝ, q + t • EuclideanSpace.single 0 (1 : ℝ) = !₂[s + t, y, 0] := fun t =>
    PiLp.ext fun i => by fin_cases i <;> simp [q]
  have he1 : ∀ t : ℝ, q + t • EuclideanSpace.single 1 (1 : ℝ) = !₂[s, y + t, 0] := fun t =>
    PiLp.ext fun i => by fin_cases i <;> simp [q]
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), s + t ∈ Ioo lo hi :=
    ((continuous_const.add continuous_id).tendsto (0 : ℝ)).eventually
      (isOpen_Ioo.mem_nhds (by simpa using hs))
  set r := rimRadius g (-y) with hr
  set r' := deriv (rimRadius g) (-y) with hr'
  set c := √(1 + s ^ 2) with hc
  have hc0 : 0 < c := sqrt_one_add_sq_pos s
  have hc2 : c ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
  have hsq : HasDerivAt (fun t : ℝ => √(1 + (s + t) ^ 2)) (s / c) 0 := by
    have := ((((hasDerivAt_id (0 : ℝ)).const_add s).pow 2).const_add 1).sqrt
      (show 1 + (s + 0) ^ 2 ≠ 0 by positivity)
    refine this.congr_deriv ?_
    simp [hc]
    field_simp
  have hR : HasDerivAt (fun t : ℝ => rimRadius g (-(y + t))) (-r') 0 := by
    have := ((contDiff_rimRadius g).differentiable (by simp) (-(y + (0 : ℝ)))).hasDerivAt.comp
      (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add y).neg
    refine this.congr_deriv ?_
    simp [hr']
  have h00 : D (EuclideanSpace.single 0 1) 0 = r / c ^ 3 := by
    refine hcol 0 0 (fun t => (s + t) * r / √(1 + (s + t) ^ 2)) _
      (hev.mono fun t ht => ?_) ?_
    · rw [he0, stripCollar_rim (hχ _ ht)]
      simp [rayPoint, hr]
    · refine ((((hasDerivAt_id (0 : ℝ)).const_add s).mul_const r).div hsq
        (by simpa using hc0.ne')).congr_deriv ?_
      simp only [add_zero, id_eq, one_mul, ← hc]
      field_simp
      linear_combination r * hc2
  have h10 : D (EuclideanSpace.single 0 1) 1 = -(r * s) / c ^ 3 := by
    refine hcol 0 1 (fun t => r / √(1 + (s + t) ^ 2)) _ (hev.mono fun t ht => ?_) ?_
    · rw [he0, stripCollar_rim (hχ _ ht)]
      simp [rayPoint, hr]
    · refine ((hasDerivAt_const (0 : ℝ) r).div hsq (by simpa using hc0.ne')).congr_deriv ?_
      simp only [add_zero, ← hc]
      field_simp
      ring
  have h20 : D (EuclideanSpace.single 0 1) 2 = 0 := by
    refine hcol 0 2 (fun _ => 1 / 2) _ (hev.mono fun t ht => ?_) (hasDerivAt_const _ _)
    rw [he0, stripCollar_rim (hχ _ ht)]
    simp [rayPoint]
  have h01 : D (EuclideanSpace.single 1 1) 0 = -r' * s / c := by
    refine hcol 1 0 (fun t => s * rimRadius g (-(y + t)) / c) _ (.of_forall fun t => ?_) ?_
    · rw [he1, stripCollar_rim (hχ _ hs)]
      simp [rayPoint, hc]
    · refine ((hR.const_mul s).div_const c).congr_deriv ?_
      ring
  have h11 : D (EuclideanSpace.single 1 1) 1 = -r' / c := by
    refine hcol 1 1 (fun t => rimRadius g (-(y + t)) / c) _ (.of_forall fun t => ?_)
      (hR.div_const c)
    rw [he1, stripCollar_rim (hχ _ hs)]
    simp [rayPoint, hc]
  have h21 : D (EuclideanSpace.single 1 1) 2 = 0 := by
    refine hcol 1 2 (fun _ => 1 / 2) _ (.of_forall fun t => ?_) (hasDerivAt_const _ _)
    rw [he1, stripCollar_rim (hχ _ hs)]
    simp [rayPoint]
  rw [det_eq_det_coords, Matrix.det_fin_three] at hdet
  simp only [Matrix.of_apply, h00, h10, h20, h01, h11, h21, mul_zero, sub_zero,
    add_zero] at hdet
  have hplane : 0 < r / c ^ 3 * (-r' / c) - -r' * s / c * (-(r * s) / c ^ 3) := by
    have : r / c ^ 3 * (-r' / c) - -r' * s / c * (-(r * s) / c ^ 3) = r * -r' / c ^ 2 := by
      field_simp
      linear_combination (r * r') * hc2
    rw [this]
    exact div_pos (mul_pos (rimRadius_spec g _).1 (neg_pos.2 (deriv_rimRadius_neg g _)))
      (by positivity)
  refine pos_of_mul_pos_right ?_ hplane.le
  rw [sub_mul]
  linarith

/-- **A strip along the rim.**  About an interval of slopes there is a strip of the surface along
the rim over which the collar has positive determinant, so that its third direction points up
over the axis. -/
theorem exists_rimStrip
    (he : Canon.IsOrientationPreserving S.toOther.reverse.orientation
      (Canon.StandardCollar.orientation g) e) {lo hi : ℝ} (hlh : lo < hi) :
    ∃ χ : EuclideanSpace ℝ (Fin 2) → S.carrier,
      IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ χ ∧ Injective χ ∧
      (∀ s ∈ Icc lo hi, e (χ !₂[s, 0]) = rimPoint g s) ∧
      ContDiff ℝ ∞ (stripCollar e χ) ∧
      (∀ q, 0 < (fderiv ℝ (stripCollar e χ) q).det) ∧
      ∀ s ∈ Icc lo hi, ∀ y,
        0 < fderiv ℝ (stripCollar e χ) !₂[s, y, 0] (EuclideanSpace.single 2 1) 2 := by
  set m := (lo + hi) / 2 with hm
  set h := (hi - lo) / 2 + 1 with hh
  have h0 : 0 < h := by linarith
  have hσ : ContDiff ℝ ∞ fun t : ℝ => m + h * t := by fun_prop
  have hd : ∀ t : ℝ, deriv (fun u : ℝ => m + h * u) t = h := fun t =>
    (((hasDerivAt_id t).const_mul h).const_add m).deriv.trans (mul_one h)
  obtain ⟨E, hE, hEi, -, hEγ⟩ := Canon.HandlebodyProfile.exists_strip
    (γ := fun t => rimPoint g (m + h * t)) (contMDiff_rimPoint_comp hσ).contMDiffOn
    (fun t ht => mfderivWithin_rimPoint_comp_ne_zero hσ ht (by rw [hd]; exact h0.ne'))
    (fun t _ u _ htu => by
      have := rimPoint_injective g htu
      exact mul_left_cancel₀ h0.ne' (add_left_cancel this))
    isOpen_univ (mapsTo_univ _ _)
  -- the plane, moved and possibly turned over
  let A : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun σ p =>
    !₂[(p 0 - m) / h, σ * p 1]
  have hA : ∀ σ, ContDiff ℝ ∞ (A σ) := fun σ => contDiff_piLp' 2 fun i => by
    fin_cases i
    · exact ((EuclideanSpace.proj (0 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.sub contDiff_const).div_const _
    · exact contDiff_const.mul
        (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  let Φ : ∀ σ : ℝ, σ ≠ 0 → EuclideanSpace ℝ (Fin 2) ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ EuclideanSpace ℝ (Fin 2) :=
    fun σ hσ => {
      toFun := A σ
      invFun := fun p => !₂[h * p 0 + m, p 1 / σ]
      left_inv := fun p => PiLp.ext fun i => by
        fin_cases i <;> simp [A, mul_div_cancel₀ _ h0.ne', mul_div_cancel_left₀ _ hσ]
      right_inv := fun p => PiLp.ext fun i => by fin_cases i <;> simp [A] <;> field_simp
      contMDiff_toFun := (hA σ).contMDiff
      contMDiff_invFun := (contDiff_piLp' 2 fun i => by
        fin_cases i
        · exact (contDiff_const.mul (EuclideanSpace.proj (0 : Fin 2) :
            EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff).add contDiff_const
        · exact (EuclideanSpace.proj (1 : Fin 2) :
            EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.div_const _).contMDiff }
  let χ : ℝ → EuclideanSpace ℝ (Fin 2) → S.carrier := fun σ p => e.symm (E (A σ p))
  have hχ : ∀ σ, σ ≠ 0 → IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (χ σ) := fun σ hσ =>
    e.symm.isLocalDiffeomorph.comp (hE.comp (Φ σ hσ).isLocalDiffeomorph)
  have hχi : ∀ σ, σ ≠ 0 → Injective (χ σ) := fun σ hσ =>
    (EquivLike.injective e.symm).comp (hEi.comp (Φ σ hσ).injective)
  have hax : ∀ σ, ∀ s ∈ Icc (lo - 1) (hi + 1), e (χ σ !₂[s, 0]) = rimPoint g s := by
    intro σ s hs
    have ht : (s - m) / h ∈ Icc (-1 : ℝ) 1 :=
      ⟨(le_div_iff₀ h0).2 (by linarith [hs.1]), (div_le_one h0).2 (by linarith [hs.2])⟩
    have hA0 : A σ !₂[s, 0] = EuclideanSpace.single 0 ((s - m) / h) :=
      PiLp.ext fun i => by fin_cases i <;> simp [A]
    have := hEγ _ ht
    rw [← hA0] at this
    refine (e.apply_symm_apply _).trans (this.trans ?_)
    rw [mul_div_cancel₀ _ h0.ne', add_sub_cancel]
  -- turning over changes the sign
  let T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi ![(EuclideanSpace.proj (0 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ), EuclideanSpace.proj (1 : Fin 3),
        -(EuclideanSpace.proj (2 : Fin 3))])
  have hT : ∀ v, T v = !₂[v 0, v 1, -(v 2)] := fun v =>
    PiLp.ext fun i => by fin_cases i <;> simp [T]
  have hflip : stripCollar e (χ (-1)) = stripCollar e (χ 1) ∘ T := funext fun v => by
    simp [stripCollar, χ, A, hT]
  have hsign : ∀ q, (fderiv ℝ (stripCollar e (χ (-1))) q).det =
      -(fderiv ℝ (stripCollar e (χ 1)) (T q)).det := fun q => by
    rw [hflip, fderiv_comp q ((contDiff_stripCollar he (hχ 1 one_ne_zero)).differentiable
      (by simp) _) T.differentiableAt, T.fderiv]
    have hdetT : T.det = -1 := by
      rw [det_eq_det_coords, Matrix.det_fin_three]
      simp [hT]
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
      at hdetT ⊢
    rw [hdetT, mul_neg_one]
  have hcont : Continuous fun q => (fderiv ℝ (stripCollar e (χ 1)) q).det := by
    have hc := (contDiff_stripCollar he (hχ 1 one_ne_zero)).continuous_fderiv (by simp)
    simp only [det_eq_det_coords, Matrix.det_fin_three, Matrix.of_apply]
    fun_prop
  obtain ⟨σ, hσ, hpos⟩ : ∃ σ, σ ≠ 0 ∧ ∀ q, 0 < (fderiv ℝ (stripCollar e (χ σ)) q).det := by
    have hne := fun q => det_fderiv_stripCollar_ne_zero he (hχ 1 one_ne_zero) q
    by_cases hp : ∀ q, 0 < (fderiv ℝ (stripCollar e (χ 1)) q).det
    · exact ⟨1, one_ne_zero, hp⟩
    push Not at hp
    obtain ⟨q₀, hq₀⟩ := hp
    refine ⟨-1, by norm_num, fun q => ?_⟩
    rw [hsign, neg_pos]
    by_contra! hge
    obtain ⟨x, hx⟩ := intermediate_value_univ q₀ (T q) hcont ⟨hq₀, hge⟩
    exact hne x hx
  refine ⟨χ σ, hχ σ hσ, hχi σ hσ, fun s hs => hax σ s ⟨by linarith [hs.1], by linarith [hs.2]⟩,
    contDiff_stripCollar he (hχ σ hσ), hpos, fun s hs y => ?_⟩
  exact stripCollar_up (contDiff_stripCollar he (hχ σ hσ))
    (fun t ht => hax σ t (Ioo_subset_Icc_self ht))
    ⟨by linarith [hs.1], by linarith [hs.2]⟩ y (hpos _)

end GilmerMasbaum

end
