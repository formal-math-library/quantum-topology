/-
Coordinates at the end of an arc of a bottom-top tangle.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.Regularise.Immersed
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.PlacedTangle

/-!
# Coordinates at an end

At an end of an arc the cube has affine coordinates: the height above the face and the coordinate
of the end disc.  The tube of the arc is read in them from that end.

## Main definitions and results

* `FiniteTypeFoundations.RelativeKirby.endChart`
* `FiniteTypeFoundations.RelativeKirby.endParam`
* `FiniteTypeFoundations.RelativeKirby.endRead`
* `FiniteTypeFoundations.RelativeKirby.IsSoftTubes.arc_independent`
-/

open Set Filter Topology Metric Function
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations.RelativeKirby

variable {g f k : ℕ}

/-- The foot of an end, with the sign of the horizontal axis of its disc. -/
private def footScale (a : ArcIndex g f) (b : Bool) : ℝ :=
  ArcIndex.footWidth a * (if ArcIndex.rightEnd a b then 1 else -1)

private theorem footScale_ne_zero (a : ArcIndex g f) (b : Bool) : footScale a b ≠ 0 :=
  mul_ne_zero (ArcIndex.footWidth_pos a).ne' (by split_ifs <;> norm_num)

private theorem faceHeight_mul_self (top : Bool) : faceHeight top * faceHeight top = 1 := by
  cases top <;> simp [faceHeight]

/-- The linear part of the coordinates at an end. -/
def endLinear (a : ArcIndex g f) (b : Bool) : (ℝ × ℂ) ≃L[ℝ] Space :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => !₂[footScale a b * p.2.im, -(p.2.re / 12),
        -faceHeight (ArcIndex.isTop a) * p.1]
      invFun := fun x => (-faceHeight (ArcIndex.isTop a) * x 2, ⟨-12 * x 1, x 0 / footScale a b⟩)
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x => by ext i; fin_cases i <;> simp <;> ring
      left_inv := fun p => by
        have h := faceHeight_mul_self (ArcIndex.isTop a)
        refine Prod.ext ?_ (Complex.ext ?_ ?_)
        · simp [← mul_assoc, h]
        · simp; ring
        · simp [footScale_ne_zero a b]
      right_inv := fun x => by
        have h := faceHeight_mul_self (ArcIndex.isTop a)
        ext i
        fin_cases i
        · simp [mul_div_cancel₀ _ (footScale_ne_zero a b)]
        · simp; ring
        · simp [← mul_assoc, h] }

/-- The affine coordinates at an end: the height above the face and the coordinate of the disc. -/
def endChart (a : ArcIndex g f) (b : Bool) : ℝ × ℂ ≃ₜ Space :=
  (endLinear a b).toHomeomorph.trans (Homeomorph.addRight (flatEnd a b 0))

theorem endChart_apply (a : ArcIndex g f) (b : Bool) (p : ℝ × ℂ) :
    endChart a b p = flatEnd a b p.2 + p.1 • inward a := by
  show !₂[footScale a b * p.2.im, -(p.2.re / 12), -faceHeight (ArcIndex.isTop a) * p.1] +
    flatEnd a b 0 = _
  ext i
  fin_cases i <;> simp [flatEnd, inward, footScale] <;> (try split_ifs) <;> ring

theorem endChart_zero (a : ArcIndex g f) (b : Bool) (w : ℂ) :
    endChart a b (0, w) = flatEnd a b w := by
  rw [endChart_apply, zero_smul, add_zero]

/-- What is in the open cube is above the face. -/
theorem height_pos_of_mem_openCube {a : ArcIndex g f} {b : Bool} {p : ℝ × ℂ}
    (h : endChart a b p ∈ openCube) : 0 < p.1 := by
  have h2 := h.2.2
  rw [endChart_apply] at h2
  cases hT : ArcIndex.isTop a <;> simp [flatEnd, inward, faceHeight, hT, abs_lt] at h2 <;>
    linarith [h2.1, h2.2]

theorem hasFDerivAt_endChart (a : ArcIndex g f) (b : Bool) (p : ℝ × ℂ) :
    HasFDerivAt (endChart a b) (endLinear a b : ℝ × ℂ →L[ℝ] Space) p :=
  (endLinear a b).hasFDerivAt.add_const _

theorem contDiff_endChart (a : ArcIndex g f) (b : Bool) : ContDiff ℝ ∞ (endChart a b) :=
  ((endLinear a b).contDiff.add contDiff_const :)

theorem contDiff_endChart_symm (a : ArcIndex g f) (b : Bool) :
    ContDiff ℝ ∞ (endChart a b).symm :=
  ((endLinear a b).symm.contDiff.comp (contDiff_id.add contDiff_const) :)

/-- The parameters of a tube read from an end. -/
def endParam (b : Bool) (p : ℝ × ℂ) : ℝ × ℂ :=
  (if b then 1 - p.1 else p.1, p.2)

/-- The linear part of `endParam`. -/
def endParamLinear (b : Bool) : ℝ × ℂ →L[ℝ] ℝ × ℂ :=
  ((if b then (-1 : ℝ) else 1) • ContinuousLinearMap.fst ℝ ℝ ℂ).prod (ContinuousLinearMap.snd ℝ ℝ ℂ)

theorem endParam_endParam (b : Bool) (p : ℝ × ℂ) : endParam b (endParam b p) = p := by
  cases b <;> simp [endParam]

theorem contDiff_endParam (b : Bool) : ContDiff ℝ ∞ (endParam b) := by
  cases b
  · exact contDiff_fst.prodMk contDiff_snd
  · exact (contDiff_const.sub contDiff_fst).prodMk contDiff_snd

theorem hasFDerivAt_endParam (b : Bool) (p : ℝ × ℂ) :
    HasFDerivAt (endParam b) (endParamLinear b) p := by
  cases b
  · refine (hasFDerivAt_fst.prodMk hasFDerivAt_snd).congr_fderiv ?_
    simp [endParamLinear]
  · refine ((hasFDerivAt_fst.const_sub 1).prodMk hasFDerivAt_snd).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    simp [endParamLinear]

theorem endParamLinear_apply (b : Bool) (t : ℝ) (w : ℂ) :
    endParamLinear b (t, w) = ((if b then (-1 : ℝ) else 1) * t, w) := rfl

theorem endParam_mem_Icc {b : Bool} {t : ℝ} (w : ℂ) (ht : t ∈ Icc (0 : ℝ) 1) :
    (endParam b (t, w)).1 ∈ Icc (0 : ℝ) 1 := by
  cases b
  · exact ht
  · exact ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩

/-- The tube read at an end, in the coordinates there. -/
def endRead (a : ArcIndex g f) (b : Bool) (K : ℝ × ℂ → Space) (p : ℝ × ℂ) : ℝ × ℂ :=
  (endChart a b).symm (K (endParam b p))

/-- The tube with given reading at an end. -/
def endWrite (a : ArcIndex g f) (b : Bool) (F : ℝ × ℂ → ℝ × ℂ) (p : ℝ × ℂ) : Space :=
  endChart a b (F (endParam b p))

theorem endWrite_endRead (a : ArcIndex g f) (b : Bool) (K : ℝ × ℂ → Space) :
    endWrite a b (endRead a b K) = K :=
  funext fun p => by simp [endWrite, endRead, endParam_endParam]

theorem endRead_endWrite (a : ArcIndex g f) (b : Bool) (F : ℝ × ℂ → ℝ × ℂ) :
    endRead a b (endWrite a b F) = F :=
  funext fun p => by simp [endWrite, endRead, endParam_endParam]

/-- The derivative of a tube from that of its reading. -/
theorem fderiv_endWrite {a : ArcIndex g f} {b : Bool} {F : ℝ × ℂ → ℝ × ℂ} {p : ℝ × ℂ}
    (hF : DifferentiableAt ℝ F (endParam b p)) (v : ℝ × ℂ) :
    fderiv ℝ (endWrite a b F) p v =
      endLinear a b (fderiv ℝ F (endParam b p) (endParamLinear b v)) := by
  have h : HasFDerivAt (endWrite a b F) ((endLinear a b : ℝ × ℂ →L[ℝ] Space).comp
      ((fderiv ℝ F (endParam b p)).comp (endParamLinear b))) p :=
    (hasFDerivAt_endChart a b _).comp p (hF.hasFDerivAt.comp p (hasFDerivAt_endParam b p))
  rw [h.fderiv]
  rfl

/-- Smoothness of a tube from that of its reading. -/
theorem contDiffAt_endWrite {a : ArcIndex g f} {b : Bool} {F : ℝ × ℂ → ℝ × ℂ} {p : ℝ × ℂ}
    (hF : ContDiffAt ℝ ∞ F (endParam b p)) : ContDiffAt ℝ ∞ (endWrite a b F) p :=
  (contDiff_endChart a b).contDiffAt.comp p (hF.comp p (contDiff_endParam b).contDiffAt)

/-- Smoothness of a reading from that of the tube. -/
theorem contDiffAt_endRead {a : ArcIndex g f} {b : Bool} {K : ℝ × ℂ → Space} {p : ℝ × ℂ}
    (hK : ContDiffAt ℝ ∞ K (endParam b p)) : ContDiffAt ℝ ∞ (endRead a b K) p :=
  (contDiff_endChart_symm a b).contDiffAt.comp p (hK.comp p (contDiff_endParam b).contDiffAt)

/-- A map of the parameters that is the core of a curve of the box has its velocity. -/
theorem fderiv_core {T : TangleB (g + f) k} {γ : ℝ → ℝ × ℝ × ℝ} {K : ℝ × ℂ → Space} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hγ : DifferentiableAt ℝ γ t) (hK : DifferentiableAt ℝ K (t, 0))
    (he : ∀ r ∈ Icc (0 : ℝ) 1, K (r, 0) = boxToCube T (γ r)) :
    fderiv ℝ K (t, 0) (1, 0) = boxToCubeLinear T (deriv γ t) := by
  have hl : HasDerivAt (fun r : ℝ => ((r, 0) : ℝ × ℂ)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t 0)
  exact (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv _
    (hK.hasFDerivAt.comp_hasDerivAt t hl).hasDerivWithinAt
    ((hasDerivAt_boxToCube hγ).hasDerivWithinAt.congr_of_mem (fun r hr => he r hr) ht)

/-- A map that has along the curve the framing up to a positive factor and a tangent vector keeps
the two directions independent. -/
theorem independent_of_framing {T : TangleB (g + f) k} {u v : ℝ × ℝ × ℝ} {x y : Space} {c d : ℝ}
    (hu : u ≠ 0) (hv : ∀ r : ℝ, v ≠ r • u) (hc : 0 < c) (hx : x = boxToCubeLinear T u)
    (hy : y = c • boxToCubeLinear T v + d • boxToCubeLinear T u) :
    LinearIndependent ℝ ![x, y] := by
  refine LinearIndependent.pair_iff.2 fun p q e => ?_
  rw [hx, hy, smul_add, smul_smul, smul_smul] at e
  obtain ⟨e1, e2⟩ := LinearIndependent.pair_iff.1 (linearIndependent_boxToCubeLinear (T := T) hu hv)
    (p + q * d) (q * c) (by rw [add_smul, ← e]; abel)
  have hq : q = 0 := (mul_eq_zero.1 e2).resolve_right hc.ne'
  exact ⟨by simpa [hq] using e1, hq⟩

namespace IsSoftTubes

variable {S : FramedTangleB (g + f) k} {B : BottomTopTangle g f}
  {K : ArcIndex g f → ℝ × ℂ → Space} {J : Fin k → ℝ × ℂ → Space}

/-- The velocity of the core of an arc, its ends included. -/
theorem fderiv_arc (h : IsSoftTubes S B K J) (a : ArcIndex g f) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : fderiv ℝ (K a) (t, 0) (1, 0) =
      boxToCubeLinear S.toTangleB (deriv (S.arc (finSumFinEquiv a)) t) :=
  fderiv_core ht ((S.arc_contDiff _).differentiable (by simp) t)
    ((h.arc_core a t ht).1.self_of_nhds.differentiableAt (by simp))
    fun r hr => (h.arc_core a r hr).2.1

/-- The framing of an arc, its ends included. -/
theorem fderiv_arc_framing (h : IsSoftTubes S B K J) (a : ArcIndex g f) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : ∃ c d : ℝ, 0 < c ∧ fderiv ℝ (K a) (t, 0) (0, 1) =
      c • boxToCubeLinear S.toTangleB (S.arcFrame (finSumFinEquiv a) t) +
        d • boxToCubeLinear S.toTangleB (deriv (S.arc (finSumFinEquiv a)) t) := by
  obtain ⟨c, d, hc, hd⟩ := (h.arc_core a t ht).2.2
  refine ⟨c, d, hc, hd.trans ?_⟩
  rw [(hasDerivAt_boxToCube ((S.arc_contDiff _).differentiable (by simp) t)).deriv]

/-- Along all of an arc the directions of the core and of the framing are independent. -/
theorem arc_independent (h : IsSoftTubes S B K J) (a : ArcIndex g f) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![fderiv ℝ (K a) (t, 0) (1, 0), fderiv ℝ (K a) (t, 0) (0, 1)] := by
  obtain ⟨c, d, hc, hd⟩ := h.fderiv_arc_framing a ht
  exact independent_of_framing (S.arc_deriv_ne_zero _ t ht) (S.arcFrame_not_tangent _ t ht) hc
    (h.fderiv_arc a ht) hd

end IsSoftTubes

end FiniteTypeFoundations.RelativeKirby

end
