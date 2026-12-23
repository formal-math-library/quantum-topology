/-
The exchange of two columns seen in the plane of the bottoms of the cones.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Pattern.CrossMove.Twist
import Canon.Lemmas.BordismPresentation.GenusZero.Motion.DiscMotion

/-!
# An exchange at the bottom

In the plane of the bottoms of the cones, with thousandths for unit about the middle of the finger
`1`, an exchange is the end of a motion that translates the discs of the strands along their
places by stages.

## Main definitions

* `Canon.CraneYetter.bottomPoint`, `bottomMap`: the plane and a motion of space seen in it;
* `Canon.CraneYetter.exchangeCentre`: the centres of the discs at a stage.

## Main results

* `Canon.CraneYetter.exists_bottomMotion`: the motion.
-/

open Set Function unitInterval
open BordismPresentation.GenusZero

noncomputable section

namespace Canon.CraneYetter

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A point of the plane of the bottoms about the finger `1`, in thousandths. -/
def bottomPoint (w : ℂ) : E :=
  !₂[16 + w.re / 1000, 383 / 16, w.im / 1000]

/-- The coordinates in that plane of a point of space. -/
def bottomCoord (v : E) : ℂ :=
  ⟨1000 * (v 0 - 16), 1000 * v 2⟩

theorem bottomCoord_bottomPoint (w : ℂ) : bottomCoord (bottomPoint w) = w := by
  apply Complex.ext <;> simp [bottomCoord, bottomPoint] <;> ring

theorem bottomPoint_bottomCoord {v : E} (h : v 1 = 383 / 16) :
    bottomPoint (bottomCoord v) = v := by
  ext i; fin_cases i <;> simp [bottomCoord, bottomPoint, h]

theorem continuous_bottomPoint : Continuous bottomPoint := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

theorem continuous_bottomCoord : Continuous bottomCoord := by
  have happ : ∀ i : Fin 3, Continuous fun v : E => v i := fun i => PiLp.continuous_apply 2 _ i
  have e : bottomCoord = fun v => ((1000 * (v 0 - 16) : ℝ) : ℂ) +
      ((1000 * v 2 : ℝ) : ℂ) * Complex.I := by
    funext v; apply Complex.ext <;> simp [bottomCoord]
  rw [e]
  fun_prop

theorem fingerPoint_bottom (z : ℂ) : fingerPoint 1 (z, -1) = bottomPoint (75 * z) := by
  ext i; fin_cases i <;> simp [fingerPoint, bottomPoint] <;> ring

/-- A motion of space that keeps the heights, seen in the plane of the bottoms. -/
def bottomMap (G : E ≃ₜ E) (h : ∀ v, G v 1 = v 1) : ℂ ≃ₜ ℂ where
  toFun w := bottomCoord (G (bottomPoint w))
  invFun w := bottomCoord (G.symm (bottomPoint w))
  left_inv w := by
    dsimp only
    rw [bottomPoint_bottomCoord (by rw [h]; simp [bottomPoint]), G.symm_apply_apply,
      bottomCoord_bottomPoint]
  right_inv w := by
    dsimp only
    rw [bottomPoint_bottomCoord, G.apply_symm_apply, bottomCoord_bottomPoint]
    conv_lhs => rw [← h (G.symm (bottomPoint w)), G.apply_symm_apply]
    simp [bottomPoint]
  continuous_toFun := continuous_bottomCoord.comp (G.continuous.comp continuous_bottomPoint)
  continuous_invFun := continuous_bottomCoord.comp (G.symm.continuous.comp continuous_bottomPoint)

theorem bottomPoint_bottomMap (G : E ≃ₜ E) (h : ∀ v, G v 1 = v 1) (w : ℂ) :
    bottomPoint (bottomMap G h w) = G (bottomPoint w) :=
  bottomPoint_bottomCoord (by rw [h]; simp [bottomPoint])

/-- The centre of the disc of the strand of a column at a stage of an exchange. -/
def exchangeCentre (p : Fin 3) (lay : Fin 4 → ℤ) (t : ℝ) (m : Fin 4) : ℂ :=
  ⟨1000 * (exchangePlace p lay m t).1, 1000 * (exchangePlace p lay m t).2⟩

theorem exchangeCentre_zero (p : Fin 3) (lay : Fin 4 → ℤ) (m : Fin 4) :
    exchangeCentre p lay 0 m = ⟨1000 * (strandPlace m).1, 1000 * (strandPlace m).2⟩ := by
  simp [exchangeCentre, exchangePlace, unitClamp_of_nonpos]

theorem exists_bottomMotion {p : Fin 3} {lay : Fin 4 → ℤ} (hp : IsSplitPair p lay) :
    ∃ F : I → ℂ ≃ₜ ℂ,
      IsDiscMotion 20000 4 (fun t => exchangeCentre p lay (unitClamp (2 * t))) F ∧
      ∀ w, crossMove hp (bottomPoint w) = bottomPoint (F 1 w) := by
  obtain ⟨Φ, hc, h0, hy, hfix, h1, hplace⟩ :=
    (exists_crossMove hp).choose_spec.2.2.2.2.2.2
  refine ⟨fun t => bottomMap (Φ t) (hy t),
    ⟨?_, ?_, fun t w hw => ?_, fun t m w hw => ?_⟩, fun w => ?_⟩
  · exact continuous_bottomCoord.comp (hc.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_bottomPoint.comp continuous_snd)))
  · ext w
    show bottomCoord (Φ ((0 : I) : ℝ) (bottomPoint w)) = w
    rw [show ((0 : I) : ℝ) = 0 from rfl, h0, bottomCoord_bottomPoint]
  · show bottomCoord (Φ t (bottomPoint w)) = w
    rw [hfix, bottomCoord_bottomPoint]
    by_contra! h
    simp [bottomPoint, abs_div] at h
    linarith [Complex.norm_le_abs_re_add_abs_im w, h.1, h.2, abs_nonneg w.re]
  · set a := w.re / 1000
    set b := w.im / 1000
    have ha : |a| ≤ 1 / 250 ∧ |b| ≤ 1 / 250 := by
      simp only [a, b, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000)]
      constructor <;> linarith [Complex.abs_re_le_norm w, Complex.abs_im_le_norm w]
    have e : bottomPoint (exchangeCentre p lay (unitClamp (2 * ((0 : I) : ℝ))) m + w) =
        !₂[16 + ((strandPlace m).1 + a), 383 / 16, (strandPlace m).2 + b] := by
      rw [show ((0 : I) : ℝ) = 0 from rfl, mul_zero, unitClamp_of_nonpos le_rfl,
        exchangeCentre_zero]
      ext i; fin_cases i <;> simp [bottomPoint, a, b] <;> ring
    show bottomCoord (Φ t _) = _
    rw [e, hplace m t a b ha.1 ha.2]
    apply Complex.ext <;> simp [bottomCoord, exchangeCentre, a, b] <;> ring
  · show crossMove hp _ = bottomPoint (bottomMap (Φ ((1 : I) : ℝ)) _ w)
    rw [bottomPoint_bottomMap, show ((1 : I) : ℝ) = 1 from rfl]
    exact (h1 _ (by simp [bottomPoint])).symm

end Canon.CraneYetter

end
