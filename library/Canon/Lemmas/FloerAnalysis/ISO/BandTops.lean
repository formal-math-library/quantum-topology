/-
The top generators of the pairs of waves of a band model.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandLens
import Canon.Lemmas.FloerAnalysis.ISO.BandModel

/-!
# Top generators of two waves

Two different waves in a band cross at the zeros of their difference.  At one of them the second
wave rises above the first in a positive band, and falls below it in a negative one; the two
lenses between the waves, as domains of discs, both start there.  These points are the top
generators of the pairs of a band quadruple.

## Main definitions

* `FloerAnalysis.Isotopy.waveArg`: the phase of the difference of two waves.
* `FloerAnalysis.Isotopy.topAngle`: the angle of the top crossing in a band.
* `FloerAnalysis.Isotopy.bandTop`: the top generator.
-/

open Set Function HeegaardFloer
open scoped Real

noncomputable section

namespace FloerAnalysis.Isotopy

/-- The phase of the wave `v' - v`. -/
def waveArg (v v' : ℝ × ℝ) : ℝ :=
  Complex.arg ⟨(v' - v).1, -(v' - v).2⟩

/-- The amplitude of the wave `v' - v`. -/
def waveNorm (v v' : ℝ × ℝ) : ℝ :=
  ‖(⟨(v' - v).1, -(v' - v).2⟩ : ℂ)‖

/-- The difference of two waves is a sine with their phase. -/
theorem wave_sub_eq_sin (v v' : ℝ × ℝ) (t : ℝ) :
    wave v' t - wave v t = waveNorm v v' * Real.sin (t - waveArg v v') := by
  rw [← wave_sub, waveNorm, waveArg, wave, Real.sin_sub]
  set c : ℂ := ⟨(v' - v).1, -(v' - v).2⟩ with hc
  rw [show (v' - v).1 = ‖c‖ * Real.cos c.arg from (Complex.norm_mul_cos_arg c).symm,
    show (v' - v).2 = -(‖c‖ * Real.sin c.arg) by rw [Complex.norm_mul_sin_arg c]; simp [hc]]
  ring

/-- Different waves have a positive amplitude. -/
theorem waveNorm_pos {v v' : ℝ × ℝ} (h : v ≠ v') : 0 < waveNorm v v' :=
  norm_pos_iff.2 fun h0 => h (Prod.ext
    (sub_eq_zero.1 (by simpa using congrArg Complex.re h0)).symm
    (sub_eq_zero.1 (by simpa [neg_eq_zero] using congrArg Complex.im h0)))

/-- The phase from the zero wave to a positive multiple of the sine is zero. -/
theorem waveArg_zero_sine {r : ℝ} (hr : 0 ≤ r) : waveArg 0 (r, 0) = 0 := by
  rw [waveArg, Complex.arg_eq_zero_iff]
  simpa using hr

/-- The phase from the zero wave to a sine with a phase is that phase up to multiples of `π`. -/
theorem sin_waveArg_sub {η : ℝ} (hη : η ≠ 0) (φ : ℝ) :
    Real.sin (waveArg 0 (η * Real.cos φ, -(η * Real.sin φ)) - φ) = 0 := by
  have h := wave_sub_eq_sin 0 (η * Real.cos φ, -(η * Real.sin φ))
    (waveArg 0 (η * Real.cos φ, -(η * Real.sin φ)))
  rw [sub_self (waveArg _ _), Real.sin_zero, mul_zero] at h
  have e : η * Real.sin (waveArg 0 (η * Real.cos φ, -(η * Real.sin φ)) - φ) = 0 := by
    rw [← h]
    simp [wave, Real.sin_sub]
    ring
  exact (mul_eq_zero.1 e).resolve_left hη

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {n : Type*} {G : n → ℝ × ℝ → S}

open Classical in
/-- The angle of the top crossing of `v` and `v'` in the band `k`. -/
def topAngle (G : n → ℝ × ℝ → S) (v v' : ℝ × ℝ) (k : n) : ℝ :=
  waveArg v v' + if IsPositiveAt (G k) 0 then 0 else π

/-- The waves agree at the top angle. -/
theorem wave_topAngle (v v' : ℝ × ℝ) (k : n) :
    wave v (topAngle G v v' k) = wave v' (topAngle G v v' k) := by
  have h := wave_sub_eq_sin v v' (topAngle G v v' k)
  rw [topAngle, add_sub_cancel_left] at h
  refine (sub_eq_zero.1 (h.trans ?_)).symm
  split_ifs <;> simp

open Classical in
/-- At the top the second wave rises in a positive band and falls in a negative one. -/
theorem hasDerivAt_topAngle (v v' : ℝ × ℝ) (k : n) :
    HasDerivAt (fun t => wave v' t - wave v t)
      ((if IsPositiveAt (G k) 0 then 1 else -1) * waveNorm v v') (topAngle G v v' k) := by
  have e : (fun t => wave v' t - wave v t) =
      fun t => waveNorm v v' * Real.sin (t - waveArg v v') := funext (wave_sub_eq_sin v v')
  rw [e]
  refine ((((hasDerivAt_id (topAngle G v v' k)).sub_const _).sin).const_mul _).congr_deriv ?_
  rw [id, topAngle, add_sub_cancel_left]
  split_ifs <;> simp [mul_comm]

/-- The top crossing of `v` and `v'` in the band `k`. -/
def topPoint (G : n → ℝ × ℝ → S) (v v' : ℝ × ℝ) (k : n) : S :=
  G k (topAngle G v v' k, wave v (topAngle G v v' k))

/-- The top crossing is on both graphs. -/
theorem topPoint_mem {K : Set S} (hG : IsBandFamily K G) (v v' : ℝ × ℝ) (k : n) :
    topPoint G v v' k ∈ range (bandCurve G v k) ∩ range (bandCurve G v' k) := by
  rw [hG.range_bandCurve, hG.range_bandCurve]
  exact ⟨⟨_, rfl⟩, topAngle G v v' k, by rw [topPoint, wave_topAngle]⟩

variable {D : PointedDiagram} {z Q : Set D.Surface} {G : Fin D.d → ℝ × ℝ → D.Surface}
  {v : Fin 3 → ℝ × ℝ}

/-- The top generator of two of the waves of a band quadruple. -/
def bandTop (h : IsBandModel D z Q G v) (l l' : Fin 3) :
    (bandQuadruple h).Generator l.succ l'.succ :=
  ⟨SymmetricProductSpace.mk (topPoint G (v l) (v l')),
    ⟨_, fun k => (topPoint_mem h.bands (v l) (v l') k).1, rfl⟩,
    ⟨_, fun k => (topPoint_mem h.bands (v l) (v l') k).2, rfl⟩⟩

end FloerAnalysis.Isotopy
