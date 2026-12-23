/-
Isotopies that turn short lines across the first page into stretched arcs about the axis.
-/
import Canon.Lemmas.Analysis.FibrewiseInverse
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Marked.Configuration

/-!
# Straight lines to stretched arcs

Two isotopies of space that keep links braided about the axis: one moves the points along their
rays from the axis, so that short segments parallel to the second axis become arcs, the other
turns every circle about the axis by a projective map, which stretches the arcs near the angle
zero.

## Main results

* `FieldTheoryResults.SurgeryHQFT.exists_tilt`: the isotopy along the rays.
* `FieldTheoryResults.SurgeryHQFT.exists_circleStretch`: the isotopy along the circles.
* `FieldTheoryResults.SurgeryHQFT.exists_polarStretch`: both, applied to a braided link.
-/

open Set Function Filter
open Braid Braid.ClosedBraid IsotopyExtension FieldTheoryResults.Orbifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The square of the distance from the axis. -/
def axisSq (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  x 0 ^ 2 + x 1 ^ 2

/-- The square of the distance from the axis is smooth. -/
theorem contDiff_axisSq : ContDiff ℝ ∞ axisSq := by
  unfold axisSq
  fun_prop

/-- The square of the distance from the axis is not negative. -/
theorem axisSq_nonneg (x : EuclideanSpace ℝ (Fin 3)) : 0 ≤ axisSq x :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- One less the cosine of the angle of a point, times a parameter. -/
def tiltParam (v : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  v * (1 - x 0 / √(axisSq x))

/-- Positive multiples of the horizontal part keep the parameter. -/
theorem tiltParam_smul {a : ℝ} (ha : 0 < a) (v : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (z : ℝ) :
    tiltParam v !₂[a * x 0, a * x 1, z] = tiltParam v x := by
  have h : axisSq !₂[a * x 0, a * x 1, z] = a ^ 2 * axisSq x := by
    simp [axisSq]; ring
  rw [tiltParam, tiltParam, h, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
  simp [mul_div_mul_left _ _ ha.ne']

/-- A strictly increasing profile that fixes the radius zero has a positive factor on the rays,
or the point is on the axis. -/
theorem radialFun_eq_smul {h : ℝ → ℝ} (h0 : h 0 = 0) (hm : StrictMono h)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ∃ a, 0 < a ∧ radialFun h x = !₂[a * x 0, a * x 1, x 2] := by
  rcases (axisSq_nonneg x).eq_or_lt with e | e
  · have e0 : x 0 = 0 := by
      simp only [axisSq] at e
      nlinarith [sq_nonneg (x 1)]
    have e1 : x 1 = 0 := by
      simp only [axisSq] at e
      nlinarith [sq_nonneg (x 0)]
    exact ⟨1, one_pos, by simp [radialFun, e0, e1]⟩
  · refine ⟨radialFactor h (axisSq x), ?_, rfl⟩
    have hρ : 0 < √(axisSq x) := Real.sqrt_pos.2 e
    rw [radialFactor, show 1 + (h √(axisSq x) - √(axisSq x)) / √(axisSq x) =
      h √(axisSq x) / √(axisSq x) by field_simp; ring]
    exact div_pos (h0 ▸ hm hρ) hρ

/-- A profile that depends on the parameter of the ray and is the identity near the axis gives a
smooth family of maps of space. -/
theorem contDiff_radialFun_ray {h : ℝ → ℝ → ℝ} (hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => h p.1 p.2)
    (hid : ∀ v, ∀ x ≤ (1 / 4 : ℝ), h v x = x) :
    ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
      radialFun (h (tiltParam (Real.smoothTransition p.1) p.2)) p.2 := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨u, x⟩
  have hQ : ContDiff ℝ ∞ fun p : ℝ × R3 => axisSq p.2 := contDiff_axisSq.comp contDiff_snd
  rcases lt_or_ge (axisSq x) ((1 / 4) ^ 2) with hx | hx
  · refine contDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt hQ.continuous continuous_const).mem_nhds hx] with p hp
    have hle : √(axisSq p.2) ≤ 1 / 4 := Real.sqrt_le_iff.2 ⟨by norm_num, hp.le⟩
    simp only [axisSq] at hle
    ext i
    fin_cases i <;> simp [radialFun, radialFactor, hid _ _ hle]
  · have h0 : 0 < axisSq x := lt_of_lt_of_le (by norm_num) hx
    have hsq : ContDiffAt ℝ ∞ (fun p : ℝ × R3 => √(axisSq p.2)) (u, x) :=
      hQ.contDiffAt.sqrt h0.ne'
    have hw : ContDiffAt ℝ ∞
        (fun p : ℝ × R3 => tiltParam (Real.smoothTransition p.1) p.2) (u, x) :=
      (Real.smoothTransition.contDiff.comp contDiff_fst).contDiffAt.mul
        (contDiffAt_const.sub ((by fun_prop : ContDiff ℝ ∞ fun p : ℝ × R3 => p.2 0).contDiffAt.div
          hsq (Real.sqrt_ne_zero'.2 h0)))
    exact ((contDiff_radialFun_family (by norm_num : (0 : ℝ) < 1 / 4) hs hid).contDiffAt).comp
      (u, x) (hw.prodMk contDiffAt_snd)

/-- The profiles of the tilting, with their inverses. -/
theorem exists_tiltProfile : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∃ f g : ℝ → ℝ → ℝ,
    (ContDiff ℝ ∞ fun p : ℝ × ℝ => f p.1 p.2) ∧ (ContDiff ℝ ∞ fun p : ℝ × ℝ => g p.1 p.2) ∧
    (∀ w, StrictMono (f w) ∧ StrictMono (g w) ∧ (∀ x, g w (f w x) = x) ∧
      (∀ x, f w (g w x) = x) ∧ ∀ x ≤ (1 / 4 : ℝ), f w x = x ∧ g w x = x) ∧
    (∀ x, f 0 x = x) ∧
    ∀ w x, 0 ≤ w → w ≤ ε → 1 / 2 ≤ x → f w x = x * (1 - w) := by
  set β : ℝ → ℝ := step (1 / 4) (1 / 2) with hβ
  have hβs : ContDiff ℝ ∞ β := contDiff_step _ _
  have hβ0 : ∀ x ≤ (1 / 4 : ℝ), β x = 0 := fun x hx => step_of_le (by norm_num) hx
  have hβ1 : ∀ x, (1 / 2 : ℝ) ≤ x → β x = 1 := fun x hx => step_of_ge (by norm_num) hx
  have hβb : ∀ x, 0 ≤ β x ∧ β x ≤ 1 := fun x => ⟨step_nonneg _ _ x, step_le_one _ _ x⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (1 / 4 : ℝ)) (b := 1 / 2)).exists_bound_of_continuousOn
    (f := fun x => β x + x * deriv β x)
    (hβs.continuous.add (continuous_id.mul (hβs.continuous_deriv (by simp)))).continuousOn
  have hβd : ∀ x, |β x + x * deriv β x| ≤ max C 1 := fun x => by
    rcases lt_or_ge x (1 / 4) with hx | hx
    · rw [hβ0 x hx.le, (EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ)) (by
        filter_upwards [Iio_mem_nhds hx] with y hy
        exact hβ0 y (le_of_lt hy))), deriv_const]
      simp
    rcases lt_or_ge (1 / 2) x with hx' | hx'
    · rw [hβ1 x hx'.le, (EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ)) (by
        filter_upwards [Ioi_mem_nhds hx'] with y hy
        exact hβ1 y (le_of_lt hy))), deriv_const]
      simp
    · exact (hC x ⟨hx, hx'⟩).trans (le_max_left _ _)
  have hM : (1 : ℝ) ≤ max C 1 := le_max_right _ _
  set ε : ℝ := 1 / (8 * max C 1) with hε
  have hε0 : 0 < ε := by positivity
  have hεC : 2 * ε * max C 1 = 1 / 4 := by rw [hε]; field_simp; ring
  let φ : ContDiffBump (0 : ℝ) := ⟨ε, 2 * ε, hε0, by linarith⟩
  have hφ : ∀ w, |w * φ w| ≤ 2 * ε := fun w => by
    rcases lt_or_ge |w| (2 * ε) with h | h
    · rw [abs_mul, abs_of_nonneg φ.nonneg]
      exact (mul_le_of_le_one_right (abs_nonneg w) φ.le_one).trans h.le
    · rw [φ.zero_of_le_dist (by rwa [Real.dist_eq, sub_zero]), mul_zero, abs_zero]
      positivity
  set f : ℝ → ℝ → ℝ := fun w x => x * (1 - β x * (w * φ w)) with hf
  have hfs : ContDiff ℝ ∞ fun p : ℝ × ℝ => f p.1 p.2 :=
    contDiff_snd.mul (contDiff_const.sub ((hβs.comp contDiff_snd).mul
      (contDiff_fst.mul (φ.contDiff.comp contDiff_fst))))
  have hfid : ∀ w, ∀ x ≤ (1 / 4 : ℝ), f w x = x := fun w x hx => by simp [hf, hβ0 x hx]
  have hfd : ∀ w x, 0 < deriv (f w) x := fun w x => by
    have h1 : HasDerivAt (f w)
        (1 * (1 - β x * (w * φ w)) + x * (-(deriv β x * (w * φ w)))) x :=
      (hasDerivAt_id x).mul ((((hβs.differentiable (by simp)) x).hasDerivAt.mul_const
        (w * φ w)).const_sub 1)
    rw [h1.deriv]
    have h2 : |(β x + x * deriv β x) * (w * φ w)| ≤ max C 1 * (2 * ε) := by
      rw [abs_mul]
      exact mul_le_mul (hβd x) (hφ w) (abs_nonneg _) (by positivity)
    have h3 := (abs_le.1 h2).2
    nlinarith [hεC]
  have hε4 : 2 * ε ≤ 1 / 4 := by
    rw [← hεC]
    exact le_mul_of_one_le_right (by positivity) hM
  have hfsurj : ∀ w, Surjective (f w) := fun w y => by
    have hfw : Continuous (f w) := hfs.continuous.comp (Continuous.prodMk_right w)
    have hk : ∀ x, 3 / 4 ≤ 1 - β x * (w * φ w) := fun x => by
      have h1 : |β x * (w * φ w)| ≤ 1 * (2 * ε) := by
        rw [abs_mul, abs_of_nonneg (hβb x).1]
        exact mul_le_mul (hβb x).2 (hφ w) (abs_nonneg _) zero_le_one
      linarith [(abs_le.1 h1).2]
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc
      (show -(2 * |y|) ≤ 2 * |y| by linarith [abs_nonneg y]) hfw.continuousOn
      (show y ∈ Icc (f w (-(2 * |y|))) (f w (2 * |y|)) by
        refine ⟨?_, ?_⟩ <;> simp only [hf]
        · nlinarith [hk (-(2 * |y|)), abs_nonneg y, neg_abs_le y]
        · nlinarith [hk (2 * |y|), abs_nonneg y, le_abs_self y])
    exact ⟨x, hx⟩
  obtain ⟨g', hgs, hgf', hfg'⟩ := Real.exists_contDiff_fibrewise_inverse
    (f := fun p : ℝ × ℝ => f p.1 p.2) hfs hfd hfsurj
  set g : ℝ → ℝ → ℝ := fun w x => g' (w, x) with hg
  have hgf : ∀ w x, g w (f w x) = x := hgf'
  have hfg : ∀ w x, f w (g w x) = x := hfg'
  have hgid : ∀ w, ∀ x ≤ (1 / 4 : ℝ), g w x = x := fun w x hx => by
    conv_lhs => rw [← hfid w x hx]
    exact hgf w x
  have hfm : ∀ w, StrictMono (f w) := fun w => strictMono_of_deriv_pos (hfd w)
  have hgm : ∀ w, StrictMono (g w) := fun w a b hab => (hfm w).lt_iff_lt.1 (by rwa [hfg, hfg])
  refine ⟨ε, hε0, by linarith, f, g, hfs, hgs,
    fun w => ⟨hfm w, hgm w, hgf w, hfg w, fun x hx => ⟨hfid w x hx, hgid w x hx⟩⟩,
    fun x => by simp [hf], fun w x hw0 hw hx => ?_⟩
  simp only [hf]
  rw [hβ1 x hx, φ.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg hw0]
    exact hw), one_mul, mul_one]

/-- **Tilting.**  An isotopy of space along the rays from the axis that carries the point at
radius `r / cos α` and angle `α` to the radius `r`, for small angles and radii from `1/2` on. -/
theorem exists_tilt : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∃ G : ℝ → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3), IsAmbientIsotopyRel ∅ G ∧
      (∀ u x, ∃ a, 0 < a ∧ G u x = !₂[a * x 0, a * x 1, x 2]) ∧
      ∀ r z c s : ℝ, c ^ 2 + s ^ 2 = 1 → 1 - ε ≤ c → 1 / 2 ≤ r →
        G 1 !₂[r, r * (s / c), z] = !₂[r * c, r * s, z] := by
  obtain ⟨ε, hε0, hε1, f, g, hfs, hgs, hfg, hf00, hval⟩ := exists_tiltProfile
  have hfid := fun w x hx => ((hfg w).2.2.2.2 x hx).1
  have hgid := fun w x hx => ((hfg w).2.2.2.2 x hx).2
  have hf0 : ∀ w, f w 0 = 0 := fun w => hfid w 0 (by norm_num)
  have hg0 : ∀ w, g w 0 = 0 := fun w => hgid w 0 (by norm_num)
  let τ := Real.smoothTransition
  set G : ℝ → R3 → R3 := fun u x => radialFun (f (tiltParam (τ u) x)) x with hG
  refine ⟨ε, hε0, hε1, G, ⟨contDiff_radialFun_ray hfs hfid, fun x => ?_, fun u =>
    ⟨⟨fun x => radialFun (g (tiltParam (τ u) x)) x, ?_, fun x => ?_, fun x => ?_⟩, by simp,
      mapsTo_empty _ _, fun x _ => notMem_empty _⟩⟩,
    fun u x => radialFun_eq_smul (hf0 _) (hfg _).1 x, fun r z c s hcs hc hr => ?_⟩
  · ext i
    fin_cases i <;> simp [hG, τ, tiltParam, radialFun, radialFactor, hf00]
  · have h := (contDiff_radialFun_ray (h := g) hgs hgid).comp (f := fun x : R3 => (u, x))
      (contDiff_const.prodMk contDiff_id)
    simpa only [comp_def, τ] using h
  · obtain ⟨a, ha, e⟩ := radialFun_eq_smul (hf0 (tiltParam (τ u) x)) (hfg _).1 x
    have hw : tiltParam (τ u) (G u x) = tiltParam (τ u) x := by
      show tiltParam (τ u) (radialFun _ x) = _
      rw [e]
      exact tiltParam_smul ha _ _ _
    show radialFun (g (tiltParam (τ u) (G u x))) (G u x) = x
    rw [hw]
    exact radialFun_leftInverse (hf0 _) (hfg _).1 (hfg _).2.2.1 x
  · obtain ⟨a, ha, e⟩ := radialFun_eq_smul (hg0 (tiltParam (τ u) x)) (hfg _).2.1 x
    have hw : tiltParam (τ u) (radialFun (g (tiltParam (τ u) x)) x) = tiltParam (τ u) x := by
      rw [e]
      exact tiltParam_smul ha _ _ _
    show radialFun (f (tiltParam (τ u) (radialFun (g (tiltParam (τ u) x)) x))) _ = x
    rw [hw]
    exact radialFun_leftInverse (hg0 _) (hfg _).2.1 (hfg _).2.2.2.1 x
  · have hc0 : 0 < c := by linarith
    have hc1 : c ≤ 1 := by nlinarith [sq_nonneg s]
    have hq : √(axisSq !₂[r, r * (s / c), z]) = r / c := by
      have h1 : axisSq !₂[r, r * (s / c), z] = (r / c) ^ 2 := by
        simp [axisSq]
        field_simp
        linear_combination hcs
      rw [h1, Real.sqrt_sq (by positivity)]
    have hw : tiltParam (τ 1) !₂[r, r * (s / c), z] = 1 - c := by
      rw [tiltParam, hq]
      simp [τ]
      field_simp
    have hrc : 1 / 2 ≤ r / c := hr.trans (by rw [le_div_iff₀ hc0]; nlinarith)
    have hfv : f (1 - c) (r / c) = r := by
      rw [hval _ _ (by linarith) (by linarith) hrc, sub_sub_cancel, div_mul_cancel₀ _ hc0.ne']
    have hfac : radialFactor (f (1 - c)) ((r / c) ^ 2) = c := by
      rw [radialFactor, Real.sqrt_sq (by positivity), hfv]
      field_simp
      ring
    have hx2 : axisSq !₂[r, r * (s / c), z] = (r / c) ^ 2 := by
      rw [← hq, Real.sq_sqrt (axisSq_nonneg _)]
    simp only [axisSq] at hx2
    simp only [hG, hw, radialFun]
    rw [hx2, hfac]
    ext i
    fin_cases i <;> simp <;> field_simp

/-- Every circle about the axis moved by the projective map with the parameter `t R` of its
radius `R`. -/
def circleFun (t : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let R := √(axisSq x)
  let A := R / ((1 + t R ^ 2) * R + 2 * t R * x 0)
  !₂[A * ((1 + t R ^ 2) * x 0 + 2 * t R * R), A * ((1 - t R ^ 2) * x 1), x 2]

/-- The denominator of the projective map is positive off the axis. -/
theorem circleDen_pos {t R X : ℝ} (ht : |t| < 1) (hR : 0 < R) (hX : X ^ 2 ≤ R ^ 2) :
    0 < (1 + t ^ 2) * R + 2 * t * X := by
  have h1 : |X| ≤ R := by simpa [abs_of_pos hR] using abs_le_of_sq_le_sq hX hR.le
  have h2 : |t * X| ≤ |t| * R := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg t)
  nlinarith [neg_abs_le (t * X), sq_abs t,
    mul_pos (pow_pos (sub_pos.2 ht) 2) hR]

/-- Without parameter the circles rest. -/
theorem circleFun_of_eq_zero {t : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (h : t √(axisSq x) = 0) : circleFun t x = x := by
  rcases (axisSq_nonneg x).eq_or_lt with e | e
  · have e0 : x 0 = 0 := by
      simp only [axisSq] at e
      nlinarith [sq_nonneg (x 1)]
    have e1 : x 1 = 0 := by
      simp only [axisSq] at e
      nlinarith [sq_nonneg (x 0)]
    ext i
    fin_cases i <;> simp [circleFun, h, e0, e1]
  · have hR := (Real.sqrt_pos.2 e).ne'
    ext i
    fin_cases i <;> simp [circleFun, h, hR]

/-- The opposite parameters undo the projective maps. -/
theorem circleFun_neg {t : ℝ → ℝ} (ht : ∀ R, |t R| < 1) (x : EuclideanSpace ℝ (Fin 3)) :
    circleFun (fun R => -t R) (circleFun t x) = x := by
  rcases (axisSq_nonneg x).eq_or_lt with e | e
  · have e0 : x 0 = 0 := by
      simp only [axisSq] at e
      nlinarith [sq_nonneg (x 1)]
    have e1 : x 1 = 0 := by
      simp only [axisSq] at e
      nlinarith [sq_nonneg (x 0)]
    ext i
    fin_cases i <;> simp [circleFun, axisSq, e0, e1]
  · set R := √(axisSq x) with hR
    have hR0 : 0 < R := Real.sqrt_pos.2 e
    have hR2 : x 0 ^ 2 + x 1 ^ 2 = R ^ 2 := (Real.sq_sqrt e.le).symm
    set s := t R with hs
    set D := (1 + s ^ 2) * R + 2 * s * x 0 with hD
    have hD0 : 0 < D := circleDen_pos (ht R) hR0 (by nlinarith [sq_nonneg (x 1)])
    have h0 : circleFun t x 0 = R / D * ((1 + s ^ 2) * x 0 + 2 * s * R) := rfl
    have h1 : circleFun t x 1 = R / D * ((1 - s ^ 2) * x 1) := rfl
    have h2 : circleFun t x 2 = x 2 := rfl
    have hR' : √(axisSq (circleFun t x)) = R := by
      have : axisSq (circleFun t x) = R ^ 2 := by
        rw [axisSq, h0, h1]
        field_simp
        rw [hD]
        linear_combination (1 - s ^ 2) ^ 2 * hR2
      rw [this, Real.sqrt_sq hR0.le]
    set y := circleFun t x with hy
    have hden : (1 + (-s) ^ 2) * R + 2 * (-s) * y 0 = R ^ 2 * (1 - s ^ 2) ^ 2 / D := by
      rw [h0]
      field_simp
      rw [hD]
      ring
    have hs1 : (1 - s ^ 2) ≠ 0 := by nlinarith [ht R, sq_abs s, abs_nonneg s]
    ext i
    fin_cases i <;> simp only [circleFun, hR', ← hs, hden]
    · simp [h0]
      field_simp
      rw [hD]
      ring
    · simp [h1]
      field_simp
    · simp [h2]

/-- Parameters that vanish near the axis give a smooth family of maps of space. -/
theorem contDiff_circleFun {t : ℝ → ℝ → ℝ} (hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => t p.1 p.2)
    (ht : ∀ u R, |t u R| < 1) {c : ℝ} (hc : 0 < c) (hid : ∀ u, ∀ R ≤ c, t u R = 0) :
    ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => circleFun (t p.1) p.2 := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨u, x⟩
  have hQ : ContDiff ℝ ∞ fun p : ℝ × R3 => axisSq p.2 := contDiff_axisSq.comp contDiff_snd
  rcases lt_or_ge (axisSq x) (c ^ 2) with hx | hx
  · refine contDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt hQ.continuous continuous_const).mem_nhds hx] with p hp
    exact circleFun_of_eq_zero (hid _ _ (Real.sqrt_le_iff.2 ⟨hc.le, hp.le⟩))
  · have h0 : 0 < axisSq x := lt_of_lt_of_le (pow_pos hc 2) hx
    have hR : ContDiffAt ℝ ∞ (fun p : ℝ × R3 => √(axisSq p.2)) (u, x) :=
      hQ.contDiffAt.sqrt h0.ne'
    have htR : ContDiffAt ℝ ∞ (fun p : ℝ × R3 => t p.1 √(axisSq p.2)) (u, x) :=
      hs.contDiffAt.comp (u, x) (contDiffAt_fst.prodMk hR)
    have hi : ∀ i : Fin 3, ContDiffAt ℝ ∞ (fun p : ℝ × R3 => p.2 i) (u, x) := fun i =>
      (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × R3 => p.2 i).contDiffAt
    have hne : (1 + t u √(axisSq x) ^ 2) * √(axisSq x) + 2 * t u √(axisSq x) * x 0 ≠ 0 :=
      (circleDen_pos (ht _ _) (Real.sqrt_pos.2 h0) (by
        rw [Real.sq_sqrt h0.le, axisSq]; nlinarith [sq_nonneg (x 1)])).ne'
    have hA := hR.div (((contDiffAt_const (c := (1 : ℝ))).add (htR.pow 2) |>.mul hR).add
      (((contDiffAt_const (c := (2 : ℝ))).mul htR).mul (hi 0))) hne
    rw [contDiffAt_euclidean]
    intro i
    fin_cases i
    · exact hA.mul ((((contDiffAt_const (c := (1 : ℝ))).add (htR.pow 2)).mul (hi 0)).add
        (((contDiffAt_const (c := (2 : ℝ))).mul htR).mul hR))
    · exact hA.mul (((contDiffAt_const (c := (1 : ℝ))).sub (htR.pow 2)).mul (hi 1))
    · exact hi 2

/-- **Stretching circles.**  From the radius `ρ` on, an isotopy of space moves every circle about
the axis by the projective map that multiplies the tangent of half the angle by `μ`. -/
theorem exists_circleStretch {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) :
    ∃ H : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), IsAmbientIsotopyRel ∅ H ∧
      ∀ x, ρ ≤ √(axisSq x) → H 1 x = circleFun (fun _ => (1 - μ) / (1 + μ)) x := by
  set a := (1 - μ) / (1 + μ) with ha
  have ha1 : |a| < 1 := by
    rw [ha, abs_div, abs_of_pos (by linarith : 0 < 1 + μ), div_lt_one (by linarith), abs_lt]
    constructor <;> linarith
  let t : ℝ → ℝ → ℝ := fun u R => Real.smoothTransition u * step (ρ / 2) ρ R * a
  have hts : ContDiff ℝ ∞ fun p : ℝ × ℝ => t p.1 p.2 :=
    ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      ((contDiff_step _ _).comp contDiff_snd)).mul contDiff_const
  have ht : ∀ u R, |t u R| < 1 := fun u R => by
    have h1 : |Real.smoothTransition u * step (ρ / 2) ρ R| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg (Real.smoothTransition.nonneg u) (step_nonneg _ _ R))]
      exact mul_le_one₀ (Real.smoothTransition.le_one u) (step_nonneg _ _ R) (step_le_one _ _ R)
    calc |t u R| = |Real.smoothTransition u * step (ρ / 2) ρ R| * |a| := abs_mul _ _
      _ ≤ 1 * |a| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ < 1 := by rwa [one_mul]
  have hid : ∀ u, ∀ R ≤ ρ / 2, t u R = 0 := fun u R hR => by
    simp [t, step_of_le (by linarith : ρ / 2 < ρ) hR]
  refine ⟨fun u => circleFun (t u), ⟨contDiff_circleFun hts ht (half_pos hρ) hid,
    fun x => circleFun_of_eq_zero (by simp [t]), fun u => ⟨⟨circleFun fun R => -t u R, ?_,
      circleFun_neg (ht u), fun x => ?_⟩, by simp, mapsTo_empty _ _, fun x _ => notMem_empty _⟩⟩,
    fun x hx => ?_⟩
  · exact (contDiff_circleFun (t := fun v R => -t v R) hts.neg (fun v R => by
      simpa using ht v R) (half_pos hρ) fun v R hR => by simp [hid v R hR]).comp
      ((contDiff_const (c := u)).prodMk contDiff_id)
  · simpa using circleFun_neg (t := fun R => -t u R) (fun R => by simpa using ht u R) x
  · simp [circleFun, t, step_of_ge (by linarith : ρ / 2 < ρ) hx, Real.smoothTransition.one]

/-- **From lines to stretched arcs.**  For large `μ` every braided link is carried to a braided
link by an isotopy of space that carries the points of radius from `1/2` on of the lines parallel
to the second axis, at the angles with small tangent `q` of their halves, to the points of the
circles at the angle `2 arctan (μ q)`. -/
theorem exists_polarStretch : ∃ μ₀ : ℝ, 1 < μ₀ ∧ ∀ μ, μ₀ ≤ μ → ∀ {n : ℕ}
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n), IsBraided K →
    ∃ (H : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n),
      IsAmbientIsotopyRel ∅ H ∧ (∀ i t, H 1 (K i t) = K' i t) ∧ IsBraided K' ∧
      ∀ p : ℝ × ℝ, 1 / 2 ≤ p.1 → ∀ q : ℝ, μ * |q| ≤ 1 →
        H 1 !₂[p.1, p.1 * (2 * q / (1 - q ^ 2)), p.2] = cyl p (2 * Real.arctan (μ * q)) := by
  obtain ⟨ε, hε, hε1, G, hG, hGray, hGval⟩ := exists_tilt
  refine ⟨max 2 (2 / ε), lt_of_lt_of_le one_lt_two (le_max_left _ _), fun μ hμ n K hK => ?_⟩
  have hμ2 : 2 ≤ μ := (le_max_left _ _).trans hμ
  have hμε : 2 ≤ μ * ε := by
    rw [← div_le_iff₀ hε]
    exact (le_max_right _ _).trans hμ
  obtain ⟨D, hD⟩ := exists_diffeomorph_of_isotopy hG
  set K₁ := K.mapDiffeo D with hK₁
  have hK₁a : ∀ i t, K₁ i t = G 1 (K i t) := fun i t => by
    rw [hK₁, Knot.Link.mapDiffeo_apply, hD]
  have hd : ∀ {L : Knot.Link (𝓡 3) R3 n} (i : Fin n) (t : ℝ) (j : Fin 3),
      HasDerivAt (fun s => L i s j) (deriv (L i) t j) t := fun {L} i t j => by
    have h := (L.contDiff i).differentiable (by simp) t
    rw [deriv_euclidean_apply h]
    exact (differentiableAt_euclidean.1 h j).hasDerivAt
  have hbr₁ : IsBraided K₁ := fun i t => by
    obtain ⟨a, ha, e⟩ := hGray 1 (K i t)
    have e0 : K₁ i t 0 = a * K i t 0 := by rw [hK₁a, e]; simp
    have e1 : K₁ i t 1 = a * K i t 1 := by rw [hK₁a, e]; simp
    have hz : ∀ s, K₁ i s 1 * K i s 0 - K₁ i s 0 * K i s 1 = 0 := fun s => by
      obtain ⟨b, -, eb⟩ := hGray 1 (K i s)
      rw [hK₁a, eb]
      simp
      ring
    have h := (((hd (L := K₁) i t 1).mul (hd (L := K) i t 0)).sub
      ((hd (L := K₁) i t 0).mul (hd (L := K) i t 1))).unique
      ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall hz))
    rw [e0, e1] at h ⊢
    have := hK i t
    nlinarith [mul_pos (mul_pos ha ha) this]
  have hpos : ∀ i t, 0 < axisSq (K₁ i t) := fun i t => by
    have := hbr₁ i t
    refine (axisSq_nonneg _).lt_of_ne' fun e => ?_
    simp only [axisSq] at e
    have e0 : K₁ i t 0 = 0 := by nlinarith [sq_nonneg (K₁ i t 1)]
    have e1 : K₁ i t 1 = 0 := by nlinarith [sq_nonneg (K₁ i t 0)]
    simp [e0, e1] at this
  obtain ⟨ρ, hρ, hρK, hρ2⟩ : ∃ ρ, 0 < ρ ∧ (∀ i t, ρ ≤ √(axisSq (K₁ i t))) ∧ ρ ≤ 1 / 2 := by
    have h : ∀ i, ∃ ρ, 0 < ρ ∧ ∀ t, ρ ≤ √(axisSq (K₁ i t)) := fun i => by
      have hc : Continuous fun t => √(axisSq (K₁ i t)) :=
        (contDiff_axisSq.continuous.comp (K₁.contDiff i).continuous).sqrt
      obtain ⟨t₀, -, hm⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_isMinOn
        (nonempty_Icc.2 Real.two_pi_pos.le) hc.continuousOn
      refine ⟨_, Real.sqrt_pos.2 (hpos i t₀), fun t => ?_⟩
      have hp : Periodic (fun t => √(axisSq (K₁ i t))) (2 * Real.pi) := fun t => by
        show √(axisSq (K₁ i (t + 2 * Real.pi))) = _
        rw [K₁.periodic i t]
      obtain ⟨s, hs, e⟩ := hp.exists_mem_Ico₀ Real.two_pi_pos t
      exact e ▸ hm ⟨hs.1, hs.2.le⟩
    choose ρ hρ hρK using h
    rcases isEmpty_or_nonempty (Fin n) with hn | hn
    · exact ⟨1 / 2, by norm_num, fun i => hn.elim i, le_rfl⟩
    obtain ⟨i₀, hi₀⟩ := Finite.exists_min ρ
    exact ⟨min (ρ i₀) (1 / 2), lt_min (hρ i₀) (by norm_num),
      fun i t => (min_le_left _ _).trans ((hi₀ i).trans (hρK i t)), min_le_right _ _⟩
  obtain ⟨P, hP, hPval⟩ := exists_circleStretch hρ (show 0 < μ by linarith)
  obtain ⟨E, hE⟩ := exists_diffeomorph_of_isotopy hP
  set K' := K₁.mapDiffeo E with hK'
  set a := (1 - μ) / (1 + μ) with ha
  have ha1 : |a| < 1 := by
    rw [ha, abs_div, abs_of_pos (by linarith : 0 < 1 + μ), div_lt_one (by linarith), abs_lt]
    constructor <;> linarith
  have hK'a : ∀ i t, K' i t = circleFun (fun _ => a) (K₁ i t) := fun i t => by
    rw [hK', Knot.Link.mapDiffeo_apply, hE, hPval _ (hρK i t)]
  refine ⟨fun u x => P u (G u x), K', hG.comp hP, fun i t => ?_, fun i t => ?_,
    fun p hp q hq => ?_⟩
  · show P 1 (G 1 (K i t)) = K' i t
    rw [← hK₁a, hPval _ (hρK i t), hK'a]
  · -- the angle still increases
    set X := fun s => K₁ i s 0 with hX
    set Y := fun s => K₁ i s 1 with hY
    set R := fun s => √(axisSq (K₁ i s)) with hR
    have hR0 : 0 < R t := Real.sqrt_pos.2 (hpos i t)
    have hR2 : X t ^ 2 + Y t ^ 2 = R t ^ 2 := (Real.sq_sqrt (hpos i t).le).symm
    have dX := hd (L := K₁) i t 0
    have dY := hd (L := K₁) i t 1
    set X' := deriv (K₁ i) t 0
    set Y' := deriv (K₁ i) t 1
    have dR : HasDerivAt R ((X t * X' + Y t * Y') / R t) t := by
      have h := ((dX.pow 2).add (dY.pow 2)).sqrt (hpos i t).ne'
      refine h.congr_deriv ?_
      simp [hX, hY, hR, axisSq]
      field_simp
    have hD0 : 0 < (1 + a ^ 2) * R t + 2 * a * X t :=
      circleDen_pos ha1 hR0 (by nlinarith [sq_nonneg (Y t)])
    have dA := dR.div ((dR.const_mul (1 + a ^ 2)).add (dX.const_mul (2 * a))) hD0.ne'
    have d0 := dA.mul ((dX.const_mul (1 + a ^ 2)).add (dR.const_mul (2 * a)))
    have d1 := dA.mul (dY.const_mul (1 - a ^ 2))
    have f0 : (fun s => K' i s 0) = fun s => R s / ((1 + a ^ 2) * R s + 2 * a * X s) *
        ((1 + a ^ 2) * X s + 2 * a * R s) := funext fun s => by rw [hK'a]; rfl
    have f1 : (fun s => K' i s 1) = fun s => R s / ((1 + a ^ 2) * R s + 2 * a * X s) *
        ((1 - a ^ 2) * Y s) := funext fun s => by rw [hK'a]; rfl
    have g0 := (hd (L := K') i t 0).unique
      (d0.congr_of_eventuallyEq (Eventually.of_forall (congrFun f0)))
    have g1 := (hd (L := K') i t 1).unique
      (d1.congr_of_eventuallyEq (Eventually.of_forall (congrFun f1)))
    have hcr : 0 < X t * Y' - Y t * X' := hbr₁ i t
    rw [g0, g1, congrFun f0 t, congrFun f1 t]
    simp only [Pi.add_apply, Pi.div_apply]
    have key : ∀ A A' : ℝ, A * ((1 + a ^ 2) * X t + 2 * a * R t) *
        (A' * ((1 - a ^ 2) * Y t) + A * ((1 - a ^ 2) * Y')) -
        A * ((1 - a ^ 2) * Y t) * (A' * ((1 + a ^ 2) * X t + 2 * a * R t) +
          A * ((1 + a ^ 2) * X' + 2 * a * ((X t * X' + Y t * Y') / R t))) =
        A ^ 2 * (1 - a ^ 2) * ((1 + a ^ 2) * R t + 2 * a * X t) *
          (X t * Y' - Y t * X') / R t := fun A A' => by
      field_simp
      linear_combination -(2 * A ^ 2 * a * (1 - a ^ 2) * Y') * hR2
    rw [key]
    have hA : 0 < R t / ((1 + a ^ 2) * R t + 2 * a * X t) := div_pos hR0 hD0
    have : 0 < 1 - a ^ 2 := by nlinarith [sq_abs a, abs_nonneg a]
    positivity
  · -- the value
    set c := (1 - q ^ 2) / (1 + q ^ 2) with hc
    set s := 2 * q / (1 + q ^ 2) with hs
    have hq1 : |q| ≤ 1 / 2 := by nlinarith [abs_nonneg q]
    have hq2 : 0 < 1 - q ^ 2 := by nlinarith [sq_abs q, abs_nonneg q]
    have hcs : c ^ 2 + s ^ 2 = 1 := by rw [hc, hs]; field_simp; ring
    have hcε : 1 - ε ≤ c := by
      rw [hc, le_div_iff₀ (by positivity)]
      have : |q| ≤ ε / 2 := by nlinarith [abs_nonneg q]
      nlinarith [sq_abs q, abs_nonneg q]
    have hsc : 2 * q / (1 - q ^ 2) = s / c := by rw [hc, hs]; field_simp
    show P 1 (G 1 _) = _
    rw [hsc, hGval _ _ c s hcs hcε hp]
    have hR : √(axisSq !₂[p.1 * c, p.1 * s, p.2]) = p.1 := by
      have : axisSq !₂[p.1 * c, p.1 * s, p.2] = p.1 ^ 2 := by
        simp [axisSq]
        linear_combination p.1 ^ 2 * hcs
      rw [this, Real.sqrt_sq (by linarith)]
    rw [hPval _ (by rw [hR]; linarith)]
    have hcos : Real.cos (2 * Real.arctan (μ * q)) = (1 - (μ * q) ^ 2) / (1 + (μ * q) ^ 2) := by
      rw [Real.cos_two_mul, Real.cos_sq_arctan]
      field_simp
      ring
    have hsin : Real.sin (2 * Real.arctan (μ * q)) = 2 * (μ * q) / (1 + (μ * q) ^ 2) := by
      rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
      field_simp
      rw [Real.sq_sqrt (by positivity)]
    have hμ1 : (1 + μ) ≠ 0 := by linarith
    have hp0 : p.1 ≠ 0 := by linarith
    have hu : 0 < 1 + q ^ 2 := by positivity
    have hv : 0 < 1 + (μ * q) ^ 2 := by positivity
    have hA : p.1 / ((1 + a ^ 2) * p.1 + 2 * a * (p.1 * c)) =
        (1 + μ) ^ 2 * (1 + q ^ 2) / (4 * (1 + (μ * q) ^ 2)) := by
      have : (1 + a ^ 2) * p.1 + 2 * a * (p.1 * c) =
          p.1 * (4 * (1 + (μ * q) ^ 2)) / ((1 + μ) ^ 2 * (1 + q ^ 2)) := by
        rw [ha, hc]; field_simp; ring
      rw [this]
      field_simp
    ext i
    fin_cases i <;> simp [circleFun, hR, cyl, hcos, hsin, hA]
    · rw [ha, hc]; field_simp; ring
    · rw [ha, hs]; field_simp; ring

end FieldTheoryResults.SurgeryHQFT

end
