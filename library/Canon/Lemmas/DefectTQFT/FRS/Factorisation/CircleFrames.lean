/-
Frames of the small figures round the poles of a cut and round the circle that is cut.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.BandArc
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapPiece.Window
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CutCapCoord

/-!
# Frames at a circle to cut along

The windows of the small figures at a circle to cut along are put into the sheets.  In the cut
sheet the window is scaled down to the centre of a cap, its vertical along the germ of the pole.  In
the sheet itself the centre `(0, 3)` of the loop stands for the whole circle: a point of the window
at the distance `ρ` from it, at the angle `φ` from the vertical, is the point of the collar at the
angle `φ` and at the height `ringHeight (l * ρ)`.

## Main definitions

* `DefectTQFT.FRS.ringFrame`: the window in the sheet.
* `DefectTQFT.FRS.CircleCut.capFrame`, `DefectTQFT.FRS.CircleCut.meridian`: the window in a cap and
  the line on which its exit runs.
* `DefectTQFT.FRS.ringNet`, `DefectTQFT.FRS.CircleCut.capNet`: a decomposition with the figures in
  the place of the arc across the band.

## Main results

* `DefectTQFT.FRS.IsCircleCollar.ringFrame_polar`, `DefectTQFT.FRS.CircleCut.capFrame_exit`: the
  frames on the verticals.
* `DefectTQFT.FRS.IsCircleCollar.isPositivePair_ringFrame`,
  `DefectTQFT.FRS.CircleCut.isPositivePair_capFrame`: both keep the orientations.
-/

open CategoryTheory RibbonGraphB Set Filter Metric Real

open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open Net (Plane)

/-- A linear map which sends the axes to a positive pair is bijective. -/
theorem bijective_of_area {L : Plane →L[ℝ] Plane} {σ : ℝ}
    (h : 0 < σ * area (L (EuclideanSpace.single 0 1)) (L (EuclideanSpace.single 1 1))) :
    Function.Bijective L := by
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have e : L v = v 0 • L (EuclideanSpace.single 0 1) + v 1 • L (EuclideanSpace.single 1 1) := by
      rw [← map_smul, ← map_smul, ← map_add]
      refine congrArg L ?_
      ext i
      fin_cases i <;> simp
    rw [hv] at e
    have e0 := congrArg (fun x : Plane => x 0) e
    have e1 := congrArg (fun x : Plane => x 1) e
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at e0 e1
    set a := L (EuclideanSpace.single 0 1)
    set b := L (EuclideanSpace.single 1 1)
    have hA : a 0 * b 1 - a 1 * b 0 ≠ 0 := fun hz => by
      rw [area, hz, MulZeroClass.mul_zero] at h
      exact lt_irrefl _ h
    ext i
    fin_cases i
    · show v 0 = 0
      refine (mul_eq_zero.1 ?_).resolve_right hA
      linear_combination -b 1 * e0 + b 0 * e1
    · show v 1 = 0
      refine (mul_eq_zero.1 ?_).resolve_right hA
      linear_combination a 1 * e0 - a 0 * e1
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 hinj⟩

/-- The height over a distance from the centre of the loop. -/
def ringHeight (ρ : ℝ) : ℝ :=
  ρ / (2 * √(1 + ρ ^ 2))

theorem ringHeight_pos {ρ : ℝ} (h : 0 < ρ) : 0 < ringHeight ρ :=
  div_pos h (by positivity)

theorem abs_ringHeight_lt (ρ : ℝ) : |ringHeight ρ| < 1 / 2 := by
  have h1 : |ρ| < √(1 + ρ ^ 2) := by
    rw [← sqrt_sq_eq_abs]
    exact sqrt_lt_sqrt (sq_nonneg ρ) (by linarith)
  rw [ringHeight, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * √(1 + ρ ^ 2)),
    div_lt_iff₀ (by positivity)]
  linarith

theorem ringHeight_le_half_abs (ρ : ℝ) : |ringHeight ρ| ≤ |ρ| / 2 := by
  have h1 : (1 : ℝ) ≤ √(1 + ρ ^ 2) := one_le_sqrt.2 (by nlinarith [sq_nonneg ρ])
  rw [ringHeight, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * √(1 + ρ ^ 2))]
  exact div_le_div_of_nonneg_left (abs_nonneg ρ) two_pos (by linarith)

theorem contDiff_ringHeight : ContDiff ℝ ∞ ringHeight :=
  contDiff_id.div (contDiff_const.mul
    ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun ρ => by positivity)) fun ρ => by positivity

theorem exists_hasDerivAt_ringHeight (ρ : ℝ) : ∃ d > 0, HasDerivAt ringHeight d ρ := by
  have hs : (0 : ℝ) < 1 + ρ ^ 2 := by positivity
  have hq := sq_sqrt hs.le
  refine ⟨1 / (2 * (1 + ρ ^ 2) * √(1 + ρ ^ 2)), by positivity, ?_⟩
  refine (((hasDerivAt_id ρ).div ((((hasDerivAt_pow 2 ρ).const_add 1).sqrt hs.ne').const_mul 2)
    (by positivity)).congr_deriv ?_)
  simp only [id]
  field_simp
  rw [hq]
  push_cast
  ring

theorem strictMono_ringHeight : StrictMono ringHeight :=
  strictMono_of_deriv_pos fun ρ => by
    obtain ⟨d, hd, h⟩ := exists_hasDerivAt_ringHeight ρ
    exact h.deriv.symm ▸ hd

/-- The point of the window at the distance `ρ` from the centre of the loop and at the angle `φ`
from the vertical. -/
def ringPolar (q : ℝ × ℝ) : Plane :=
  !₂[q.2 * sin q.1, 3 + q.2 * cos q.1]

theorem norm_ringPolar_sub {φ ρ : ℝ} (h : 0 ≤ ρ) : ‖ringPolar (φ, ρ) - !₂[0, 3]‖ = ρ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [ringPolar, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero,
    add_sub_cancel_left, Real.norm_eq_abs, sq_abs]
  rw [show (ρ * sin φ) ^ 2 + (ρ * cos φ) ^ 2 = ρ ^ 2 by
    linear_combination ρ ^ 2 * sin_sq_add_cos_sq φ, sqrt_sq h]

theorem exists_ringPolar_eq (z : Plane) : ∃ φ, ringPolar (φ, ‖z - !₂[0, 3]‖) = z := by
  have hn : ‖(⟨z 1 - 3, z 0⟩ : ℂ)‖ = ‖z - !₂[0, 3]‖ := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs, add_comm]
  refine ⟨Complex.arg ⟨z 1 - 3, z 0⟩, ?_⟩
  rw [← hn]
  ext i
  fin_cases i
  · simp [ringPolar, Complex.norm_mul_sin_arg]
  · simp [ringPolar, Complex.norm_mul_cos_arg]

/-- The point of the annulus over a point of the window, the circle being at `(0, 3)`. -/
def ringPoint (r l : ℝ) (z : Plane) : ℝ × ℝ × ℝ :=
  (√(1 - (r / 2 * ringHeight (l * ‖z - !₂[0, 3]‖)) ^ 2) * ((z 1 - 3) / ‖z - !₂[0, 3]‖),
    √(1 - (r / 2 * ringHeight (l * ‖z - !₂[0, 3]‖)) ^ 2) * (z 0 / ‖z - !₂[0, 3]‖),
    r / 2 * ringHeight (l * ‖z - !₂[0, 3]‖))

theorem ringPoint_polar (r l : ℝ) {φ ρ : ℝ} (h : 0 < ρ) :
    ringPoint r l (ringPolar (φ, ρ)) = annulusPoint φ (r / 2 * ringHeight (l * ρ)) := by
  rw [ringPoint, norm_ringPolar_sub h.le]
  simp [ringPolar, annulusPoint, mul_div_cancel_left₀ _ h.ne']

/-- The window in the sheet, the centre of the loop standing for the circle. -/
def ringFrame {α : Type*} (f : ℝ × ℝ × ℝ → α) (r l : ℝ) (z : Plane) : α :=
  f (ringPoint r l z)

/-- A set less the open band, with the figure round the circle and the two lines to it. -/
def ringNet {α : Type*} (f : ℝ × ℝ × ℝ → α) (r l : ℝ) (G : Set α) : Set α :=
  G \ bandMap f r '' {q | |q.2| < 1} ∪
    (fun a => bandMap f r (π, a)) '' Icc (-1) (ringHeight (2 * l)) ∪
    (fun a => bandMap f r (0, a)) '' Icc (ringHeight (2 * l)) 1 ∪
    ringFrame f r l '' range CapPiece.loop

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A} {f : ℝ × ℝ × ℝ → X.carrier} {ε r l : ℝ}

namespace IsCircleCollar

theorem abs_half_mul_ringHeight_lt (hr : 0 < r) (hr3 : r * 3 < 2 * ε) (ρ : ℝ) :
    |r / 2 * ringHeight ρ| < ε :=
  abs_height_lt hr (mul_abs_lt hr hr3 ((abs_ringHeight_lt ρ).le.trans (by norm_num)))

theorem ringFrame_polar {α : Type*} (g : ℝ × ℝ × ℝ → α) (r l : ℝ) {φ ρ : ℝ} (h : 0 < ρ) :
    ringFrame g r l (ringPolar (φ, ρ)) = bandMap g r (φ, ringHeight (l * ρ)) :=
  congrArg g (ringPoint_polar r l h)

theorem ringPoint_mem (hf : IsCircleCollar X f ε) (hr : 0 < r) (hr3 : r * 3 < 2 * ε) {z : Plane}
    (hz : z ≠ !₂[0, 3]) : ringPoint r l z ∈ equatorialAnnulus ε := by
  obtain ⟨φ, hφ⟩ := exists_ringPolar_eq z
  rw [← hφ, ringPoint_polar r l (norm_pos_iff.2 (sub_ne_zero.2 hz))]
  exact annulusPoint_mem (abs_half_mul_ringHeight_lt hr hr3 _) hf.width.2.le

theorem ringFrame_mem_interior (hf : IsCircleCollar X f ε) (hr : 0 < r) (hr3 : r * 3 < 2 * ε)
    {z : Plane} (hz : z ≠ !₂[0, 3]) : ringFrame f r l z ∈ (𝓡∂ 2).interior X.carrier :=
  hf.interior (mem_image_of_mem f (hf.ringPoint_mem hr hr3 hz))

theorem contDiffAt_ringPoint (hf : IsCircleCollar X f ε) (hr : 0 < r) (hr3 : r * 3 < 2 * ε)
    {z : Plane} (hz : z ≠ !₂[0, 3]) : ContDiffAt ℝ ∞ (ringPoint r l) z := by
  have hp : ∀ i : Fin 2, ContDiffAt ℝ ∞ (fun y : Plane => y i) z := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt
  have hn : ContDiffAt ℝ ∞ (fun y : Plane => ‖y - !₂[0, 3]‖) z :=
    (contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.2 hz)
  have hn0 : ‖z - !₂[0, 3]‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hz)
  have hh : ContDiffAt ℝ ∞ (fun y : Plane => r / 2 * ringHeight (l * ‖y - !₂[0, 3]‖)) z :=
    contDiffAt_const.mul (contDiff_ringHeight.contDiffAt.comp z (contDiffAt_const.mul hn))
  have hs : ContDiffAt ℝ ∞
      (fun y : Plane => √(1 - (r / 2 * ringHeight (l * ‖y - !₂[0, 3]‖)) ^ 2)) z :=
    (contDiffAt_const.sub (hh.pow 2)).sqrt
      (one_sub_sq_pos ((abs_half_mul_ringHeight_lt hr hr3 _).trans hf.width.2)).ne'
  exact (hs.mul (((hp 1).sub contDiffAt_const).div hn hn0)).prodMk
    ((hs.mul ((hp 0).div hn hn0)).prodMk hh)

theorem contMDiffAt_ringFrame (hf : IsCircleCollar X f ε) (hr : 0 < r) (hr3 : r * 3 < 2 * ε)
    {z : Plane} (hz : z ≠ !₂[0, 3]) :
    ContMDiffAt 𝓘(ℝ, Plane) (𝓡∂ 2) ∞ (ringFrame f r l) z := by
  obtain ⟨O, hO, hsub, hs⟩ := hf.contMDiffOn
  exact (hs.contMDiffAt (hO.mem_nhds (hsub (hf.ringPoint_mem hr hr3 hz)))).comp z
    (hf.contDiffAt_ringPoint hr hr3 hz).contMDiffAt

/-- **The window keeps the orientation.** -/
theorem isPositivePair_ringFrame (hf : IsCircleCollar X f ε) (hr : 0 < r) (hr3 : r * 3 < 2 * ε)
    (hl : 0 < l) {z : Plane} (hz : z ≠ !₂[0, 3]) :
    IsPositivePair X.orientation (ringFrame f r l z)
      (mfderiv 𝓘(ℝ, Plane) (𝓡∂ 2) (ringFrame f r l) z (EuclideanSpace.single 0 1))
      (mfderiv 𝓘(ℝ, Plane) (𝓡∂ 2) (ringFrame f r l) z (EuclideanSpace.single 1 1)) := by
  obtain ⟨φ, hφ⟩ := exists_ringPolar_eq z
  set ρ := ‖z - !₂[0, 3]‖ with hρ
  have hρ0 : 0 < ρ := norm_pos_iff.2 (sub_ne_zero.2 hz)
  set h := r / 2 * ringHeight (l * ρ) with hh
  have hh1 : |h| < ε := abs_half_mul_ringHeight_lt hr hr3 _
  have hh2 := hh1.trans hf.width.2
  obtain ⟨L, hL, hLv⟩ := hasFDerivAt_annulusPoint (φ := φ) hh2
  obtain ⟨d, hd, hdh⟩ := exists_hasDerivAt_ringHeight (l * ρ)
  set d' := r / 2 * (d * l) with hd'
  have hd'0 : 0 < d' := by positivity
  have hB : HasFDerivAt (fun q : ℝ × ℝ => (q.1, r / 2 * ringHeight (l * q.2)))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (d' • ContinuousLinearMap.snd ℝ ℝ ℝ)) (φ, ρ) := by
    refine hasFDerivAt_fst.prodMk ?_
    have h1 : HasDerivAt (fun x => r / 2 * ringHeight (l * x)) d' ρ := by
      have h2 := (hdh.comp ρ ((hasDerivAt_id ρ).const_mul l)).const_mul (r / 2)
      exact h2.congr_deriv (by rw [hd', _root_.mul_one])
    exact HasDerivAt.comp_hasFDerivAt (f := fun q : ℝ × ℝ => q.2) (φ, ρ) h1 hasFDerivAt_snd
  obtain ⟨Q, hQd, hQv⟩ : ∃ Q : ℝ × ℝ →L[ℝ] Plane, HasFDerivAt ringPolar Q (φ, ρ) ∧
      ∀ a b, Q (a, b) =
        !₂[a * (ρ * cos φ) + b * sin φ, a * (-(ρ * sin φ)) + b * cos φ] := by
    have hs : ∀ {g : ℝ → ℝ} {g' : ℝ}, HasDerivAt g g' φ →
        HasFDerivAt (fun q : ℝ × ℝ => q.2 * g q.1)
          (ρ • (g' • ContinuousLinearMap.fst ℝ ℝ ℝ) + g φ • ContinuousLinearMap.snd ℝ ℝ ℝ)
          (φ, ρ) := fun {g g'} hg =>
      hasFDerivAt_snd.mul (HasDerivAt.comp_hasFDerivAt (f := fun q : ℝ × ℝ => q.1) (φ, ρ) hg
        hasFDerivAt_fst)
    refine ⟨_, (((hs (hasDerivAt_sin φ)).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
      (((hs (hasDerivAt_cos φ)).const_add 3).smul_const
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))).congr_of_eventuallyEq
          (Eventually.of_forall fun q => ?_), fun a b => ?_⟩
    · ext i
      fin_cases i <;> simp [ringPolar]
    · ext i
      fin_cases i <;> simp <;> ring
  have hg := ((hf.contDiffAt_ringPoint (l := l) hr hr3 hz).differentiableAt
    (by simp)).hasFDerivAt
  set M := fderiv ℝ (ringPoint r l) z
  have heq : ringPoint r l ∘ ringPolar =ᶠ[𝓝 (φ, ρ)]
      (fun q : ℝ × ℝ => annulusPoint q.1 q.2) ∘ fun q => (q.1, r / 2 * ringHeight (l * q.2)) := by
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds
      (show (0 : ℝ) < (φ, ρ).2 from hρ0)] with q hq
    exact ringPoint_polar r l hq
  have hMQ : M.comp Q = L.comp
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (d' • ContinuousLinearMap.snd ℝ ℝ ℝ)) :=
    ((HasFDerivAt.comp (g := ringPoint r l) (φ, ρ) (hφ ▸ hg) hQd).congr_of_eventuallyEq
      heq.symm).unique (HasFDerivAt.comp (g := fun q : ℝ × ℝ => annulusPoint q.1 q.2) (φ, ρ) hL hB)
  have hM : ∀ a b, M (Q (a, b)) = L (a, d' * b) := fun a b =>
    DFunLike.congr_fun hMQ (a, b)
  have hcs := sin_sq_add_cos_sq φ
  have q0 : Q (cos φ / ρ, sin φ) = EuclideanSpace.single 0 1 := by
    rw [hQv]
    ext i
    fin_cases i
    · simp
      field_simp
      linear_combination hcs
    · simp
      field_simp
      ring
  have q1 : Q (-sin φ / ρ, cos φ) = EuclideanSpace.single 1 1 := by
    rw [hQv]
    ext i
    fin_cases i
    · simp
      field_simp
      ring
    · simp
      field_simp
      linear_combination hcs
  have hp : ringPoint r l z = annulusPoint φ h := by
    rw [← hφ]
    exact ringPoint_polar r l hρ0
  obtain ⟨O, hO, hsub, hs⟩ := hf.contMDiffOn
  have hmem : annulusPoint φ h ∈ equatorialAnnulus ε := annulusPoint_mem hh1 hf.width.2.le
  have hfd := (hs.contMDiffAt (hO.mem_nhds (hsub hmem))).mdifferentiableAt (by simp)
  have hcomp : mfderiv 𝓘(ℝ, Plane) (𝓡∂ 2) (ringFrame f r l) z =
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) f (annulusPoint φ h)).comp M := by
    have := mfderiv_comp z (g := f) (f := ringPoint r l) (hp.symm ▸ hfd)
      hg.hasMFDerivAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, hp] at this
    exact this
  rw [hcomp]
  show IsPositivePair X.orientation (f (ringPoint r l z)) _ _
  rw [hp]
  have hsp := sqrt_pos.2 (one_sub_sq_pos hh2)
  have hsq := sq_sqrt (one_sub_sq_pos hh2).le
  have htan : ∀ x y, (annulusPoint φ h).1 * (L (x, y)).1 +
      (annulusPoint φ h).2.1 * (L (x, y)).2.1 + (annulusPoint φ h).2.2 * (L (x, y)).2.2 = 0 := by
    intro x y
    rw [hLv]
    simp [annulusPoint]
    field_simp
    linear_combination (-(h * y)) * hcs
  have hdet : ∀ x y x' y', det3 (annulusPoint φ h) (L (x, y)) (L (x', y')) =
      x * y' - y * x' := by
    intro x y x' y'
    rw [hLv, hLv]
    simp [det3, annulusPoint]
    field_simp
    rw [hsq]
    linear_combination ((x * y' - y * x') * (1 - h ^ 2)) * hcs
  refine hf.positive _ hmem (M (EuclideanSpace.single 0 1)) (M (EuclideanSpace.single 1 1))
    ?_ ?_ ?_
  · rw [← q0, hM]
    exact htan _ _
  · rw [← q1, hM]
    exact htan _ _
  rw [← q0, ← q1, hM, hM, hdet]
  refine lt_of_lt_of_eq (div_pos hd'0 hρ0) ?_
  field_simp
  linear_combination -hcs

/-- The window is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_ringFrame (hf : IsCircleCollar X f ε) (hr : 0 < r)
    (hr3 : r * 3 < 2 * ε) (hl : 0 < l) {z : Plane} (hz : z ≠ !₂[0, 3]) :
    IsLocalDiffeomorphAt 𝓘(ℝ, Plane) (𝓡∂ 2) ∞ (ringFrame f r l) z := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    ((isOpen_ne.eventually_mem hz).mono fun y hy => hf.contMDiffAt_ringFrame hr hr3 hy) ?_
  obtain ⟨σ, -, hσ⟩ := exists_sign_isPositivePair X.orientation (ringFrame f r l z)
  exact bijective_of_area ((hσ _ _).1 (hf.isPositivePair_ringFrame hr hr3 hl hz))

/-- The window is injective. -/
theorem injOn_ringFrame (hf : IsCircleCollar X f ε) (hr : 0 < r) (hr3 : r * 3 < 2 * ε)
    (hl : 0 < l) : InjOn (ringFrame f r l) {z | z ≠ !₂[0, 3]} := by
  intro z hz w hw e
  obtain ⟨φ, hφ⟩ := exists_ringPolar_eq z
  obtain ⟨ψ, hψ⟩ := exists_ringPolar_eq w
  rw [← hφ, ← hψ, ringFrame_polar f r l (norm_pos_iff.2 (sub_ne_zero.2 hz)),
    ringFrame_polar f r l (norm_pos_iff.2 (sub_ne_zero.2 hw))] at e
  obtain ⟨e1, e2, e3⟩ := (hf.bandMap_eq_iff hr
    (mul_abs_lt hr hr3 ((abs_ringHeight_lt _).le.trans (by norm_num)))
    (mul_abs_lt hr hr3 ((abs_ringHeight_lt _).le.trans (by norm_num)))).1 e
  rw [← hφ, ← hψ]
  simp only [ringPolar, show sin φ = sin ψ from e3, show cos φ = cos ψ from e2,
    mul_left_cancel₀ hl.ne' (strictMono_ringHeight.injective e1)]

end IsCircleCollar

variable {i j i' j' : C} {φ : bulkFields k A i j} {φ' : bulkFields k A i' j'}

/-- The angle of the line to the pole of a side. -/
def capAngle (b : Bool) : ℝ :=
  if b then π else 0

namespace CircleCut

variable (Y : CircleCut X f ε i j i' j' φ φ')

/-- The window in a cap, its vertical along the germ of the pole. -/
def capFrame (l : ℝ) (b : Bool) (z : Plane) : Y.sheet.carrier :=
  Y.capDisc b (l • !₂[-side b * z 1, z 0])

/-- The line on which the exit from a cap runs, by the height. -/
def meridian (b : Bool) (s : ℝ) : Y.sheet.carrier :=
  Y.cap b (annulusPoint (capAngle b) s)

/-- A set less the open band carried, with the figures in the caps and their exits. -/
def capNet (r l : ℝ) (G : Set X.carrier) : Set Y.sheet.carrier :=
  Y.rest '' (G \ bandMap f r '' {q | |q.2| < 1}) ∪
    ⋃ b, Y.meridian b '' uIcc (-side b * (r / 2)) (side b * √(1 - (5 * l) ^ 2)) ∪
      Y.capFrame l b '' range CapPiece.loop

theorem capFrame_mem_ball (hl : 0 < l) (hl' : l ≤ 1 / 32) {b : Bool} {z : Plane}
    (hz : z ∈ CapPiece.box) : l • !₂[-side b * z 1, z 0] ∈ ball (0 : Plane) 1 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
  refine mem_ball_of_sq_add_sq_lt_one ?_
  have hs := side_mul_self b
  have e : (l • !₂[-side b * z 1, z 0] : Plane) 0 ^ 2 +
      (l • !₂[-side b * z 1, z 0] : Plane) 1 ^ 2 = l ^ 2 * (z 0 ^ 2 + z 1 ^ 2) := by
    simp
    linear_combination (l ^ 2 * z 1 ^ 2) * hs
  rw [e]
  calc l ^ 2 * (z 0 ^ 2 + z 1 ^ 2) ≤ (1 / 32) ^ 2 * (z 0 ^ 2 + z 1 ^ 2) := by
        gcongr
    _ < 1 := by nlinarith

theorem capFrame_mem_interior (hε : 0 < ε) (hl : 0 < l) (hl' : l ≤ 1 / 32) {b : Bool} {z : Plane}
    (hz : z ∈ CapPiece.box) : Y.capFrame l b z ∈ (𝓡∂ 2).interior Y.sheet.carrier :=
  Y.capDisc_mem_interior hε (capFrame_mem_ball hl hl' hz)

theorem capFrame_zero (l : ℝ) (b : Bool) : Y.capFrame l b 0 = Y.cap b (pole b) := by
  rw [← Y.capDisc_zero b]
  refine congrArg (Y.capDisc b) ?_
  ext i
  fin_cases i <;> simp

/-- The two windows are apart, and each is injective. -/
theorem capFrame_eq_iff (hε : 0 < ε) (hl : 0 < l) (hl' : l ≤ 1 / 32) {b c : Bool} {z w : Plane}
    (hz : z ∈ CapPiece.box) (hw : w ∈ CapPiece.box) :
    Y.capFrame l b z = Y.capFrame l c w ↔ b = c ∧ z = w := by
  refine ⟨fun h => ?_, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
  obtain ⟨rfl, e⟩ := (Y.capDisc_eq_iff hε (capFrame_mem_ball hl hl' hz)
    (capFrame_mem_ball hl hl' hw)).1 h
  have e' := smul_right_injective Plane hl.ne' e
  have hs : -side b ≠ 0 := neg_ne_zero.2 (left_ne_zero_of_mul_eq_one (side_mul_self b))
  refine ⟨rfl, ?_⟩
  ext i
  fin_cases i
  · simpa using congrArg (fun v : Plane => v 1) e'
  · exact mul_left_cancel₀ hs (by simpa using congrArg (fun v : Plane => v 0) e')

/-- The linear map of a window to the disc of its cap. -/
theorem exists_capLinear (l : ℝ) (b : Bool) : ∃ S : Plane →L[ℝ] Plane,
    ∀ z, S z = l • !₂[-side b * z 1, z 0] := by
  refine ⟨l • ((-side b) • (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).smulRight
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
    (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).smulRight
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))), fun z => ?_⟩
  ext i
  fin_cases i <;> simp

theorem mfderiv_capFrame (hε : 0 < ε) (hl : 0 < l) (hl' : l ≤ 1 / 32) (b : Bool) {z : Plane}
    (hz : z ∈ CapPiece.box) (v : Plane) :
    mfderiv 𝓘(ℝ, Plane) (𝓡∂ 2) (Y.capFrame l b) z v =
      mfderiv 𝓘(ℝ, Plane) (𝓡∂ 2) (Y.capDisc b) (l • !₂[-side b * z 1, z 0])
        (l • !₂[-side b * v 1, v 0]) := by
  obtain ⟨S, hS⟩ := exists_capLinear l b
  have e : Y.capFrame l b = Y.capDisc b ∘ S := funext fun y => congrArg (Y.capDisc b) (hS y).symm
  rw [e, ← hS v, ← hS z]
  have h := mfderiv_comp z (g := Y.capDisc b) (f := S)
    ((Y.isLocalDiffeomorphAt_capDisc hε b
      (hS z ▸ capFrame_mem_ball hl hl' hz)).mdifferentiableAt (by simp))
    S.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, S.fderiv] at h
  rw [h]
  rfl

/-- **The window in a cap keeps the orientation.** -/
theorem isPositivePair_capFrame (hε : 0 < ε) (hl : 0 < l) (hl' : l ≤ 1 / 32) (b : Bool)
    {z : Plane} (hz : z ∈ CapPiece.box) :
    IsPositivePair Y.sheet.orientation (Y.capFrame l b z)
      (mfderiv 𝓘(ℝ, Plane) (𝓡∂ 2) (Y.capFrame l b) z (EuclideanSpace.single 0 1))
      (mfderiv 𝓘(ℝ, Plane) (𝓡∂ 2) (Y.capFrame l b) z (EuclideanSpace.single 1 1)) := by
  set w : Plane := l • !₂[-side b * z 1, z 0] with hw
  have hwb : w ∈ ball (0 : Plane) 1 := capFrame_mem_ball hl hl' hz
  have hcap := capPoint_mem_sphereCap hε (b := b) hwb
  have key : ∀ v : Plane, mfderiv 𝓘(ℝ, Plane) (𝓡∂ 2) (Y.capFrame l b) z v =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) (Y.cap b) (capPoint b w)
        (fderiv ℝ (capPoint b) w (l • !₂[-side b * v 1, v 0])) := fun v => by
    obtain ⟨O, hO, hsub, hs⟩ := Y.cap_smooth b
    refine (Y.mfderiv_capFrame hε hl hl' b hz v).trans ?_
    have hm := mfderiv_comp_apply w (g := Y.cap b) (f := capPoint b)
      ((hs.contMDiffAt (hO.mem_nhds (hsub hcap))).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0))
      ((contDiffAt_capPoint hwb).contMDiffAt.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0))
      (l • !₂[-side b * v 1, v 0])
    erw [mfderiv_eq_fderiv] at hm
    exact hm
  erw [key, key]
  have h1 := sq_add_sq_lt_one hwb
  have h2 := sqrt_pos.2 (show 0 < 1 - (w 0 ^ 2 + w 1 ^ 2) by linarith)
  have hsq := sq_sqrt (show 0 ≤ 1 - (w 0 ^ 2 + w 1 ^ 2) by linarith)
  have hs := side_mul_self b
  refine (Y.cap_positive b _ hcap).2 _ _ ?_ ?_ ?_
  all_goals simp only [fderiv_capPoint hwb, capPoint]
  · simp
    field_simp
    linear_combination (-(w 1 * l)) * hs
  · simp
    field_simp
    linear_combination (side b * w 0 * l) * hs
  · refine lt_of_lt_of_eq (div_pos (pow_pos hl 2) h2) ?_
    simp [det3]
    field_simp
    linear_combination (-(side b * side b)) * hsq + (-1) * hs

theorem isLocalDiffeomorphAt_capFrame (hε : 0 < ε) (hl : 0 < l) (hl' : l ≤ 1 / 32) (b : Bool)
    {z : Plane} (hz : z ∈ CapPiece.box) :
    IsLocalDiffeomorphAt 𝓘(ℝ, Plane) (𝓡∂ 2) ∞ (Y.capFrame l b) z := by
  have hc : ∀ᶠ y in 𝓝 z, ContMDiffAt 𝓘(ℝ, Plane) (𝓡∂ 2) ∞ (Y.capFrame l b) y :=
    (CapPiece.isOpen_box.eventually_mem hz).mono fun y hy =>
      (Y.isLocalDiffeomorphAt_capDisc hε b (capFrame_mem_ball hl hl' hy)).contMDiffAt.comp y
        (show ContDiff ℝ ∞ fun v : Plane => l • !₂[-side b * v 1, v 0] by
          obtain ⟨S, hS⟩ := exists_capLinear l b
          exact funext hS ▸ S.contDiff).contMDiff.contMDiffAt
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint hc ?_
  obtain ⟨σ, -, hσ⟩ := exists_sign_isPositivePair Y.sheet.orientation (Y.capFrame l b z)
  exact bijective_of_area ((hσ _ _).1 (Y.isPositivePair_capFrame hε hl hl' b hz))

/-- The vertical of a window is along the germ of its pole. -/
theorem exists_bulkVec_capFrame (hε : 0 < ε) (hl : 0 < l) (hl' : l ≤ 1 / 32) (b : Bool) :
    ∃ a > (0 : ℝ), (mfderiv 𝓘(ℝ, Plane) (𝓡∂ 2) (Y.capFrame l b) 0 (EuclideanSpace.single 1 1) :
      EuclideanSpace ℝ (Fin 2)) =
      a • (Y.sheet.bulkVec (Y.bulkEquiv (Sum.inr b)) : EuclideanSpace ℝ (Fin 2)) := by
  obtain ⟨c, hc, h⟩ := Y.exists_bulkVec_capDisc hε b
  refine ⟨l / c, div_pos hl hc, ?_⟩
  have h0 : (0 : Plane) ∈ CapPiece.box :=
    show (0 : ℝ) ∈ Ioo (-3 : ℝ) 3 ∧ (0 : ℝ) ∈ Ioo (-2 : ℝ) 8 from
      ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  rw [Y.mfderiv_capFrame hε hl hl' b h0]
  have e1 : (l • !₂[-side b * (EuclideanSpace.single 1 (1 : ℝ) : Plane) 1,
      (EuclideanSpace.single 1 (1 : ℝ) : Plane) 0] : Plane) =
      l • EuclideanSpace.single 0 (-side b) := by
    ext i
    fin_cases i <;> simp
  have e2 : (l • !₂[-side b * (0 : Plane) 1, (0 : Plane) 0] : Plane) = 0 := by
    ext i
    fin_cases i <;> simp
  rw [e1, e2]
  refine (map_smul _ _ _).trans ?_
  show l • tangentCoord (mfderiv 𝓘(ℝ, Plane) (𝓡∂ 2) (Y.capDisc b) 0 _) =
    (l / c) • tangentCoord (Y.sheet.bulkVec _)
  rw [h, smul_smul, div_mul_cancel₀ l hc.ne']

/-- **The exit runs along the meridian.** -/
theorem capFrame_exit (hl : 0 ≤ l) {b : Bool} {y : ℝ} (hy : 0 ≤ y) (hy1 : l * y ≤ 1) :
    Y.capFrame l b !₂[0, y] = Y.meridian b (side b * √(1 - (l * y) ^ 2)) := by
  refine congrArg (Y.cap b) ?_
  have hp : 0 ≤ l * y := mul_nonneg hl hy
  have e : √(1 - (1 - (l * y) ^ 2)) = l * y := by rw [sub_sub_cancel, sqrt_sq hp]
  have e' : √(1 - (l * y) ^ 2) ^ 2 = 1 - (l * y) ^ 2 :=
    sq_sqrt (by nlinarith)
  rw [mul_pow] at e e'
  cases b <;> simp [annulusPoint, capPoint, capAngle, side, mul_pow, e'] <;>
    rw [← mul_pow, sqrt_sq hp]

/-- Below the cap the line is that of the band. -/
theorem meridian_eq_rest (hf : IsCircleCollar X f ε) {b : Bool} {s : ℝ} (hs : side b * s < 0)
    (hε : |s| < ε) : Y.meridian b s = Y.rest (f (annulusPoint (capAngle b) s)) := by
  have hmem := annulusPoint_mem (φ := capAngle b) hε hf.width.2.le
  refine ((Y.overlap _ ?_ b _ ⟨hmem.1, ?_⟩).2 ⟨hs, rfl⟩).symm
  · rintro ⟨p, ⟨hp, hp0⟩, e⟩
    have e' := hf.injOn ⟨hp, by rw [hp0, abs_zero]; exact hf.width.1⟩ hmem e
    rw [e'] at hp0
    rw [show s = 0 from hp0, MulZeroClass.mul_zero] at hs
    exact lt_irrefl _ hs
  · show -ε < side b * s
    have h := abs_lt.1 hε
    cases b <;> simp [side] <;> linarith

end CircleCut

end DefectTQFT.FRS

end
