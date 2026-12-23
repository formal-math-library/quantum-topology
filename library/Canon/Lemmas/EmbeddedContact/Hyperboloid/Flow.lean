/-
The Reeb flow of the hyperboloid contact form and its closed orbit.
-/
import Canon.Lemmas.EmbeddedContact.Hyperboloid.Form
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The flow of the hyperboloid form

In the coordinates `z`, `ξ`, `η` of the hyperboloid the flow multiplies `z` by `exp (i t)` and
moves `(ξ, η)` by the hyperbolic rotation of rapidity `t`.  The unit circle of the plane `η = 0`
is a closed orbit of period `2 π`, and the linearised flow along it is a hyperbolic rotation of
the radial and the vertical direction.

## Main results

* `EmbeddedContact.Hyperboloid.isReebFlow_flow`: the flow.
* `EmbeddedContact.Hyperboloid.eq_circle_of_isReebOrbit`: an orbit with the circle as range is
  the circle from one of its points.
* `EmbeddedContact.Hyperboloid.flowDifferential_circle`: the linearisation.
-/

open scoped Manifold ContDiff Topology
open Set Module Filter Manifold3 Manifold3.RadialForm

noncomputable section

namespace EmbeddedContact.Hyperboloid

/-- The coordinate `η` after time `t`. -/
def heightAt (t : ℝ) (p : Space3) : ℝ := p 2 * Real.cosh t + reeb p 2 * Real.sinh t

/-- The coordinate `ξ` after time `t`. -/
def levelAt (t : ℝ) (p : Space3) : ℝ := reeb p 2 * Real.cosh t + p 2 * Real.sinh t

/-- The sum `√(1 + η²) + ξ` after time `t`. -/
def denominatorAt (t : ℝ) (p : Space3) : ℝ := root (heightAt t p) + levelAt t p

/-- The factor by which the horizontal coordinates are stretched after time `t`. -/
def stretchAt (t : ℝ) (p : Space3) : ℝ :=
  2 * root (p 2) / (1 + radiusSq p) / denominatorAt t p

/-- The Reeb flow. -/
def flow (t : ℝ) (p : Space3) : Space3 :=
  !₂[(Real.cos t * p 0 - Real.sin t * p 1) * stretchAt t p,
    (Real.sin t * p 0 + Real.cos t * p 1) * stretchAt t p, heightAt t p]

theorem reeb_two (p : Space3) :
    reeb p 2 = root (p 2) * (1 - radiusSq p) / (1 + radiusSq p) := by
  simp [reeb]

/-- The quantity `η² + 1 - ξ²` does not change. -/
theorem sq_levelAt (t : ℝ) (p : Space3) :
    1 + heightAt t p ^ 2 - levelAt t p ^ 2 =
      radiusSq p * (2 * root (p 2) / (1 + radiusSq p)) ^ 2 := by
  have hD := (one_add_radiusSq_pos p).ne'
  have h1 : reeb p 2 ^ 2 - p 2 ^ 2 = 1 - radiusSq p * (2 * root (p 2) / (1 + radiusSq p)) ^ 2 := by
    rw [reeb_two]
    field_simp
    linear_combination (1 + radiusSq p) ^ 2 * sq_root (p 2)
  simp only [heightAt, levelAt]
  linear_combination (p 2 ^ 2 - reeb p 2 ^ 2) * Real.cosh_sq_sub_sinh_sq t - h1

theorem denominatorAt_pos (t : ℝ) (p : Space3) : 0 < denominatorAt t p := by
  by_contra! h
  simp only [denominatorAt] at h
  have hN := root_pos (heightAt t p)
  have h1 : root (heightAt t p) ^ 2 ≤ levelAt t p ^ 2 := by nlinarith
  rw [sq_root] at h1
  have h2 := sq_levelAt t p
  have hk : 0 < (2 * root (p 2) / (1 + radiusSq p)) ^ 2 :=
    pow_pos (div_pos (mul_pos two_pos (root_pos _)) (one_add_radiusSq_pos p)) 2
  have hu : radiusSq p = 0 := by nlinarith [radiusSq_nonneg p]
  have hx : reeb p 2 = root (p 2) := by simp [reeb_two, hu]
  have ha : |p 2 * Real.sinh t| < root (p 2) * Real.cosh t := by
    rw [abs_mul]
    have h3 : |p 2| < root (p 2) := by
      rw [root, Real.lt_sqrt (abs_nonneg _), sq_abs]
      linarith
    have h4 : |Real.sinh t| ≤ Real.cosh t := by
      rw [abs_le]
      exact ⟨by linarith [Real.exp_pos t, Real.cosh_add_sinh t], (Real.sinh_lt_cosh t).le⟩
    calc |p 2| * |Real.sinh t| ≤ |p 2| * Real.cosh t := by gcongr
      _ < root (p 2) * Real.cosh t := by gcongr
  have hl : 0 < levelAt t p := by
    rw [levelAt, hx]
    linarith [neg_abs_le (p 2 * Real.sinh t)]
  linarith

/-- The level of a moved point. -/
theorem reeb_flow_two (t : ℝ) (p : Space3) : reeb (flow t p) 2 = levelAt t p := by
  have hden := (denominatorAt_pos t p).ne'
  have h2 : flow t p 2 = heightAt t p := by simp [flow]
  have hu : radiusSq (flow t p) = radiusSq p * stretchAt t p ^ 2 := by
    simp only [radiusSq, flow, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    linear_combination (p 0 ^ 2 + p 1 ^ 2) * stretchAt t p ^ 2 * Real.cos_sq_add_sin_sq t
  have key : radiusSq p * stretchAt t p ^ 2 =
      (root (heightAt t p) - levelAt t p) / denominatorAt t p := by
    have h := sq_levelAt t p
    have hs := sq_root (heightAt t p)
    have e : denominatorAt t p * (root (heightAt t p) - levelAt t p) =
        radiusSq p * (2 * root (p 2) / (1 + radiusSq p)) ^ 2 := by
      simp only [denominatorAt]
      linarith
    rw [stretchAt, div_pow _ (denominatorAt t p), ← mul_div_assoc, ← e]
    field_simp
  rw [reeb_two, h2, hu, key]
  have hN := (root_pos (heightAt t p)).ne'
  have e1 : 1 + (root (heightAt t p) - levelAt t p) / denominatorAt t p =
      2 * root (heightAt t p) / denominatorAt t p := by
    field_simp
    simp only [denominatorAt]
    ring
  have e2 : 1 - (root (heightAt t p) - levelAt t p) / denominatorAt t p =
      2 * levelAt t p / denominatorAt t p := by
    field_simp
    simp only [denominatorAt]
    ring
  rw [e1, e2]
  field_simp

theorem contDiff_flow : ContDiff ℝ ∞ fun r : ℝ × Space3 => flow r.1 r.2 := by
  have hp : ∀ j : Fin 3, ContDiff ℝ ∞ fun r : ℝ × Space3 => r.2 j := fun j =>
    (EuclideanSpace.proj j : Space3 →L[ℝ] ℝ).contDiff.comp contDiff_snd
  have hu : ContDiff ℝ ∞ fun r : ℝ × Space3 => radiusSq r.2 := ((hp 0).pow 2).add ((hp 1).pow 2)
  have hd : ContDiff ℝ ∞ fun r : ℝ × Space3 => 1 + radiusSq r.2 := contDiff_const.add hu
  have hx : ContDiff ℝ ∞ fun r : ℝ × Space3 => reeb r.2 2 := by
    simp only [reeb_two]
    exact ((contDiff_root.comp (hp 2)).mul (contDiff_const.sub hu)).div hd fun r =>
      (one_add_radiusSq_pos r.2).ne'
  have hch : ContDiff ℝ ∞ fun r : ℝ × Space3 => Real.cosh r.1 :=
    Real.contDiff_cosh.comp contDiff_fst
  have hsh : ContDiff ℝ ∞ fun r : ℝ × Space3 => Real.sinh r.1 :=
    Real.contDiff_sinh.comp contDiff_fst
  have hη : ContDiff ℝ ∞ fun r : ℝ × Space3 => heightAt r.1 r.2 :=
    ((hp 2).mul hch).add (hx.mul hsh)
  have hk : ContDiff ℝ ∞ fun r : ℝ × Space3 => stretchAt r.1 r.2 :=
    ((contDiff_const.mul (contDiff_root.comp (hp 2))).div hd fun r =>
      (one_add_radiusSq_pos r.2).ne').div
      ((contDiff_root.comp hη).add ((hx.mul hch).add ((hp 2).mul hsh))) fun r =>
        (denominatorAt_pos r.1 r.2).ne'
  have hc : ContDiff ℝ ∞ fun r : ℝ × Space3 => Real.cos r.1 := Real.contDiff_cos.comp contDiff_fst
  have hs : ContDiff ℝ ∞ fun r : ℝ × Space3 => Real.sin r.1 := Real.contDiff_sin.comp contDiff_fst
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact ((hc.mul (hp 0)).sub (hs.mul (hp 1))).mul hk
  · exact ((hs.mul (hp 0)).add (hc.mul (hp 1))).mul hk
  · exact hη

theorem flow_zero (p : Space3) : flow 0 p = p := by
  have hh : heightAt 0 p = p 2 := by simp [heightAt]
  have hk : stretchAt 0 p = 1 := by
    have hD := (one_add_radiusSq_pos p).ne'
    have hN := (root_pos (p 2)).ne'
    simp only [stretchAt, denominatorAt, hh, levelAt, Real.cosh_zero, Real.sinh_zero, mul_one,
      mul_zero, add_zero, reeb_two]
    field_simp
    ring
  ext i
  fin_cases i <;> simp [flow, hh, hk]

theorem hasDerivAt_flow (p : Space3) (t : ℝ) :
    HasDerivAt (fun t => flow t p) (reeb (flow t p)) t := by
  have hden := (denominatorAt_pos t p).ne'
  have hη : HasDerivAt (fun t => heightAt t p) (levelAt t p) t :=
    (((Real.hasDerivAt_cosh t).const_mul (p 2)).add
      ((Real.hasDerivAt_sinh t).const_mul (reeb p 2))).congr_deriv (by simp [levelAt]; ring)
  have hξ : HasDerivAt (fun t => levelAt t p) (heightAt t p) t :=
    (((Real.hasDerivAt_cosh t).const_mul (reeb p 2)).add
      ((Real.hasDerivAt_sinh t).const_mul (p 2))).congr_deriv (by simp [heightAt]; ring)
  have hd : HasDerivAt (fun t => denominatorAt t p)
      (heightAt t p / root (heightAt t p) * denominatorAt t p) t :=
    ((((hasDerivAt_root (heightAt t p)).comp t hη).add hξ).congr_of_eventuallyEq
      (f₁ := fun t => denominatorAt t p) (Eventually.of_forall fun _ => rfl)).congr_deriv (by
      have hN := (root_pos (heightAt t p)).ne'
      simp only [denominatorAt]
      field_simp
      ring)
  have hk : HasDerivAt (fun t => stretchAt t p)
      (-(heightAt t p / root (heightAt t p)) * stretchAt t p) t :=
    ((hasDerivAt_const t (2 * root (p 2) / (1 + radiusSq p))).div hd hden).congr_deriv (by
      simp only [stretchAt]
      field_simp
      ring)
  have h0 := (((Real.hasDerivAt_cos t).mul_const (p 0)).sub
    ((Real.hasDerivAt_sin t).mul_const (p 1))).mul hk
  have h1 := (((Real.hasDerivAt_sin t).mul_const (p 0)).add
    ((Real.hasDerivAt_cos t).mul_const (p 1))).mul hk
  have h := ((h0.smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).add
    (h1.smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))).add
    (hη.smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_
  · ext i
    fin_cases i <;> simp [flow]
  · have h2 : flow t p 2 = heightAt t p := by simp [flow]
    have e2 := reeb_flow_two t p
    ext i
    fin_cases i
    · simp [reeb, h2]
      simp [flow]
      ring
    · simp [reeb, h2]
      simp [flow]
      ring
    · simp [e2]

theorem isReebFlow_flow : IsReebFlow form flow := by
  refine ⟨?_, flow_zero, fun p =>
    ⟨fun t => (hasDerivAt_flow p t).differentiableAt.mdifferentiableAt, fun t => ?_⟩⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact contDiff_flow.contMDiff
  · rw [show (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => flow t p) t (1 : ℝ) : Space3) = reeb (flow t p) from
      (congrArg (fun L : ℝ →L[ℝ] Space3 => L 1)
        (hasDerivAt_flow p t).hasFDerivAt.hasMFDerivAt.mfderiv).trans (one_smul ℝ _)]
    exact isReebVector_reeb _

theorem eq_flow {φ : ℝ → Space3 → Space3} (h : IsReebFlow form φ) : φ = flow :=
  Reeb.flow_unique isContactForm_form h isReebFlow_flow

/-- The closed orbit. -/
def circle (t : ℝ) : Space3 := !₂[Real.cos t, Real.sin t, 0]

theorem radiusSq_circle (t : ℝ) : radiusSq (circle t) = 1 := by simp [radiusSq, circle]

theorem flow_circle (t a : ℝ) : flow t (circle a) = circle (t + a) := by
  have h2 : circle a 2 = 0 := by simp [circle]
  have hk : stretchAt t (circle a) = 1 := by
    simp [stretchAt, denominatorAt, heightAt, levelAt, reeb_two, radiusSq_circle, h2, root_zero]
    norm_num
  ext i
  fin_cases i <;> simp [flow, hk, heightAt, reeb_two, radiusSq_circle, h2] <;>
    simp [circle, Real.cos_add, Real.sin_add]

theorem isReebOrbit_circle : IsReebOrbit form circle (2 * Real.pi) := by
  refine ⟨Real.two_pi_pos, ?_, fun t => ?_, fun a ha b hb h => ?_⟩
  · have e : circle = fun t => flow t (circle 0) := funext fun t => by simp [flow_circle]
    exact e ▸ isReebFlow_flow.2.2 _
  · ext i
    fin_cases i <;> simp [circle, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · have hc : Real.cos a = Real.cos b := by
      simpa [circle] using congrArg (fun v : Space3 => v 0) h
    have hs : Real.sin a = Real.sin b := by
      simpa [circle] using congrArg (fun v : Space3 => v 1) h
    obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
    have hπ := Real.pi_pos
    have h1 : (n : ℝ) < 1 := by nlinarith [ha.2, hb.1]
    have h2 : (-1 : ℝ) < n := by nlinarith [ha.1, hb.2]
    have h0 : n = 0 := by
      have h1' : n < 1 := by exact_mod_cast h1
      have h2' : -1 < n := by exact_mod_cast h2
      omega
    subst h0
    simp at hn
    linarith

/-- An orbit that fills the circle runs round it once in time `2 π`. -/
theorem eq_circle_of_isReebOrbit {γ : ℝ → Space3} {T : ℝ} (h : IsReebOrbit form γ T)
    (hr : range γ = range circle) : T = 2 * Real.pi ∧ ∃ a, γ = fun t => circle (t + a) := by
  obtain ⟨hT, hγ, hper, hinj⟩ := h
  obtain ⟨a, ha⟩ : γ 0 ∈ range circle := hr ▸ mem_range_self 0
  have e : γ = fun t => circle (t + a) := by
    have := Reeb.trajectory_eq isContactForm_form isReebFlow_flow hγ
      (isReebFlow_flow.2.2 (γ 0)) (t₀ := 0) (isReebFlow_flow.2.1 (γ 0)).symm
    rw [this, ← ha]
    exact funext fun t => flow_circle t a
  refine ⟨?_, a, e⟩
  subst e
  obtain ⟨-, -, hper', hinj'⟩ := isReebOrbit_circle
  have hπ := Real.two_pi_pos
  rcases lt_trichotomy T (2 * Real.pi) with h | h | h
  · have h1 : circle (0 + T + a) = circle (0 + a) := hper 0
    obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj
      (by simpa [circle] using congrArg (fun v : Space3 => v 0) h1)
      (by simpa [circle] using congrArg (fun v : Space3 => v 1) h1))
    have h3 : (n : ℝ) < 1 := by nlinarith
    have h4 : 0 < (n : ℝ) := by nlinarith
    have h3' : n < 1 := by exact_mod_cast h3
    have h4' : 0 < n := by exact_mod_cast h4
    omega
  · exact h
  · have h2 : circle (0 + a) = circle (2 * Real.pi + a) := by
      rw [show 2 * Real.pi + a = a + 2 * Real.pi from add_comm _ _, hper' a, zero_add]
    have := hinj ⟨le_rfl, hT⟩ ⟨hπ.le, h⟩ h2
    linarith

/-- A vector of the contact plane over the circle: radial and vertical parts. -/
def frameVector (a r z : ℝ) : Space3 := !₂[r * Real.cos a, r * Real.sin a, z]

/-- The linearised flow along the circle. -/
theorem flowDifferential_circle (t a r z : ℝ) :
    Manifold3.flowDifferential flow t (circle a) (frameVector a r z) =
      frameVector (t + a) (r * Real.cosh t - z * Real.sinh t)
        (z * Real.cosh t - r * Real.sinh t) := by
  set p := circle a with hpdef
  have hp : ∀ j : Fin 3, HasFDerivAt (fun q : Space3 => q j)
      (EuclideanSpace.proj j : Space3 →L[ℝ] ℝ) p := fun j =>
    (EuclideanSpace.proj j : Space3 →L[ℝ] ℝ).hasFDerivAt
  have hD := (one_add_radiusSq_pos p).ne'
  have hu := ((hp 0).pow 2).fun_add ((hp 1).pow 2)
  have hN := (hasDerivAt_root (p 2)).comp_hasFDerivAt p (hp 2)
  have hinv := (hasDerivAt_inv hD).comp_hasFDerivAt p (hu.const_add 1)
  have hξ := (hN.mul (hu.const_sub 1)).mul hinv
  have hη := ((hp 2).mul_const (Real.cosh t)).fun_add (hξ.mul_const (Real.sinh t))
  have hlev := (hξ.mul_const (Real.cosh t)).fun_add ((hp 2).mul_const (Real.sinh t))
  have hden := ((hasDerivAt_root (heightAt t p)).comp_hasFDerivAt_of_eq p hη
    (by simp [heightAt, reeb_two, radiusSq, div_eq_mul_inv])).fun_add hlev
  have hdinv := (hasDerivAt_inv (denominatorAt_pos t p).ne').comp_hasFDerivAt_of_eq p hden
    (by simp [denominatorAt, heightAt, levelAt, reeb_two, radiusSq, div_eq_mul_inv])
  have hk := ((hN.const_mul 2).mul hinv).mul hdinv
  have h0 := (((hp 0).const_mul (Real.cos t)).fun_sub ((hp 1).const_mul (Real.sin t))).mul hk
  have h1 := (((hp 0).const_mul (Real.sin t)).fun_add ((hp 1).const_mul (Real.cos t))).mul hk
  have h : HasFDerivAt (flow t) _ p := (((h0.smul_const (EuclideanSpace.single (0 : Fin 3)
    (1 : ℝ))).fun_add (h1.smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))).fun_add
    (hη.smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))).congr_of_eventuallyEq
      (Eventually.of_forall fun q => by
        ext i
        fin_cases i <;> simp [flow, stretchAt, denominatorAt, heightAt, levelAt, reeb_two,
          radiusSq, div_eq_mul_inv])
  refine (congrArg (fun L : Space3 →L[ℝ] Space3 => L (frameVector a r z))
    h.hasMFDerivAt.mfderiv).trans ?_
  have c0 : p 0 = Real.cos a := by simp [hpdef, circle]
  have c1 : p 1 = Real.sin a := by simp [hpdef, circle]
  have c2 : p 2 = 0 := by simp [hpdef, circle]
  ext i
  have hone := Real.cos_sq_add_sin_sq a
  fin_cases i <;>
    simp [frameVector, c0, c1, c2, root_zero, denominatorAt, heightAt, levelAt, reeb_two,
      radiusSq, Real.cos_add, Real.sin_add]
  · linear_combination r * (Real.cosh t - 1) *
      (Real.cos t * Real.cos a - Real.sin t * Real.sin a) * hone
  · linear_combination r * (Real.cosh t - 1) *
      (Real.sin t * Real.cos a + Real.cos t * Real.sin a) * hone
  · linear_combination -(Real.sinh t * r) * hone

end EmbeddedContact.Hyperboloid

end
