/-
Frames that carry the structures scaled to a cut-off along a representative.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Transported
import Canon.HeegaardFloer.Holomorphic.Orientation
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Tilted representatives

While a tamed path is scaled towards the complex structure, the frame of a representative is
tilted inside a compact subset of the interior of the strip so that in it the structure read in
the frame stays where a cut-off is one, and follows the scaling where it is zero.  Both the tilt
and the structure in the tilted frame are given by the deviation of the structure from `i`.

## Main definitions

* `FloerAnalysis.Orientation.IsCutoff`: a cut-off in the interior.
* `FloerAnalysis.Orientation.tiltedRep`: the representative with the tilted frame.

## Main results

* `FloerAnalysis.Orientation.lead_tiltedRep`: the structure in the tilted frame.
* `FloerAnalysis.Orientation.isContinuousFamily_tiltedRep`: the family.
* `FloerAnalysis.Orientation.continuous_scaledPath`: the scaled paths.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer HeegaardFloer.PathCoefficients

set_option maxSynthPendingDepth 3

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ}

/-- The map `(1 + τ μ) (1 + σ μ)⁻¹`, and one for equal parameters. -/
def shrink (μ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (τ σ : ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  if τ = σ then 1 else (1 + τ • μ) * Ring.inverse (1 + σ • μ)

/-- For equal parameters it is one. -/
theorem shrink_self (μ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (τ : ℝ) : shrink μ τ τ = 1 :=
  if_pos rfl

variable {μ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {τ σ : ℝ}

/-- The formula, where it makes sense. -/
theorem shrink_eq (hσ : IsUnit (1 + σ • μ)) :
    shrink μ τ σ = (1 + τ • μ) * Ring.inverse (1 + σ • μ) := by
  rw [shrink]
  split_ifs with h
  · rw [h, Ring.mul_inverse_cancel _ hσ]
  · rfl

/-- It is invertible. -/
theorem isUnit_shrink (hτ : IsUnit (1 + τ • μ)) (hσ : IsUnit (1 + σ • μ)) :
    IsUnit (shrink μ τ σ) := by
  rw [shrink_eq hσ]
  exact hτ.mul hσ.ringInverse

/-- It carries the conjugate by `1 + σ μ` to that by `1 + τ μ`. -/
theorem shrink_conj (hτ : IsUnit (1 + τ • μ)) (hσ : IsUnit (1 + σ • μ))
    (Z : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    Ring.inverse (shrink μ τ σ) * ((1 + τ • μ) * Z * Ring.inverse (1 + τ • μ)) * shrink μ τ σ =
      (1 + σ • μ) * Z * Ring.inverse (1 + σ • μ) := by
  rw [shrink_eq hσ]
  obtain ⟨a, ha⟩ := hτ
  obtain ⟨b, hb⟩ := hσ
  rw [← ha, ← hb, Ring.inverse_unit, Ring.inverse_unit,
    ← Units.val_mul, Ring.inverse_unit, mul_inv_rev, inv_inv]
  simp [mul_assoc]

/-- `1 + t μ` commutes with conjugation. -/
theorem one_add_smul_units_conj (a : ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))ˣ) (t : ℝ) :
    1 + t • ((a : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) * μ *
        (↑a⁻¹ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))) =
      (a : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) * (1 + t • μ) *
        (↑a⁻¹ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) := by
  rw [mul_add, mul_one, add_mul, a.mul_inv, mul_smul_comm, smul_mul_assoc]

/-- It commutes with conjugation. -/
theorem shrink_units_conj (a : ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))ˣ) (hσ : IsUnit (1 + σ • μ)) :
    shrink ((a : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) * μ * (↑a⁻¹ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))) τ σ =
      (a : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) * shrink μ τ σ *
        (↑a⁻¹ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) := by
  have hσ' : IsUnit (1 + σ • ((a : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) * μ *
      (↑a⁻¹ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)))) := by
    rw [one_add_smul_units_conj]
    exact (a.isUnit.mul hσ).mul a⁻¹.isUnit
  rw [shrink_eq hσ', shrink_eq hσ, one_add_smul_units_conj, one_add_smul_units_conj,
    Scaling.inverse_conj a hσ]
  simp [mul_assoc]

/-- A point between `τ` and one. -/
theorem cutLevel_mem {τ c : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) :
    τ + c * (1 - τ) ∈ Icc (0 : ℝ) 1 := by
  constructor <;> nlinarith [hτ.1, hτ.2, hc.1, hc.2]

/-- A smooth function with values in `[0, 1]`, zero on the edges and late. -/
structure IsCutoff (χ : ℝ × ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ χ
  mem : ∀ q, χ q ∈ Icc (0 : ℝ) 1
  edge : ∀ q, q.1 = 0 ∨ q.1 = 1 → χ q = 0
  late : ∃ R : ℝ, ∀ q, R ≤ |q.2| → χ q = 0

/-- A disc in the interior has a cut-off that is one on it. -/
theorem exists_discCutoff {c : ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (h : ∀ q, StripRep.distFrom c q ≤ ρ → q ∈ Ioo (0 : ℝ) 1 ×ˢ univ) :
    ∃ χ, IsCutoff χ ∧ ∀ q, StripRep.distFrom c q ≤ ρ → χ q = 1 := by
  set z : ℝ × ℝ → ℂ := fun q => Complex.equivRealProd.symm q - Complex.equivRealProd.symm c
    with hz
  have hnorm : ∀ q, ‖z q‖ = StripRep.distFrom c q := fun q => rfl
  have hre : ∀ q, (z q).re = q.1 - c.1 ∧ (z q).im = q.2 - c.2 := fun q => by
    simp [hz, Complex.equivRealProd]
  have hside : ∀ e : ℝ, |e| = ρ → c.1 + e ∈ Ioo (0 : ℝ) 1 := fun e he => by
    refine (h (c.1 + e, c.2) (le_of_eq ?_)).1
    rw [← hnorm, show z (c.1 + e, c.2) = (e : ℂ) from Complex.ext (by simp [hre]) (by simp [hre]),
      Complex.norm_real, Real.norm_eq_abs, he]
  have hl := hside (-ρ) (by rw [abs_neg, abs_of_pos hρ])
  have hr := hside ρ (abs_of_pos hρ)
  have hlt : ρ < (ρ + min c.1 (1 - c.1)) / 2 := by
    have : ρ < min c.1 (1 - c.1) := lt_min (by linarith [hl.1]) (by linarith [hr.2])
    linarith
  let B : ContDiffBump (0 : ℂ) := ⟨ρ, (ρ + min c.1 (1 - c.1)) / 2, hρ, hlt⟩
  refine ⟨fun q => B (z q), ⟨B.contDiff.comp ((Complex.equivRealProdCLM.symm.contDiff).sub
    contDiff_const), fun q => ⟨B.nonneg, B.le_one⟩, fun q hq => B.zero_of_le_dist ?_,
    |c.2| + B.rOut, fun q hq => B.zero_of_le_dist ?_⟩, fun q hq =>
      B.one_of_mem_closedBall (by simpa [hnorm] using hq)⟩
  · rw [dist_zero_right]
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    rw [(hre q).1]
    have := min_le_left c.1 (1 - c.1)
    have := min_le_right c.1 (1 - c.1)
    show (ρ + min c.1 (1 - c.1)) / 2 ≤ _
    rcases hq with e | e <;> rw [e]
    · exact le_abs.2 (Or.inr (by linarith))
    · exact le_abs.2 (Or.inl (by linarith))
  · rw [dist_zero_right]
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    rw [(hre q).2]
    linarith [abs_sub_abs_le_abs_sub q.2 c.2]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X}
  {φ : WhitneyClass Tα Tβ x y} {r : StripRep d X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {χ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}

/-- The deviation of the structure from `i`, read in the frame. -/
def frameDeviation (r : StripRep d X) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (p : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  r.coframe p * Scaling.deviation (GLUB.flatPath J p.1 (r.map p)) * r.frame p

/-- The tilt of the frame at the level `τ`. -/
def frameTilt (χ : ℝ × ℝ → ℝ) (r : StripRep d X) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (τ : ℝ) (p : ℝ × ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  shrink (frameDeviation r J p) τ (τ + χ p * (1 - τ))

/-- The representative with the tilted frame. -/
def tiltedRep (χ : ℝ × ℝ → ℝ) (r : StripRep d X) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (τ : ℝ) : StripRep d X :=
  (r.map, fun p => r.frame p * frameTilt χ r J τ p,
    fun p => Ring.inverse (frameTilt χ r J τ p) * r.coframe p, r.potential)

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Where the cut-off vanishes the frame is not tilted. -/
theorem frameTilt_of_eq_zero (h : χ p = 0) : frameTilt χ r J τ p = 1 := by
  rw [frameTilt, h, zero_mul, add_zero, shrink_self]

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- At the level one it is the representative. -/
theorem tiltedRep_one : tiltedRep χ r J 1 = r := by
  have h : ∀ p, frameTilt χ r J 1 p = 1 := fun p => by
    rw [frameTilt, sub_self, mul_zero, add_zero, shrink_self]
  refine Prod.ext rfl (Prod.ext (funext fun p => ?_) (Prod.ext (funext fun p => ?_) rfl))
  · show r.frame p * frameTilt χ r J 1 p = r.frame p
    rw [h, mul_one]
  · show Ring.inverse (frameTilt χ r J 1 p) * r.coframe p = r.coframe p
    rw [h, Ring.inverse_one, one_mul]

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] (hJ : IsTamedPath Tα Tβ J) (hr : r.IsOver φ)
include hJ

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- Along a tamed path the deviations may be scaled. -/
theorem IsTamedPath.isUnit_flatPath {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (z : X) :
    IsUnit (GLUB.flatPath J s z + Scaling.mulI (Fin d → ℂ)) ∧
      IsUnit (1 + t • Scaling.deviation (GLUB.flatPath J s z)) := by
  obtain ⟨β, hβ, -⟩ := hJ.exists_form z
  exact (hβ s hs).isUnit ht

include hr

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- In the frame they may be scaled as well. -/
theorem isUnit_frameDeviation (hp : p ∈ HeegaardFloer.strip) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsUnit (1 + t • frameDeviation r J p) := by
  let a : ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))ˣ :=
    ⟨r.coframe p, r.frame p, (hr.2.1 p hp).2, (hr.2.1 p hp).1⟩
  exact (one_add_smul_units_conj a t).symm ▸
    (a.isUnit.mul (hJ.isUnit_flatPath hp.1 ht (r.map p)).2).mul a⁻¹.isUnit

/-- The deviation in the frame is smooth. -/
theorem contDiffOn_frameDeviation : ContDiffOn ℝ ∞ (frameDeviation r J) HeegaardFloer.strip := by
  have hA : ContDiffOn ℝ ∞ (lead r J) HeegaardFloer.strip :=
    (hasUniformDerivBounds_coefficients hr hJ.1).1.1 () |>.of_le le_rfl
  have hI := contDiffOn_frameStructure hr
  have e : ∀ q ∈ HeegaardFloer.strip, IsUnit (lead r J q + frameStructure r q) ∧
      frameDeviation r J q =
        Ring.inverse (lead r J q + frameStructure r q) * (frameStructure r q - lead r J q) := by
    intro q hq
    let a : ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))ˣ :=
      ⟨r.coframe q, r.frame q, (hr.2.1 q hq).2, (hr.2.1 q hq).1⟩
    let A := GLUB.flatPath J q.1 (r.map q)
    have hu := (hJ.isUnit_flatPath hq.1 (left_mem_Icc.2 zero_le_one) (r.map q)).1
    have e1 : lead r J q + frameStructure r q =
        (a : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) * (A + Scaling.mulI (Fin d → ℂ)) * ↑a⁻¹ := by
      rw [mul_add, add_mul]
      rfl
    have e2 : frameStructure r q - lead r J q =
        (a : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) * (Scaling.mulI (Fin d → ℂ) - A) * ↑a⁻¹ := by
      rw [mul_sub, sub_mul]
      rfl
    refine ⟨e1 ▸ (a.isUnit.mul hu).mul a⁻¹.isUnit, ?_⟩
    rw [e1, e2, Scaling.inverse_conj a hu]
    show (a : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) * (Ring.inverse (A + Scaling.mulI (Fin d → ℂ)) *
      (Scaling.mulI (Fin d → ℂ) - A)) * ↑a⁻¹ = _
    simp only [mul_assoc, Units.inv_mul_cancel_left]
    rfl
  exact ((contDiffOn_inverse (hA.add hI) fun q hq => (e q hq).1).clm_comp (hI.sub hA)).congr
    fun q hq => (e q hq).2

variable (hχ : IsCutoff χ)
include hχ

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The tilt is invertible. -/
theorem isUnit_frameTilt {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hp : p ∈ HeegaardFloer.strip) :
    IsUnit (frameTilt χ r J τ p) :=
  isUnit_shrink (isUnit_frameDeviation hJ hr hp hτ)
    (isUnit_frameDeviation hJ hr hp (cutLevel_mem hτ (hχ.mem p)))

/-- The tilt is smooth in all variables. -/
theorem contDiffOn_frameTilt :
    ContDiffOn ℝ ∞ (fun a : ℝ × (ℝ × ℝ) => frameTilt χ r J a.1 a.2)
      (Icc (0 : ℝ) 1 ×ˢ HeegaardFloer.strip) := by
  have hμ : ContDiffOn ℝ ∞ (fun a : ℝ × (ℝ × ℝ) => frameDeviation r J a.2)
      (Icc (0 : ℝ) 1 ×ˢ HeegaardFloer.strip) :=
    (contDiffOn_frameDeviation hJ hr).comp contDiffOn_snd fun _ ha => ha.2
  have hu : ∀ a ∈ Icc (0 : ℝ) 1 ×ˢ HeegaardFloer.strip,
      IsUnit (1 + (a.1 + χ a.2 * (1 - a.1)) • frameDeviation r J a.2) := fun a ha =>
    isUnit_frameDeviation hJ hr ha.2 (cutLevel_mem ha.1 (hχ.mem _))
  exact ((contDiffOn_const.add (contDiffOn_fst.smul hμ)).clm_comp
    (contDiffOn_inverse (contDiffOn_const.add ((contDiffOn_fst.add
      ((hχ.contDiff.comp contDiff_snd).contDiffOn.mul (contDiffOn_const.sub contDiffOn_fst))).smul
        hμ)) hu)).congr fun a ha => shrink_eq (hu a ha)

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- **The structure in the tilted frame** is the structure scaled to the cut level. -/
theorem lead_tiltedRep {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hp : p ∈ HeegaardFloer.strip) :
    lead (tiltedRep χ r J τ) (Scaling.scaledPath (fun _ _ => τ) J) p =
      lead r (Scaling.scaledPath (fun _ _ => τ + χ p * (1 - τ)) J) p := by
  set σ := τ + χ p * (1 - τ)
  set D := Scaling.deviation (GLUB.flatPath J p.1 (r.map p)) with hD
  let a : ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))ˣ :=
    ⟨r.coframe p, r.frame p, (hr.2.1 p hp).2, (hr.2.1 p hp).1⟩
  have hτu := (hJ.isUnit_flatPath hp.1 hτ (r.map p)).2
  have hσu := (hJ.isUnit_flatPath hp.1 (cutLevel_mem hτ (hχ.mem p)) (r.map p)).2
  have hK : IsUnit (shrink D τ σ) := isUnit_shrink hτu hσu
  have hT : frameTilt χ r J τ p = r.coframe p * shrink D τ σ * r.frame p :=
    shrink_units_conj a hσu
  have hT' : Ring.inverse (frameTilt χ r J τ p) =
      r.coframe p * Ring.inverse (shrink D τ σ) * r.frame p := by
    rw [hT]
    exact Scaling.inverse_conj a hK
  have hFC : r.frame p * r.coframe p = 1 := (hr.2.1 p hp).1
  show (Ring.inverse (frameTilt χ r J τ p) * r.coframe p) *
      (Scaling.ofDeviation (τ • D) * (r.frame p * frameTilt χ r J τ p)) =
    r.coframe p * (Scaling.ofDeviation (σ • D) * r.frame p)
  rw [hT', hT, mul_assoc (r.coframe p * Ring.inverse _), hFC, mul_one, ← mul_assoc (r.frame p),
    ← mul_assoc (r.frame p), hFC, one_mul,
    show Scaling.ofDeviation (σ • D) = Ring.inverse (shrink D τ σ) * Scaling.ofDeviation (τ • D) *
      shrink D τ σ from (shrink_conj hτu hσu _).symm]
  simp only [mul_assoc]

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] hJ hr in
/-- Late the tilted representative is the representative. -/
theorem exists_late_tiltedRep (σ : ℤˣ) : ∃ R : ℝ, ∀ (τ : ℝ) (p : ℝ × ℝ), R ≤ ((σ : ℤ) : ℝ) * p.2 →
    χ p = 0 ∧ (tiltedRep χ r J τ).map p = r.map p ∧ (tiltedRep χ r J τ).frame p = r.frame p ∧
      (tiltedRep χ r J τ).coframe p = r.coframe p := by
  obtain ⟨R, hR⟩ := hχ.late
  refine ⟨R, fun τ p hp => ?_⟩
  have h0 : χ p = 0 := hR p (hp.trans (by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [le_abs_self, neg_le_abs]))
  refine ⟨h0, rfl, ?_, ?_⟩
  · show r.frame p * frameTilt χ r J τ p = r.frame p
    rw [frameTilt_of_eq_zero h0, mul_one]
  · show Ring.inverse (frameTilt χ r J τ p) * r.coframe p = r.coframe p
    rw [frameTilt_of_eq_zero h0, Ring.inverse_one, one_mul]

/-- **The tilted representative** is over the class. -/
theorem isOver_tiltedRep {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) : (tiltedRep χ r J τ).IsOver φ := by
  have hsm : ContDiffOn ℝ ∞ (frameTilt χ r J τ) HeegaardFloer.strip :=
    (contDiffOn_frameTilt hJ hr hχ).comp (contDiffOn_const.prodMk contDiffOn_id) fun q hq =>
      ⟨hτ, hq⟩
  have he : ∀ c : ℝ, c = 0 ∨ c = 1 → ∀ t : ℝ,
      (tiltedRep χ r J τ).frame (c, t) = r.frame (c, t) := fun c hc t => by
    show r.frame (c, t) * frameTilt χ r J τ (c, t) = r.frame (c, t)
    rw [frameTilt_of_eq_zero (hχ.edge _ hc), mul_one]
  refine ⟨hr.1, fun q hq => ?_, ?_, hr.2.2.2.1, fun t => ?_, ?_, ?_⟩
  · have hu := isUnit_frameTilt hJ hr hχ hτ hq
    have h1 : r.frame q * r.coframe q = 1 := (hr.2.1 q hq).1
    have h2 : r.coframe q * r.frame q = 1 := (hr.2.1 q hq).2
    refine ⟨?_, ?_⟩
    · show r.frame q * frameTilt χ r J τ q * (Ring.inverse (frameTilt χ r J τ q) * r.coframe q) = 1
      rw [mul_assoc, ← mul_assoc (frameTilt χ r J τ q), Ring.mul_inverse_cancel _ hu, one_mul, h1]
    · show Ring.inverse (frameTilt χ r J τ q) * r.coframe q * (r.frame q * frameTilt χ r J τ q) = 1
      rw [mul_assoc, ← mul_assoc (r.coframe q), h2, one_mul, Ring.inverse_mul_cancel _ hu]
  · exact hr.2.2.1.comp (f := fun a : (ℝ × ℝ) × (Fin d → ℂ) => (a.1, frameTilt χ r J τ a.1 a.2))
      (contDiffOn_fst.prodMk ((hsm.comp contDiffOn_fst fun a ha => ha.1).clm_apply
        contDiffOn_snd)).contMDiffOn fun a ha => ⟨ha.1, mem_univ _⟩
  · rw [he 1 (Or.inr rfl), he 0 (Or.inl rfl)]
    exact hr.2.2.2.2.1 t
  all_goals
    obtain ⟨R, hR⟩ := exists_late_tiltedRep (r := r) (J := J) hχ _
    refine hasEnd_of_eq_late hr ?_ (R := R) fun q _ hqR =>
      ⟨rfl, (hR τ q hqR).2.2.1, rfl⟩
  exacts [hr.2.2.2.2.2.1, hr.2.2.2.2.2.2]

/-- **The family of tilted representatives** is continuous. -/
theorem isContinuousFamily_tiltedRep {θ : ℝ → ℝ} (hθ : Continuous θ)
    (hθm : ∀ τ, θ τ ∈ Icc (0 : ℝ) 1) :
    StripRep.IsContinuousFamily (fun τ => tiltedRep χ r J (θ τ)) x y := by
  refine ⟨?_, hr.2.2.2.1.continuousOn.comp continuous_snd.continuousOn fun a ha => ha.2, ?_, ?_⟩
  · exact hr.2.2.1.continuousOn.comp
      (f := fun a : ℝ × (ℝ × ℝ) × (Fin d → ℂ) => (a.2.1, frameTilt χ r J (θ a.1) a.2.1 a.2.2))
      (((continuous_fst.comp continuous_snd).continuousOn).prodMk
        (((contDiffOn_frameTilt hJ hr hχ).continuousOn.comp
          (f := fun a : ℝ × (ℝ × ℝ) × (Fin d → ℂ) => (θ a.1, a.2.1))
          ((hθ.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)).continuousOn
          fun a ha => ⟨hθm _, ha.2.1⟩).clm_apply
            (continuous_snd.comp continuous_snd).continuousOn))
      fun a ha => ⟨ha.2.1, mem_univ _⟩
  all_goals
    obtain ⟨R, hR⟩ := exists_late_tiltedRep (r := r) (J := J) hχ _
    refine hasUniformEnd_of_eq_late hr ?_ (R₁ := R) fun τ _ q _ hqR =>
      ⟨rfl, (hR (θ τ) q hqR).2.2.1, rfl⟩
  exacts [hr.2.2.2.2.2.1, hr.2.2.2.2.2.2]

omit hr hχ in
/-- **The scaled paths** vary continuously. -/
theorem continuous_scaledPath {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hθm : ∀ τ, θ τ ∈ Icc (0 : ℝ) 1) :
    Continuous (X := ℝ) (Y := EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
      fun τ => Scaling.scaledPath (fun _ _ => θ τ) J := by
  refine continuousOn_univ.1 (continuousOn_smoothFamily isOpen_univ fun z a ha => ?_)
  have key : ∀ b ∈ (univ : Set ℝ) ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).target),
      IsUnit (coefficients J z b.2 + Scaling.mulI (Fin d → ℂ)) ∧
      IsUnit (1 + θ b.1 • Scaling.deviation (coefficients J z b.2)) ∧
      coefficients (Scaling.scaledPath (fun _ _ => θ b.1) J) z b.2 =
        Scaling.scaleToI (θ b.1) (coefficients J z b.2) := fun b hb => by
    obtain ⟨h1, h2⟩ := hJ.isUnit_flatPath hb.2.1 (hθm b.1)
      ((extChartAt 𝓘(ℝ, Fin d → ℂ) z).symm b.2.2)
    exact Scaling.coefficients_scaledPath (J := J) (ρ := fun _ _ => θ b.1) z (s := b.2.1) hb.2.2
      h1 h2
  exact ((Scaling.contDiffAt_scaleToI (key a ha).1 (key a ha).2.1).comp_contDiffWithinAt a
    (f := fun b : ℝ × (ℝ × (Fin d → ℂ)) => (θ b.1, coefficients J z b.2))
    ((hθ.comp contDiff_fst).contDiffWithinAt.prodMk
      ((contDiffOn_coefficients hJ.1.2 z a.2 ha.2).comp a contDiffWithinAt_snd
        fun b hb => hb.2))).congr (fun b hb => (key b hb).2.2) (key a ha).2.2

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] hr hχ in
/-- Scaling by one changes no orientation. -/
theorem orientationSign_scaledPath_one (F : FramedTori (d := d) Tα Tβ)
    (sgn : (Fin d → ℝ) → (Fin d → ℝ) →
      (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ) (r : StripRep d X)
    (b : StripBorder d) :
    orientationSign sgn F x y (Scaling.scaledPath (fun _ _ => 1) J) r b =
      orientationSign sgn F x y J r b := by
  have h : scalingOperator r (Scaling.scaledPath (fun _ _ => 1) J) = scalingOperator r J := by
    funext t ξ q
    simp only [scalingOperator, StripRep.operator]
    split
    · next hq =>
      obtain ⟨β, hβ, -⟩ := hJ.exists_form (r.map q)
      have h := hβ q.1 hq.1
      have e : Scaling.scaleToI (1 : ℝ) (GLUB.flatPath J q.1 (r.map q)) =
          GLUB.flatPath J q.1 (r.map q) :=
        Scaling.scaleToI_one h.sq (h.isUnit (right_mem_Icc.2 zero_le_one)).1
      rw [show Scaling.scaledPath (fun _ _ => t) (Scaling.scaledPath (fun _ _ => (1 : ℝ)) J) q.1
          (r.map q) = Scaling.scaledPath (fun _ _ => t) J q.1 (r.map q) from
        congrArg (Scaling.scaleToI t) e]
    · rfl
  unfold orientationSign HasOrientationSign
  rw [h]

end FloerAnalysis.Orientation
