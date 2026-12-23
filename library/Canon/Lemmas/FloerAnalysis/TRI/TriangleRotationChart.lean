/-
A chart family along a triangle read in the turned coordinate.
-/
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRegular
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotationEquation
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotationModuli

/-!
# Turned chart families

A chart family along a triangle, read in the coordinate at the puncture, is a family along the
rotated triangle.  On the open strip its coefficients for the rotated family are the turn of the
coefficients: that of the derivative at the moved point, and the term of order zero there changed
by the derivative of the turn.

## Main results

* `FloerAnalysis.turnChart`: the turned family, `FloerAnalysis.stripForm_rotateTriangle`.
* `FloerAnalysis.triangleLead_turnChart`, `FloerAnalysis.triangleZero_turnChart`: the coefficients.
* `FloerAnalysis.scaledZero_turnChart`: the scaled term of order zero.
-/

open Set Metric Filter HeegaardFloer
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis

/-- In the strip the automorphism of the disc is the coordinate at the puncture. -/
theorem vertexShiftFun_trianglePoint {x : ℝ × ℝ} (hx : x ∈ triangleStrip) :
    vertexShiftFun (trianglePoint x) = trianglePoint (cornerCoord x) := by
  have h := vertexShift_stripPointIn (s := ⟨x.1, hx.1.1⟩) (t := x.2)
    fun h => hx.2 (Prod.ext h.1 h.2)
  rw [coe_vertexShift] at h
  refine h.trans (congrArg stripMap ?_)
  simp only [cornerCoord, holoMap, Complex.equivRealProdCLM_symm_apply,
    Complex.equivRealProdCLM_apply, Complex.re_add_im]

variable {d : ℕ} {X : Type*} [TopologicalSpace X]

/-- The strip form of a rotated triangle is the strip form at the turned point. -/
theorem stripForm_rotateTriangle (u : C(closedBall (0 : ℂ) 1, X)) {x : ℝ × ℝ}
    (hx : x ∈ triangleStrip) :
    stripForm (rotateTriangle u) x = stripForm u (cornerCoord x) := by
  show diskExtension (rotateTriangle u) (trianglePoint x) =
    diskExtension u (trianglePoint (cornerCoord x))
  rw [diskExtension_rotateTriangle u (trianglePoint_mem hx).1, vertexShiftFun_trianglePoint hx]

/-- A chart family read in the turned coordinate. -/
def turnChart (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) : (ℝ × ℝ) × (Fin d → ℂ) → X :=
  fun q => Φ (cornerCoord q.1, q.2)

variable [ChartedSpace (Fin d → ℂ) X] {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {x : ℝ × ℝ}
  {v : Fin d → ℂ}

/-- The derivatives of a turned chart family. -/
theorem fibreDeriv_baseDeriv_turnChart (hx : x ∈ interior strip)
    (hΦ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ (cornerCoord x, v)) :
    GLUB.fibreDeriv (turnChart Φ) (x, v) = GLUB.fibreDeriv Φ (cornerCoord x, v) ∧
      ∀ w, GLUB.baseDeriv (turnChart Φ) (x, v) w = GLUB.baseDeriv Φ (cornerCoord x, v)
        (planeMul (cornerDeriv 0 (Complex.equivRealProdCLM.symm x)) w) := by
  set M := planeMul (cornerDeriv 0 (Complex.equivRealProdCLM.symm x))
  have hg : HasFDerivAt (fun q : (ℝ × ℝ) × (Fin d → ℂ) => (cornerCoord q.1, q.2))
      ((M.comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (Fin d → ℂ))).prod
        (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (Fin d → ℂ))) (x, v) :=
    ((hasFDerivAt_holoMap
      (hasDerivAt_cornerMap (mem_interior_strip_iff.1 hx))).comp (x, v) hasFDerivAt_fst).prodMk
        hasFDerivAt_snd
  have h := mfderiv_comp (I := 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)))
    (I' := 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ))) (I'' := 𝓘(ℝ, Fin d → ℂ)) (x, v) hΦ
    hg.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, hg.fderiv] at h
  have key : ∀ w : (ℝ × ℝ) × (Fin d → ℂ), GLUB.flatDeriv (turnChart Φ) (x, v) w =
      GLUB.flatDeriv Φ (cornerCoord x, v) (M w.1, w.2) :=
    fun w => ContinuousLinearMap.ext_iff.1 h w
  refine ⟨ContinuousLinearMap.ext fun w => (key (0, w)).trans ?_, fun w => key (w, 0)⟩
  simp [GLUB.fibreDeriv]

variable {P : Type*} {J : P → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {c : P}

/-- The coefficient of the derivative of a turned chart family is that at the turned point. -/
theorem triangleLead_turnChart (hx : x ∈ interior strip) (hxT : x ∈ triangleStrip)
    (hΦ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ (cornerCoord x, v)) :
    triangleLead (turnChart Φ) (fun q => rotateFamily (J q)) x (c, v) =
      triangleLead Φ J (cornerCoord x) (c, v) := by
  simp only [triangleLead, GLUB.chartA, (fibreDeriv_baseDeriv_turnChart hx hΦ).1, rotateFamily,
    vertexShiftFun_trianglePoint hxT]
  rfl

/-- The term of order zero of a turned chart family is that at the turned point, changed by the
derivative of the turn. -/
theorem triangleZero_turnChart (hx : x ∈ interior strip) (hxT : x ∈ triangleStrip)
    (hΦ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ (cornerCoord x, v))
    (hf : (GLUB.fibreDeriv Φ (cornerCoord x, v)).IsInvertible)
    (hJ : ∀ q w, J c (trianglePoint (cornerCoord x)) q
      (J c (trianglePoint (cornerCoord x)) q w) = -w) :
    triangleZero (turnChart Φ) (fun q => rotateFamily (J q)) x (c, v) =
      Punctured.cornerFactor (triangleLead Φ J (cornerCoord x) (c, v))
        (cornerDeriv 0 (Complex.equivRealProdCLM.symm x))
        (triangleZero Φ J (cornerCoord x) (c, v)) := by
  obtain ⟨hF, hB⟩ := fibreDeriv_baseDeriv_turnChart hx hΦ
  set κ := cornerDeriv 0 (Complex.equivRealProdCLM.symm x)
  set B := GLUB.baseDeriv Φ (cornerCoord x, v)
  set L := GLUB.flatPath (fun _ => J c (trianglePoint (cornerCoord x))) (cornerCoord x).1
    (Φ (cornerCoord x, v)) with hL
  have hsq : ∀ w, L (L w) = -w := hJ _
  have hsplit : ∀ r s : ℝ, B (r, s) = r • B (1, 0) + s • B (0, 1) := fun r s => by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  simp only [triangleZero, triangleLead, GLUB.chartA, GLUB.chartB, hF, hB, rotateFamily,
    vertexShiftFun_trianglePoint hxT, planeMul_apply]
  show (GLUB.fibreDeriv Φ (cornerCoord x, v)).inverse (B _ + L (B _)) = _
  rw [hsplit, hsplit (0 * κ.re - 1 * κ.im)]
  simp only [Punctured.cornerFactor_apply, ContinuousLinearMap.comp_apply, ← hL]
  rw [hf.self_apply_inverse]
  simp only [map_add, map_smul, hsq, map_neg]
  module

/-- The scaled term of order zero of a turned chart family. -/
theorem scaledZero_turnChart (hx : x ∈ interior strip) (hxT : x ∈ triangleStrip)
    (hΦ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ (cornerCoord x, v))
    (hf : (GLUB.fibreDeriv Φ (cornerCoord x, v)).IsInvertible)
    (hJ : ∀ q w, J c (trianglePoint (cornerCoord x)) q
      (J c (trianglePoint (cornerCoord x)) q w) = -w) :
    Punctured.scaledZero {0} (triangleZero (turnChart Φ) fun q => rotateFamily (J q)) x (c, v) =
      Punctured.cornerFactor (triangleLead Φ J (cornerCoord x) (c, v)) (Punctured.turnFactor x)
        (Punctured.scaledZero {0} (triangleZero Φ J) (cornerCoord x) (c, v)) := by
  have hs : Punctured.scale {0} (cornerCoord x) * Punctured.unscale {0} (cornerCoord x) = 1 :=
    (Punctured.scale_spec {0} _).2.2
  simp only [Punctured.scaledZero, triangleZero_turnChart hx hxT hΦ hf hJ,
    Punctured.cornerFactor_apply, Punctured.turnFactor, ← Complex.ofReal_mul, Complex.re_mul_ofReal,
    Complex.im_mul_ofReal, map_smul, cornerCoord] at hs ⊢
  match_scalars
  · linear_combination
      -(Punctured.scale {0} x * (cornerDeriv 0 (Complex.equivRealProdCLM.symm x)).re) * hs
  · linear_combination
      (Punctured.scale {0} x * (cornerDeriv 0 (Complex.equivRealProdCLM.symm x)).im) * hs

end FloerAnalysis
