/-
Covectors of a tube around a knot, for another parameter of the knot.
-/
import Canon.Lemmas.BareCurves.Brane.Parameter
import Canon.Lemmas.BareCurves.Path.TubePoint
import Canon.Lemmas.BareCurves.ScaledTube

/-!
# Covectors of a tube

A covector at a point of a tube around a knot is determined by its values on the derivatives of this
point.  With another parameter of the knot only the value on the direction of the knot changes.

## Main results

* `BareCurves.eq_tubeCovector`, `BareCurves.tubeCovector_inj`: covectors and their values.
* `BareCurves.IsParameter.tubeCovector_eq`: the covectors for another parameter of the knot.
* `BareCurves.IsParameter.scaledTube_eq`: the coordinates of the tube with scaled fibres.
* `BareCurves.conormalPoint_one`: the points near the shifted conormal.
-/

open KnotContact
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace BareCurves

variable {K K₁ : SpaceKnot} {b g φ : ℝ → ℝ} {N N' : ℝ → Space} {β : ℝ}

/-- Multiples of the covectors. -/
theorem smul_tubeCovector (c : ℝ) (q : ℝ × (Fin 2 → ℝ)) (p : ℝ) (y : Fin 2 → ℝ) :
    c • tubeCovector K N N' q p y = tubeCovector K N N' q (c * p) (c • y) := by
  simp only [tubeCovector, Pi.smul_apply, smul_eq_mul, mul_smul, ← smul_add, real_inner_smul_left,
    ← mul_sub, mul_div_assoc]

/-- The points near the shifted conormal, as points and covectors of the tube. -/
theorem conormalPoint_one (c q : ℝ) (x : ℝ × ℂ) : conormalPoint K b g N N' c 1 q x =
    (tubeBase K N N' (x.1, ![c, 0]), tubeCovector K N N' (x.1, ![c, 0]) (b x.1 + q)
      ![g x.1 * x.2.re, g x.1 * x.2.im]) := by
  simp [conormalPoint, tubeBase, tubeCovector, tubeSpeed]

section Values

variable (hN : IsSpaceFrame K N N') {q : ℝ × (Fin 2 → ℝ)}
  (hq : ⟪deriv (K 0) q.1, tubeSpeed K N N' q⟫ ≠ 0)

include hN hq

/-- A covector has its values on the derivatives of the point of the tube. -/
theorem eq_tubeCovector (η : Space) :
    η = tubeCovector K N N' q ⟪η, tubeSpeed K N N' q⟫ ![⟪η, N q.1⟫, ⟪η, N' q.1⟫] := by
  obtain ⟨L, hL, hLv⟩ := hasFDerivAt_tubeBase hN q
  obtain ⟨e, he⟩ := exists_hasFDerivAt_tubeBase hN q hq
  refine ext_inner_right ℝ fun w => ?_
  obtain ⟨v, rfl⟩ : ∃ v, L v = w := ⟨e.symm w, by rw [hL.unique he]; simp⟩
  rw [hLv, inner_tubeCovector hN q hq]
  simp [inner_add_right, real_inner_smul_right, mul_comm]

/-- The values of a covector are determined by it. -/
theorem tubeCovector_inj {p p' : ℝ} {y y' : Fin 2 → ℝ}
    (h : tubeCovector K N N' q p y = tubeCovector K N N' q p' y') : p = p' ∧ y = y' := by
  have h1 (v : ℝ × (Fin 2 → ℝ)) := (inner_tubeCovector hN q hq p y v).symm.trans
    ((congrArg (⟪·, _⟫) h).trans (inner_tubeCovector hN q hq p' y' v))
  refine ⟨by simpa using h1 (1, 0), funext fun j => ?_⟩
  fin_cases j
  · simpa using h1 (0, ![1, 0])
  · simpa using h1 (0, ![0, 1])

end Values

section Parameter

variable (hφ : IsParameter K b φ K₁ β) (hN : IsSpaceFrame K N N')

include hφ hN

/-- The derivative of the points of a tube in the direction of the knot, for another parameter. -/
theorem IsParameter.tubeSpeed_eq (t : ℝ) (x : Fin 2 → ℝ) :
    tubeSpeed K₁ (N ∘ φ) (N' ∘ φ) (t, x) = deriv φ t • tubeSpeed K N N' (φ t, x) := by
  have h1 {f : ℝ → Space} (hf : ContDiff ℝ ∞ f) : deriv (f ∘ φ) t = deriv φ t • deriv f (φ t) :=
    deriv.scomp t (hf.differentiable (by simp) _) (hφ.contDiff.differentiable (by simp) t)
  rw [tubeSpeed, tubeSpeed, hφ.deriv_eq, h1 hN.contDiff.1, h1 hN.contDiff.2]
  module

/-- The covectors of a tube, for another parameter. -/
theorem IsParameter.tubeCovector_eq (t : ℝ) (x : Fin 2 → ℝ) (p : ℝ) (y : Fin 2 → ℝ) :
    tubeCovector K₁ (N ∘ φ) (N' ∘ φ) (t, x) p y =
      tubeCovector K N N' (φ t, x) (p / deriv φ t) y := by
  have h0 := (hφ.deriv_pos t).ne'
  simp only [tubeCovector, hφ.tubeSpeed_eq hN, hφ.deriv_eq, Function.comp_apply,
    real_inner_smul_left, real_inner_smul_right, smul_smul]
  congr 2
  rw [← mul_div_cancel₀ p h0, mul_div_cancel_left₀ _ h0, ← mul_sub, mul_div_mul_left _ _ h0,
    div_mul_eq_div_div_swap, div_mul_cancel₀ _ h0]

/-- The coordinates of a tube with scaled fibres, for another parameter of the knot. -/
theorem IsParameter.scaledTube_eq (s : ℝ) (z : Fin 3 → ℂ) :
    scaledTube K₁ (N ∘ φ) (N' ∘ φ) s z =
      (tubeBase K N N' (φ (z 0).arg, fun j => (z j.succ).re),
        tubeCovector K N N' (φ (z 0).arg, fun j => (z j.succ).re)
          (s⁻¹ * Real.log ‖z 0‖ / deriv φ (z 0).arg) fun j => -(s⁻¹ * (z j.succ).im)) := by
  have h1 : (s⁻¹ • fun j : Fin 2 => -(1 * (z j.succ).im)) = fun j => -(s⁻¹ * (z j.succ).im) :=
    funext fun j => by simp
  refine Prod.ext (by simp [scaledTube, tubePoint_eq, tubeBase, hφ.apply_eq]) ?_
  dsimp only [scaledTube]
  rw [tubePoint_eq, smul_tubeCovector, hφ.tubeCovector_eq hN, h1]

end Parameter

end BareCurves
