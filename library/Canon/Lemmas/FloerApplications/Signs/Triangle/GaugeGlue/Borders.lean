/-
Borders glued at the three corners, read in glued gauges.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.GaugeGlue.Window
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeGlue

/-!
# Glued borders in glued gauges

For borders seen in windows and long gluing times, reading in a glued gauge commutes with gluing
at a corner: each piece is read in its own gauge.

## Main results

* `FarFloer.Signs.changeBorder_append`: reading commutes with appending.
* `FarFloer.Signs.changeBorder_eq_of_windowed`: only the window of the gauge is seen.
* `FarFloer.Signs.changeBorder_incomingBorder`, `FarFloer.Signs.changeBorder_outgoingBorder`,
  `FarFloer.Signs.exists_changeBorder_cornerBorder`: the pieces of the strip.
-/

open scoped Manifold ContDiff ComplexConjugate
open Set HeegaardFloer SingularInstanton FloerAnalysis.Orientation
open FarFloer.ContactIndependence (triangleStrip triangleWeight cornerPoint cornerCoordinate
  cornerDerivative scaleBy triangleTargets cornerCoordinate_cornerPoint)
open FarFloer.ContactIndependence.TriangleOrientation (stripPointAtCorner incomingBorder
  outgoingBorder cornerBorder)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ}

/-- Reading in a field commutes with appending. -/
theorem changeBorder_append (G H : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (a b : StripBorder d) :
    changeBorder G H (a.append b) = (changeBorder G H a).append (changeBorder G H b) := by
  obtain ⟨m, n, ψ, Q, M⟩ := a
  obtain ⟨m', n', ψ', Q', M'⟩ := b
  simp only [changeBorder, Border.append, Border.transport]
  refine congrArg₂ (fun a b => (⟨m + m', n + n', a, b, _⟩ : StripBorder d)) ?_ rfl
  funext j
  induction j using Fin.addCases with
  | left j => simp only [Fin.append_left]
  | right j => simp only [Fin.append_right]

/-- **Only the window is seen.**  Two gauges that agree in the window of a border read it alike. -/
theorem changeBorder_eq_of_windowed {f : StripBorder d} {ρ : ℝ}
    (h : IsTriangleWindowed f ρ) (hψ : ∀ j, f.ψ j ∈ triangleTargets d)
    {K H : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hKH : ∀ p ∈ triangleStrip, |p.2| < ρ → -ρ < (cornerCoordinate p).2 → K p = H p) :
    changeBorder K (fun p => Ring.inverse (K p)) f =
      changeBorder H (fun p => Ring.inverse (H p)) f := by
  obtain ⟨m, n, ψ, Q, M⟩ := f
  simp only [changeBorder, Border.transport]
  refine congrArg₂ (fun a b => (⟨m, n, a, b, M⟩ : StripBorder d)) (funext fun j => funext fun p =>
    ?_) (funext fun u => funext fun i => ?_)
  · show Ring.inverse (K p) (ψ j p) = Ring.inverse (H p) (ψ j p)
    by_cases hp : p ∈ triangleStrip
    · by_cases hw : |p.2| < ρ ∧ -ρ < (cornerCoordinate p).2
      · rw [hKH p hp hw.1 hw.2]
      · have h0 : ψ j p = 0 := h.vector j p hp
          ((not_and_or.1 hw).imp not_lt.1 not_lt.1)
        rw [h0, map_zero, map_zero]
    · have h0 : ψ j p = 0 := (hψ j).1 p hp
      rw [h0, map_zero, map_zero]
  · obtain ⟨q, ℓ, hq, h1, h2, hl⟩ := h.equation i
    replace hl : ∀ w, Q w i = ℓ (w q) := congrFun hl
    rw [hl, hl, fieldMul_apply, fieldMul_apply, hKH q hq h1 h2]

variable {G' H : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {f' : StripBorder d} {ρ' T : ℝ}

/-- The piece of the strip at the first corner in the glued gauge. -/
theorem changeBorder_incomingBorder (hf : IsWindowed f' ρ') (hT : ρ' ≤ T) :
    changeBorder (incomingField G' H T) (fun p => Ring.inverse (incomingField G' H T p))
        (incomingBorder f' T) =
      incomingBorder (changeBorder G' (fun p => Ring.inverse (G' p)) f') T := by
  obtain ⟨m, n, ψ, Q, M⟩ := f'
  obtain ⟨hv, he⟩ := hf
  simp only [changeBorder, incomingBorder, Border.transport]
  refine congrArg₂ (fun a b => (⟨m, n, a, b, M⟩ : StripBorder d)) (funext fun j => funext fun p =>
    ?_) (funext fun u => funext fun i => ?_)
  · show Ring.inverse (incomingField G' H T p)
        (Real.smoothTransition (-p.2) • ψ j (p.1, p.2 + 2 * T)) =
      Real.smoothTransition (-p.2) •
        Ring.inverse (G' (p.1, p.2 + 2 * T)) (ψ j (p.1, p.2 + 2 * T))
    by_cases hp : p.2 ≤ -T
    · rw [incomingField, if_pos hp, map_smul]
    · have h0 : ψ j (p.1, p.2 + 2 * T) = 0 := hv j _ (hT.trans ((le_abs_self _).trans' (by
        show T ≤ p.2 + 2 * T
        linarith)))
      rw [h0, smul_zero, map_zero, map_zero, smul_zero]
  · obtain ⟨x, ℓ, -, hx, hl⟩ := he i
    replace hl : ∀ w, Q w i = ℓ (w x) := congrFun hl
    rw [hl, hl]
    show ℓ (incomingField G' H T (x.1, x.2 - 2 * T) (u (x.1, x.2 - 2 * T))) =
      ℓ (G' x (u (x.1, x.2 - 2 * T)))
    have h := (le_abs_self x.2).trans_lt hx
    rw [incomingField, if_pos (show x.2 - 2 * T ≤ -T by linarith), sub_add_cancel]

/-- The piece of the strip at the last corner in the glued gauge. -/
theorem changeBorder_outgoingBorder (hu : ∀ p ∈ strip, IsUnit (G' p)) (k : ℤ)
    (hψ : ∀ j, f'.ψ j ∈ stripTargets d) (hf : IsWindowed f' ρ') (hT : ρ' ≤ T) :
    changeBorder
        (outgoingField H
          (fun q => G' q * FloerAnalysis.TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) q.1) T)
        (fun p => Ring.inverse (outgoingField H
          (fun q => G' q * FloerAnalysis.TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) q.1) T p))
        (outgoingBorder f' T) =
      outgoingBorder ((changeBorder G' (fun p => Ring.inverse (G' p)) f').transport
        (turnSection k) (turnSection (-k))) T := by
  obtain ⟨m, n, ψ, Q, M⟩ := f'
  obtain ⟨hv, he⟩ := hf
  replace hψ : ∀ j, ψ j ∈ stripTargets d := hψ
  simp only [changeBorder, outgoingBorder, Border.transport]
  refine congrArg₂ (fun a b => (⟨m, n, a, b, M⟩ : StripBorder d)) (funext fun j => funext fun p =>
    ?_) (funext fun u => funext fun i => ?_)
  · show Ring.inverse (outgoingField H
          (fun q => G' q * FloerAnalysis.TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) q.1) T p)
        (Real.smoothTransition p.2 • ψ j (p.1, p.2 - 2 * T)) =
      Real.smoothTransition p.2 • FloerAnalysis.TR.endRotation (shiftEnd (-k) (0 : Fin d → ℝ)) p.1
        (Ring.inverse (G' (p.1, p.2 - 2 * T)) (ψ j (p.1, p.2 - 2 * T)))
    by_cases hp : T ≤ p.2
    · rw [outgoingField, if_pos hp, map_smul]
      by_cases hs : (p.1, p.2 - 2 * T) ∈ strip
      · rw [inverse_mul_turn (hu _ hs) k p.1]
        rfl
      · rw [(hψ j).1 _ hs, map_zero, map_zero, map_zero]
    · have h0 : ψ j (p.1, p.2 - 2 * T) = 0 := hv j _ (hT.trans ((neg_le_abs _).trans' (by
        show T ≤ -(p.2 - 2 * T)
        linarith)))
      rw [h0, smul_zero, map_zero, map_zero, map_zero, smul_zero]
  · obtain ⟨x, ℓ, -, hx, hl⟩ := he i
    replace hl : ∀ w, Q w i = ℓ (w x) := congrFun hl
    rw [hl, hl]
    show ℓ (outgoingField H
          (fun q => G' q * FloerAnalysis.TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) q.1) T
          (x.1, x.2 - -(2 * T)) (u (x.1, x.2 - -(2 * T)))) =
      ℓ (G' x (FloerAnalysis.TR.endRotation (shiftEnd (- -k) (0 : Fin d → ℝ)) x.1
        (u (x.1, x.2 - -(2 * T)))))
    have h := (neg_le_abs x.2).trans_lt hx
    rw [outgoingField, if_pos (show T ≤ x.2 - -(2 * T) by linarith), neg_neg]
    simp only [sub_neg_eq_add, add_sub_cancel_right]
    rfl

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {y' y : X}
  {F : FloerAnalysis.Orientation.FramedTori (d := d) Tα Tβ} {k : ℤ} {r' : StripRep d X}
  {φ : WhitneyClass Tα Tβ y' y} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

/-- The piece of the strip at the middle corner in the glued gauge, for a path that multiplies
by `i`. -/
theorem exists_changeBorder_cornerBorder (hr' : r'.IsOver φ) (hG' : IsGauge F r' y' y k G')
    (hJ : ∀ (s : ℝ) (q : X) (w : Fin d → ℂ),
      (show Fin d → ℂ from J s q w) = Complex.I • w)
    (hf : IsWindowed f' ρ') :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ H : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      changeBorder
          (fun p => if (cornerCoordinate p).2 ≤ -T then G' (stripPointAtCorner T p) else H p)
          (fun p => Ring.inverse
            (if (cornerCoordinate p).2 ≤ -T then G' (stripPointAtCorner T p) else H p))
          (cornerBorder r' J f' T) =
        cornerModelBorder (changeBorder G' (fun p => Ring.inverse (G' p)) f') T := by
  obtain ⟨m, n, ψ, Q, M⟩ := f'
  obtain ⟨hv, he⟩ := hf
  obtain ⟨Rs, hRs1, hRs⟩ := exists_forall_cornerCoordinate_small
  refine ⟨max Rs |ρ'|, fun T hT H => ?_⟩
  have hTs : Rs ≤ T := (le_max_left _ _).trans hT
  have hTρ : ρ' ≤ T := ((le_abs_self ρ').trans (le_max_right Rs _)).trans hT
  simp only [changeBorder, cornerBorder, cornerModelBorder, Border.transport]
  refine congrArg₂ (fun a b => (⟨m, n, a, b, M⟩ : StripBorder d)) (funext fun j => funext fun p =>
    ?_) (funext fun u => funext fun i => ?_)
  · simp only [fieldMul_apply]
    by_cases hp : p ∈ triangleStrip
    · simp only [indicator_of_mem hp, map_smul]
      refine congrArg _ ?_
      by_cases hc : (cornerCoordinate p).2 ≤ -T
      · rw [if_pos hc]
        obtain ⟨hm, -⟩ := hRs p hp (hc.trans (neg_le_neg hTs))
        set q := stripPointAtCorner T p
        have hq : q ∈ strip := ⟨hm.1, mem_univ _⟩
        set Gi := Ring.inverse (G' q)
        set A := (r'.coframe q).comp
          ((J q.1 (r'.map q) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)).comp (r'.frame q))
        set w := ψ j q
        have hA : A = FloerAnalysis.Orientation.frameStructure r' q := by
          ext v : 1
          show r'.coframe q (show Fin d → ℂ from J q.1 (r'.map q) (r'.frame q v)) =
            r'.coframe q (Complex.I • r'.frame q v)
          rw [hJ]
        have hc : Gi * A = FloerAnalysis.Gauge.mulI d * Gi := by
          rw [hA]
          calc Gi * FloerAnalysis.Orientation.frameStructure r' q
              = Gi * (FloerAnalysis.Orientation.frameStructure r' q * G' q) * Gi := by
                rw [mul_assoc, mul_assoc, Ring.mul_inverse_cancel _ (hG'.isUnit hq), mul_one]
            _ = _ := by
                rw [hG'.frameStructure_mul hr' hq, ← mul_assoc,
                  Ring.inverse_mul_cancel _ (hG'.isUnit hq), one_mul]
        set z : ℂ := (conj (cornerDerivative (cornerCoordinate p)))⁻¹
        show Gi (z.re • w + z.im • A w) = z.re • Gi w + z.im • (FloerAnalysis.Gauge.mulI d (Gi w))
        rw [map_add, map_smul, map_smul, ← mul_apply_eq_comp Gi A, hc]
        rfl
      · have h0 : ψ j (stripPointAtCorner T p) = 0 := hv j _ (hTρ.trans ((le_abs_self _).trans'
          (show T ≤ (cornerCoordinate p).2 + 2 * T by linarith)))
        rw [h0, map_zero, map_zero, map_zero, map_zero]
    · simp only [indicator_of_notMem hp, map_zero]
  · obtain ⟨x, ℓ, hxs, hx, hl⟩ := he i
    replace hl : ∀ w, Q w i = ℓ (w x) := congrFun hl
    simp only [hl, fieldMul_apply]
    have h := (le_abs_self x.2).trans_lt hx
    have hc : cornerCoordinate (cornerPoint (x.1, x.2 - 2 * T)) = (x.1, x.2 - 2 * T) :=
      cornerCoordinate_cornerPoint (show (x.1, x.2 - 2 * T).2 < 0 by
        show x.2 - 2 * T < 0
        linarith) hxs.1
    rw [if_pos (show (cornerCoordinate (cornerPoint (x.1, x.2 - 2 * T))).2 ≤ -T by
      rw [hc]
      show x.2 - 2 * T ≤ -T
      linarith)]
    simp only [stripPointAtCorner, hc, sub_add_cancel]

end FarFloer.Signs
