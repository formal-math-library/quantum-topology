/-
Signs for tamed paths are kept by changes of frame along a map moved in time.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Spin.ComplexReframe
import Canon.Lemmas.FloerAnalysis.Orientation.Spin.TamedSign

/-!
# Signs for tamed paths and changes of frame

A change of frame that carries one operator for a tamed path to another also carries the operators
for the scaled paths to one another, after a change of the potential that vanishes at the ends.  So
the signs that a coherent orientation for the complex structure gives for the path are kept by
changes of frame.

## Main results

* `FloerAnalysis.Orientation.tamedSign_reframe`: the law.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer SingularInstanton SeidelSmith

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {r q : StripRep d X} {c : ℝ}

/-- **The sign for a tamed path is kept by changes of frame** along a map moved in time. -/
theorem tamedSign_reframe {x y : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (x : X) y}
    {o : CoherentOrientation {complexPath d X} Tα Tβ} {b : StripBorder d}
    (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J) (hr : r.IsOver φ)
    (hq : q.IsOver φ) (hm : ∀ p ∈ HeegaardFloer.strip, q.map p = r.map (p.1, p.2 - c))
    (hop : ∀ ξ ∈ stripSections d, ∀ p ∈ HeegaardFloer.strip,
      q.operator J (r.reframe q c ξ) p = r.reframe q c (r.operator J ξ) p)
    (hb : b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d)) :
    tamedSign o φ J q (b.transport (r.reframe q c) (q.reframe r (-c))) = tamedSign o φ J r b := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  set R := scaledRep r q c (fun _ => J)
  have hov : ∀ τ ∈ Icc (0 : ℝ) 1, (R τ).IsOver φ := fun τ hτ =>
    isOver_scaledRep (hJ.isTamedJoining 0) hr hq hm hτ
  have hfam : StripRep.IsContinuousFamily R (x : X) y :=
    isContinuousFamily_scaledRep (hJ.isTamedJoining 0) hr hq hm
  have hR1 : R 1 = r := scaledRep_one r q c fun _ => J
  have hint : ∀ t ∈ Icc (0 : ℝ) 1, (reframeChange hr hq hm).Intertwines
      (scalingOperator (R t) J t) (scalingOperator q J t) := fun t ht =>
    intertwines_reframeChange hT hJ.complex.1 (hJ.scaled ht) hr hq hm (hov t ht) fun _ hp =>
      potential_scaledRep (K := fun _ => J) (hJ.isTamedJoining 0) hr hq hm (fun ξ hξ p hp => by
        simp only [fieldOperator_familyLead_const]
        exact hop ξ hξ p hp) t hp
  have hint0 := hint 0 h0
  rw [scalingOperator_zero, scalingOperator_zero] at hint0
  have hJr : ∀ τ ∈ Icc (0 : ℝ) 1, IsTamedPath Tα Tβ J ∧ (R τ).IsOver φ := fun τ hτ =>
    ⟨hJ, hov τ hτ⟩
  obtain ⟨f, hf⟩ := hT.exists_framing hJ.complex.1 hJ.complex (hov 0 h0)
  have hdiag : MapsTo (fun t : ℝ => (t, t)) (Icc 0 1) (Icc 0 1 ×ˢ Icc 0 1) := fun _ ht => ⟨ht, ht⟩
  obtain ⟨σ, hσ⟩ := exists_transportSign_scalingFamily hT (J := fun _ => J) hJr continuousOn_const
    hfam (γ := fun t => (t, t)) (by fun_prop) hdiag f b
  have e1 := tamedSign_eq_of_path (o := o) hT (J := fun _ => J) hJr continuousOn_const hfam
    (γ := fun t => (t, t)) (by fun_prop) hdiag rfl rfl hf (by rw [hR1]; exact hb) hσ
  rw [hR1] at e1
  have hC := (reframeChange hr hq hm).transportSign (D := fun t => scalingOperator (R t) J t)
    (D' := scalingOperator q J) hint (by rw [scalingOperator_zero]; exact hf)
    (by rw [hR1, hJ.scalingOperator_one]; exact hb) hσ
  rw [e1]
  refine (tamedSign_eq hT hJ hq ((reframeChange hr hq hm).isFraming hint0 hf) hC).trans
    (congrArg (σ * ·) (o.sign_reframe φ (complexPath d X) (R 0) (q, c) f rfl (hov 0 h0) hq hm
      (fun ξ hξ p _ => ?_) hf))
  have hmem : r.reframe q c ξ ∈ stripSections d :=
    reframe_mem_stripSections (isSmoothlyOver_of_isOver hr) (isSmoothlyOver_of_isOver hq) hm hξ
  have e := congrFun (hint0.eq (r.reframe q c ξ) hmem) p
  rw [show (reframeChange hr hq hm).back (r.reframe q c ξ) = ξ from
    reframe_reframe hr hq hξ.1.1] at e
  exact e

end FloerAnalysis.Orientation
