/-
Signs at the complex structure are kept by changes of frame along a map moved in time.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Reframe
import Canon.Lemmas.FloerAnalysis.Orientation.Spin.ComplexSign

/-!
# Signs at the complex structure and changes of frame

A change of frame that carries one operator at the complex structure to another also carries the
operators for the scaled paths to one another, after a change of the potential that vanishes at the
ends.  So the signs that a coherent orientation for a tamed path gives at the complex structure are
kept by changes of frame.

## Main definitions

* `FloerAnalysis.Orientation.unscaledRep`: the representative with the potential for the path.

## Main results

* `FloerAnalysis.Orientation.unscaledSign_reframe`: the law.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer SingularInstanton SeidelSmith

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {r q : StripRep d X} {c : ℝ}

/-- The representative whose potential, moved along the path scaled to the complex structure, is
that of `r`. -/
def unscaledRep (r q : StripRep d X) (c : ℝ) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) :
    StripRep d X :=
  (r.map, r.frame, r.coframe, fun p => r.potential p - frameChange q r (-c) p *
    ((movedLead q c (fun _ => J) 0 (p.1, p.2 - -c) - movedLead q c (fun _ => J) 1 (p.1, p.2 - -c)) *
      fderivWithin ℝ (frameChange r q c) HeegaardFloer.strip (p.1, p.2 - -c) (0, 1)))

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Moved to the complex structure it is `r`. -/
theorem scaledRep_unscaledRep : scaledRep (unscaledRep r q c J) q c (fun _ => J) 0 = r := by
  obtain ⟨u, f, g, B⟩ := r
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun p => sub_add_cancel _ _)))

/-- **A change of frame** carries the operator with the corresponding potential to that of the
second representative. -/
theorem intertwines_reframeChange {x y : X} {φ : WhitneyClass Tα Tβ x y}
    {B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hT : IsStraightPair (d := d) Tα Tβ)
    (hI : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) X))
    (hJ : IsTamedPath Tα Tβ J) (hr : r.IsOver φ) (hq : q.IsOver φ)
    (hm : ∀ p ∈ HeegaardFloer.strip, q.map p = r.map (p.1, p.2 - c))
    (hR : StripRep.IsOver (r.map, r.frame, r.coframe, B) φ)
    (hB : ∀ p ∈ HeegaardFloer.strip,
      fderivWithin ℝ (frameChange r q c) HeegaardFloer.strip p (1, 0) +
          familyLead q (fun _ => J) p *
            fderivWithin ℝ (frameChange r q c) HeegaardFloer.strip p (0, 1) +
          q.potential p * frameChange r q c p = frameChange r q c p * B (p.1, p.2 - c)) :
    (reframeChange hr hq hm).Intertwines
      (StripRep.operator (r.map, r.frame, r.coframe, B) J) (q.operator J) := by
  have h := (hT.realises_operator hI hJ hR).1
  refine ⟨h.isLinearMap, fun u hu => h.mapsTo ⟨u, hu⟩, fun u hu => ?_⟩
  have hξ := (reframeChange hr hq hm).bijOn_back.mapsTo hu
  have hback : r.reframe q c (q.reframe r (-c) u) = u := by
    have := reframe_reframe (r := q) (r' := r) (c := -c) hq hr hu.1.1
    rwa [neg_neg] at this
  exact ((congrFun (fieldOperator_familyLead_const q J).symm u).trans (congrArg _ hback.symm)).trans
    ((operator_reframe_eq (r := (r.map, r.frame, r.coframe, B)) (K := fun _ => J) hR hq hm hB
      hξ.1.2.1).trans (congrArg (r.reframe q c) (congrFun (fieldOperator_familyLead_const _ J) _)))

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]

section Change

variable {x y : X} {φ : WhitneyClass Tα Tβ x y} (hJ : IsTamedPath Tα Tβ J) (hr : r.IsOver φ)
  (hq : q.IsOver φ) (hm : ∀ p ∈ HeegaardFloer.strip, q.map p = r.map (p.1, p.2 - c))
include hJ hr hq hm

/-- It is over the class. -/
theorem isOver_unscaledRep : (unscaledRep r q c J).IsOver φ := by
  obtain ⟨h1, h2, h3, h4, h5, hx, hy⟩ := id hr
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hK := hJ.isTamedJoining 0
  have hs := (isOver_scaledRep hK hr hq hm h0).2.2.2.1
  have hend : ∀ {z : X} {σ : ℤˣ}, r.HasEnd z σ → q.HasEnd z σ →
      (unscaledRep r q c J).HasEnd z σ := by
    intro z σ her heq
    obtain ⟨R, l, hR, hl, hmap, hf, hpot⟩ := exists_rep_end hr her
    refine hasEnd_of_endLimits (R := R) hR hl hmap hf ?_
    have h := (hpot.prodMk (endLimit_correction hK hr hq hm h0 her heq)).comp_contDiff
      (Φ := fun w : ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) =>
        w.1 - w.2) (contDiff_fst.sub contDiff_snd)
    exact h.congr_limit fun s _ => by simp
  refine ⟨h1, h2, h3, ?_, h5, hend hx hq.2.2.2.2.2.1, hend hy hq.2.2.2.2.2.2⟩
  exact ((h4.add h4).sub hs).congr fun p _ => by
    show r.potential p - _ = r.potential p + r.potential p - (r.potential p + _)
    abel

variable (hop : ∀ ξ ∈ stripSections d, ∀ p ∈ HeegaardFloer.strip,
  q.operator (complexPath d X) (r.reframe q c ξ) p =
    r.reframe q c (r.operator (complexPath d X) ξ) p)
include hop

/-- Along every scaled path the change carries the operator of the moved representative to that of
the second one. -/
theorem potential_scaledRep_unscaledRep (t : ℝ) {p : ℝ × ℝ} (hp : p ∈ HeegaardFloer.strip) :
    fderivWithin ℝ (frameChange r q c) HeegaardFloer.strip p (1, 0) +
        movedLead q c (fun _ => J) t p *
          fderivWithin ℝ (frameChange r q c) HeegaardFloer.strip p (0, 1) +
        q.potential p * frameChange r q c p =
      frameChange r q c p *
        (scaledRep (unscaledRep r q c J) q c (fun _ => J) t).potential (p.1, p.2 - c) := by
  have h := potential_eq_of_intertwines hr hq hm (hJ.complex.isTamedJoining 0)
    (fun ξ hξ p hp => by simp only [fieldOperator_familyLead_const]; exact hop ξ hξ p hp) hp
  have e0 : movedLead q c (fun _ => J) 0 p = familyLead q (fun _ => complexPath d X) p := by
    simp only [movedLead, scaledPath_zero]
  have e2 : ((p.1, p.2 - c - -c) : ℝ × ℝ) = p := Prod.ext rfl (by ring)
  set W := frameChange r q c
  show _ = W p * (r.potential (p.1, p.2 - c) - frameChange q r (-c) (p.1, p.2 - c) *
    ((movedLead q c (fun _ => J) 0 (p.1, p.2 - c - -c) -
      movedLead q c (fun _ => J) 1 (p.1, p.2 - c - -c)) *
        fderivWithin ℝ W HeegaardFloer.strip (p.1, p.2 - c - -c) (0, 1)) +
    frameChange q r (-c) (p.1, p.2 - c) * ((movedLead q c (fun _ => J) t (p.1, p.2 - c - -c) -
      movedLead q c (fun _ => J) 1 (p.1, p.2 - c - -c)) *
        fderivWithin ℝ W HeegaardFloer.strip (p.1, p.2 - c - -c) (0, 1)))
  rw [e2, mul_add, mul_sub, ← mul_assoc (W p), ← mul_assoc (W p),
    (frameChange_mul_frameChange hr hq hp).1, one_mul, one_mul, ← h, ← e0, sub_mul, sub_mul]
  abel

variable (hT : IsStraightPair (d := d) Tα Tβ)
include hT

/-- **The change along the scaled paths** carries the operators of the moved representatives to
those of the second one. -/
theorem intertwines_unscaledRep {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (reframeChange hr hq hm).Intertwines
      (scalingOperator (scaledRep (unscaledRep r q c J) q c (fun _ => J) t) J t)
      (scalingOperator q J t) :=
  intertwines_reframeChange hT hJ.complex.1 (hJ.scaled ht) hr hq hm
    (isOver_scaledRep (hJ.isTamedJoining 0) (isOver_unscaledRep hJ hr hq hm) hq hm ht)
    fun _ hp => potential_scaledRep_unscaledRep hJ hr hq hm hop t hp

end Change

/-- **The sign at the complex structure is kept by changes of frame** along a map moved in time. -/
theorem unscaledSign_reframe {x y : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (x : X) y}
    {o : CoherentOrientation {J} Tα Tβ} {f : StripBorder d} (hT : IsStraightPair (d := d) Tα Tβ)
    (hJ : IsTamedPath Tα Tβ J) (hr : r.IsOver φ) (hq : q.IsOver φ)
    (hm : ∀ p ∈ HeegaardFloer.strip, q.map p = r.map (p.1, p.2 - c))
    (hop : ∀ ξ ∈ stripSections d, ∀ p ∈ HeegaardFloer.strip,
      q.operator (complexPath d X) (r.reframe q c ξ) p =
        r.reframe q c (r.operator (complexPath d X) ξ) p)
    (hf : f.IsFraming (r.operator (complexPath d X)) (stripSections d) (stripTargets d)
      (stripForms d)) :
    unscaledSign o φ q (f.transport (r.reframe q c) (q.reframe r (-c))) = unscaledSign o φ r f := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hr₁ := isOver_unscaledRep hJ hr hq hm
  set R := scaledRep (unscaledRep r q c J) q c (fun _ => J)
  have hov : ∀ τ ∈ Icc (0 : ℝ) 1, (R τ).IsOver φ := fun τ hτ =>
    isOver_scaledRep (hJ.isTamedJoining 0) hr₁ hq hm hτ
  have hfam : StripRep.IsContinuousFamily R (x : X) y :=
    isContinuousFamily_scaledRep (hJ.isTamedJoining 0) hr₁ hq hm
  have hR0 : R 0 = r := scaledRep_unscaledRep
  have hR1 : R 1 = unscaledRep r q c J := scaledRep_one _ q c fun _ => J
  obtain ⟨b, hb⟩ := hT.exists_framing hJ.complex.1 hJ hr₁
  have hdiag : MapsTo (fun t : ℝ => (t, t)) (Icc 0 1) (Icc 0 1 ×ˢ Icc 0 1) := fun _ ht => ⟨ht, ht⟩
  obtain ⟨σ, hσ⟩ := exists_transportSign_scalingOperator hT hJ hov hfam (γ := fun t => (t, t))
    (by fun_prop) hdiag f b
  have hint := fun (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) =>
    intertwines_unscaledRep hJ hr hq hm hop hT ht
  have hint1 := hint 1 h1
  rw [show scaledRep (unscaledRep r q c J) q c (fun _ => J) 1 = unscaledRep r q c J from hR1,
    hJ.scalingOperator_one, hJ.scalingOperator_one] at hint1
  have hC := (reframeChange hr hq hm).transportSign (D := fun t => scalingOperator (R t) J t)
    (D' := scalingOperator q J) hint
    (by rw [hR0, scalingOperator_zero]; exact hf) (by rw [hR1, hJ.scalingOperator_one]; exact hb) hσ
  have e1 := unscaledSign_eq_of_path (o := o) hT hJ hov hfam (γ := fun t => (t, t)) (by fun_prop)
    hdiag rfl rfl (by rw [hR0]; exact hf) (by rw [hR1]; exact hb) hσ
  rw [hR0, hR1] at e1
  rw [e1]
  refine (unscaledSign_eq hT hJ hq ((reframeChange hr hq hm).isFraming hint1 hb) hC).trans
    (congrArg (σ * ·) (o.sign_reframe φ J (unscaledRep r q c J) (q, c) b rfl hr₁ hq hm
      (fun ξ hξ p _ => ?_) hb))
  have hmem : r.reframe q c ξ ∈ stripSections d :=
    reframe_mem_stripSections (isSmoothlyOver_of_isOver hr) (isSmoothlyOver_of_isOver hq) hm hξ
  have e := congrFun (hint1.eq (r.reframe q c ξ) hmem) p
  rw [show (reframeChange hr hq hm).back (r.reframe q c ξ) = ξ from
    reframe_reframe hr hq hξ.1.1] at e
  exact e

end FloerAnalysis.Orientation
