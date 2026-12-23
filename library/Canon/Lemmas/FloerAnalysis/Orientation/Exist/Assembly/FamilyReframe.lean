/-
The orientation of a joining is kept by changes of frame along a map moved in time.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Reframe

/-!
# Orientations of joinings and changes of frame

A representative with a joining and one that arises from it by a motion in time and a change of
frame, with the joining moved by the same time, are oriented alike when the change carries the
one operator to the other: scaling joins the change to one between operators at the complex
structure, where the system of orientations is invariant.

## Main results

* `FloerAnalysis.Orientation.familySign_reframe`: the law.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer SingularInstanton

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {Tα Tβ : Set X}
  {F : FramedTori (d := d) Tα Tβ} {o : CoherentOrientation 𝒥 Tα Tβ} {x y : ↥(Tα ∩ Tβ)}
  {φ : WhitneyClass Tα Tβ (x : X) y} {r q : StripRep d X} {c T : ℝ}
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {b : StripBorder d}

/-- **The sign of a joining is kept by changes of frame along a map moved in time**, the joining
moved with it. -/
theorem familySign_reframe (hI : complexPath d X ∈ 𝒥) (hF : F.ExtendsLocally)
    (hK : IsTamedJoining Tα Tβ K T) (hr : r.IsOver φ) (hq : q.IsOver φ)
    (hm : ∀ p ∈ HeegaardFloer.strip, q.map p = r.map (p.1, p.2 - c))
    (hop : ∀ ξ ∈ stripSections d, ∀ p ∈ HeegaardFloer.strip,
      fieldOperator (familyLead q fun t => K (t - c)) q.potential (r.reframe q c ξ) p =
        r.reframe q c (fieldOperator (familyLead r K) r.potential ξ) p)
    (hb : b.IsFraming (fieldOperator (familyLead r K) r.potential) (stripSections d)
      (stripTargets d) (stripForms d)) :
    familySign o φ q (fun t => K (t - c)) (b.transport (r.reframe q c) (q.reframe r (-c))) =
      familySign o φ r K b := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  set R := scaledRep r q c K
  have hov : ∀ τ ∈ Icc (0 : ℝ) 1, (R τ).IsOver φ := fun τ hτ => isOver_scaledRep hK hr hq hm hτ
  have hfam : StripRep.IsContinuousFamily R (x : X) y := isContinuousFamily_scaledRep hK hr hq hm
  have hR1 : R 1 = r := scaledRep_one r q c K
  obtain ⟨f, hf⟩ := (hK.tamed 0).complex.exists_framing hF (hov 0 h0)
  have hdiag : MapsTo (fun t : ℝ => (t, t)) (Icc 0 1) (Icc 0 1 ×ˢ Icc 0 1) := fun _ ht => ⟨ht, ht⟩
  obtain ⟨σ, hσ⟩ := hK.exists_transportSign hF hov hfam (γ := fun t => (t, t)) (by fun_prop) hdiag
    f b
  have hf' : f.IsFraming (familyScaling (R 0) K 0) (stripSections d) (stripTargets d)
      (stripForms d) := by rw [familyScaling_zero]; exact hf
  have hb' : b.IsFraming (familyScaling (R 1) K 1) (stripSections d) (stripTargets d)
      (stripForms d) := by rw [hR1, hK.familyScaling_one]; exact hb
  have hint := fun (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) =>
    intertwines_familyScaling hK hF hr hq hm hop ht
  have hint0 := hint 0 h0
  rw [familyScaling_zero, familyScaling_zero] at hint0
  have hkey := familySign_eq_of_path (o := o) hI hF hK hov hfam (γ := fun t => (t, t))
    (by fun_prop) hdiag rfl rfl hf (by rw [hR1]; exact hb) hσ
  rw [hR1] at hkey
  rw [hkey]
  refine (familySign_eq hI hF (hK.shift c) hq ((reframeChange hr hq hm).isFraming hint0 hf)
    ((reframeChange hr hq hm).transportSign (D := fun t => familyScaling (R t) K t)
      (D' := familyScaling q fun s => K (s - c)) hint hf' hb' hσ)).trans ?_
  refine congrArg (σ * ·) (o.sign_reframe φ (complexPath d X) (R 0) (q, c) f hI (hov 0 h0) hq hm
    (fun ξ hξ p _ => ?_) hf)
  have hmem : r.reframe q c ξ ∈ stripSections d :=
    reframe_mem_stripSections (isSmoothlyOver_of_isOver hr) (isSmoothlyOver_of_isOver hq) hm hξ
  have e := congrFun (hint0.eq (r.reframe q c ξ) hmem) p
  rw [show (reframeChange hr hq hm).back (r.reframe q c ξ) = ξ from
    reframe_reframe hr hq hξ.1.1] at e
  exact e

end FloerAnalysis.Orientation
