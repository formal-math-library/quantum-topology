/-
The fields of a representative glued at the middle corner of the triangle along the scaling.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gluing.Sides

/-!
# Glued fields at the middle corner

A triangle that stands still at the middle corner and a strip that meets it there with the same
frame have all values in common there, the potential of the triangle read in the coordinates of the
corner.  So along the scaling the fields of the glued triangle are those of the triangle up to the
time `-3T/2` of the corner and, from the time `-T/2` on, those of the strip in its coordinates.

## Main results

* `FarFloer.Signs.IsTamedTriangleFamily.eq_at_cornerSeam`: the values where the two meet.
* `FarFloer.Signs.IsTamedTriangleFamily.eventually_scaled_glueCorner_eq`: the glued fields.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter HeegaardFloer
open FloerAnalysis (EndomorphismFamily TriangleClass)
open FloerAnalysis.Orientation (IsTamedPath lead)
open FarFloer.ContactIndependence (IsOverTriangle IsTriangleStatic triangleStrip cornerPoint
  cornerCoordinate cornerDerivative cornerRep scaleBy)
open FarFloer.ContactIndependence.TriangleOrientation (glueCorner stripPointAtCorner)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X}
  {x y' y v : X} {r r' : StripRep d X} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {ψ : TriangleClass Tα Tβ Tγ x y v} {φ : WhitneyClass Tβ Tγ y' y}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {R : ℝ}

namespace IsTamedTriangleFamily

/-- The middle corner of a representative, folded, lies over a class of discs. -/
theorem exists_isOver_cornerFold (hK : IsTamedTriangleFamily Tα Tβ Tγ K)
    (hr : IsOverTriangle r K ψ) :
    ∃ φ : WhitneyClass Tβ Tγ y y, (reparam (cornerRep r K) cornerFold).IsOver φ := by
  have hcp := contDiffOn_cornerPoint.mono (inter_subset_right (s := strip) (t := {q | q.2 < 0}))
  have hk := Complex.conjCLE.contDiff.comp_contDiffOn (contDiffOn_cornerDerivative.mono
    (inter_subset_right (s := strip) (t := {q : ℝ × ℝ | q.2 < 0})))
  have hm : MapsTo cornerPoint (strip ∩ {q | q.2 < 0}) triangleStrip :=
    fun q hq => (cornerPoint_mem hq.1 hq.2).1
  exact FarFloer.Signs.exists_isOver_cornerFold hr
    ((((Complex.reCLM.contDiff.comp_contDiffOn hk).smul contDiffOn_const).add
      ((Complex.imCLM.contDiff.comp_contDiffOn hk).smul
        ((hK.contDiffOn_frameStructure hr).comp hcp hm))).clm_comp (hr.2.2.2.1.comp hcp hm))

/-- **Where the strip and the triangle meet** at the middle corner they have all values in
common, those of the triangle read in the coordinates of the corner. -/
theorem eq_at_cornerSeam (hK : IsTamedTriangleFamily Tα Tβ Tγ K) (hr : IsOverTriangle r K ψ)
    (hr' : r'.IsOver φ) (hst : IsTriangleStatic r K Jab Jbc Jac R) (hst' : r'.IsStaticBeyond R)
    (hseam : ∀ s ∈ Icc (0 : ℝ) 1, r'.frame (s, R) = (cornerRep r K).frame (s, -R))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {t t' : ℝ} (ht : max R 2 ≤ t) (ht' : t' ≤ -max R 2) :
    r'.map (s, t) = (cornerRep r K).map (s, t') ∧
      r'.frame (s, t) = (cornerRep r K).frame (s, t') ∧
      r'.coframe (s, t) = (cornerRep r K).coframe (s, t') ∧
      r'.potential (s, t) = (cornerRep r K).potential (s, t') := by
  set M := max R 2
  have hR : 1 ≤ R := hst.1
  have hMR : R ≤ M := le_max_left _ _
  have hM2 : 2 ≤ M := le_max_right _ _
  obtain ⟨φc, hφc⟩ := hK.exists_isOver_cornerFold hr
  have hl : ∀ (u : ℝ) {w : ℝ}, w ≤ -M → cornerFold (u, w) = (u, w) := fun u {w} hw => by
    simp [cornerFold, foldTime_of_le one_pos (show w ≤ -(2 * 1) by linarith)]
  have h := eq_of_common_end hr' hφc hr'.2.2.2.2.2.2 hφc.2.2.2.2.2.1 (M := M)
    (fun u _ a a' ha ha' => by
      simp only [Units.val_one, Int.cast_one, one_mul] at ha ha'
      exact hst' u a a' (mul_nonneg (by linarith) (by linarith))
        ((hMR.trans ha).trans (le_abs_self a)) ((hMR.trans ha').trans (le_abs_self a')))
    (fun u hu a a' ha ha' => by
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at ha ha'
      obtain ⟨c1, c2, -, c4⟩ := (still_of_isTriangleStatic hr hst hu (t := a) (t' := a')).2
        (by linarith) (by linarith)
      show ((cornerRep r K).map (cornerFold (u, a)) = (cornerRep r K).map (cornerFold (u, a'))) ∧
        ((cornerRep r K).frame (cornerFold (u, a)) =
          (cornerRep r K).frame (cornerFold (u, a'))) ∧
        ((cornerRep r K).potential (cornerFold (u, a)) =
          (cornerRep r K).potential (cornerFold (u, a')))
      rw [hl u (show a ≤ -M by linarith), hl u (show a' ≤ -M by linarith)]
      exact ⟨c1, c2, c4⟩)
    (fun u hu => by
      simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul]
      show r'.frame (u, M) = (cornerRep r K).frame (cornerFold (u, -M))
      rw [hl u le_rfl, (hst' u M R (mul_nonneg (by linarith) (by linarith))
        (hMR.trans (le_abs_self M)) (le_abs_self R)).2.1,
        ((still_of_isTriangleStatic hr hst hu (t := -M) (t' := -R)).2 (by linarith) le_rfl).2.1]
      exact hseam u hu)
    hs (t := t) (t' := t') (by simpa using ht) (by simp; linarith)
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1.trans ?_, h2.trans ?_, h3.trans ?_, h4.trans ?_⟩
  · exact congrArg (cornerRep r K).map (hl s ht')
  · exact congrArg (cornerRep r K).frame (hl s ht')
  · exact congrArg (cornerRep r K).coframe (hl s ht')
  · exact congrArg (cornerRep r K).potential (hl s ht')

/-- **The glued fields at the middle corner along the scaling.**  Up to the time `-3T/2` of the
corner they are those of the triangle, from the time `-T/2` on those of the strip for the scaled
path, in the coordinates of the corner. -/
theorem eventually_scaled_glueCorner_eq (hK : IsTamedTriangleFamily Tα Tβ Tγ K)
    (hJ : IsTamedPath Tβ Tγ Jbc) (hr : IsOverTriangle r K ψ) (hr' : r'.IsOver φ)
    (hst : IsTriangleStatic r K Jab Jbc Jac R) (hst' : r'.IsStaticBeyond R)
    (hseam : ∀ s ∈ Icc (0 : ℝ) 1, r'.frame (s, R) = (cornerRep r K).frame (s, -R)) :
    ∀ᶠ T in atTop, ∀ τ : ℝ, ∀ p ∈ triangleStrip,
      (-(3 * T / 2) ≤ (cornerCoordinate p).2 →
        ContactIndependence.frameStructure (glueCorner r r' Jbc T) (scaledFamily τ K) p =
            ContactIndependence.frameStructure r (scaledFamily τ K) p ∧
          (scaledTriangleRep (glueCorner r r' Jbc T) K τ).potential p =
            (scaledTriangleRep r K τ).potential p) ∧
      ((cornerCoordinate p).2 ≤ -T / 2 →
        ContactIndependence.frameStructure (glueCorner r r' Jbc T) (scaledFamily τ K) p =
            lead r' (FloerAnalysis.Scaling.scaledPath (fun _ _ => τ) Jbc)
              (stripPointAtCorner T p) ∧
          (scaledTriangleRep (glueCorner r r' Jbc T) K τ).potential p =
            scaleBy (conj (cornerDerivative (cornerCoordinate p)))⁻¹
                (lead r' (FloerAnalysis.Scaling.scaledPath (fun _ _ => τ) Jbc)
                  (stripPointAtCorner T p)) *
              r'.potential (stripPointAtCorner T p)) := by
  obtain ⟨Rs, hRs1, hRs⟩ := exists_forall_cornerCoordinate_small
  obtain ⟨T₂, hT₂⟩ := exists_scaledTriangleRep_glueCorner (r := r) (K := K) hr' hst
    fun u hu q w => by
    obtain ⟨β, hβ, -⟩ := hJ.exists_form q
    exact DFunLike.congr_fun (hβ u hu).sq w
  filter_upwards [eventually_ge_atTop T₂, eventually_ge_atTop (2 * max (max R 2) Rs)]
    with T hT hTM τ p hp
  have hM := le_max_left (max R 2) Rs
  have hR2 := le_max_right R 2
  have hRR := le_max_left R 2
  -- a point deep at the corner, read in the two representatives
  have hdeep : (cornerCoordinate p).2 ≤ -T / 2 →
      -(3 * T / 2) ≤ (cornerCoordinate p).2 →
        r.map p = r'.map (stripPointAtCorner T p) ∧
          r.frame p = r'.frame (stripPointAtCorner T p) ∧
          r.coframe p = r'.coframe (stripPointAtCorner T p) ∧
        ContactIndependence.frameStructure r (scaledFamily τ K) p =
            lead r' (FloerAnalysis.Scaling.scaledPath (fun _ _ => τ) Jbc)
              (stripPointAtCorner T p) ∧
          (scaledTriangleRep r K τ).potential p =
            scaleBy (conj (cornerDerivative (cornerCoordinate p)))⁻¹
                (lead r' (FloerAnalysis.Scaling.scaledPath (fun _ _ => τ) Jbc)
                  (stripPointAtCorner T p)) *
              r'.potential (stripPointAtCorner T p) := by
    intro h h'
    obtain ⟨hm, hcp, -⟩ := hRs p hp (h.trans (by linarith [le_max_right (max R 2) Rs]))
    obtain ⟨e1, e2, e3, e4⟩ := hK.eq_at_cornerSeam hr hr' hst hst' hseam hm.1
      (t := (cornerCoordinate p).2 + 2 * T) (t' := (cornerCoordinate p).2) (by linarith)
      (by linarith)
    have hK' : K (stripPoint p) = Jbc (cornerCoordinate p).1 := by
      have := ((hst.2 (cornerCoordinate p).1 hm.1 (cornerCoordinate p).2 (by linarith)).2.2).2.2.2
      rwa [hcp] at this
    have a1 : r.map p = r'.map (stripPointAtCorner T p) :=
      ((congrArg r.map hcp).symm.trans e1.symm)
    have a2 : r.frame p = r'.frame (stripPointAtCorner T p) :=
      ((congrArg r.frame hcp).symm.trans e2.symm)
    have a3 : r.coframe p = r'.coframe (stripPointAtCorner T p) :=
      ((congrArg r.coframe hcp).symm.trans e3.symm)
    have a5 := frameStructure_scaledFamily_eq_lead a1 a2 a3 hK' τ
    refine ⟨a1, a2, a3, a5, ?_⟩
    show r.potential p + Real.smoothTransition (-1 - (cornerCoordinate p).2) •
      (scaleBy (conj (cornerDerivative (cornerCoordinate p)))⁻¹
          (ContactIndependence.frameStructure r (scaledFamily τ K) p) *
        (scaleBy (conj (cornerDerivative (cornerCoordinate p)))
          (ContactIndependence.frameStructure r K p) * r.potential p) - r.potential p) = _
    rw [Real.smoothTransition.one_of_one_le (by linarith), one_smul, add_sub_cancel, a5,
      show r'.potential (stripPointAtCorner T p) =
        (cornerRep r K).potential (cornerCoordinate p) from e4]
    show _ = _ * (scaleBy _ (ContactIndependence.frameStructure r K (cornerPoint _))).comp
      (r.potential (cornerPoint _))
    rw [hcp]
    rfl
  by_cases hle : (cornerCoordinate p).2 ≤ -T
  · obtain ⟨hm, hcp, -⟩ := hRs p hp (hle.trans (by linarith [le_max_right (max R 2) Rs]))
    have hK' : K (stripPoint p) = Jbc (cornerCoordinate p).1 := by
      have := ((hst.2 (cornerCoordinate p).1 hm.1 (cornerCoordinate p).2 (by linarith)).2.2).2.2.2
      rwa [hcp] at this
    have g5 : ContactIndependence.frameStructure (glueCorner r r' Jbc T) (scaledFamily τ K) p =
        lead r' (FloerAnalysis.Scaling.scaledPath (fun _ _ => τ) Jbc) (stripPointAtCorner T p) :=
      frameStructure_scaledFamily_eq_lead (q := glueCorner r r' Jbc T) (q' := r') (p := p)
        (p' := stripPointAtCorner T p) (if_pos hle) (if_pos hle) (if_pos hle) hK' τ
    have g4 : (scaledTriangleRep (glueCorner r r' Jbc T) K τ).potential p =
        scaleBy (conj (cornerDerivative (cornerCoordinate p)))⁻¹
            (lead r' (FloerAnalysis.Scaling.scaledPath (fun _ _ => τ) Jbc)
              (stripPointAtCorner T p)) *
          r'.potential (stripPointAtCorner T p) := by
      rw [hT₂ T hT τ p hp]
      simp only [glueCorner, StripRep.potential, if_pos hle]
      rfl
    refine ⟨fun h => ?_, fun _ => ⟨g5, g4⟩⟩
    obtain ⟨-, -, -, a5, a4⟩ := hdeep (by linarith) h
    exact ⟨g5.trans a5.symm, g4.trans a4.symm⟩
  · have g5 := frameStructure_congr_point (q := glueCorner r r' Jbc T) (r := r) (p := p)
      (if_neg hle) (if_neg hle) (if_neg hle) (scaledFamily τ K)
    have g4 := scaledTriangleRep_potential_congr (q := glueCorner r r' Jbc T) (r := r) (K := K)
      (t := τ) (p := p) (if_neg hle) (if_neg hle) (if_neg hle) (if_neg hle)
    refine ⟨fun _ => ⟨g5, g4⟩, fun h => ?_⟩
    obtain ⟨-, -, -, a5, a4⟩ := hdeep h (by linarith [not_le.1 hle])
    exact ⟨g5.trans a5, g4.trans a4⟩

end IsTamedTriangleFamily

end FarFloer.Signs
