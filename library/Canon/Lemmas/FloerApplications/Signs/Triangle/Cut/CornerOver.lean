/-
The class of a representative glued at the middle corner of the triangle.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gluing.CornerAgree

/-!
# The representative glued at the middle corner lies over its class

Let a triangle stand still at the middle corner, where a disc that stands still late meets it with
the same frame.  The representative spliced there late is smooth with invertible frame, has the
edges of the triangle and the ends of the outer corners and of the far end of the disc: it lies
over the class of every Whitney triangle that its map is.

## Main results

* `FarFloer.Signs.hasEnd_translate`: ends of a translated representative.
* `FarFloer.Signs.exists_isOverTriangle_glueCorner`: the class from the fields past the seam.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter HeegaardFloer
open FloerAnalysis (EndomorphismFamily TriangleClass IsWhitneyTriangle)
open FloerAnalysis.Orientation (lead lead_lead convergesAtEnd_translate
  hasUniformDerivBounds_coefficients)
open FarFloer.ContactIndependence (IsOverTriangle IsTriangleStatic triangleStrip cornerPoint
  cornerCoordinate cornerDerivative cornerRep scaleBy cornerCoordinate_cornerPoint)
open FarFloer.ContactIndependence.TriangleOrientation (glueCorner stripPointAtCorner)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- An end of a representative is an end of the translated representative. -/
theorem hasEnd_translate {r : StripRep d X} {z : X} {σ : ℤˣ} (h : r.HasEnd z σ) (c : ℝ) :
    (reparam r fun q => (q.1, q.2 - c)).HasEnd z σ := by
  obtain ⟨l, l', hinv, hl, ⟨R, hR⟩, hm, hf, hp⟩ := h
  refine ⟨l, l', hinv, hl, ⟨R + |c|, fun q hq hqR => hR _ ⟨hq.1, mem_univ _⟩ ?_⟩,
    convergesAtEnd_translate hm c, convergesAtEnd_translate hf c, convergesAtEnd_translate hp c⟩
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp at hqR ⊢ <;>
    linarith [le_abs_self c, neg_le_abs c]

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X}
  {x y' y v : X} {r r' : StripRep d X} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {ψ : TriangleClass Tα Tβ Tγ x y v} {φ : WhitneyClass Tβ Tγ y' y}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {R : ℝ}

namespace IsTamedTriangleFamily

end IsTamedTriangleFamily

/-- **The representative spliced at the middle corner lies over its class**, late, where one step
past the splicing time its fields are still those of the disc in the coordinates of the corner. -/
theorem exists_isOverTriangle_glueCorner (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) Jbc)
    (hr : IsOverTriangle r K ψ) (hr' : r'.IsOver φ) (hst : IsTriangleStatic r K Jab Jbc Jac R) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀,
      (∀ p ∈ triangleStrip, (cornerCoordinate p).2 < -T + 1 →
        (glueCorner r r' Jbc T).map p = r'.map (stripPointAtCorner T p) ∧
        (glueCorner r r' Jbc T).frame p = r'.frame (stripPointAtCorner T p) ∧
        (glueCorner r r' Jbc T).potential p =
          scaleBy (conj (cornerDerivative (cornerCoordinate p)))⁻¹
              (lead r' Jbc (stripPointAtCorner T p)) *
            r'.potential (stripPointAtCorner T p)) →
      ∀ χ : TriangleClass Tα Tβ Tγ x y' v,
      (∃ (u : C(Metric.closedBall (0 : ℂ) 1, X))
          (h : IsWhitneyTriangle Tα Tβ Tγ x y' v u), Quot.mk _ ⟨u, h⟩ = χ ∧
        ∀ p ∈ triangleStrip, (glueCorner r r' Jbc T).map p = diskExtension u (stripPoint p)) →
        IsOverTriangle (glueCorner r r' Jbc T) K χ := by
  obtain ⟨Rs, hRs1, hRs⟩ := exists_forall_cornerCoordinate_small
  refine ⟨max Rs (max R 2), fun T hT hdeep χ hχ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hT
  obtain ⟨hTs, hTR, hT2⟩ := hT
  have hin : ∀ {p : ℝ × ℝ}, p ∈ triangleStrip → (cornerCoordinate p).2 ≤ -T →
      stripPointAtCorner T p ∈ strip ∧ |p.1| < 1 / 8 := fun {p} hp h => by
    obtain ⟨hm, -, h1, -⟩ := hRs p hp (by linarith)
    exact ⟨⟨hm.1, mem_univ _⟩, h1⟩
  have hlead : ContDiffOn ℝ ∞ (lead r' Jbc) strip :=
    ((hasUniformDerivBounds_coefficients hr' hJ).1.1 ()).of_le le_rfl
  -- near each point the fields are those of the triangle or those of the disc
  have hsp : ContDiffOn ℝ ∞ (stripPointAtCorner T) (triangleStrip ∩ {p | p.1 < 1 / 2}) :=
    (contDiff_fst.comp_contDiffOn contDiffOn_cornerCoordinate).prodMk
      ((contDiff_snd.comp_contDiffOn contDiffOn_cornerCoordinate).add contDiffOn_const)
  have hspm : MapsTo (stripPointAtCorner T) (triangleStrip ∩ {p | p.1 < 1 / 2}) strip :=
    fun p hp => ⟨(cornerCoordinate_mem hp.1 hp.2).1.1, mem_univ _⟩
  have hnear : ∀ p ∈ triangleStrip,
      (∀ᶠ a in 𝓝[triangleStrip] p, ¬(cornerCoordinate a).2 ≤ -T) ∨
        (triangleStrip ∩ {a | a.1 < 1 / 2} ∈ 𝓝[triangleStrip] p ∧
          ∀ᶠ a in 𝓝[triangleStrip] p, (cornerCoordinate a).2 < -T + 1) := by
    intro p hp
    rcases le_or_gt (1 / 4) p.1 with hs | hs
    · refine Or.inl ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        ((isOpen_Ioi.preimage continuous_fst).mem_nhds
          (show p ∈ Prod.fst ⁻¹' Ioi (1 / 8 : ℝ) from show (1 / 8 : ℝ) < p.1 by linarith))]
        with a ha ha1 hc
      have h1 : (1 / 8 : ℝ) < a.1 := ha1
      linarith [(hin ha hc).2, le_abs_self a.1]
    have hs' : p.1 < 1 / 2 := by linarith
    have hN : triangleStrip ∩ {a | a.1 < 1 / 2} ∈ 𝓝[triangleStrip] p :=
      inter_mem_nhdsWithin _ ((isOpen_Iio.preimage continuous_fst).mem_nhds hs')
    have hc : Tendsto (fun a => (cornerCoordinate a).2) (𝓝[triangleStrip] p)
        (𝓝 (cornerCoordinate p).2) :=
      ((continuous_snd.comp_continuousOn contDiffOn_cornerCoordinate.continuousOn) p
        ⟨hp, hs'⟩).mono_of_mem_nhdsWithin hN
    rcases lt_or_ge (cornerCoordinate p).2 (-T + 1) with h | h
    · exact Or.inr ⟨hN, hc (Iio_mem_nhds h)⟩
    · refine Or.inl ?_
      filter_upwards [hc (Ioi_mem_nhds (show -T < (cornerCoordinate p).2 by linarith))] with a ha
      exact not_le.2 ha
  refine ⟨hχ, fun p hp => ?_, ?_, ?_, fun t => ?_,
    FloerAnalysis.Continuation.hasEnd_congr_late hr.2.2.2.2.2.1 (T₀ := 1) fun q hq hqT => ?_,
    FloerAnalysis.Continuation.hasEnd_congr_late hr.2.2.2.2.2.2.1 (T₀ := 1) fun q hq hqT => ?_,
    FloerAnalysis.Continuation.hasEnd_congr_late (hasEnd_translate hr'.2.2.2.2.2.1 (-(2 * T)))
      (T₀ := T) fun q hq hqT => ?_⟩
  · -- the frames
    by_cases h : (cornerCoordinate p).2 ≤ -T
    · rw [show (glueCorner r r' Jbc T).frame p = _ from if_pos h,
        show (glueCorner r r' Jbc T).coframe p = _ from if_pos h]
      exact hr'.2.1 _ (hin hp h).1
    · rw [show (glueCorner r r' Jbc T).frame p = _ from if_neg h,
        show (glueCorner r r' Jbc T).coframe p = _ from if_neg h]
      exact hr.2.1 p hp
  · -- the frame is smooth
    rintro ⟨p, w⟩ ⟨hp, -⟩
    rcases hnear p hp with hn | ⟨hN, hn⟩
    · refine (hr.2.2.1 _ ⟨hp, mem_univ _⟩).congr_of_eventuallyEq ?_ ?_
      · rw [nhdsWithin_prod_eq]
        filter_upwards [hn.prod_inl _] with a ha
        rw [show (glueCorner r r' Jbc T).map a.1 = _ from if_neg ha,
          show (glueCorner r r' Jbc T).frame a.1 = _ from if_neg ha]
      · rw [show (glueCorner r r' Jbc T).map p = _ from if_neg (hn.self_of_nhdsWithin hp),
          show (glueCorner r r' Jbc T).frame p = _ from if_neg (hn.self_of_nhdsWithin hp)]
    · refine ((contMDiffOn_reparam hr'.2.2.1 hsp hspm (p, w)
        ⟨mem_of_mem_nhdsWithin hp hN, mem_univ _⟩).mono_of_mem_nhdsWithin ?_).congr_of_eventuallyEq
          ?_ ?_
      · rw [nhdsWithin_prod_eq]
        exact prod_mem_prod hN univ_mem
      · rw [nhdsWithin_prod_eq]
        filter_upwards [(hn.and self_mem_nhdsWithin).prod_inl _] with a ha
        obtain ⟨e1, e2, -⟩ := hdeep a.1 ha.2 ha.1
        rw [e1, e2]
        rfl
      · obtain ⟨e1, e2, -⟩ := hdeep p hp (hn.self_of_nhdsWithin hp)
        rw [e1, e2]
        rfl
  · -- the potential is smooth
    intro p hp
    rcases hnear p hp with hn | ⟨hN, hn⟩
    · refine (hr.2.2.2.1 p hp).congr_of_eventuallyEq ?_ (if_neg (hn.self_of_nhdsWithin hp))
      filter_upwards [hn] with a ha
      exact if_neg ha
    · have hz : ∀ a ∈ triangleStrip ∩ {a | a.1 < 1 / 2},
          conj (cornerDerivative (cornerCoordinate a)) ≠ 0 := fun a ha => by
        simpa using cornerDerivative_ne_zero (cornerCoordinate_mem ha.1 ha.2).2
      have hk : ContDiffOn ℝ ∞ (fun a => (conj (cornerDerivative (cornerCoordinate a)))⁻¹)
          (triangleStrip ∩ {a | a.1 < 1 / 2}) :=
        (Complex.conjCLE.contDiff.comp_contDiffOn (contDiffOn_cornerDerivative.comp
          contDiffOn_cornerCoordinate fun a ha => (cornerCoordinate_mem ha.1 ha.2).2)).inv hz
      have hA := hlead.comp hsp hspm
      have hf : ContDiffOn ℝ ∞ (fun a => scaleBy (conj (cornerDerivative (cornerCoordinate a)))⁻¹
            (lead r' Jbc (stripPointAtCorner T a)) * r'.potential (stripPointAtCorner T a))
          (triangleStrip ∩ {a | a.1 < 1 / 2}) :=
        (((Complex.reCLM.contDiff.comp_contDiffOn hk).smul contDiffOn_const).add
          ((Complex.imCLM.contDiff.comp_contDiffOn hk).smul hA)).clm_comp
            (hr'.2.2.2.1.comp hsp hspm)
      refine ((hf p (mem_of_mem_nhdsWithin hp hN)).mono_of_mem_nhdsWithin
        hN).congr_of_eventuallyEq ?_ (hdeep p hp (hn.self_of_nhdsWithin hp)).2.2
      filter_upwards [hn, self_mem_nhdsWithin] with a ha ha'
      exact (hdeep a ha' ha).2.2
  · -- the edges
    have hm1 : ((1 : ℝ), t) ∈ triangleStrip :=
      ⟨⟨by simp, mem_univ _⟩, fun e => by simp [Prod.ext_iff] at e⟩
    have hn : ¬(cornerCoordinate (1, t)).2 ≤ -T := fun h => by
      have h1 : |(1 : ℝ)| < 1 / 8 := (hin hm1 h).2
      norm_num at h1
    refine ⟨?_, fun ht => ?_, fun ht => ?_⟩
    · rw [show (glueCorner r r' Jbc T).frame (1, t) = _ from if_neg hn,
        show (glueCorner r r' Jbc T).map (1, t) = _ from if_neg hn]
      exact (hr.2.2.2.2.1 t).1
    · by_cases h : (cornerCoordinate (0, t)).2 ≤ -T
      · rw [show (glueCorner r r' Jbc T).frame (0, t) = _ from if_pos h,
          show (glueCorner r r' Jbc T).map (0, t) = _ from if_pos h,
          show stripPointAtCorner T (0, t) = (1, (cornerCoordinate (0, t)).2 + 2 * T) from
            Prod.ext (cornerCoordinate_edge.2 ht) rfl]
        exact (hr'.2.2.2.2.1 _).1
      · rw [show (glueCorner r r' Jbc T).frame (0, t) = _ from if_neg h,
          show (glueCorner r r' Jbc T).map (0, t) = _ from if_neg h]
        exact (hr.2.2.2.2.1 t).2.1 ht
    · by_cases h : (cornerCoordinate (0, t)).2 ≤ -T
      · rw [show (glueCorner r r' Jbc T).frame (0, t) = _ from if_pos h,
          show (glueCorner r r' Jbc T).map (0, t) = _ from if_pos h,
          show stripPointAtCorner T (0, t) = (0, (cornerCoordinate (0, t)).2 + 2 * T) from
            Prod.ext (cornerCoordinate_edge.1 ht) rfl]
        exact (hr'.2.2.2.2.1 _).2
      · rw [show (glueCorner r r' Jbc T).frame (0, t) = _ from if_neg h,
          show (glueCorner r r' Jbc T).map (0, t) = _ from if_neg h]
        exact (hr.2.2.2.2.1 t).2.2 ht
  · -- the two outer ends
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hqT
    have hn : ¬(cornerCoordinate q).2 ≤ -T := fun hc => by
      linarith [neg_one_le_snd_cornerCoordinate (hqT.trans (neg_le_abs q.2))]
    exact ⟨if_neg hn, if_neg hn, if_neg hn⟩
  · simp only [Units.val_one, Int.cast_one, one_mul] at hqT
    have hn : ¬(cornerCoordinate q).2 ≤ -T := fun hc => by
      linarith [neg_one_le_snd_cornerCoordinate (hqT.trans (le_abs_self q.2))]
    exact ⟨if_neg hn, if_neg hn, if_neg hn⟩
  · -- the end at the middle corner
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hqT
    have hq0 : q.2 < 0 := by linarith
    have hc : cornerCoordinate (cornerPoint q) = q := cornerCoordinate_cornerPoint hq0 hq.1
    have hle : (cornerCoordinate (cornerPoint q)).2 ≤ -T := by
      rw [hc]
      linarith
    have hsq : stripPointAtCorner T (cornerPoint q) = (q.1, q.2 - -(2 * T)) := by
      rw [stripPointAtCorner, hc, sub_neg_eq_add]
    have hm : (cornerRep (glueCorner r r' Jbc T) K).map q = r'.map (q.1, q.2 - -(2 * T)) :=
      (if_pos hle).trans (congrArg r'.map hsq)
    have hf : (cornerRep (glueCorner r r' Jbc T) K).frame q = r'.frame (q.1, q.2 - -(2 * T)) :=
      (if_pos hle).trans (congrArg r'.frame hsq)
    refine ⟨hm, hf, ?_⟩
    have hK' : K (stripPoint (cornerPoint q)) = Jbc q.1 :=
      ((hst.2 q.1 hq.1 q.2 (by linarith)).2.2).2.2.2
    have hA : ContactIndependence.frameStructure (glueCorner r r' Jbc T) K (cornerPoint q) =
        lead r' Jbc (q.1, q.2 - -(2 * T)) := by
      rw [frameStructure_congr_point (q := glueCorner r r' Jbc T) (p := cornerPoint q)
        (r := (fun _ => r'.map (q.1, q.2 - -(2 * T)), fun _ => r'.frame (q.1, q.2 - -(2 * T)),
          fun _ => r'.coframe (q.1, q.2 - -(2 * T)),
          fun _ => r'.potential (q.1, q.2 - -(2 * T))))
        hm hf ((if_pos hle).trans (congrArg r'.coframe hsq))]
      show (r'.coframe _).comp
        ((K (stripPoint (cornerPoint q)) (r'.map _) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)).comp
          (r'.frame _)) = _
      rw [hK']
      rfl
    have hB : (glueCorner r r' Jbc T).potential (cornerPoint q) =
        scaleBy (conj (cornerDerivative q))⁻¹ (lead r' Jbc (q.1, q.2 - -(2 * T))) *
          r'.potential (q.1, q.2 - -(2 * T)) := by
      refine (if_pos hle).trans ?_
      rw [hsq, hc]
      rfl
    show scaleBy (conj (cornerDerivative q))
        (ContactIndependence.frameStructure (glueCorner r r' Jbc T) K (cornerPoint q)) *
      (glueCorner r r' Jbc T).potential (cornerPoint q) = r'.potential (q.1, q.2 - -(2 * T))
    have hsqr : lead r' Jbc (q.1, q.2 - -(2 * T)) * lead r' Jbc (q.1, q.2 - -(2 * T)) = -1 :=
      ContinuousLinearMap.ext fun w =>
        lead_lead (p := (q.1, q.2 - -(2 * T))) hr' hJ ⟨hq.1, mem_univ _⟩ w
    rw [hA, hB, ← mul_assoc, scaleBy_mul_scaleBy hsqr,
      mul_inv_cancel₀ (by simpa using cornerDerivative_ne_zero hq0), scaleBy_one, one_mul]

end FarFloer.Signs
