/-
Representatives glued at an outer corner from fields that agree near the seam.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.TriangleFrameChange
import Canon.Lemmas.FloerApplications.Signs.Triangle.Cut.CornerOver
import Canon.Lemmas.FloerApplications.Signs.Triangle.GaugeGlue.ScaledGlue

/-!
# Glued representatives over a class

If a disc moved to the time `∓ 2 T` has the fields of a triangle one step next to the seam `∓ T`,
then the representative spliced there lies over the class of every Whitney triangle that its map is.

## Main results

* `FarFloer.Signs.isOverTriangle_glueIncoming`, `FarFloer.Signs.isOverTriangle_glueOutgoing`.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer
open FloerAnalysis (EndomorphismFamily TriangleClass IsWhitneyTriangle)
open FarFloer.ContactIndependence (IsOverTriangle triangleStrip cornerPoint cornerRep
  exists_forall_norm_cornerPoint_lt)
open FarFloer.ContactIndependence.TriangleOrientation (glueIncoming glueOutgoing)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- Fields that are near each point those of one of two representatives, the second one moved in
time, are smooth on the triangle. -/
theorem smooth_of_locally_eq [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {g r r' : StripRep d X} {c : ℝ}
    (hr : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun a => (⟨r.map a.1, r.frame a.1 a.2⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X))
      (triangleStrip ×ˢ univ))
    (hr' : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun a => (⟨r'.map a.1, r'.frame a.1 a.2⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X))
      (strip ×ˢ univ))
    (hp : ContDiffOn ℝ ∞ r.potential triangleStrip) (hp' : ContDiffOn ℝ ∞ r'.potential strip)
    (h : ∀ p ∈ triangleStrip,
      (∀ᶠ a in 𝓝[triangleStrip] p,
        g.map a = r.map a ∧ g.frame a = r.frame a ∧ g.potential a = r.potential a) ∨
      ∀ᶠ a in 𝓝[triangleStrip] p, g.map a = r'.map (a.1, a.2 - c) ∧
        g.frame a = r'.frame (a.1, a.2 - c) ∧ g.potential a = r'.potential (a.1, a.2 - c)) :
    ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ).tangent ∞
        (fun a => (⟨g.map a.1, g.frame a.1 a.2⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X))
        (triangleStrip ×ˢ univ) ∧
      ContDiffOn ℝ ∞ g.potential triangleStrip := by
  have hι : ContDiffOn ℝ ∞ (fun a : ℝ × ℝ => (a.1, a.2 - c)) triangleStrip :=
    (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)).contDiffOn
  have hm : MapsTo (fun a : ℝ × ℝ => (a.1, a.2 - c)) triangleStrip strip :=
    fun a ha => ⟨ha.1.1, mem_univ _⟩
  refine ⟨?_, fun p hp1 => ?_⟩
  · rintro ⟨p, w⟩ ⟨hp1, -⟩
    rcases h p hp1 with hn | hn
    · refine (hr _ ⟨hp1, mem_univ _⟩).congr_of_eventuallyEq ?_ ?_
      · rw [nhdsWithin_prod_eq]
        filter_upwards [hn.prod_inl _] with a ha
        rw [ha.1, ha.2.1]
      · obtain ⟨e1, e2, -⟩ := hn.self_of_nhdsWithin hp1
        rw [e1, e2]
    · refine (contMDiffOn_reparam hr' hι hm (p, w) ⟨hp1, mem_univ _⟩).congr_of_eventuallyEq ?_ ?_
      · rw [nhdsWithin_prod_eq]
        filter_upwards [hn.prod_inl _] with a ha
        rw [ha.1, ha.2.1]
        rfl
      · obtain ⟨e1, e2, -⟩ := hn.self_of_nhdsWithin hp1
        rw [e1, e2]
        rfl
  · rcases h p hp1 with hn | hn
    · exact (hp p hp1).congr_of_eventuallyEq (hn.mono fun a ha => ha.2.2)
        (hn.self_of_nhdsWithin hp1).2.2
    · exact ((hp'.comp hι hm) p hp1).congr_of_eventuallyEq (hn.mono fun a ha => ha.2.2)
        (hn.self_of_nhdsWithin hp1).2.2

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X} {x x' y v v' : X}
  {r r' : StripRep d X} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {T : ℝ}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The fields of the middle end, read where a representative is the triangle. -/
theorem hasEnd_cornerRep_congr {g : StripRep d X} (h : (cornerRep r K).HasEnd y (-1))
    (he : ∀ p : ℝ × ℝ, |p.2| < 1 →
      g.map p = r.map p ∧ g.frame p = r.frame p ∧ g.coframe p = r.coframe p ∧
        g.potential p = r.potential p) : (cornerRep g K).HasEnd y (-1) := by
  obtain ⟨R, hR⟩ := exists_forall_norm_cornerPoint_lt one_pos
  refine FloerAnalysis.Continuation.hasEnd_congr_late h (T₀ := R) fun q _ hqR => ?_
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hqR
  obtain ⟨e1, e2, e3, e4⟩ := he (cornerPoint q)
    ((norm_snd_le _).trans_lt (hR q (by linarith)))
  refine ⟨e1, e2, ?_⟩
  show (ContactIndependence.scaleBy _ (ContactIndependence.frameStructure g K (cornerPoint q))).comp
    (g.potential (cornerPoint q)) = _
  rw [frameStructure_congr_point e1 e2 e3, e4]
  rfl

/-- **A representative glued at the first corner lies over its class.** -/
theorem isOverTriangle_glueIncoming {ψ : TriangleClass Tα Tβ Tγ x y v}
    {φ : WhitneyClass Tα Tβ x' x} {χ : TriangleClass Tα Tβ Tγ x' y v} (hr : IsOverTriangle r K ψ)
    (hr' : r'.IsOver φ) (hT : 2 ≤ T)
    (hband : ∀ p ∈ strip, -T < p.2 → p.2 < -T + 1 → r.map p = r'.map (p.1, p.2 + 2 * T) ∧
      r.frame p = r'.frame (p.1, p.2 + 2 * T) ∧ r.potential p = r'.potential (p.1, p.2 + 2 * T))
    (hmap : ∃ (u : C(Metric.closedBall (0 : ℂ) 1, X))
      (h : IsWhitneyTriangle Tα Tβ Tγ x' y v u), Quot.mk _ ⟨u, h⟩ = χ ∧
      ∀ p ∈ triangleStrip, (glueIncoming r' r T).map p = diskExtension u (stripPoint p)) :
    IsOverTriangle (glueIncoming r' r T) K χ := by
  set g := glueIncoming r' r T with hg
  have h1 : ∀ p : ℝ × ℝ, -T < p.2 → g.map p = r.map p ∧ g.frame p = r.frame p ∧
      g.coframe p = r.coframe p ∧ g.potential p = r.potential p := fun p hp =>
    ⟨if_neg (not_le.2 hp), if_neg (not_le.2 hp), if_neg (not_le.2 hp), if_neg (not_le.2 hp)⟩
  have h2 : ∀ p ∈ strip, p.2 < -T + 1 → g.map p = r'.map (p.1, p.2 - -(2 * T)) ∧
      g.frame p = r'.frame (p.1, p.2 - -(2 * T)) ∧
      g.potential p = r'.potential (p.1, p.2 - -(2 * T)) := fun p hp h => by
    rw [sub_neg_eq_add]
    rcases le_or_gt p.2 (-T) with hle | hlt
    · exact ⟨if_pos hle, if_pos hle, if_pos hle⟩
    · obtain ⟨e1, e2, e3⟩ := hband p hp hlt h
      exact ⟨(h1 p hlt).1.trans e1, (h1 p hlt).2.1.trans e2, (h1 p hlt).2.2.2.trans e3⟩
  obtain ⟨hs, hpot⟩ := smooth_of_locally_eq (g := g) (c := -(2 * T)) hr.2.2.1 hr'.2.2.1
    hr.2.2.2.1 hr'.2.2.2.1 fun p hp => by
      rcases lt_or_ge (-T) p.2 with h | h
      · refine Or.inl (eventually_of_mem (nhdsWithin_le_nhds
          ((isOpen_Ioi.preimage continuous_snd).mem_nhds (show p ∈ Prod.snd ⁻¹' Ioi (-T) from h)))
          fun a ha => ?_)
        exact ⟨(h1 a ha).1, (h1 a ha).2.1, (h1 a ha).2.2.2⟩
      · refine Or.inr ?_
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
          ((isOpen_Iio.preimage continuous_snd).mem_nhds
            (show p ∈ Prod.snd ⁻¹' Iio (-T + 1) from show p.2 < -T + 1 by linarith))] with a ha ha'
        exact h2 a ha.1 ha'
  refine ⟨hmap, fun p hp => ?_, hs, hpot, fun t => ?_, ?_, ?_, ?_⟩
  · rcases lt_or_ge (-T) p.2 with h | h
    · rw [(h1 p h).2.1, (h1 p h).2.2.1]
      exact hr.2.1 p hp
    · rw [show g.frame p = _ from if_pos h, show g.coframe p = _ from if_pos h]
      exact hr'.2.1 _ ⟨hp.1.1, mem_univ _⟩
  · rcases lt_or_ge (-T) t with h | h
    · rw [(h1 (1, t) h).1, (h1 (1, t) h).2.1, (h1 (0, t) h).1, (h1 (0, t) h).2.1]
      exact hr.2.2.2.2.1 t
    · rw [show g.frame (1, t) = _ from if_pos h, show g.map (1, t) = _ from if_pos h,
        show g.frame (0, t) = _ from if_pos h, show g.map (0, t) = _ from if_pos h]
      exact ⟨(hr'.2.2.2.2.1 _).1, fun _ => (hr'.2.2.2.2.1 _).2, fun h' => absurd h' (by linarith)⟩
  · refine FloerAnalysis.Continuation.hasEnd_congr_late
      (hasEnd_translate hr'.2.2.2.2.2.1 (-(2 * T))) (T₀ := T) fun q hq hqT => ?_
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hqT
    exact h2 q hq (by linarith)
  · refine FloerAnalysis.Continuation.hasEnd_congr_late hr.2.2.2.2.2.2.1 (T₀ := 0) fun q _ hqT => ?_
    simp only [Units.val_one, Int.cast_one, one_mul] at hqT
    obtain ⟨e1, e2, -, e4⟩ := h1 q (by linarith)
    exact ⟨e1, e2, e4⟩
  · exact hasEnd_cornerRep_congr hr.2.2.2.2.2.2.2 fun p hp =>
      h1 p (by linarith [(abs_lt.1 hp).1])

/-- **A representative glued at the last corner lies over its class.** -/
theorem isOverTriangle_glueOutgoing {ψ : TriangleClass Tα Tβ Tγ x y v}
    {φ : WhitneyClass Tα Tγ v v'} {χ : TriangleClass Tα Tβ Tγ x y v'} (hr : IsOverTriangle r K ψ)
    (hr' : r'.IsOver φ) (hT : 2 ≤ T)
    (hband : ∀ p ∈ strip, T - 1 < p.2 → p.2 < T → r.map p = r'.map (p.1, p.2 - 2 * T) ∧
      r.frame p = r'.frame (p.1, p.2 - 2 * T) ∧ r.potential p = r'.potential (p.1, p.2 - 2 * T))
    (hmap : ∃ (u : C(Metric.closedBall (0 : ℂ) 1, X))
      (h : IsWhitneyTriangle Tα Tβ Tγ x y v' u), Quot.mk _ ⟨u, h⟩ = χ ∧
      ∀ p ∈ triangleStrip, (glueOutgoing r r' T).map p = diskExtension u (stripPoint p)) :
    IsOverTriangle (glueOutgoing r r' T) K χ := by
  set g := glueOutgoing r r' T with hg
  have h1 : ∀ p : ℝ × ℝ, p.2 < T → g.map p = r.map p ∧ g.frame p = r.frame p ∧
      g.coframe p = r.coframe p ∧ g.potential p = r.potential p := fun p hp =>
    ⟨if_neg (not_le.2 hp), if_neg (not_le.2 hp), if_neg (not_le.2 hp), if_neg (not_le.2 hp)⟩
  have h2 : ∀ p ∈ strip, T - 1 < p.2 → g.map p = r'.map (p.1, p.2 - 2 * T) ∧
      g.frame p = r'.frame (p.1, p.2 - 2 * T) ∧
      g.potential p = r'.potential (p.1, p.2 - 2 * T) := fun p hp h => by
    rcases le_or_gt T p.2 with hle | hlt
    · exact ⟨if_pos hle, if_pos hle, if_pos hle⟩
    · obtain ⟨e1, e2, e3⟩ := hband p hp h hlt
      exact ⟨(h1 p hlt).1.trans e1, (h1 p hlt).2.1.trans e2, (h1 p hlt).2.2.2.trans e3⟩
  obtain ⟨hs, hpot⟩ := smooth_of_locally_eq (g := g) (c := 2 * T) hr.2.2.1 hr'.2.2.1
    hr.2.2.2.1 hr'.2.2.2.1 fun p hp => by
      rcases lt_or_ge p.2 T with h | h
      · refine Or.inl (eventually_of_mem (nhdsWithin_le_nhds
          ((isOpen_Iio.preimage continuous_snd).mem_nhds (show p ∈ Prod.snd ⁻¹' Iio T from h)))
          fun a ha => ?_)
        exact ⟨(h1 a ha).1, (h1 a ha).2.1, (h1 a ha).2.2.2⟩
      · refine Or.inr ?_
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
          ((isOpen_Ioi.preimage continuous_snd).mem_nhds
            (show p ∈ Prod.snd ⁻¹' Ioi (T - 1) from show T - 1 < p.2 by linarith))] with a ha ha'
        exact h2 a ha.1 ha'
  refine ⟨hmap, fun p hp => ?_, hs, hpot, fun t => ?_, ?_, ?_, ?_⟩
  · rcases lt_or_ge p.2 T with h | h
    · rw [(h1 p h).2.1, (h1 p h).2.2.1]
      exact hr.2.1 p hp
    · rw [show g.frame p = _ from if_pos h, show g.coframe p = _ from if_pos h]
      exact hr'.2.1 _ ⟨hp.1.1, mem_univ _⟩
  · rcases lt_or_ge t T with h | h
    · rw [(h1 (1, t) h).1, (h1 (1, t) h).2.1, (h1 (0, t) h).1, (h1 (0, t) h).2.1]
      exact hr.2.2.2.2.1 t
    · rw [show g.frame (1, t) = _ from if_pos h, show g.map (1, t) = _ from if_pos h,
        show g.frame (0, t) = _ from if_pos h, show g.map (0, t) = _ from if_pos h]
      exact ⟨(hr'.2.2.2.2.1 _).1, fun h' => absurd h' (by linarith), fun _ => (hr'.2.2.2.2.1 _).2⟩
  · refine FloerAnalysis.Continuation.hasEnd_congr_late hr.2.2.2.2.2.1 (T₀ := 0) fun q _ hqT => ?_
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hqT
    obtain ⟨e1, e2, -, e4⟩ := h1 q (by linarith)
    exact ⟨e1, e2, e4⟩
  · refine FloerAnalysis.Continuation.hasEnd_congr_late
      (hasEnd_translate hr'.2.2.2.2.2.2 (2 * T)) (T₀ := T) fun q hq hqT => ?_
    simp only [Units.val_one, Int.cast_one, one_mul] at hqT
    exact h2 q hq (by linarith)
  · exact hasEnd_cornerRep_congr hr.2.2.2.2.2.2.2 fun p hp =>
      h1 p (by linarith [(abs_lt.1 hp).2])

end FarFloer.Signs

end
