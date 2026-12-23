/-
Static representatives on the triangle read in static gauges.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.Potential
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.Potentials
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeGlue

/-!
# Static gauges on the triangle

Where a representative on the triangle and a gauge stand still near the three corners, the map
stands at the corner and the gauge at its limit, and the potential in the gauge is constant there.

## Main results

* `FarFloer.Signs.IsTriangleGauge.static_values`: the values near the corners.
* `FarFloer.Signs.IsTriangleGauge.exists_static_potential`: static gauges have static potentials.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis.Orientation
open FarFloer.ContactIndependence (triangleStrip cornerPoint cornerRep IsOverTriangle
  IsTriangleStatic)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] in
/-- Where a representative and a field of endomorphisms stand still from the time `M` on, so does
the potential in the field, after `M`. -/
theorem gaugePotential_eq_of_still {q : StripRep d X}
    {H : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {σ : ℤˣ} {M : ℝ}
    (hstill : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', M ≤ ((σ : ℤ) : ℝ) * t → M ≤ ((σ : ℤ) : ℝ) * t' →
      (q.frame (s, t) = q.frame (s, t') ∧ q.coframe (s, t) = q.coframe (s, t') ∧
        q.potential (s, t) = q.potential (s, t')) ∧ H (s, t) = H (s, t'))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {t t' : ℝ} (ht : M < ((σ : ℤ) : ℝ) * t)
    (ht' : M < ((σ : ℤ) : ℝ) * t') :
    gaugePotential q H (s, t) = gaugePotential q H (s, t') := by
  obtain ⟨⟨e1, e2, e3⟩, -⟩ := hstill s hs t t' ht.le ht'.le
  have e := gaugePotential_eq_translate (r := q) (q := q) (G := H) (H := H) (c := t - t')
    (p := (s, t)) ⟨hs, mem_univ _⟩ (by simp [FloerAnalysis.Orientation.frameStructure, e1, e2])
    (by simp [e3]) ?_
  · simpa using e
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      ((continuous_const.mul continuous_snd).continuousAt.preimage_mem_nhds (Ioi_mem_nhds ht)),
      nhdsWithin_le_nhds
        ((continuous_const.mul (continuous_snd.sub continuous_const)).continuousAt
          |>.preimage_mem_nhds (Ioi_mem_nhds
            (show M < ((σ : ℤ) : ℝ) * (((s, t) : ℝ × ℝ).2 - (t - t')) by
              simpa only [sub_sub_cancel] using ht')))] with w hw h1 h2
    exact (hstill w.1 hw.1 w.2 _ (le_of_lt (mem_Ioi.1 h1)) (le_of_lt (mem_Ioi.1 h2))).2

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X} {x y v : X} {r : StripRep d X}
  {K : FloerAnalysis.EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {ψ : FloerAnalysis.TriangleClass Tα Tβ Tγ x y v}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {R : ℝ}

/-- Where the frame is the same, so is the coframe. -/
theorem coframe_eq_of_frame_eq (hr : IsOverTriangle r K ψ) {p p' : ℝ × ℝ} (hp : p ∈ triangleStrip)
    (hp' : p' ∈ triangleStrip) (h : r.frame p = r.frame p') : r.coframe p = r.coframe p' :=
  left_inv_eq_right_inv (a := r.frame p) (hr.2.1 p hp).2 (by rw [h]; exact (hr.2.1 p' hp').1)

/-- A static representative stands still beyond `R` at the three ends, at the middle one in its
coordinates. -/
theorem still_of_isTriangleStatic (hr : IsOverTriangle r K ψ)
    (hst : IsTriangleStatic r K Jab Jbc Jac R) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {t t' : ℝ} :
    (∀ σ : ℤˣ, R ≤ ((σ : ℤ) : ℝ) * t → R ≤ ((σ : ℤ) : ℝ) * t' →
      r.map (s, t) = r.map (s, t') ∧ r.frame (s, t) = r.frame (s, t') ∧
        r.coframe (s, t) = r.coframe (s, t') ∧ r.potential (s, t) = r.potential (s, t')) ∧
    (t ≤ -R → t' ≤ -R →
      (cornerRep r K).map (s, t) = (cornerRep r K).map (s, t') ∧
        (cornerRep r K).frame (s, t) = (cornerRep r K).frame (s, t') ∧
        (cornerRep r K).coframe (s, t) = (cornerRep r K).coframe (s, t') ∧
        (cornerRep r K).potential (s, t) = (cornerRep r K).potential (s, t')) := by
  obtain ⟨hR, hst⟩ := hst
  have hm : ∀ u : ℝ, u ≠ 0 → ((s, u) : ℝ × ℝ) ∈ triangleStrip := fun u hu =>
    ⟨⟨hs, mem_univ _⟩, fun h => hu (congrArg Prod.snd (mem_singleton_iff.1 h))⟩
  refine ⟨fun σ ht ht' => ?_, fun ht ht' => ?_⟩
  · have h0 : ∀ {u : ℝ}, R ≤ ((σ : ℤ) : ℝ) * u → u ≠ 0 := fun {u} h e => by
      rw [e, mul_zero] at h
      linarith
    have key : r.map (s, t) = r.map (s, t') ∧ r.frame (s, t) = r.frame (s, t') ∧
        r.potential (s, t) = r.potential (s, t') := by
      rcases Int.units_eq_one_or σ with rfl | rfl
      · simp only [Units.val_one, Int.cast_one, one_mul] at ht ht'
        obtain ⟨-, ⟨a1, a2, a3, -⟩, -⟩ := hst s hs (-t) (by linarith)
        obtain ⟨-, ⟨b1, b2, b3, -⟩, -⟩ := hst s hs (-t') (by linarith)
        rw [neg_neg] at a1 a2 a3 b1 b2 b3
        exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩
      · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at ht ht'
        obtain ⟨⟨a1, a2, a3, -⟩, -, -⟩ := hst s hs t (by linarith)
        obtain ⟨⟨b1, b2, b3, -⟩, -, -⟩ := hst s hs t' (by linarith)
        exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩
    exact ⟨key.1, key.2.1, coframe_eq_of_frame_eq hr (hm t (h0 ht)) (hm t' (h0 ht')) key.2.1,
      key.2.2⟩
  · obtain ⟨-, -, a1, a2, a3, -⟩ := hst s hs t ht
    obtain ⟨-, -, b1, b2, b3, -⟩ := hst s hs t' ht'
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, coframe_eq_of_frame_eq hr
      (cornerPoint_mem (q := (s, t)) ⟨hs, mem_univ _⟩ (show t < 0 by linarith)).1
      (cornerPoint_mem (q := (s, t')) ⟨hs, mem_univ _⟩ (show t' < 0 by linarith)).1
      (a2.trans b2.symm), a3.trans b3.symm⟩

variable {F : FramedTriple (d := d) Tα Tβ Tγ} {k : ℤ}
  {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {R' : ℝ}

namespace IsTriangleGauge

/-- **The values near the corners** of a static representative and a static gauge. -/
theorem static_values (hG : IsTriangleGauge F r x y v k G) (hr : IsOverTriangle r K ψ)
    (hst : IsTriangleStatic r K Jab Jbc Jac R)
    (hGst : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≤ -R', G (s, t) = G (s, -R') ∧ G (s, -t) = G (s, R') ∧
      G (cornerPoint (s, t)) = G (cornerPoint (s, -R')))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : t ≤ -max R R') :
    (r.map (s, t) = x ∧ r.frameInChart x (s, t) * G (s, t) =
      (F.ab.frameβ x).restrictScalars ℝ * FloerAnalysis.TR.endRotation (F.ab.angle x) s) ∧
    (r.map (s, -t) = v ∧ r.frameInChart v (s, -t) * G (s, -t) =
      (F.ac.frameβ v).restrictScalars ℝ *
        FloerAnalysis.TR.endRotation (shiftEnd k (F.ac.angle v)) s) ∧
    (r.map (cornerPoint (s, t)) = y ∧
      r.frameInChart y (cornerPoint (s, t)) * G (cornerPoint (s, t)) =
        (F.bc.frameβ y).restrictScalars ℝ * FloerAnalysis.TR.endRotation (F.bc.angle y) s) := by
  set M := max R R'
  have hMR : R ≤ M := le_max_left _ _
  have hMR' : R' ≤ M := le_max_right _ _
  obtain ⟨hx, hv, hy⟩ := hr.2.2.2.2.2
  refine ⟨?_, ?_, ?_⟩
  · refine IsGauge.mul_eq_of_static hx hG.left (R := M) hs (by simp; linarith) fun t' ht' => ?_
    replace ht' : t' ≤ -M := by simp at ht'; linarith
    obtain ⟨e1, e2, -⟩ := (still_of_isTriangleStatic hr hst hs (t := t') (t' := t)).1 (-1)
      (by simp; linarith) (by simp; linarith)
    exact ⟨e1, e2, ((hGst s hs t' (by linarith)).1).trans (hGst s hs t (by linarith)).1.symm⟩
  · refine IsGauge.mul_eq_of_static hv hG.right (R := M) hs (by simp; linarith) fun t' ht' => ?_
    replace ht' : M ≤ t' := by simpa using ht'
    obtain ⟨e1, e2, -⟩ := (still_of_isTriangleStatic hr hst hs (t := t') (t' := -t)).1 1
      (by simp; linarith) (by simp; linarith)
    have a := (hGst s hs (-t') (by linarith)).2.1
    rw [neg_neg] at a
    exact ⟨e1, e2, a.trans (hGst s hs t (by linarith)).2.1.symm⟩
  · refine IsGauge.mul_eq_of_static (G := fun q => G (cornerPoint q)) (r := cornerRep r K) hy
      hG.corner (R := M) hs (by simp; linarith) fun t' ht' => ?_
    replace ht' : t' ≤ -M := by simp at ht'; linarith
    obtain ⟨e1, e2, -⟩ := (still_of_isTriangleStatic hr hst hs (t := t') (t' := t)).2
      (by linarith) (by linarith)
    exact ⟨e1, e2, ((hGst s hs t' (by linarith)).2.2).trans (hGst s hs t (by linarith)).2.2.symm⟩

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]

/-- **Static gauges have static potentials.**  A field that is constant near the corners, with
the ends of the potential, is on the triangle the potential in a static gauge of a static
representative. -/
theorem exists_static_potential (hG : IsTriangleGauge F r x y v k G) (hr : IsOverTriangle r K ψ)
    (hK : IsComplexFamily K) (hst : IsTriangleStatic r K Jab Jbc Jac R)
    (hGst : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≤ -R', G (s, t) = G (s, -R') ∧ G (s, -t) = G (s, R') ∧
      G (cornerPoint (s, t)) = G (cornerPoint (s, -R'))) :
    ∃ (R₁ : ℝ) (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)),
      EqOn S (gaugePotential r G) triangleStrip ∧
      IsTrianglePotential (F.ab.angle x) (F.bc.angle y) (shiftEnd k (F.ac.angle v)) S ∧
      IsTriangleStaticPotential (F.ab.angle x) (F.bc.angle y) (shiftEnd k (F.ac.angle v)) R₁ S := by
  have hR1 : 1 ≤ R := hst.1
  set M := max (max R R') 2
  have hMR : R ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hMR' : R' ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hM2 : 2 ≤ M := le_max_right _ _
  set P := gaugePotential r G
  have hP := hG.isTrianglePotential hr hK
  have hGs : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u u', u ≤ -R' → u' ≤ -R' →
      G (s, u) = G (s, u') ∧ G (s, -u) = G (s, -u') ∧
        G (cornerPoint (s, u)) = G (cornerPoint (s, u')) := fun s hs u u' h h' =>
    ⟨(hGst s hs u h).1.trans (hGst s hs u' h').1.symm,
      (hGst s hs u h).2.1.trans (hGst s hs u' h').2.1.symm,
      (hGst s hs u h).2.2.trans (hGst s hs u' h').2.2.symm⟩
  -- constant near the two ends
  have hside : ∀ (σ : ℤˣ), ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t' : ℝ,
      M + 1 ≤ ((σ : ℤ) : ℝ) * t → M + 1 ≤ ((σ : ℤ) : ℝ) * t' → P (s, t) = P (s, t') := by
    intro σ s hs t t' ht ht'
    refine gaugePotential_eq_of_still (σ := σ) (M := M) (fun s' hs' u u' hu hu' => ⟨?_, ?_⟩) hs
      (by linarith) (by linarith)
    · obtain ⟨-, e⟩ := (still_of_isTriangleStatic hr hst hs' (t := u) (t' := u')).1 σ
        (hMR.trans hu) (hMR.trans hu')
      exact e
    · rcases Int.units_eq_one_or σ with rfl | rfl
      · simp only [Units.val_one, Int.cast_one, one_mul] at hu hu'
        have := (hGs s' hs' (-u) (-u') (by linarith) (by linarith)).2.1
        rwa [neg_neg, neg_neg] at this
      · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hu hu'
        exact (hGs s' hs' u u' (by linarith) (by linarith)).1
  -- constant near the middle corner
  have hcorner : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', t ≤ -(M + 1) → t' ≤ -(M + 1) →
      cornerPotential P (s, t) = cornerPotential P (s, t') := by
    intro s hs t t' ht ht'
    rw [← hG.gaugePotential_cornerFold hr hK (q := (s, t)) ⟨hs, mem_univ _⟩
        (show t < -2 by linarith),
      ← hG.gaugePotential_cornerFold hr hK (q := (s, t')) ⟨hs, mem_univ _⟩
        (show t' < -2 by linarith)]
    refine gaugePotential_eq_of_still (σ := -1) (M := M) (fun s' hs' u u' hu hu' => ?_) hs
      (by simp; linarith) (by simp; linarith)
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hu hu'
    have f : ∀ {w : ℝ}, w ≤ -M → cornerFold (s', w) = (s', w) := fun {w} hw => by
      simp [cornerFold, foldTime_of_le one_pos (show w ≤ -(2 * 1) by linarith)]
    obtain ⟨-, e2, e3, e4⟩ := (still_of_isTriangleStatic hr hst hs' (t := u) (t' := u')).2
      (by linarith) (by linarith)
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · show (cornerRep r K).frame (cornerFold (s', u)) = (cornerRep r K).frame (cornerFold (s', u'))
      rw [f (by linarith), f (by linarith), e2]
    · show (cornerRep r K).coframe (cornerFold (s', u)) =
        (cornerRep r K).coframe (cornerFold (s', u'))
      rw [f (by linarith), f (by linarith), e3]
    · show (cornerRep r K).potential (cornerFold (s', u)) =
        (cornerRep r K).potential (cornerFold (s', u'))
      rw [f (by linarith), f (by linarith), e4]
    · show G (cornerPoint (cornerFold (s', u))) = G (cornerPoint (cornerFold (s', u')))
      rw [f (by linarith), f (by linarith)]
      exact (hGs s' hs' u u' (by linarith) (by linarith)).2.2
  classical
  set S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun p => if p.1 ∈ Icc (0 : ℝ) 1 then P p
    else if p.2 ≤ 0 then diagI (F.ab.angle x) else diagI (shiftEnd k (F.ac.angle v))
  have heq : EqOn S P triangleStrip := fun p hp => if_pos hp.1.1
  have hval : IsTriangleStaticPotential (F.ab.angle x) (F.bc.angle y)
      (shiftEnd k (F.ac.angle v)) (M + 1) S := by
    refine ⟨by linarith, fun s t => ⟨fun ht => ?_, fun ht => ?_, fun hs ht => ?_⟩⟩
    · by_cases hs : s ∈ Icc (0 : ℝ) 1
      · rw [show S (s, t) = P (s, t) from if_pos hs]
        exact eq_of_convergesAtEnd_static hP.left (R := M + 1) hs fun t' ht' =>
          hside (-1) s hs t' t ht' (by simp; linarith)
      · exact (if_neg hs).trans (if_pos (show t ≤ 0 by linarith))
    · by_cases hs : s ∈ Icc (0 : ℝ) 1
      · rw [show S (s, t) = P (s, t) from if_pos hs]
        exact eq_of_convergesAtEnd_static hP.right (R := M + 1) hs fun t' ht' =>
          hside 1 s hs t' t ht' (by simpa using ht)
      · exact (if_neg hs).trans (if_neg (show ¬t ≤ 0 by linarith))
    · have e : cornerPotential S (s, t) = cornerPotential P (s, t) :=
        congrArg (ContinuousLinearMap.comp _) (heq
          (cornerPoint_mem (q := (s, t)) ⟨hs, mem_univ _⟩ (show t < 0 by linarith)).1)
      rw [e]
      exact eq_of_convergesAtEnd_static hP.corner (R := M + 1) hs fun t' ht' =>
        hcorner s hs t' t (by simp at ht'; linarith) ht
  refine ⟨M + 1, S, heq, ⟨hP.contDiffOn.congr heq, ?_, ?_, ?_⟩, hval⟩
  · refine convergesAtEnd_congr_tail hP.left (R₀ := 1) fun q hq hR => heq ⟨hq, fun h => ?_⟩
    simp [mem_singleton_iff.1 h] at hR
    linarith
  · refine convergesAtEnd_congr_tail hP.corner (R₀ := 0) fun q hq hR => ?_
    exact congrArg (ContinuousLinearMap.comp _) (heq (cornerPoint_mem hq (by simpa using hR)).1)
  · refine convergesAtEnd_congr_tail hP.right (R₀ := 1) fun q hq hR => heq ⟨hq, fun h => ?_⟩
    simp [mem_singleton_iff.1 h] at hR
    linarith

end IsTriangleGauge

end FarFloer.Signs
