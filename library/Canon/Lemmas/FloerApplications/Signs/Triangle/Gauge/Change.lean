/-
Changes of gauges on the triangle.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.Potential
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeUnique

/-!
# Changes of gauges on the triangle

A change is a field of invertible complex linear maps on the triangle that is one on the edges
and tends to one at the three corners.  A gauge followed by a change is a gauge, and its potential
is the changed one.  A field with limits at the three corners is bounded.

## Main definitions

* `FarFloer.Signs.IsTriangleChange`: the changes.

## Main results

* `FarFloer.Signs.IsTriangleGauge.endLimits_chart`: the limits of a gauge in the charts.
* `FarFloer.Signs.IsTriangleGauge.mul_change`: a gauge followed by a change.
* `FarFloer.Signs.gaugePotential_mul_triangle`: the potential in it.
* `FarFloer.Signs.exists_bound_triangle`: fields with limits at the corners are bounded.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer FloerAnalysis.Orientation
open FarFloer.ContactIndependence (triangleStrip triangleWeight cornerPoint cornerCoordinate
  IsOverTriangle)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ}

/-- A field of invertible complex linear maps on the triangle, one on the edges and at the three
corners. -/
structure IsTriangleChange (M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ M triangleStrip
  isUnit : ∀ p ∈ triangleStrip, IsUnit (M p)
  commute : ∀ p ∈ triangleStrip, Commute (M p) (FloerAnalysis.Gauge.mulI d)
  edge : ∀ p ∈ triangleStrip, p.1 = 0 ∨ p.1 = 1 → M p = 1
  endLimit : ∀ σ : ℤˣ, EndLimit M (fun _ => 1) σ
  corner : EndLimit (fun q => M (cornerPoint q)) (fun _ => 1) (-1)

/-- Far out at either end one is in the triangle. -/
theorem mem_triangleStrip_of_end {σ : ℤˣ} {p : ℝ × ℝ} (hp : p ∈ strip)
    (h : 0 < ((σ : ℤ) : ℝ) * p.2) : p ∈ triangleStrip :=
  ⟨hp, fun e => by simp [mem_singleton_iff.1 e] at h⟩

/-- A field with limits at the three corners is bounded. -/
theorem exists_bound_triangle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} (hf : ContinuousOn f triangleStrip) {a b c : ℝ → E}
    (hl : EndLimit f a (-1)) (hr : EndLimit f c 1)
    (hc : EndLimit (fun q => f (cornerPoint q)) b (-1)) :
    ∃ C, ∀ p ∈ triangleStrip, ‖f p‖ ≤ C := by
  have tail : ∀ {g : ℝ × ℝ → E} {l : ℝ → E} {σ : ℤˣ}, EndLimit g l σ →
      ∃ C T, ∀ p ∈ strip, T ≤ ((σ : ℤ) : ℝ) * p.2 → ‖g p‖ ≤ C := fun {g l σ} h => by
    obtain ⟨T, hT⟩ := h.exists_norm_sub_le one_pos
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn h.contDiffOn_limit.continuousOn
    refine ⟨1 + B, T, fun p hp ht => ?_⟩
    have := norm_add_le (g p - l p.1) (l p.1)
    rw [sub_add_cancel] at this
    exact this.trans (add_le_add (hT p hp ht) (hB p.1 hp.1))
  obtain ⟨C₁, T₁, h₁⟩ := tail hl
  obtain ⟨C₂, T₂, h₂⟩ := tail hc
  obtain ⟨C₃, T₃, h₃⟩ := tail hr
  obtain ⟨ε, hε, hε2, hlt⟩ := exists_cornerCoordinate_lt T₂
  set Kc : Set (ℝ × ℝ) := (Icc 0 1 ×ˢ Icc (-|T₁|) |T₃|) ∩ {p | ε ≤ ‖p‖}
  have hKc : IsCompact Kc := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le continuous_const continuous_norm)
  obtain ⟨C₀, h₀⟩ := hKc.exists_bound_of_continuousOn (hf.mono fun p hp =>
    ⟨⟨hp.1.1, mem_univ _⟩, fun e => by
      have h' : ε ≤ ‖p‖ := hp.2
      rw [mem_singleton_iff.1 e, norm_zero] at h'
      linarith⟩)
  refine ⟨max (max C₀ C₁) (max C₂ C₃), fun p hp => ?_⟩
  by_cases hn : ‖p‖ < ε
  · have hs : p.1 < 1 / 2 :=
      ((le_abs_self p.1).trans_lt ((norm_fst_le p).trans_lt hn)).trans hε2
    have h := h₂ (cornerCoordinate p) (cornerCoordinate_mem hp hs).1 (by
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul]
      linarith [hlt p hp hn])
    rw [cornerPoint_cornerCoordinate hp hs] at h
    exact h.trans ((le_max_left _ _).trans (le_max_right _ _))
  by_cases h1 : p.2 < -|T₁|
  · refine (h₁ p hp.1 ?_).trans ((le_max_right _ _).trans (le_max_left _ _))
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul]
    linarith [le_abs_self T₁]
  by_cases h3 : |T₃| < p.2
  · refine (h₃ p hp.1 ?_).trans ((le_max_right _ _).trans (le_max_right _ _))
    simp only [Units.val_one, Int.cast_one, one_mul]
    linarith [le_abs_self T₃]
  exact (h₀ p ⟨⟨hp.1.1, not_lt.1 h1, not_lt.1 h3⟩, not_lt.1 hn⟩).trans
    ((le_max_left _ _).trans (le_max_left _ _))

/-- A change is bounded. -/
theorem IsTriangleChange.exists_bound {M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hM : IsTriangleChange M) : ∃ C, ∀ p ∈ triangleStrip, ‖M p‖ ≤ C :=
  exists_bound_triangle hM.contDiffOn.continuousOn (hM.endLimit (-1)) (hM.endLimit 1) hM.corner

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X} {x y v : X} {r : StripRep d X}
  {K : FloerAnalysis.EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {ψ : FloerAnalysis.TriangleClass Tα Tβ Tγ x y v} {F : FramedTriple (d := d) Tα Tβ Tγ} {k : ℤ}
  {G G' M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- **The limits of a gauge in the charts** of the three corners. -/
theorem IsTriangleGauge.endLimits_chart (hG : IsTriangleGauge F r x y v k G)
    (hr : IsOverTriangle r K ψ) :
    EndLimit (fun p => r.frameInChart x p * G p) (fun s => (F.ab.frameβ x).restrictScalars ℝ *
        FloerAnalysis.TR.endRotation (F.ab.angle x) s) (-1) ∧
      EndLimit (fun p => r.frameInChart v p * G p) (fun s => (F.ac.frameβ v).restrictScalars ℝ *
        FloerAnalysis.TR.endRotation (shiftEnd k (F.ac.angle v)) s) 1 ∧
      EndLimit (fun q => r.frameInChart y (cornerPoint q) * G (cornerPoint q))
        (fun s => (F.bc.frameβ y).restrictScalars ℝ *
          FloerAnalysis.TR.endRotation (F.bc.angle y) s) (-1) := by
  obtain ⟨T, ε, hT, hε, -, hx, hv, hy⟩ := exists_triangle_charts hr
  obtain ⟨R, hR⟩ := ContactIndependence.exists_forall_norm_cornerPoint_lt hε
  have hsm : ∀ {z : X} {S : Set (ℝ × ℝ)}, (∀ p ∈ S, p ∈ triangleStrip ∧
      r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source) →
      ContDiffOn ℝ ∞ (fun p => r.frameInChart z p * G p) S := fun {z S} hS p hp =>
    (((contDiffWithinAt_triangleFrameInChart hr (hS p hp).1 (hS p hp).2).1.clm_comp
      (hG.contDiffOn p (hS p hp).1))).mono fun q hq => (hS q hq).1
  have hH : ∀ (B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (θ : Fin d → ℝ),
      ContDiffOn ℝ ∞ (fun s => B * FloerAnalysis.TR.endRotation θ s) (Icc 0 1) := fun B θ =>
    contDiffOn_const.clm_comp (contDiffOn_rotation θ)
  refine ⟨endLimit_of_convergesAtEnd (R := T) (hsm fun p hp => ?_) (hH _ _) hG.left,
    endLimit_of_convergesAtEnd (R := T) (hsm fun p hp => ?_) (hH _ _) hG.right,
    endLimit_of_convergesAtEnd (R := max R 0) ?_ (hH _ _) hG.corner⟩
  · have hm := mem_triangleStrip_of_end (σ := -1) hp.1 (hT.trans hp.2)
    exact ⟨hm, hx p hm (by linarith [show T < -p.2 by simpa using hp.2])⟩
  · have hm := mem_triangleStrip_of_end (σ := 1) hp.1 (hT.trans hp.2)
    exact ⟨hm, hv p hm (by linarith [show T < p.2 by simpa using hp.2])⟩
  · have hneg : ∀ q ∈ endRegion (-1) (max R 0), q.2 < 0 ∧ q.2 ≤ -R := fun q hq => by
      have h : max R 0 < (((-1 : ℤˣ) : ℤ) : ℝ) * q.2 := hq.2
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at h
      exact ⟨by linarith [le_max_right R 0], by linarith [le_max_left R 0]⟩
    exact (hsm (z := y) (S := cornerPoint '' endRegion (-1) (max R 0))
      (by
        rintro _ ⟨q, hq, rfl⟩
        have hm := (cornerPoint_mem hq.1 (hneg q hq).1).1
        exact ⟨hm, hy _ hm (hR q (hneg q hq).2)⟩)).comp
      (contDiffOn_cornerPoint.mono fun q hq => (hneg q hq).1) (mapsTo_image _ _)

/-- **A gauge followed by a change** is a gauge. -/
theorem IsTriangleGauge.mul_change (hG : IsTriangleGauge F r x y v k G)
    (hr : IsOverTriangle r K ψ) (hM : IsTriangleChange M) :
    IsTriangleGauge F r x y v k fun p => G p * M p where
  contDiffOn := hG.contDiffOn.clm_comp hM.contDiffOn
  bijective p hp :=
    ContinuousLinearMap.isUnit_iff_bijective.1 ((hG.isUnit hp).mul (hM.isUnit p hp))
  map_smul_I p hp w := by
    show r.frame p (G p (M p (Complex.I • w))) = Complex.I • r.frame p (G p (M p w))
    rw [commute_mulI_iff.1 (hM.commute p hp), hG.map_smul_I p hp]
  edge_one t w := by
    rw [hM.edge (1, t) ⟨⟨by simp, mem_univ _⟩, fun h => by
      simpa using congrArg Prod.fst (mem_singleton_iff.1 h)⟩ (Or.inr rfl), mul_one]
    exact hG.edge_one t w
  edge_lower t ht w := by
    rw [hM.edge (0, t) (edge_mem_triangleStrip ht.ne).1 (Or.inl rfl), mul_one]
    exact hG.edge_lower t ht w
  edge_upper t ht w := by
    rw [hM.edge (0, t) (edge_mem_triangleStrip ht.ne').1 (Or.inl rfl), mul_one]
    exact hG.edge_upper t ht w
  left := by
    refine EndLimit.convergesAtEnd ((((hG.endLimits_chart hr).1.mul (hM.endLimit (-1))).congr
      (T₀ := 0) fun p _ _ => ?_).congr_limit fun s _ => ?_)
    · exact (mul_assoc (r.frameInChart x p) (G p) (M p)).symm
    · exact (mul_one _).symm
  corner := by
    refine EndLimit.convergesAtEnd ((((hG.endLimits_chart hr).2.2.mul hM.corner).congr
      (T₀ := 0) fun q _ _ => ?_).congr_limit fun s _ => ?_)
    · exact (mul_assoc (r.frameInChart y (cornerPoint q)) (G (cornerPoint q))
        (M (cornerPoint q))).symm
    · exact (mul_one _).symm
  right := by
    refine EndLimit.convergesAtEnd ((((hG.endLimits_chart hr).2.1.mul (hM.endLimit 1)).congr
      (T₀ := 0) fun p _ _ => ?_).congr_limit fun s _ => ?_)
    · exact (mul_assoc (r.frameInChart v p) (G p) (M p)).symm
    · exact (mul_one _).symm

/-- **The potential in a changed gauge.** -/
theorem gaugePotential_mul_triangle (hr : IsOverTriangle r K ψ)
    (hG' : IsTriangleGauge F r x y v k G') (hM : ContDiffOn ℝ ∞ M triangleStrip)
    (hMu : ∀ p ∈ triangleStrip, IsUnit (M p)) (he : EqOn G (fun p => G' p * M p) triangleStrip)
    {p : ℝ × ℝ} (hp : p ∈ triangleStrip) :
    gaugePotential r G p =
      Ring.inverse (M p) * (dbarField M p + gaugePotential r G' p * M p) := by
  have hU := uniqueDiffOn_triangleStrip p hp
  have hd : ∀ u : ℝ × ℝ, fderivWithin ℝ G strip p u =
      G' p * fderivWithin ℝ M strip p u + fderivWithin ℝ G' strip p u * M p := fun u => by
    rw [← fderivWithin_triangleStrip G hp, ← fderivWithin_triangleStrip M hp,
      ← fderivWithin_triangleStrip G' hp, fderivWithin_congr he (he hp),
      fderivWithin_fun_mul' hU ((hG'.contDiffOn p hp).differentiableWithinAt (by simp))
        ((hM p hp).differentiableWithinAt (by simp))]
    rfl
  set j := frameStructure r p
  have e : gaugePotential r G p = Ring.inverse (G p) * (fderivWithin ℝ G strip p (1, 0) +
      j * fderivWithin ℝ G strip p (0, 1) + r.potential p * G p) := rfl
  have e' : gaugePotential r G' p = Ring.inverse (G' p) * (fderivWithin ℝ G' strip p (1, 0) +
      j * fderivWithin ℝ G' strip p (0, 1) + r.potential p * G' p) := rfl
  have hu := hG'.isUnit hp
  obtain ⟨g, hg⟩ := hu
  obtain ⟨m, hm⟩ := hMu p hp
  have hi : Ring.inverse (G p) = Ring.inverse (M p) * Ring.inverse (G' p) := by
    rw [he hp]
    beta_reduce
    rw [← hg, ← hm, ← Units.val_mul, Ring.inverse_unit, Ring.inverse_unit,
      Ring.inverse_unit, mul_inv_rev, Units.val_mul]
  rw [e, e', hd, hd, dbarField, hi, he hp]
  have hjG : ∀ w, j * (G' p * w) = G' p * (FloerAnalysis.Gauge.mulI d * w) := fun w => by
    rw [← mul_assoc, hG'.frameStructure_mul hr hp, mul_assoc]
  simp only [mul_add, add_mul, mul_assoc, hjG,
    Ring.inverse_mul_cancel_left _ _ (hG'.isUnit hp)]
  abel

end FarFloer.Signs
