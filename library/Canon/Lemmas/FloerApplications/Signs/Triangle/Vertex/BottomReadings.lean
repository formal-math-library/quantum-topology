/-
Lemmas only: a triangle spliced at the first vertex, read in the strip.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexReread
import Canon.Lemmas.FloerAnalysis.TRI.VertexCoordinates
import Canon.Lemmas.FloerAnalysis.TRI.TriangleChart
import Canon.Lemmas.FloerAnalysis.ISO.DualDisk

/-!
# Readings at the first vertex

The neighbourhoods of a configuration with a disc at the vertex `-i` are read with this vertex on
top and the disc turned.  Deep at the vertex that reading is the strip reflected in both
coordinates, up to an error tending to zero.  So a triangle spliced there at a length `L` is, in
the coordinates of the strip, uniformly near the disc moved back by `L` up to the time `-L / 2`,
followed by the triangle; and if `L` differs little from `2 T`, near the disc moved back by `2 T`
up to the time `-T`, followed by the triangle.

## Main results

* `FarFloer.Signs.exists_vertexReading_bottom_close`: the two readings deep at the vertex.
* `FarFloer.Signs.exists_dist_bottomSplice_le`: the splice at its own length.
* `FarFloer.Signs.exists_dist_bottomReading_le`: at a nearby length `2 T`.
-/

open scoped Topology
open Set Metric Filter FloerAnalysis
open FloerAnalysis.GLUB (stripPointIn)

noncomputable section

namespace FarFloer.Signs

/-- Every point of the strip other than the puncture is read with the vertex `-i` on top. -/
theorem exists_vertexReading_bottom_eq {q : ℝ × ℝ} (hq : q ∈ FloerAnalysis.triangleStrip) :
    ∃ s t, vertexReading 2 s t = stripPointIn ⟨q.1, hq.1.1⟩ q.2 := by
  set z := stripPointIn ⟨q.1, hq.1.1⟩ q.2 with hz
  obtain ⟨w, hw⟩ := surjective_vertexShift.iterate ((2 : Fin 3) : ℕ) z
  have h2 : ∀ a, vertexShift^[((2 : Fin 3) : ℕ)] a = vertexShift (vertexShift a) := fun a => rfl
  have htop : (w : ℂ) ≠ Complex.I := fun h => by
    have hw0 : w = vertexPoint 0 := Subtype.ext (h.trans (by simp [vertexPoint]))
    rw [hw0, iterate_vertexShift_top 2] at hw
    exact StripPath.stripPoint_ne_bottomPoint (q.2, ⟨q.1, hq.1.1⟩)
      (hw.symm.trans (Subtype.ext (by simp [vertexPoint, StripPath.bottomPoint])))
  have hbot : (w : ℂ) ≠ -Complex.I := fun h => by
    have hw2 : w = vertexPoint 2 := Subtype.ext (h.trans (by simp [vertexPoint]))
    rw [hw2, h2, vertexShift_vertexPoint, vertexShift_vertexPoint] at hw
    have h0 : stripPointIn 0 0 = z := by
      rw [← hw]
      refine Subtype.ext ?_
      simp [stripPointIn, StripPath.coe_stripPoint, StripPath.stripPair, vertexPoint,
        stripMap_zero_eq]
    obtain ⟨ht, hs⟩ := Prod.ext_iff.1 (StripPath.stripPoint_injective (h0.trans hz))
    exact hq.2 (Prod.ext (congrArg Subtype.val hs).symm ht.symm)
  obtain ⟨s, t, hst⟩ := exists_endPoint_eq 1 (σ := 1) (Or.inl rfl) (z := w)
    (by simpa using htop) (by simpa using hbot)
  exact ⟨s, t, by rw [← vertexReading_zero] at hst; rw [← hw, ← hst]; rfl⟩

/-- Deep at the vertex `-i` the reading with this vertex on top is the strip reflected in both
coordinates, up to an error tending to zero. -/
theorem exists_vertexReading_bottom_close {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ M : ℝ, ∀ (s s' : Icc (0 : ℝ) 1) (t t' : ℝ), vertexReading 2 s t = stripPointIn s' t' →
      M ≤ t ∨ t' ≤ -M → dist s' (unitInterval.symm s) ≤ η₀ ∧ |t + t'| ≤ η₀ := by
  obtain ⟨η, T₀, hη, hπ⟩ := exists_vertexCoordinate_bottom
  obtain ⟨T₁, hT₁⟩ := hη η₀ hη₀
  obtain ⟨O, hO, hOn⟩ := exists_nhds_vertexReading_notMem 2 (max T₀ T₁)
  obtain ⟨r, hr, hrO⟩ := Metric.mem_nhds_iff.1 hO
  obtain ⟨R, hR⟩ := (hasLimits_stripPointIn
    (ContinuousMap.id (Metric.closedBall (0 : ℂ) 1))).atBot r hr
  refine ⟨max (max T₀ T₁) (-R), fun s s' t t' heq hdeep => ?_⟩
  have ht : max T₀ T₁ ≤ t := hdeep.elim (le_max_left _ _).trans fun h =>
    le_of_not_ge fun hle => hOn s t hle (heq ▸ hrO (hR s' t'
      (h.trans (neg_le.1 (le_max_right _ _)))))
  have hpt : endPoint 1 (-1) (η (s, t)) = stripPointIn (η (s, t)).1 (-(η (s, t)).2) :=
    Subtype.ext (by simp [stripPointIn, endPoint, StripPath.coe_stripPoint, StripPath.stripPair])
  obtain ⟨ht', hs'⟩ := Prod.ext_iff.1 (StripPath.stripPoint_injective
    (show StripPath.stripPoint (t', s') = StripPath.stripPoint (-(η (s, t)).2, (η (s, t)).1) from
      heq.symm.trans ((hπ s t ((le_max_left _ _).trans ht)).trans hpt)))
  obtain ⟨hd, ha⟩ := hT₁ s t ((le_max_right _ _).trans ht)
  dsimp only at ht' hs'
  subst ht' hs'
  refine ⟨hd, ?_⟩
  rwa [show t + -(η (s, t)).2 = -((η (s, t)).2 - (t + 0)) by ring, abs_neg]

variable {X : Type*} [MetricSpace X] {U W : C(Metric.closedBall (0 : ℂ) 1, X)}

/-- **The splice at its own length.**  A map spliced at the vertex `-i` at a large length `L` is,
in the strip, uniformly near the disc moved back by `L` up to the time `-L / 2` and near the
triangle after it. -/
theorem exists_dist_bottomSplice_le (hnode : U (vertexPoint 2) = W (vertexPoint 0)) {ε₂ : ℝ}
    (hε₂ : 0 < ε₂) :
    ∃ ε > 0, ∃ L₀, ∀ L > L₀, ∀ u : C(Metric.closedBall (0 : ℂ) 1, X),
      GLUB.IsSplicedAt (fun s t => U (vertexReading 2 s t))
        (fun s t => Duality.halfTurn W (stripPointIn s t)) ε 0 L
        (fun s t => u (vertexReading 2 s t)) →
      ∀ q ∈ FloerAnalysis.triangleStrip, dist (stripForm u q)
        (if q.2 ≤ -(L / 2) then stripForm W (q + (0, L)) else stripForm U q) ≤ ε₂ := by
  have h4 : 0 < ε₂ / 4 := by positivity
  obtain ⟨η, hη, hunif⟩ := exists_forall_dist_lt_of_hasLimits (hasLimits_stripPointIn W)
    (W.continuous.comp GLUB.continuous_stripPointIn) h4
  obtain ⟨RW, hRW⟩ := (hasLimits_stripPointIn W).atTop _ h4
  obtain ⟨RU, hRU⟩ := (hasLimits_stripPointIn U).atBot _ h4
  obtain ⟨M, hM⟩ := exists_vertexReading_bottom_close (lt_min hη one_pos)
  refine ⟨ε₂ / 4, h4, 2 * (|M| + |RW| + |RU| + 1), fun L hL u hu q hq => ?_⟩
  obtain ⟨s, t, hst⟩ := exists_vertexReading_bottom_eq hq
  have hd := hu.2 s t
  set s' : Icc (0 : ℝ) 1 := ⟨q.1, hq.1.1⟩
  have hu' : u (vertexReading 2 s t) = stripForm u q := by rw [hst, GLUB.apply_stripPointIn]
  have hW : stripForm W (q + (0, L)) = W (stripPointIn s' (q.2 + L)) := by
    rw [GLUB.apply_stripPointIn]
    exact congrArg _ (Prod.ext (add_zero _) rfl)
  have hU : stripForm U q = U (stripPointIn s' q.2) := (GLUB.apply_stripPointIn U s' q.2).symm
  rw [hU, hW]
  simp only [GLUB.splice, zero_add, sub_zero, hu', halfTurn_stripPointIn] at hd
  have hMb := le_abs_self M
  have hWb := le_abs_self RW
  have hUb := neg_abs_le RU
  have hMp := abs_nonneg M
  have hWp := abs_nonneg RW
  have hUp := abs_nonneg RU
  by_cases ht : t ≤ L / 2
  · rw [if_pos ht, hst] at hd
    by_cases hq2 : q.2 ≤ -(L / 2)
    · rw [if_pos hq2]
      obtain ⟨-, htq⟩ := hM s s' t q.2 hst (Or.inr (by linarith))
      obtain ⟨hl, -⟩ := abs_le.1 (htq.trans (min_le_right _ _))
      have h1 := hRU s' q.2 (by linarith)
      have h2 := hRW s' (q.2 + L) (by linarith)
      rw [hnode] at h1
      linarith [dist_triangle4 (stripForm u q) (U (stripPointIn s' q.2)) (W (vertexPoint 0))
        (W (stripPointIn s' (q.2 + L))), dist_comm (W (vertexPoint 0))
          (W (stripPointIn s' (q.2 + L)))]
    · rw [if_neg hq2]
      linarith
  · rw [if_neg ht] at hd
    obtain ⟨hsq, htq⟩ := hM s s' t q.2 hst (Or.inl (by linarith))
    obtain ⟨hl, hr⟩ := abs_le.1 (htq.trans (min_le_right _ _))
    have hclose : dist (W (stripPointIn (unitInterval.symm s) (-(t - L))))
        (W (stripPointIn s' (q.2 + L))) < ε₂ / 4 :=
      hunif s' (unitInterval.symm s) (q.2 + L) (-(t - L))
        ((dist_comm _ _).trans_le (hsq.trans (min_le_left _ _)))
        (by rw [show -(t - L) - (q.2 + L) = -(t + q.2) by ring, abs_neg]
            exact htq.trans (min_le_left _ _))
    by_cases hq2 : q.2 ≤ -(L / 2)
    · rw [if_pos hq2]
      linarith [dist_triangle (stripForm u q) (W (stripPointIn (unitInterval.symm s) (-(t - L))))
        (W (stripPointIn s' (q.2 + L)))]
    · rw [if_neg hq2]
      have h1 := hRU s' q.2 (by linarith)
      have h2 := hRW s' (q.2 + L) (by linarith)
      rw [hnode] at h1
      linarith [dist_triangle4 (stripForm u q) (W (stripPointIn s' (q.2 + L))) (W (vertexPoint 0))
        (U (stripPointIn s' q.2)), dist_triangle (stripForm u q)
        (W (stripPointIn (unitInterval.symm s) (-(t - L)))) (W (stripPointIn s' (q.2 + L))),
        dist_comm (W (vertexPoint 0)) (U (stripPointIn s' q.2))]

/-- **Readings at a nearby length.**  A map spliced at the vertex `-i` at a length within `δ` of
`2 T` is, in the strip, uniformly near the disc moved back by `2 T` up to the time `-T` and near
the triangle after it. -/
theorem exists_dist_bottomReading_le (hnode : U (vertexPoint 2) = W (vertexPoint 0)) {ε₂ : ℝ}
    (hε₂ : 0 < ε₂) :
    ∃ ε > 0, ∃ δ > 0, ∃ T₀, ∀ T > T₀, ∀ L ∈ Icc (2 * T - δ) (2 * T + δ),
      ∀ u : C(Metric.closedBall (0 : ℂ) 1, X),
      GLUB.IsSplicedAt (fun s t => U (vertexReading 2 s t))
        (fun s t => Duality.halfTurn W (stripPointIn s t)) ε 0 L
        (fun s t => u (vertexReading 2 s t)) →
      ∀ q ∈ FloerAnalysis.triangleStrip, dist (stripForm u q)
        (if q.2 ≤ -T then stripForm W (q + (0, 2 * T)) else stripForm U q) ≤ ε₂ := by
  have h4 : 0 < ε₂ / 4 := by positivity
  obtain ⟨η, hη, hunif⟩ := exists_forall_dist_lt_of_hasLimits (hasLimits_stripPointIn W)
    (W.continuous.comp GLUB.continuous_stripPointIn) h4
  obtain ⟨RW, hRW⟩ := (hasLimits_stripPointIn W).atTop _ h4
  obtain ⟨RU, hRU⟩ := (hasLimits_stripPointIn U).atBot _ h4
  obtain ⟨ε, hε, L₀, hmain⟩ := exists_dist_bottomSplice_le hnode h4
  refine ⟨ε, hε, min η 1, lt_min hη one_pos, |L₀| + |RW| + |RU| + 2,
    fun T hT L hL u hu q hq => ?_⟩
  obtain ⟨hL₁, hL₂⟩ := hL
  have hδ1 : min η 1 ≤ 1 := min_le_right _ _
  have hLb := le_abs_self L₀
  have hWb := le_abs_self RW
  have hUb := neg_abs_le RU
  have hLp := abs_nonneg L₀
  have hWp := abs_nonneg RW
  have hUp := abs_nonneg RU
  have hd := hmain L (by linarith) u hu q hq
  set s' : Icc (0 : ℝ) 1 := ⟨q.1, hq.1.1⟩
  have hWe : ∀ c : ℝ, stripForm W (q + (0, c)) = W (stripPointIn s' (q.2 + c)) := fun c => by
    rw [GLUB.apply_stripPointIn]
    exact congrArg _ (Prod.ext (add_zero _) rfl)
  have hUe : stripForm U q = U (stripPointIn s' q.2) := (GLUB.apply_stripPointIn U s' q.2).symm
  simp only [hWe, hUe] at hd ⊢
  have hclose : dist (W (stripPointIn s' (q.2 + L))) (W (stripPointIn s' (q.2 + 2 * T))) < ε₂ / 4 :=
    hunif s' s' (q.2 + 2 * T) (q.2 + L) (by simpa using hη.le)
      ((abs_le.2 ⟨by linarith, by linarith⟩ : |q.2 + L - (q.2 + 2 * T)| ≤ min η 1).trans
        (min_le_left _ _))
  by_cases ha : q.2 ≤ -(L / 2) <;> by_cases hb : q.2 ≤ -T
  · rw [if_pos ha] at hd
    rw [if_pos hb]
    linarith [dist_triangle (stripForm u q) (W (stripPointIn s' (q.2 + L)))
      (W (stripPointIn s' (q.2 + 2 * T)))]
  · rw [if_pos ha] at hd
    rw [if_neg hb]
    have h1 := hRU s' q.2 (by linarith)
    have h2 := hRW s' (q.2 + L) (by linarith)
    rw [hnode] at h1
    linarith [dist_triangle4 (stripForm u q) (W (stripPointIn s' (q.2 + L))) (W (vertexPoint 0))
      (U (stripPointIn s' q.2)), dist_comm (W (vertexPoint 0)) (U (stripPointIn s' q.2))]
  · rw [if_neg ha] at hd
    rw [if_pos hb]
    have h1 := hRU s' q.2 (by linarith)
    have h2 := hRW s' (q.2 + 2 * T) (by linarith)
    rw [hnode] at h1
    linarith [dist_triangle4 (stripForm u q) (U (stripPointIn s' q.2)) (W (vertexPoint 0))
      (W (stripPointIn s' (q.2 + 2 * T))), dist_comm (W (vertexPoint 0))
        (W (stripPointIn s' (q.2 + 2 * T)))]
  · rw [if_neg ha] at hd
    rw [if_neg hb]
    linarith

end FarFloer.Signs

end
