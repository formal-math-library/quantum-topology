/-
Maps spliced at the middle vertex, read at the points of the triangle.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Corner.DeepZone
import Canon.Lemmas.FloerApplications.Signs.Triangle.Rotation.Coordinates
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.CornerReading
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotationChart
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotationPieces
import Canon.Lemmas.FloerAnalysis.TRI.TriangleSingleBreak
import Canon.Lemmas.FloerAnalysis.TRI.VertexParity

/-!
# Readings at the middle vertex

The time of a point of the triangle in the coordinates of the middle vertex is the height after two
turns, so it is minus the height at the puncture up to one.  Thus a map spliced at a late length
`L` from a triangle and a disc is near the triangle above the level `-L / 2` at the puncture and
near the disc moved by `L` below it, in a band of any fixed width about that level near both.  As
the strip form of a disc is uniformly continuous, deep at the puncture the disc may be read,
turned, at any point near the coordinate there moved by `L`; the coordinate of the turned strip,
moved by `log 2 / π`, is such a point.

## Main results

* `FarFloer.Signs.exists_vertexReading_one_eq`: the point in the coordinates of the middle vertex.
* `FarFloer.Signs.snd_cornerCoord_le`: the height after a turn is bounded by the one before.
* `FarFloer.Signs.exists_dist_le_of_isSplicedAt_middle`: the two zones.
* `FarFloer.Signs.exists_dist_halfTurn_le`: the disc deep at the puncture.
* `FarFloer.Signs.exists_norm_cornerCoord_sub_cornerCoordinate_le`: the two coordinates there.
-/

open scoped Real
open Set Metric FloerAnalysis
open HeegaardFloer (strip)
open FarFloer.ContactIndependence (cornerCoordinate)

noncomputable section

namespace FarFloer.Signs

variable {X : Type*}

/-- A point of the triangle in the coordinates of the middle vertex is its image under two
turns. -/
theorem exists_vertexReading_one_eq [TopologicalSpace X] (u : C(closedBall (0 : ℂ) 1, X))
    {q : ℝ × ℝ} (hq : q ∈ FloerAnalysis.triangleStrip) :
    ∃ s : Icc (0 : ℝ) 1, (s : ℝ) = (cornerCoord (cornerCoord q)).1 ∧
      stripForm u q = u (vertexReading 1 s (cornerCoord (cornerCoord q)).2) := by
  have h₁ := cornerCoord_mem_triangleStrip hq
  have h₂ := cornerCoord_mem_triangleStrip h₁
  refine ⟨⟨_, h₂.1.1⟩, rfl, ?_⟩
  have h := stripForm_rotateTriangle u h₂
  rw [cornerCoord_iterate_three hq] at h
  rw [← h]
  exact (GLUB.apply_stripPointIn (rotateTriangle u) ⟨_, h₂.1.1⟩ _).symm

/-- A turn carries a height to one at most the opposite height, or zero, plus one. -/
theorem snd_cornerCoord_le {p : ℝ × ℝ} (hp : p ∈ FloerAnalysis.triangleStrip) :
    (cornerCoord p).2 ≤ max 0 (-p.2) + 1 := by
  refine le_of_mul_le_mul_left ?_ Real.pi_pos
  rw [← Real.exp_le_exp, exp_pi_mul_cornerCoord_snd hp]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, norm_cornerExp_zero, mul_add, mul_one, Real.exp_add]
  have h1 : Real.exp (-(π * p.2)) ≤ Real.exp (π * max 0 (-p.2)) :=
    Real.exp_le_exp.2 (by nlinarith [le_max_right (0 : ℝ) (-p.2), Real.pi_pos])
  have h2 : (1 : ℝ) ≤ Real.exp (π * max 0 (-p.2)) :=
    Real.one_le_exp (mul_nonneg Real.pi_pos.le (le_max_left _ _))
  have h3 : (2 : ℝ) ≤ Real.exp π := by linarith [Real.add_one_le_exp π, Real.two_le_pi]
  nlinarith

variable [MetricSpace X] {U D : C(closedBall (0 : ℂ) 1, X)}

/-- **The two zones at the middle vertex.**  A map spliced at a late length `L` at the middle vertex
is near the triangle above any level within a fixed distance of `-L / 2` at the puncture, and near
the disc moved by `L` below it. -/
theorem exists_dist_le_of_isSplicedAt_middle (hnode : D (vertexPoint 2) = U (vertexPoint 1))
    (C : ℝ) {ε₂ : ℝ} (hε₂ : 0 < ε₂) :
    ∃ ε > 0, ∃ T₀ : ℝ, ∀ L > T₀, ∀ u : C(closedBall (0 : ℂ) 1, X),
      GLUB.IsSplicedAt (fun s t => U (vertexReading 1 s t))
        (fun s t => D (GLUB.stripPointIn s t)) ε 0 L (fun s t => u (vertexReading 1 s t)) →
      ∀ q ∈ FloerAnalysis.triangleStrip,
        (-(L / 2) - C ≤ (cornerCoord q).2 → dist (stripForm u q) (stripForm U q) ≤ ε₂) ∧
        ((cornerCoord q).2 ≤ -(L / 2) + C →
          dist (stripForm u q) (stripForm D (cornerCoord (cornerCoord q) + (0, -L))) ≤ ε₂) := by
  obtain ⟨RU, hRU⟩ := (hasLimits_vertexReading U 1).atTop (ε₂ / 3) (by positivity)
  obtain ⟨RD, hRD⟩ := (hasLimits_stripPointIn D).atBot (ε₂ / 3) (by positivity)
  refine ⟨ε₂ / 3, by positivity, 2 * (|C| + |RU| + |RD| + 3), fun L hL u hu q hq => ?_⟩
  have hC := le_abs_self C
  have hU := le_abs_self RU
  have hD := neg_abs_le RD
  have h₁ := cornerCoord_mem_triangleStrip hq
  obtain ⟨s, hs, hsq⟩ := exists_vertexReading_one_eq u hq
  obtain ⟨s', hs', hsq'⟩ := exists_vertexReading_one_eq U hq
  obtain rfl : s' = s := Subtype.ext (hs'.trans hs.symm)
  set t := (cornerCoord (cornerCoord q)).2 with ht
  have hsp := hu.2 s' t
  simp only [GLUB.splice, zero_add, sub_zero] at hsp
  rw [← hsq] at hsp
  constructor <;> intro hlev
  · have hle : t ≤ max 0 (L / 2 + C) + 1 :=
      (snd_cornerCoord_le h₁).trans (add_le_add (max_le_max le_rfl (by linarith)) le_rfl)
    rw [hsq']
    split_ifs at hsp with hc
    · exact hsp.trans (by linarith)
    · have hmax : max 0 (L / 2 + C) ≤ L / 2 + |C| :=
        max_le (by linarith [abs_nonneg C, abs_nonneg RU, abs_nonneg RD]) (by linarith)
      have hd := hRD s' (t - L) (by linarith [abs_nonneg RU])
      have hu' := hRU s' t (by linarith [abs_nonneg C, abs_nonneg RD])
      rw [hnode] at hd
      rw [dist_comm] at hu'
      linarith [dist_triangle4 (stripForm u q) (D (GLUB.stripPointIn s' (t - L)))
        (U (vertexPoint 1)) (U (vertexReading 1 s' t))]
  · have hge : L / 2 - C - 1 ≤ t :=
      le_trans (by linarith) (neg_snd_sub_one_le_cornerCoord_snd h₁
        (by linarith [abs_nonneg RU, abs_nonneg RD])).1
    have hmove : cornerCoord (cornerCoord q) + (0, -L) = ((s' : ℝ), t - L) :=
      Prod.ext (by simp [hs']) (by simp [ht, sub_eq_add_neg])
    rw [hmove, ← GLUB.apply_stripPointIn]
    split_ifs at hsp with hc
    · have hu' := hRU s' t (by linarith [abs_nonneg RD])
      have hd := hRD s' (t - L) (by linarith [abs_nonneg C, abs_nonneg RU])
      rw [hnode, dist_comm] at hd
      linarith [dist_triangle4 (stripForm u q) (U (vertexReading 1 s' t)) (U (vertexPoint 1))
        (D (GLUB.stripPointIn s' (t - L)))]
    · exact hsp.trans (by linarith)

/-- **Deep at the puncture** the disc in the turned time is the turned disc at any point near the
coordinate there moved by the length. -/
theorem exists_dist_halfTurn_le (D : C(closedBall (0 : ℂ) 1, X)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ N : ℝ, ∀ L : ℝ, ∀ q ∈ FloerAnalysis.triangleStrip, (cornerCoord q).2 ≤ -N →
      ∀ p ∈ strip, ‖p - (cornerCoord q + (0, L))‖ ≤ δ →
        dist (stripForm D (cornerCoord (cornerCoord q) + (0, -L)))
          (stripForm (Duality.halfTurn D) p) ≤ ε := by
  obtain ⟨δ, hδ, hδD⟩ := exists_forall_dist_stripPointIn_le D hε
  obtain ⟨e, T, he, heq⟩ := exists_cornerCoord_left
  obtain ⟨T', hT'⟩ := he.exists_norm_sub_le (half_pos hδ)
  refine ⟨δ / 2, half_pos hδ, max T T', fun L q hq hlev p hp hpd => ?_⟩
  set w := cornerCoord q with hw
  have hwt := cornerCoord_mem_triangleStrip hq
  have hw2 := cornerCoord_mem_triangleStrip hwt
  have hT : T ≤ -w.2 ∧ T' ≤ -w.2 := max_le_iff.1 (by linarith)
  obtain ⟨-, hcc⟩ := heq w hwt.1 hT.1
  have hsmall : ‖e w‖ ≤ δ / 2 := by simpa using hT' w hwt.1 (by simpa using hT.2)
  have hp' : ((1 - p.1, -p.2) : ℝ × ℝ) ∈ strip :=
    ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, mem_univ _⟩
  have hturn : stripForm (Duality.halfTurn D) p = stripForm D (1 - p.1, -p.2) := by
    have h := GLUB.apply_stripPointIn (Duality.halfTurn D) ⟨p.1, hp.1⟩ p.2
    rw [halfTurn_stripPointIn, GLUB.apply_stripPointIn] at h
    simpa [unitInterval.coe_symm_eq] using h.symm
  rw [hturn]
  have hp₀ : cornerCoord w + (0, -L) ∈ strip := ⟨by simpa using hw2.1.1, mem_univ _⟩
  suffices hd : ‖cornerCoord w + (0, -L) - (1 - p.1, -p.2)‖ ≤ δ by
    have h := hδD ⟨_, hp₀.1⟩ ⟨_, hp'.1⟩ _ _ ((norm_fst_le _).trans hd) ((norm_snd_le _).trans hd)
    rwa [GLUB.apply_stripPointIn, GLUB.apply_stripPointIn] at h
  have hsum : cornerCoord w + (0, -L) - (1 - p.1, -p.2) = p - (w + (0, L)) + e w := by
    rw [hcc]
    ext <;> simp <;> ring
  rw [hsum]
  exact (norm_add_le _ _).trans (by linarith)

/-- Deep at the puncture the coordinate there is that of the turned strip moved by `log 2 / π`. -/
theorem exists_norm_cornerCoord_sub_cornerCoordinate_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℝ, ∀ q ∈ FloerAnalysis.triangleStrip, (cornerCoord q).2 ≤ -N →
      cornerCoordinate q ∈ strip ∧
        ‖cornerCoord q - (cornerCoordinate q + (0, Real.log 2 / π))‖ ≤ δ := by
  obtain ⟨e, T, he, heq⟩ := exists_cornerCoord_corner
  obtain ⟨T', hT'⟩ := he.exists_norm_sub_le hδ
  refine ⟨max 2 (max T T'), fun q hq hlev => ?_⟩
  have h2 : 2 ≤ -(cornerCoord q).2 := (le_max_left _ _).trans (by linarith)
  have hmax : max T T' ≤ -(cornerCoord q).2 := (le_max_right _ _).trans (by linarith)
  have hs := (cornerZone_subset le_rfl (show q ∈ cornerZone 1 from ⟨hq, by linarith⟩)).1
  obtain ⟨hc, hc0⟩ := cornerCoordinate_mem hq hs
  set w := cornerCoordinate q with hwdef
  have hback : ContactIndependence.cornerPoint w = q := cornerPoint_cornerCoordinate hq hs
  have hle : w.2 ≤ (cornerCoord q).2 := by
    have h := congrArg Prod.snd (cornerCoord_cornerPoint hc hc0).1
    rw [hback] at h
    have hu : ‖1 + (ContactIndependence.halfPlanePoint w)⁻¹‖ ≤ 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_one, norm_inv]
      linarith [inv_le_one_of_one_le₀
        (ContactIndependence.one_lt_norm_halfPlanePoint hc0).le]
    have hlog : Real.log ‖1 + (ContactIndependence.halfPlanePoint w)⁻¹‖ ≤ Real.log 2 := by
      rcases (norm_nonneg (1 + (ContactIndependence.halfPlanePoint w)⁻¹)).lt_or_eq with h0 | h0
      · exact Real.log_le_log h0 hu
      · rw [← h0, Real.log_zero]
        exact (Real.log_pos one_lt_two).le
    have := div_nonneg (sub_nonneg.2 hlog) Real.pi_pos.le
    rw [h]
    linarith
  obtain ⟨-, heq'⟩ := heq w hc ((le_max_left T T').trans (by linarith))
  rw [hback] at heq'
  refine ⟨hc, ?_⟩
  rw [heq', add_sub_cancel_left]
  simpa using hT' w hc (by simpa using (le_max_right T T').trans (hmax.trans (by linarith)))

end FarFloer.Signs

end
