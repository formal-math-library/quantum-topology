/-
The ends of the strip without two points of its left edge.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedIntertwiner
import Canon.Lemmas.FloerAnalysis.TRI.RectangleChartData

/-!
# The ends of a rectangle of a given height

The rectangle of height `h` is the strip without `0` and `(0, h)`.  Near each puncture it is the
strip of a triangle moved, so its coordinates are those at the origin.

## Main definitions

* `FloerAnalysis.cornerCoordAt`: the coordinate at a puncture.
* `FloerAnalysis.RectangleEndEquiv`: points in one end with one abscissa.

## Main results

* `FloerAnalysis.exists_end_separation`: deep at a puncture means close to it.
* `FloerAnalysis.exists_deep_at`: close to a puncture means deep at it.
-/

open scoped Manifold ContDiff Topology Real
open Complex Set Metric HeegaardFloer

noncomputable section

namespace FloerAnalysis

/-- The coordinate at the puncture at the height `c`. -/
def cornerCoordAt (c : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  cornerCoord (p + (0, -c))

/-- Beyond `T` the two points lie in the same end of the rectangle of height `h` and have the same
abscissa in its coordinate. -/
def RectangleEndEquiv (h T : ℝ) (p p' : ℝ × ℝ) : Prop :=
  EndEquiv T p p' ∨ ((cornerCoordAt h p).2 ≤ -T ∧ (cornerCoordAt h p').2 ≤ -T ∧
    (cornerCoordAt h p).1 = (cornerCoordAt h p').1)

variable {h c : ℝ} {p : ℝ × ℝ}

/-- At the origin the coordinate is that of a triangle. -/
@[simp]
theorem cornerCoordAt_zero (p : ℝ × ℝ) : cornerCoordAt 0 p = cornerCoord p := by
  simp [cornerCoordAt, ← Prod.zero_eq_mk]

/-- The coordinate at a puncture is the coordinate map of the strip there. -/
theorem cornerCoordAt_eq (c : ℝ) (p : ℝ × ℝ) : cornerCoordAt c p = holoMap (cornerMap c) p := by
  simp only [cornerCoordAt, cornerCoord, holoMap, cornerMap, cornerExp, map_add,
    equivRealProdCLM_symm_apply, ofReal_zero, ofReal_neg, zero_mul, sub_zero, zero_sub, neg_mul,
    ← sub_eq_add_neg]

/-- The inverse of the coordinate at a puncture is that at the origin, moved. -/
theorem holoMap_cornerInv_eq (c : ℝ) (w : ℝ × ℝ) :
    holoMap (cornerInv c) w = holoMap (cornerInv 0) w + (0, c) := by
  simp only [holoMap, cornerInv, ofReal_zero, zero_mul, zero_add]
  rw [add_comm ((c : ℂ) * I), map_add]
  congr 1
  simp [equivRealProdCLM_apply]

/-- A point of the rectangle is a point of the triangle at each puncture. -/
theorem mem_triangleStrip_of_rectangleStrip (hp : p ∈ rectangleStrip h) :
    p ∈ triangleStrip ∧ p + (0, -h) ∈ triangleStrip := by
  refine ⟨⟨hp.1, fun e => hp.2 (Or.inl e)⟩, ⟨⟨by simpa using hp.1.1, trivial⟩, fun e => hp.2 ?_⟩⟩
  right
  rw [mem_singleton_iff] at e ⊢
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] at e ⊢
  exact ⟨by linarith [e.1], by linarith [e.2]⟩

/-- The membership in the rectangle. -/
theorem mem_rectangleStrip {s t : ℝ} :
    ((s, t) : ℝ × ℝ) ∈ rectangleStrip h ↔ s ∈ Icc (0 : ℝ) 1 ∧ (s = 0 → t ≠ 0 ∧ t ≠ h) := by
  simp only [rectangleStrip, strip, Set.mem_sdiff, mem_prod, mem_univ, and_true, mem_insert_iff,
    mem_singleton_iff, not_or, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
  tauto

/-- The coordinates at the punctures are smooth on the rectangle. -/
theorem contDiffOn_cornerCoord_rectangle :
    ContDiffOn ℝ ∞ cornerCoord (rectangleStrip h) ∧
      ContDiffOn ℝ ∞ (cornerCoordAt h) (rectangleStrip h) :=
  ⟨contDiffOn_cornerCoord.mono fun _ hp => (mem_triangleStrip_of_rectangleStrip hp).1,
    contDiffOn_cornerCoord.comp (contDiff_id.add contDiff_const).contDiffOn
      fun _ hp => (mem_triangleStrip_of_rectangleStrip hp).2⟩

/-- The abscissas at the punctures lie in `[0, 1]`. -/
theorem cornerCoord_fst_mem_rectangle (hp : p ∈ rectangleStrip h) :
    (cornerCoord p).1 ∈ Icc (0 : ℝ) 1 ∧ (cornerCoordAt h p).1 ∈ Icc (0 : ℝ) 1 :=
  ⟨cornerCoord_fst_mem (mem_triangleStrip_of_rectangleStrip hp).1,
    cornerCoord_fst_mem (mem_triangleStrip_of_rectangleStrip hp).2⟩

/-- Further out is also further out than less. -/
theorem RectangleEndEquiv.mono {T T' : ℝ} (hT : T' ≤ T) {p p' : ℝ × ℝ}
    (he : RectangleEndEquiv h T p p') : RectangleEndEquiv h T' p p' := by
  rcases he with he | ⟨h1, h2, h3⟩
  exacts [Or.inl (he.mono hT), Or.inr ⟨by linarith, by linarith, h3⟩]

/-- Deep at a puncture means close to it; below the depth the ends do not meet. -/
theorem exists_end_separation (hh : 0 < h) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀, h + 1 ≤ R₀ ∧ ∀ p ∈ rectangleStrip h,
      ((cornerCoord p).2 ≤ -R₀ → ‖p‖ < ε ∧ |p.2| < h / 4 ∧ |p.1| < 1 / 4 ∧ |p.2| < 1 / 4) ∧
      ((cornerCoordAt h p).2 ≤ -R₀ →
        ‖p + (0, -h)‖ < ε ∧ |p.2 - h| < h / 4 ∧ |p.1| < 1 / 4 ∧ |p.2 - h| < 1 / 4) := by
  obtain ⟨R₁, -, hs⟩ := exists_corner_small (ε := min ε (min (h / 4) (1 / 4)))
    (lt_min hε (lt_min (by linarith) (by norm_num)))
  have hkey : ∀ p ∈ triangleStrip, (cornerCoord p).2 ≤ -(max (h + 1) (R₁ + 1)) →
      ‖p‖ < ε ∧ |p.2| < h / 4 ∧ |p.1| < 1 / 4 ∧ |p.2| < 1 / 4 := fun p hp hle => by
    have h1 := hs p hp (by linarith [le_max_right (h + 1) (R₁ + 1)])
    simp only [lt_min_iff] at h1
    have h2 : |p.1| ≤ ‖p‖ := norm_fst_le p
    have h3 : |p.2| ≤ ‖p‖ := norm_snd_le p
    exact ⟨h1.1, by linarith, by linarith, by linarith⟩
  refine ⟨max (h + 1) (R₁ + 1), le_max_left _ _, fun p hp => ?_⟩
  obtain ⟨h0, h1⟩ := mem_triangleStrip_of_rectangleStrip hp
  refine ⟨hkey p h0, fun hle => ?_⟩
  simpa [sub_eq_add_neg] using hkey _ h1 hle

/-- Close to a puncture means deep at it. -/
theorem exists_deep_at (R : ℝ) :
    ∃ δ > 0, ∀ p ∈ rectangleStrip h, (‖p‖ < δ → (cornerCoord p).2 < -R) ∧
      (‖p + (0, -h)‖ < δ → (cornerCoordAt h p).2 < -R) := by
  obtain ⟨δ, hδ, hdeep⟩ := exists_corner_deep R
  refine ⟨δ, hδ, fun p hp => ?_⟩
  obtain ⟨h0, h1⟩ := mem_triangleStrip_of_rectangleStrip hp
  exact ⟨hdeep p h0, hdeep _ h1⟩

/-- Far below zero a point in the coordinate at either puncture is a point of the rectangle,
smooth in its coordinate. -/
theorem exists_cornerInv_rectangle (hh : 0 < h) :
    ∃ R₀, h + 1 ≤ R₀ ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≤ -R₀,
      (holoMap (cornerInv 0) (s, t) ∈ rectangleStrip h ∧
        cornerCoord (holoMap (cornerInv 0) (s, t)) = (s, t) ∧
        ContDiffAt ℝ ∞ (holoMap (cornerInv 0)) (s, t)) ∧
      (holoMap (cornerInv h) (s, t) ∈ rectangleStrip h ∧
        cornerCoordAt h (holoMap (cornerInv h) (s, t)) = (s, t) ∧
        ContDiffAt ℝ ∞ (holoMap (cornerInv h)) (s, t)) := by
  obtain ⟨R₁, -, hs⟩ := exists_corner_small (ε := h / 2) (by linarith)
  refine ⟨max (h + 1) (R₁ + 1), le_max_left _ _, fun s hs' t ht => ?_⟩
  have ht0 : t < 0 := by linarith [le_max_left (h + 1) (R₁ + 1)]
  obtain ⟨hm, he, hd⟩ := cornerInv_point (w := (s, t)) hs' ht0
  set P := holoMap (cornerInv 0) (s, t) with hP
  have hsmall : |P.2| < h / 2 := (norm_snd_le P).trans_lt (hs P hm (by
    rw [he]; simp only; linarith [le_max_right (h + 1) (R₁ + 1)]))
  rw [abs_lt] at hsmall
  refine ⟨⟨⟨hm.1, fun e => ?_⟩, he, hd⟩, ?_⟩
  · rcases e with e | e
    · exact hm.2 e
    · rw [mem_singleton_iff] at e
      rw [e] at hsmall
      linarith [hsmall.2]
  rw [holoMap_cornerInv_eq]
  refine ⟨⟨⟨by simpa using hm.1.1, trivial⟩, fun e => ?_⟩, ?_, ?_⟩
  · simp only [← hP, mem_insert_iff, mem_singleton_iff, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
      Prod.fst_zero, Prod.snd_zero] at e
    rcases e with e | e
    · linarith [hsmall.1, e.2]
    · exact hm.2 (Prod.ext (by simp only [Prod.fst_zero]; linarith [e.1])
        (by simp only [Prod.snd_zero]; linarith [e.2]))
  · rw [cornerCoordAt, show P + (0, h) + (0, -h) = P by ext <;> simp]
    exact he
  · rw [show holoMap (cornerInv h) = fun w => holoMap (cornerInv 0) w + (0, h) from
      funext (holoMap_cornerInv_eq h)]
    exact hd.add contDiffAt_const

end FloerAnalysis
