import Canon.Bridge.Proofs.MullerSkein.BoxPoints
import Canon.Lemmas.Skein.MullerExchange.Pinch

/-!
# The pictures of two ends in a box as pinched pictures at the boundary

The crossed picture of an exchange box and the straight picture with the end of slope `-1` above
are those of two ends at the boundary (`Skein.crossStrands`, `Skein.endStrands`), pinched so that
the two ends come to lie over the marked point.

## Main results

* `Canon.MarkedSurface.ExchangeBox.eq_of_pinch_eq`: the pinch into a box is injective off the
  boundary line;
* `Canon.MarkedSurface.ExchangeBox.pinch_crossStrands`,
  `Canon.MarkedSurface.ExchangeBox.pinch_endStrands`: the ribbons of the two pictures in the box
  as pinched pictures.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.MarkedSurface.ExchangeBox

open _root_.Skein.MullerExchange (pinch blowDown boxHeight blowDown_val_zero blowDown_val_one)
open _root_.Skein.HalfPlaneBand (pt pt_val_zero pt_val_one)

variable {S : MarkedSurface} {L : Link S} {h : Fin L.numCurves → ℝ → ℝ} {a b : L.ends}
  (B : ExchangeBox L h a b) {r : ℝ}

/-- The chart of a box is an oriented half-disc chart. -/
lemma isOrientedHalfDisc :
    _root_.Skein.IsOrientedHalfDisc (_root_.Manifold.Orientation.ofOther S.orientation) B.chart :=
  ⟨B.contMDiff_chart, B.preserves_chart, B.injective_chart.injOn, B.mem_boundary_iff⟩

/-- The pinch into a box is continuous. -/
lemma continuous_pinch : Continuous (pinch B.chart 1 0 r) := by
  have h : Continuous fun z : EuclideanHalfSpace 2 => z.1 := continuous_subtype_val
  exact (B.contMDiff_chart.continuous.comp
    (((𝓡∂ 2).continuous_symm.comp (by fun_prop) : Continuous (blowDown 1)).comp
      continuous_fst)).prodMk (by unfold boxHeight; fun_prop)

/-- Points with one pinched image in a box have one first coordinate. -/
lemma val_zero_of_pinch_eq {p q : EuclideanHalfSpace 2 × ℝ}
    (e : pinch B.chart 1 0 r p = pinch B.chart 1 0 r q) : p.1.1 0 = q.1.1 0 := by
  have h := congrArg (fun z : EuclideanHalfSpace 2 => z.1 0) (B.injective_chart (Prod.mk.inj e).1)
  simpa [blowDown_val_zero] using h

/-- Off the boundary line the pinch into a box is injective. -/
lemma eq_of_pinch_eq (hr : 0 < r) {p q : EuclideanHalfSpace 2 × ℝ} (hq : 0 < q.1.1 0)
    (e : pinch B.chart 1 0 r p = pinch B.chart 1 0 r q) : p = q := by
  have h0 := B.val_zero_of_pinch_eq e
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  have h1 := congrArg (fun z : EuclideanHalfSpace 2 => z.1 1) (B.injective_chart e1)
  simp only [blowDown_val_one, one_mul, h0] at h1
  simp only [boxHeight, zero_add] at e2
  exact Prod.ext (_root_.Skein.halfPlane_ext h0 (mul_left_cancel₀ hq.ne' h1))
    (mul_left_cancel₀ (by positivity : (4 : ℝ) * r ≠ 0) e2)

/-- The box map at a point of a graph `y = x G x` is the pinch at the point of `y = G x`. -/
lemma boxMap_pt {x : ℝ} (hx : 0 ≤ x) (y z : ℝ) :
    B.boxMap r (pt x (x * y), z) = pinch B.chart 1 0 r (pt x y, z) := by
  simp [boxMap, pinch, blowDown, boxHeight, pt_val_zero, pt_val_one, max_eq_left hx]

/-- A pinched point is in the box at its sheared place. -/
lemma pinch_eq_boxMap (p : EuclideanHalfSpace 2 × ℝ) :
    pinch B.chart 1 0 r p = B.boxMap r (pt (p.1.1 0) (p.1.1 0 * p.1.1 1), p.2) := by
  simp [boxMap, pinch, blowDown, boxHeight]

/-- The ribbons over graphs `y = G x`, pinched into a box, are those of the graphs `y = x G x`. -/
lemma pinch_graphs (P : BoxPicture) {S₀ : Set (EuclideanHalfSpace 2 × ℝ)}
    (h : ∀ p, p ∈ S₀ ↔ ∃ k, p.1.1 1 = P.slope k (p.1.1 0) ∧
      |p.2 - P.height k (p.1.1 0)| ≤ 1 / 4) :
    pinch B.chart 1 0 r '' (S₀ ∩ {p | p.1.1 0 ≤ 3}) = B.boxMap r '' P.ribbons := by
  ext y
  constructor
  · rintro ⟨p, ⟨hp, hp3⟩, rfl⟩
    obtain ⟨k, e, hh⟩ := (h p).1 hp
    refine ⟨_, ?_, (B.pinch_eq_boxMap p).symm⟩
    have h0 : (pt (p.1.1 0) (p.1.1 0 * p.1.1 1)).1 0 = p.1.1 0 := by
      rw [pt_val_zero, max_eq_left p.1.2]
    exact ⟨by rw [h0]; exact hp3, k, by rw [h0, pt_val_one, e], by rwa [h0]⟩
  · rintro ⟨q, ⟨h3, k, e, hh⟩, rfl⟩
    have hq : q = (pt (q.1.1 0) (q.1.1 0 * P.slope k (q.1.1 0)), q.2) :=
      Prod.ext (_root_.Skein.halfPlane_ext (by rw [pt_val_zero, max_eq_left q.1.2])
        (by rw [pt_val_one, e])) rfl
    refine ⟨(pt (q.1.1 0) (P.slope k (q.1.1 0)), q.2), ⟨(h _).2 ⟨k, ?_, ?_⟩, ?_⟩, ?_⟩
    · rw [pt_val_one, pt_val_zero, max_eq_left q.1.2]
    · rwa [pt_val_zero, max_eq_left q.1.2]
    · show (pt (q.1.1 0) _).1 0 ≤ 3
      rwa [pt_val_zero, max_eq_left q.1.2]
    · rw [← B.boxMap_pt q.1.2, ← hq]

/-- The crossed strands, pinched into a box, are the ribbons of the crossed picture. -/
theorem pinch_crossStrands :
    pinch B.chart 1 0 r '' (_root_.Skein.crossStrands ∩ {p | p.1.1 0 ≤ 3}) =
      B.boxMap r '' crossPicture.ribbons :=
  B.pinch_graphs crossPicture fun p => by
    simp [crossPicture, _root_.Skein.crossStrands, Bool.exists_bool, or_comm]

/-- The standard strands, pinched into a box, are the ribbons of the picture with the end of
slope `-1` above. -/
theorem pinch_endStrands :
    pinch B.chart 1 0 r '' (_root_.Skein.endStrands ∩ {p | p.1.1 0 ≤ 3}) =
      B.boxMap r '' posPicture.ribbons :=
  B.pinch_graphs posPicture fun p => by
    simp [posPicture, straightPicture, endProfile, _root_.Skein.endStrands, Bool.exists_bool]

end Canon.MarkedSurface.ExchangeBox

end
