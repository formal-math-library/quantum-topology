/-
Tests for the gluing of coloured open-closed cobordisms along an interval.
-/
import Canon.Geometry.Manifold.Bordism.OpenClosed.IntervalGluing
import Canon.Geometry.Manifold.Bordism.OpenClosed.Widening.ExampleStackedStrips
import Canon.Geometry.Manifold.Bordism.OpenClosed.Widening.FurtherChecks
import Canon.Lemmas.Bordism.SquareIntervalChart

/-!
# Tests for `OpenClosedCobordism.IsGluingAlongInterval`

The example is the unit square `[0, 1]²` cut along the line `t = 1/2`: the black boundary of the
square consists of the lower and the upper edge, the left edge has the colour `a` and the right
edge the colour `b`. The lower half is a copy `M` of the square, included by
`(s, t) ↦ (s, t / 2)`, the upper half a copy `N`, included by `(s, t) ↦ (s, t / 2 + 1/2)`; the
upper edge of `M` is glued to the lower edge of `N`, both parametrised from left to right. On the
upper edge of `M` the outward vector points up, so the boundary orientation runs from right to
left, and the parametrisation from left to right preserves the orientation from the reversed
interval; on the lower edge of `N` it preserves the orientation from the interval itself.

* The stacked squares are a gluing along the interval.
* The same picture with the names of the two squares exchanged is not: there the square that
  plays the part of `M` is glued along its lower edge, whose boundary orientation runs from left
  to right.
* The colours of the two squares agree when they can be glued along these edges.
* The glued interval leaves the black boundary.
* The image of a chart of the black boundary is a connected component of the black boundary.
-/

namespace OpenClosedCobordism

namespace IntervalGluingSanity

open Set Topology Manifold Module SquareTwoBordism ColouredUnitSquare OpenClosedStrip
open scoped ContDiff

universe u v

/-! ### The stacked squares -/

/-- The squeeze onto the lower half is the map `lowerHalf` of the model. -/
theorem squeeze_zero_eq : squeeze 0 = lowerHalf := by
  funext p
  refine ext_coord rfl ?_
  rw [tc_squeeze le_rfl (by norm_num)]
  show (tc p : ℝ) / 2 + 0 = (tc p : ℝ) / 2
  ring

/-- The squeeze onto the upper half is the map `upperHalf` of the model. -/
theorem squeeze_half_eq : squeeze (1 / 2) = upperHalf := by
  funext p
  refine ext_coord rfl ?_
  rw [tc_squeeze (by norm_num) le_rfl]
  show (tc p : ℝ) / 2 + 1 / 2 = (1 + (tc p : ℝ)) / 2
  ring

/-- Example. The unit square is the gluing of two copies of itself along an interval: the lower
half `M`, glued along its upper edge, and the upper half `N`, glued along its lower edge, both
edges parametrised from left to right. -/
theorem isGluingAlongInterval_stacked {S : Type} (a b : S) :
    (square a b).IsGluingAlongInterval (square a b) (square a b) (intervalChart 1)
      (intervalChart 0) (squeeze 0) (squeeze (1 / 2)) := by
  rw [squeeze_zero_eq, squeeze_half_eq]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ :=
    StackedStripsGluing.stacked_gluing_clauses a b
  obtain ⟨t1, t2, -, t4⟩ := StackedStripsGluing.topChart_clauses a b
  obtain ⟨b1, b2, -, b4⟩ := StackedStripsGluing.bottomChart_clauses a b
  exact ⟨⟨t1, t2, t4, fun p =>
      ⟨(StackedStripsGluing.topChart_derivative_clauses a b p).1, fun hc =>
        (intervalChart_orientation_iff a b 1 (Or.inr rfl) p hc (by norm_num)).2
          (by simp [chartSign])⟩⟩,
    ⟨b1, b2, b4, fun p =>
      ⟨(StackedStripsGluing.bottomChart_derivative_clauses a b p).1, fun hc =>
        (intervalChart_orientation_iff a b 0 (Or.inl rfl) p hc (by norm_num)).2
          (by simp [chartSign])⟩⟩,
    fun p hM hN => SlidSquareEquivalence.colouring_eq_of_sc a b ⟨intervalChart 0 p, hN⟩
      ⟨intervalChart 1 p, hM⟩ rfl,
    h1, h2, h3, h7, h4, h5, h6, h8, fun p => congrFun h11 p, h9, h10, h12, h13, h14, h15⟩

/-- Non-example. The same picture with the names of the two squares exchanged is not a gluing
along the interval: the upper half would be glued along its lower edge, parametrised from left
to right, and on that edge the outward vector points down, so that this parametrisation
preserves the orientation from the interval and not from the reversed interval. -/
theorem not_isGluingAlongInterval_exchanged {S : Type} (a b : S) :
    ¬ (square a b).IsGluingAlongInterval (square a b) (square a b) (intervalChart 0)
      (intervalChart 1) (squeeze (1 / 2)) (squeeze 0) := by
  rintro ⟨hf, -⟩
  obtain ⟨p, hp⟩ := exists_cornerIndex_intervalChart_eq_one 0 (Or.inl rfl)
  have h1 := (intervalChart_orientation_iff a b 0 (Or.inl rfl) p hp (ε := -1) (by norm_num)).1
    ((hf.2.2.2 p).2 hp)
  norm_num [chartSign] at h1

/-- Property. Two coloured squares that are glued along the upper edge of the first and the
lower edge of the second have the same colours: `a = a'` on the left edges and `b = b'` on the
right edges. -/
theorem colours_eq_of_isGluingAlongInterval {S : Type} {a b a' b' : S}
    {T : OpenClosedCobordism.{0} S} {j : (square a b).carrier → T.carrier}
    {j' : (square a' b').carrier → T.carrier}
    (h : (square a b).IsGluingAlongInterval (square a' b') T (intervalChart 1) (intervalChart 0)
      j j') : a = a' ∧ b = b' := by
  obtain ⟨-, -, hcol, -⟩ := h
  constructor
  · obtain ⟨p, hp⟩ := exists_intervalChart_eq 1 0
    have hs : sc (intervalChart 1 p) = sc (pt 0 1) := congrArg sc hp
    have hq : intervalChart 0 p = pt 0 0 := ext_coord (congrArg Subtype.val hs) rfl
    have hM : intervalChart 1 p ∈ (square a b).faces.face 1 := Or.inl (congrArg sc hp)
    have hN : intervalChart 0 p ∈ (square a' b').faces.face 1 := Or.inl (congrArg sc hq)
    have h1 := hcol p hM hN
    rw [show (⟨intervalChart 1 p, hM⟩ : (square a b).faces.face 1) = leftPt 1 from
        Subtype.ext hp,
      show (⟨intervalChart 0 p, hN⟩ : (square a' b').faces.face 1) = leftPt 0 from
        Subtype.ext hq, colouring_left, colouring_left] at h1
    exact h1
  · obtain ⟨p, hp⟩ := exists_intervalChart_eq 1 1
    have hs : sc (intervalChart 1 p) = sc (pt 1 1) := congrArg sc hp
    have hq : intervalChart 0 p = pt 1 0 := ext_coord (congrArg Subtype.val hs) rfl
    have hM : intervalChart 1 p ∈ (square a b).faces.face 1 := Or.inr (congrArg sc hp)
    have hN : intervalChart 0 p ∈ (square a' b').faces.face 1 := Or.inr (congrArg sc hq)
    have h1 := hcol p hM hN
    rw [show (⟨intervalChart 1 p, hM⟩ : (square a b).faces.face 1) = rightPt 1 from
        Subtype.ext hp,
      show (⟨intervalChart 0 p, hN⟩ : (square a' b').faces.face 1) = rightPt 0 from
        Subtype.ext hq, colouring_right, colouring_right] at h1
    exact h1

/-- Non-example. The square coloured `true` on the left and `false` on the right cannot be
glued in this way to the square with the two colours exchanged, whatever the glued cobordism
and the inclusions are. -/
theorem not_isGluingAlongInterval_of_colours (T : OpenClosedCobordism.{0} Bool)
    (j : (square true false).carrier → T.carrier)
    (j' : (square false true).carrier → T.carrier) :
    ¬ (square true false).IsGluingAlongInterval (square false true) T (intervalChart 1)
      (intervalChart 0) j j' := fun h =>
  Bool.noConfusion (colours_eq_of_isGluingAlongInterval h).1

/-! ### General properties -/

section General

variable {S : Type v} {M N T : OpenClosedCobordism.{u} S}
  {f : stdOneManifold 0 ![1] → M.carrier} {g : stdOneManifold 0 ![1] → N.carrier}
  {j : M.carrier → T.carrier} {j' : N.carrier → T.carrier}

/-- Property. The glued interval is no longer part of the black boundary. -/
theorem seam_notMem_face_zero (h : M.IsGluingAlongInterval N T f g j j')
    (p : stdOneManifold 0 ![1]) : j (f p) ∉ T.faces.face 0 := by
  obtain ⟨-, -, -, -, hj, -, -, -, hj', -, -, hseam, -, -, hf0, -⟩ := h
  rw [hf0]
  rintro (⟨x, ⟨-, hxf⟩, hx⟩ | ⟨y, ⟨-, hyg⟩, hy⟩)
  · exact hxf ⟨p, (hj.injective hx).symm⟩
  · exact hyg ⟨p, (hj'.injective (hy.trans (hseam p))).symm⟩

/-- Property. The points of the black boundary of `M` outside the glued interval stay in the
black boundary. -/
theorem mem_face_zero_of_notMem_range (h : M.IsGluingAlongInterval N T f g j j')
    {x : M.carrier} (hx : x ∈ M.faces.face 0) (hxf : x ∉ range f) : j x ∈ T.faces.face 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hf0, -⟩ := h
  rw [hf0]
  exact Or.inl ⟨x, ⟨hx, hxf⟩, rfl⟩

/-- Property. A chart of the black boundary is injective. -/
theorem injective_of_isBlackIntervalChart {C : OpenClosedCobordism.{u} S}
    {τ : EuclideanSpace ℝ (Fin 2)} {φ : stdOneManifold 0 ![1] → C.carrier}
    (h : C.IsBlackIntervalChart τ φ) : Function.Injective φ := by
  obtain ⟨ψ, -, hψ⟩ := h.2.2.1
  intro p q hpq
  exact Subtype.ext ((hψ p).symm.trans ((congrArg ψ hpq).trans (hψ q)))

/-- Property. A chart of the black boundary is continuous. -/
theorem continuous_of_isBlackIntervalChart {C : OpenClosedCobordism.{u} S}
    {τ : EuclideanSpace ℝ (Fin 2)} {φ : stdOneManifold 0 ![1] → C.carrier}
    (h : C.IsBlackIntervalChart τ φ) : Continuous φ := by
  rw [continuous_iff_continuousAt]
  intro p
  have h1 := ((h.2.2.2 p).1.continuousWithinAt)
  rw [continuousWithinAt_iff_continuousAt_domRestrict _ p.2] at h1
  have h2 : (stdOneManifold 0 ![1]).domRestrict
      (Function.extend Subtype.val φ fun _ => φ p) = φ :=
    funext fun q => Subtype.val_injective.extend_apply φ (fun _ => φ p) q
  rwa [h2] at h1

/-- Property. The image of a chart of the black boundary is a connected component of the
black boundary: the component of each of its points. -/
theorem image_connectedComponent_of_isBlackIntervalChart {C : OpenClosedCobordism.{u} S}
    {τ : EuclideanSpace ℝ (Fin 2)} {φ : stdOneManifold 0 ![1] → C.carrier}
    (h : C.IsBlackIntervalChart τ φ) (p : stdOneManifold 0 ![1]) :
    Subtype.val '' connectedComponent (⟨φ p, h.1 ⟨p, rfl⟩⟩ : C.faces.face 0) = range φ := by
  have hconv : Convex ℝ (stdOneManifold 0 ![1]) :=
    convex_iff_segment_subset.2 fun x hx y hy =>
      StackedStripsGluing.segment_subset_interval x y hx hy
  have : PreconnectedSpace (stdOneManifold 0 ![1]) :=
    Subtype.preconnectedSpace hconv.isPreconnected
  have hc : Continuous fun q : stdOneManifold 0 ![1] =>
      (⟨φ q, h.1 ⟨q, rfl⟩⟩ : C.faces.face 0) :=
    (continuous_of_isBlackIntervalChart h).subtype_mk _
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact h.2.1.connectedComponent_subset (show (⟨φ p, _⟩ : C.faces.face 0) ∈
      ((↑) : C.faces.face 0 → C.carrier) ⁻¹' range φ from ⟨p, rfl⟩) hx
  · rintro _ ⟨q, rfl⟩
    exact ⟨⟨φ q, h.1 ⟨q, rfl⟩⟩,
      (isPreconnected_range hc).subset_connectedComponent ⟨p, rfl⟩ ⟨q, rfl⟩, rfl⟩

/-- A chart in the sense of this file, along the tangent vector `τ₀`, is a boundary chart of
the black boundary in the sense of the cobordism category, for the constant field `τ₀`. -/
theorem isBlackIntervalChart_iff_isBoundaryChart (C : OpenClosedCobordism.{u} S)
    (τ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (τ₀ : EuclideanSpace ℝ (Fin 2))
    (hτ : ∀ q, τ q = τ₀) (φ : stdOneManifold 0 ![1] → C.carrier) :
    C.IsBlackIntervalChart τ₀ φ ↔ C.IsBoundaryChart (stdOneManifold 0 ![1]) τ φ (range φ) := by
  unfold IsBlackIntervalChart IsBoundaryChart
  simp only [hτ]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, trivial, h3, fun p => ⟨(h4 p).1, fun hc b hb ho => (h4 p).2 hc b ho hb⟩⟩
  · rintro ⟨h1, h2, -, h3, h4⟩
    exact ⟨h1, h2, h3, fun p => ⟨(h4 p).1, fun hc b ho hb => (h4 p).2 hc b hb ho⟩⟩

end General

end IntervalGluingSanity

end OpenClosedCobordism
