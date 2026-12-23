import Canon.Lemmas.Bordism.ColouredUnitSquare
import Canon.Lemmas.Bordism.StripEdges

/-!
# The identity strip of one open string

The coloured unit square, with its bottom edge as source and its top edge as target, represents
a morphism of open-closed cobordisms from one open string to one open string.

* `OpenClosedStrip.stringObject`: the object of one interval with colours `γ₊ = r`, `γ₋ = l`.
* `OpenClosedStrip.strip`: the representative on the square coloured `l` on its left edge and
  `r` on its right edge.
-/

open Set Topology Manifold SquareTwoBordism ColouredUnitSquare
open scoped ContDiff

noncomputable section

namespace OpenClosedStrip

variable {S : Type}

/-- The object `(1)` of one open string whose end points carry the colours `γ₊ = r` and
`γ₋ = l`. -/
def stringObject (l r : S) : OpenClosedObject S where
  length := 1
  seq := ![1]
  colourPlus j := if (![1] : Fin 1 → Fin 2) j = 1 then some r else none
  colourMinus j := if (![1] : Fin 1 → Fin 2) j = 1 then some l else none
  isSome_colourPlus j := by simp
  isSome_colourMinus j := by simp

/-- Over one colour the object of one open string is `ofSeq ![1]`. -/
theorem stringObject_unit : stringObject () () = OpenClosedObject.ofSeq ![1] := rfl

/-- The standard interval `[a + 3/4, a + 5/4] × {0}`. -/
theorem mem_stdOneManifold_interval (a : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ stdOneManifold a ![1] ↔ p 1 = 0 ∧ (a : ℝ) + 3 / 4 ≤ p 0 ∧ p 0 ≤ a + 5 / 4 := by
  simp only [stdOneManifold, mem_iUnion, Fin.exists_fin_one]
  simp
  intro _
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The black boundary of a morphism from one open string to one open string: the two standard
intervals `[3/4, 5/4] × {0}` and `[7/4, 9/4] × {0}`. -/
theorem mem_blackBoundary_iff (l r : S) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ (stringObject l r).blackBoundary (stringObject l r) ↔
      p 1 = 0 ∧ (3 / 4 ≤ p 0 ∧ p 0 ≤ 5 / 4 ∨ 7 / 4 ≤ p 0 ∧ p 0 ≤ 9 / 4) := by
  show p ∈ stdOneManifold 0 ![1] ∪ stdOneManifold 1 ![1] ↔ _
  rw [mem_union, mem_stdOneManifold_interval, mem_stdOneManifold_interval]
  norm_num
  constructor
  · rintro (⟨h, h1, h2⟩ | ⟨h, h1, h2⟩)
    · exact ⟨h, Or.inl ⟨h1, h2⟩⟩
    · exact ⟨h, Or.inr ⟨by linarith, by linarith⟩⟩
  · rintro ⟨h, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact Or.inl ⟨h, h1, h2⟩
    · exact Or.inr ⟨h, by linarith, by linarith⟩

/-- The standard tangent vector of a standard interval is `(1, 0)`. -/
theorem stdTangent_interval (a : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    stdTangent a ![1] p = !₂[1, 0] := by
  simp [stdTangent]

/-- On the source interval the black tangent is `-(1, 0)`. -/
theorem blackTangent_source (l r : S) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ stdOneManifold 0 ![1]) :
    (stringObject l r).blackTangent (stringObject l r) p = -!₂[1, 0] := by
  unfold OpenClosedObject.blackTangent
  rw [if_pos (show p ∈ stdOneManifold 0 (stringObject l r).seq from hp)]
  exact congrArg Neg.neg (stdTangent_interval 0 p)

/-- On the target interval the black tangent is `(1, 0)`. -/
theorem blackTangent_target (l r : S) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∉ stdOneManifold 0 ![1]) :
    (stringObject l r).blackTangent (stringObject l r) p = !₂[1, 0] := by
  unfold OpenClosedObject.blackTangent
  rw [if_neg (show p ∉ stdOneManifold 0 (stringObject l r).seq from hp)]
  exact stdTangent_interval 1 p

/-- The chart of the strip on the source interval: `(q₀, 0) ↦ (2 (q₀ - 3/4), 0)`. -/
theorem stripMap_source {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ stdOneManifold 0 ![1]) :
    (sc (stripMap q) : ℝ) = 2 * (q 0 - 3 / 4) ∧ tc (stripMap q) = 0 := by
  rw [mem_stdOneManifold_interval] at hq
  norm_num at hq
  exact stripMap_left hq.2

/-- The chart of the strip on the target interval: `(q₀, 0) ↦ (2 (q₀ - 7/4), 1)`. -/
theorem stripMap_target {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ stdOneManifold 1 ![1]) :
    (sc (stripMap q) : ℝ) = 2 * (q 0 - 7 / 4) ∧ tc (stripMap q) = 1 := by
  rw [mem_stdOneManifold_interval] at hq
  norm_num at hq
  exact stripMap_right hq.2

/-- The chart of the strip maps the black boundary onto the bottom and top edges. -/
theorem range_stripMap (l r : S) :
    range (fun p : (stringObject l r).blackBoundary (stringObject l r) => stripMap p.1) =
      face0 :=
  range_stripMap_twoSegments (mem_blackBoundary_iff l r)

/-- The inverse chart undoes the chart of the strip. -/
theorem stripInverse_stripMap (l r : S)
    (p : (stringObject l r).blackBoundary (stringObject l r)) :
    stripInverse (stripMap p.1) = p :=
  stripInverse_stripMap_of_mem ((mem_blackBoundary_iff l r _).1 p.2)

/-- The chart of the strip is smooth within the black boundary, and at the points that are no
corners it carries the black tangent to a vector that, after an outward vector, is a positive basis for
the reversed orientation of the square. -/
theorem stripMap_clauses (l r : S) (p : (stringObject l r).blackBoundary (stringObject l r)) :
    ContMDiffWithinAt (𝓡 2) (modelWithCornersEuclideanQuadrant 2) ∞
        (Function.extend Subtype.val
          (fun q : (stringObject l r).blackBoundary (stringObject l r) => stripMap q.1)
          fun _ => stripMap p.1)
        ((stringObject l r).blackBoundary (stringObject l r)) p ∧
      (ChartedSpace.cornerIndex (m := 2) (stripMap p.1) = 1 →
        ∀ b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)),
          b 1 = mfderivWithin (𝓡 2) (modelWithCornersEuclideanQuadrant 2)
            (Function.extend Subtype.val
              (fun q : (stringObject l r).blackBoundary (stringObject l r) => stripMap q.1)
              fun _ => stripMap p.1)
            ((stringObject l r).blackBoundary (stringObject l r)) p
            ((stringObject l r).blackTangent (stringObject l r) p) →
          EuclideanQuadrant.IsOutward
            (extChartAt (modelWithCornersEuclideanQuadrant 2) (stripMap p.1) (stripMap p.1))
            (b 0) →
          b.orientation = ColouredUnitSquare.orientation.neg.toFun (stripMap p.1)) :=
  stripMap_spec (mem_blackBoundary_iff l r)
    (fun q hq h => blackTangent_source l r (p := q) (by
      have h' := (mem_blackBoundary_iff l r q).1 hq
      rw [mem_stdOneManifold_interval]
      rcases h'.2 with h2 | h2
      · exact ⟨h'.1, by norm_num; exact h2.1, by norm_num; exact h2.2⟩
      · linarith [h2.1]))
    (fun q _ h => blackTangent_target l r (p := q) (by
      rw [mem_stdOneManifold_interval]
      rintro ⟨-, -, h2⟩
      norm_num at h2
      linarith)) p

/-- A point of the left edge of the coloured square carries the colour `l`. -/
theorem colouring_of_sc_eq_zero (l r : S) (x : (square l r).faces.face 1) (h : sc x.1 = 0) :
    (square l r).colouring (.mk x) = l := by
  have hx : x = leftPt (tc x.1) := Subtype.ext (ext_coord (by rw [h]; rfl) rfl)
  rw [hx]
  exact colouring_left l r _

/-- A point of the right edge of the coloured square carries the colour `r`. -/
theorem colouring_of_sc_eq_one (l r : S) (x : (square l r).faces.face 1) (h : sc x.1 = 1) :
    (square l r).colouring (.mk x) = r := by
  have hx : x = rightPt (tc x.1) := Subtype.ext (ext_coord (by rw [h]; rfl) rfl)
  rw [hx]
  exact colouring_right l r _

/-- The chart of the strip is a boundary chart of the coloured square onto its black boundary,
the bottom and top edges. -/
theorem isBoundaryChart_stripMap (l r : S) :
    OpenClosedCobordism.IsBoundaryChart
      { square l r with orientation := ColouredUnitSquare.orientation.neg }
      ((stringObject l r).blackBoundary (stringObject l r))
      ((stringObject l r).blackTangent (stringObject l r)) (fun p => stripMap p.1)
      ((square l r).faces.face 0) := by
  refine ⟨Subset.rfl, ?_, range_stripMap l r, ⟨stripInverse,
    contMDiff_stripInverse.contMDiffOn, stripInverse_stripMap l r⟩, stripMap_clauses l r⟩
  rw [Subtype.coe_preimage_self]
  exact isClopen_univ

/-- The identity strip: the unit square, turned over, coloured `l` on its left edge and `r` on
its right edge, with its bottom edge as source and its top edge as target, as a representative of a
morphism from one open string to one open string. -/
def strip (l r : S) : OpenClosedObject.HomRep.{0} (stringObject l r) (stringObject l r) where
  cob := { square l r with orientation := ColouredUnitSquare.orientation.neg }
  chart p := stripMap p.1
  isBoundaryChart := isBoundaryChart_stripMap l r
  equips_source j hj := by
    have hj0 : ((j : ℕ) : ℝ) = 0 := by
      have h : (j : ℕ) < 1 := j.2
      simp [Nat.lt_one_iff.1 h]
    refine ⟨r, l, if_pos hj, if_pos hj,
      fun t => pt (unitInterval.symm t) 0, ⟨Or.inl ?_, Or.inr ?_, ?_, ?_⟩, fun t h => ?_⟩
    · exact Subtype.ext (by simp [sc, pt])
    · exact Subtype.ext (by simp [sc, pt])
    · exact colouring_of_sc_eq_zero l r _ (Subtype.ext (by simp [sc, pt]))
    · exact colouring_of_sc_eq_one l r _ (Subtype.ext (by simp [sc, pt]))
    · have ht0 := t.2.1
      have ht1 := t.2.2
      have hq : (!₂[((j : ℕ) : ℝ) + 5 / 4 - (t : ℝ) / 2, 0] : EuclideanSpace ℝ (Fin 2)) 0 =
          5 / 4 - (t : ℝ) / 2 := by simp [hj0]
      show pt (unitInterval.symm t) 0 = stripMap _
      rw [stripMap_of_lt (by rw [hq]; linarith)]
      refine ext_coord ?_ rfl
      rw [sc_edgeMap 0 (by rw [hq]; constructor <;> linarith), hq]
      show ((unitInterval.symm t : unitInterval) : ℝ) = _
      rw [unitInterval.coe_symm_eq]
      ring
  equips_target j hj := by
    have hj0 : ((j : ℕ) : ℝ) = 0 := by
      have h : (j : ℕ) < 1 := j.2
      simp [Nat.lt_one_iff.1 h]
    refine ⟨r, l, if_pos hj, if_pos hj,
      fun t => pt t 1, ⟨Or.inr rfl, Or.inl rfl, ?_, ?_⟩, fun t h => ?_⟩
    · exact colouring_of_sc_eq_one l r _ rfl
    · exact colouring_of_sc_eq_zero l r _ rfl
    · have ht0 := t.2.1
      have ht1 := t.2.2
      have hq : (!₂[(((stringObject l r).length : ℕ) : ℝ) + ((j : ℕ) : ℝ) + 3 / 4 +
          (t : ℝ) / 2, 0] : EuclideanSpace ℝ (Fin 2)) 0 = 7 / 4 + (t : ℝ) / 2 := by
        simp [stringObject, hj0]
        ring
      show pt t 1 = stripMap _
      rw [stripMap_of_not_lt (by rw [hq]; linarith)]
      refine ext_coord ?_ rfl
      rw [sc_edgeMap 1 (by rw [hq]; constructor <;> linarith), hq]
      show (t : ℝ) = _
      ring

/-- The chart of the strip, as a rule. -/
theorem strip_chart (l r : S) (p : (stringObject l r).blackBoundary (stringObject l r)) :
    (strip l r).chart p = stripMap p.1 := rfl

/-- The chart of the strip maps the black boundary onto the bottom and top edges. -/
theorem range_strip_chart (l r : S) : range (strip l r).chart = face0 := range_stripMap l r

/-- The points of the square off the chart of the strip are those strictly between the bottom
and top edges. -/
theorem notMem_range_strip_chart_iff (l r : S) (x : Sq) :
    x ∉ range (strip l r).chart ↔ 0 < (tc x : ℝ) ∧ (tc x : ℝ) < 1 := by
  rw [range_strip_chart, ← mid_iff]
  exact Iff.rfl

/-- The source interval of the strip is charted onto the bottom edge `{t = 0}`. -/
theorem exists_source_strip_chart_iff (l r : S) (x : Sq) :
    (∃ q : (stringObject l r).blackBoundary (stringObject l r),
      (q : EuclideanSpace ℝ (Fin 2)) ∈ stdOneManifold 0 (stringObject l r).seq ∧
        (strip l r).chart q = x) ↔ tc x = 0 := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact (stripMap_source hq).2
  · intro hx
    have hq : (!₂[3 / 4 + (sc x : ℝ) / 2, 0] : EuclideanSpace ℝ (Fin 2)) ∈
        stdOneManifold 0 ![1] := by
      rw [mem_stdOneManifold_interval]
      refine ⟨by simp, ?_, ?_⟩ <;> simp <;> linarith [(sc x).2.1, (sc x).2.2]
    refine ⟨⟨_, Or.inl hq⟩, hq, ext_coord ?_ ?_⟩
    · rw [strip_chart, (stripMap_source hq).1]
      simp
      ring
    · rw [strip_chart, (stripMap_source hq).2, hx]

/-- The target interval of the strip is charted onto the top edge `{t = 1}`. -/
theorem exists_target_strip_chart_iff (l r : S) (x : Sq) :
    (∃ q : (stringObject l r).blackBoundary (stringObject l r),
      (q : EuclideanSpace ℝ (Fin 2)) ∈
          stdOneManifold (stringObject l r).length (stringObject l r).seq ∧
        (strip l r).chart q = x) ↔ tc x = 1 := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact (stripMap_target hq).2
  · intro hx
    have hq : (!₂[7 / 4 + (sc x : ℝ) / 2, 0] : EuclideanSpace ℝ (Fin 2)) ∈
        stdOneManifold 1 ![1] := by
      rw [mem_stdOneManifold_interval]
      refine ⟨by simp, ?_, ?_⟩ <;> simp <;> linarith [(sc x).2.1, (sc x).2.2]
    refine ⟨⟨_, Or.inr hq⟩, hq, ext_coord ?_ ?_⟩
    · rw [strip_chart, (stripMap_target hq).1]
      simp
      ring
    · rw [strip_chart, (stripMap_target hq).2, hx]

/-- A smooth function of the height `t` is a smooth function on the square. -/
theorem contMDiff_comp_tc {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContMDiff (modelWithCornersEuclideanQuadrant 2) 𝓘(ℝ, ℝ) ∞ fun x : Sq => g (tc x) :=
  hg.contMDiff.comp contMDiff_tc

/-- The derivative of a chart of `[0, 1]`, read on real numbers, is its sign. -/
theorem hasDerivAt_chartCoord (u : unitInterval) (r : ℝ) :
    HasDerivAt (chartCoord u) ((chartSign u : ℝˣ) : ℝ) r := by
  by_cases h : (u : ℝ) < 1
  · have e : chartCoord u = fun r => r := funext fun r => if_pos h
    rw [e, chartSign, if_pos h]
    exact hasDerivAt_id' r
  · have e : chartCoord u = fun r => 1 - r := funext fun r => if_neg h
    rw [e, chartSign, if_neg h]
    simpa using (hasDerivAt_id' r).const_sub 1

/-- Near the image of `x` in its chart, within the quadrant, a function `g` of the height
reads `w ↦ g (chartCoord (t x) w₁)`. -/
theorem writtenInExtChartAt_comp_tc (g : ℝ → ℝ) (x : Sq) :
    writtenInExtChartAt (modelWithCornersEuclideanQuadrant 2) 𝓘(ℝ, ℝ) x
        (fun y : Sq => g (tc y))
      =ᶠ[𝓝[range (modelWithCornersEuclideanQuadrant 2)]
        (extChartAt (modelWithCornersEuclideanQuadrant 2) x x)]
      fun w => g (chartCoord (tc x) (w 1)) := by
  have hr : range (modelWithCornersEuclideanQuadrant 2) =
      {y : EuclideanSpace ℝ (Fin 2) | ∀ i, 0 ≤ y i} := by
    change range (Subtype.val : EuclideanQuadrant 2 → _) = _
    exact range_euclideanQuadrant 2
  have hopen : IsOpen {w : EuclideanSpace ℝ (Fin 2) | w 0 < 1 ∧ w 1 < 1} :=
    (isOpen_lt ((PiLp.continuous_apply 2 _ 0)) continuous_const).inter
      (isOpen_lt ((PiLp.continuous_apply 2 _ 1)) continuous_const)
  have hz : (chartAt (EuclideanQuadrant 2) x).extend (modelWithCornersEuclideanQuadrant 2) x ∈
      {w : EuclideanSpace ℝ (Fin 2) | w 0 < 1 ∧ w 1 < 1} := by
    rw [extend_chartAt_apply]
    exact ⟨chartCoord_self_lt_one _, chartCoord_self_lt_one _⟩
  filter_upwards [inter_mem_nhdsWithin (range (modelWithCornersEuclideanQuadrant 2))
    (hopen.mem_nhds hz), self_mem_nhdsWithin] with w hw hwr
  rw [hr] at hwr
  simp only [writtenInExtChartAt, extChartAt, Function.comp_apply]
  rw [extend_chartAt_symm_apply x w (hwr 0) (hwr 1) hw.2.1.le hw.2.2.le]
  rfl

/-- The derivative of a function `g` of the height, in the chart at `x`: the second coordinate
of a tangent vector times `g' (t x)`, up to the sign of the chart. -/
theorem mfderiv_comp_tc {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (x : Sq) {g' : ℝ}
    (hg' : HasDerivAt g g' (tc x)) :
    (mfderiv (modelWithCornersEuclideanQuadrant 2) 𝓘(ℝ, ℝ) (fun y : Sq => g (tc y)) x :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) =
      (g' * ((chartSign (tc x) : ℝˣ) : ℝ)) •
        (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := by
  have hmd : MDifferentiableAt (modelWithCornersEuclideanQuadrant 2) 𝓘(ℝ, ℝ)
      (fun y : Sq => g (tc y)) x := (contMDiff_comp_tc hg).mdifferentiableAt (by simp)
  rw [hmd.mfderiv]
  have hc := writtenInExtChartAt_comp_tc g x
  have hz : extChartAt (modelWithCornersEuclideanQuadrant 2) x x 1 =
      chartCoord (tc x) (tc x) := by
    show (chartAt (EuclideanQuadrant 2) x).extend (modelWithCornersEuclideanQuadrant 2) x 1 = _
    rw [extend_chartAt_apply]
    simp
  have hd : HasDerivAt (fun r => g (chartCoord (tc x) r))
      (g' * ((chartSign (tc x) : ℝˣ) : ℝ))
      (extChartAt (modelWithCornersEuclideanQuadrant 2) x x 1) := by
    rw [hz]
    have hg'' : HasDerivAt g g' (chartCoord (tc x) (chartCoord (tc x) (tc x))) := by
      rw [chartCoord_chartCoord_self]
      exact hg'
    exact HasDerivAt.comp _ hg'' (hasDerivAt_chartCoord (tc x) _)
  have hf : HasFDerivWithinAt (fun w : EuclideanSpace ℝ (Fin 2) => g (chartCoord (tc x) (w 1)))
      ((g' * ((chartSign (tc x) : ℝˣ) : ℝ)) •
        (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
      (range (modelWithCornersEuclideanQuadrant 2))
      (extChartAt (modelWithCornersEuclideanQuadrant 2) x x) := by
    have h1 := HasDerivAt.comp_hasFDerivAt (extChartAt (modelWithCornersEuclideanQuadrant 2) x x)
      hd (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    exact h1.hasFDerivWithinAt
  exact (hf.congr_of_eventuallyEq hc (hc.eq_of_nhdsWithin (mem_range_self _))).fderivWithin
    ((modelWithCornersEuclideanQuadrant 2).uniqueDiffOn _ (mem_range_self _))

/-- A function `g` of the height has `x` as a critical point exactly when `g' (t x) = 0`. -/
theorem mem_criticalSet_comp_tc_iff {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (x : Sq) {g' : ℝ}
    (hg' : HasDerivAt g g' (tc x)) :
    x ∈ criticalSet (modelWithCornersEuclideanQuadrant 2) 𝓘(ℝ, ℝ) (fun y : Sq => g (tc y)) ↔
      g' = 0 := by
  have hσ : ((chartSign (tc x) : ℝˣ) : ℝ) ≠ 0 := (chartSign (tc x)).ne_zero
  have hm := mfderiv_comp_tc hg x hg'
  have hfun : (fun v : EuclideanSpace ℝ (Fin 2) =>
      ((mfderiv (modelWithCornersEuclideanQuadrant 2) 𝓘(ℝ, ℝ) (fun y : Sq => g (tc y)) x :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) v : ℝ)) =
      fun v => g' * ((chartSign (tc x) : ℝˣ) : ℝ) * v 1 := by
    funext v
    rw [hm]
    rfl
  show ¬@Function.Surjective (EuclideanSpace ℝ (Fin 2)) ℝ (fun v : EuclideanSpace ℝ (Fin 2) =>
    ((mfderiv (modelWithCornersEuclideanQuadrant 2) 𝓘(ℝ, ℝ) (fun y : Sq => g (tc y)) x :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) v : ℝ)) ↔ _
  rw [hfun]
  constructor
  · intro h
    by_contra hne
    refine h fun s => ⟨!₂[0, s / (g' * ((chartSign (tc x) : ℝˣ) : ℝ))], ?_⟩
    simp
    field_simp
  · rintro rfl h
    obtain ⟨v, hv⟩ := h 1
    simp at hv

/-- The vertical path `τ ↦ (s x, t x + u τ)` through `x`, clamped to the square. -/
def verticalPath (x : Sq) (u τ : ℝ) : Sq := γs (sc x) ((tc x : ℝ) + u * τ)

/-- In the chart at `y`, the vertical path through `x` reads
`τ ↦ (s x, t x + u τ)` in the chart coordinates of `y`, where it is not clamped. -/
theorem extChartAt_verticalPath (y x : Sq) (u : ℝ) {τ : ℝ}
    (hτ : (tc x : ℝ) + u * τ ∈ Icc (0 : ℝ) 1) :
    extChartAt (modelWithCornersEuclideanQuadrant 2) y (verticalPath x u τ) =
      WithLp.toLp 2 ![chartCoord (sc y) (sc x), chartCoord (tc y) ((tc x : ℝ) + u * τ)] := by
  show (chartAt (EuclideanQuadrant 2) y).extend (modelWithCornersEuclideanQuadrant 2)
    (verticalPath x u τ) = _
  rw [extend_chartAt_apply]
  have h : ((tc (verticalPath x u τ) : unitInterval) : ℝ) = (tc x : ℝ) + u * τ := by
    show ((projIcc (0 : ℝ) 1 zero_le_one ((tc x : ℝ) + u * τ) : unitInterval) : ℝ) = _
    rw [projIcc_of_mem _ hτ]
  rw [h]
  rfl

/-- A derivative at `0` within `[0, ε]` of a path in the plane that is `τ ↦ τ • v + w` there
sends `1` to `v`. -/
theorem apply_one_eq_of_eq_affine {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    {f' : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)} {v w : EuclideanSpace ℝ (Fin 2)} {ε : ℝ}
    (hε : 0 < ε) (hf' : HasFDerivWithinAt f f' (Icc 0 ε) 0)
    (hf : ∀ τ ∈ Icc (0 : ℝ) ε, f τ = τ • v + w) : f' 1 = v := by
  have h0ε : (0 : ℝ) ∈ Icc (0 : ℝ) ε := left_mem_Icc.2 hε.le
  have hA : HasDerivWithinAt f v (Icc 0 ε) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const v).add_const w
    rw [one_smul] at h
    exact h.hasDerivWithinAt.congr hf (hf 0 h0ε)
  exact (uniqueDiffOn_Icc hε 0 h0ε).eq_deriv _ (hasFDerivWithinAt_iff_hasDerivWithinAt.1 hf') hA

/-- Strictly between the bottom and top edges of the square, every vertical vector `(0, u)`
lies in the inward tangent cone: the vertical path through the point stays in the square for a
short time. -/
theorem vertical_mem_inwardTangentCone (x : Sq) (h0 : 0 < (tc x : ℝ)) (h1 : (tc x : ℝ) < 1)
    (u : ℝ) :
    (!₂[0, u] : EuclideanSpace ℝ (Fin 2)) ∈
      inwardTangentCone (modelWithCornersEuclideanQuadrant 2) x := by
  obtain ⟨ε, hε, hεu⟩ : ∃ ε > (0 : ℝ), ∀ τ ∈ Icc (0 : ℝ) ε,
      (tc x : ℝ) + u * τ ∈ Icc (0 : ℝ) 1 := by
    have hm : 0 < min (tc x : ℝ) (1 - (tc x : ℝ)) := lt_min h0 (by linarith)
    refine ⟨min (tc x : ℝ) (1 - (tc x : ℝ)) / (|u| + 1), by positivity, fun τ hτ => ?_⟩
    have hτu : |u * τ| ≤ min (tc x : ℝ) (1 - (tc x : ℝ)) := by
      rw [abs_mul, abs_of_nonneg hτ.1]
      calc |u| * τ ≤ |u| * (min (tc x : ℝ) (1 - (tc x : ℝ)) / (|u| + 1)) :=
            mul_le_mul_of_nonneg_left hτ.2 (abs_nonneg u)
        _ = min (tc x : ℝ) (1 - (tc x : ℝ)) * (|u| / (|u| + 1)) := by ring
        _ ≤ min (tc x : ℝ) (1 - (tc x : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 (by linarith)) hm.le
        _ = min (tc x : ℝ) (1 - (tc x : ℝ)) := mul_one _
    have h2 := abs_le.1 hτu
    constructor
    · linarith [min_le_left (tc x : ℝ) (1 - (tc x : ℝ))]
    · linarith [min_le_right (tc x : ℝ) (1 - (tc x : ℝ))]
  have hγ0 : verticalPath x u 0 = x := by
    refine ext_coord rfl ?_
    show ((projIcc (0 : ℝ) 1 zero_le_one ((tc x : ℝ) + u * 0) : unitInterval) : ℝ) = _
    rw [mul_zero, add_zero, projIcc_of_mem _ (tc x).2]
  have hcont : Continuous (verticalPath x u) :=
    (continuous_γs (sc x)).comp (continuous_const.add (continuous_const.mul continuous_id))
  have hsmooth : ContMDiffOn 𝓘(ℝ, ℝ) (modelWithCornersEuclideanQuadrant 2) ∞
      (verticalPath x u) (Icc 0 ε) := by
    intro τ₀ _
    rw [contMDiffWithinAt_iff_target]
    refine ⟨hcont.continuousWithinAt, ?_⟩
    have hA : ContDiff ℝ ∞ fun τ : ℝ =>
        (WithLp.toLp 2 ![chartCoord (sc (verticalPath x u τ₀)) (sc x),
          chartCoord (tc (verticalPath x u τ₀)) ((tc x : ℝ) + u * τ)] :
          EuclideanSpace ℝ (Fin 2)) := by
      have hlin : ContDiff ℝ ∞ fun τ : ℝ => (tc x : ℝ) + u * τ :=
        contDiff_const.add (contDiff_const.mul contDiff_id)
      rw [contDiff_euclidean]
      intro i
      fin_cases i
      · exact contDiff_const
      · show ContDiff ℝ ∞ fun τ : ℝ =>
          chartCoord (tc (verticalPath x u τ₀)) ((tc x : ℝ) + u * τ)
        unfold chartCoord
        split_ifs
        · exact hlin
        · exact contDiff_const.sub hlin
    exact hA.contMDiff.contMDiffAt.contMDiffWithinAt.congr
      (fun τ hτ => extChartAt_verticalPath _ x u (hεu τ hτ))
      (extChartAt_verticalPath _ x u (hεu τ₀ ‹_›))
  refine ⟨ε, hε, verticalPath x u, hγ0, hsmooth, ?_⟩
  have h0ε : (0 : ℝ) ∈ Icc (0 : ℝ) ε := left_mem_Icc.2 hε.le
  have hmd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (modelWithCornersEuclideanQuadrant 2)
      (verticalPath x u) (Icc 0 ε) 0 := (hsmooth 0 h0ε).mdifferentiableWithinAt (by simp)
  have hD := hmd.hasMFDerivWithinAt.2
  have hset : (extChartAt 𝓘(ℝ, ℝ) (0 : ℝ)).symm ⁻¹' Icc 0 ε ∩ range 𝓘(ℝ, ℝ) = Icc 0 ε := by
    simp [chartAt_self_eq]
  rw [hset] at hD
  have hW : ∀ τ ∈ Icc (0 : ℝ) ε,
      writtenInExtChartAt 𝓘(ℝ, ℝ) (modelWithCornersEuclideanQuadrant 2) (0 : ℝ)
        (verticalPath x u) τ =
      τ • (!₂[0, u] : EuclideanSpace ℝ (Fin 2)) + !₂[chartCoord (sc x) (sc x), (tc x : ℝ)] := by
    intro τ hτ
    show extChartAt (modelWithCornersEuclideanQuadrant 2) (verticalPath x u 0)
      (verticalPath x u τ) = _
    rw [hγ0, extChartAt_verticalPath x x u (hεu τ hτ), chartCoord, chartCoord, if_pos h1]
    ext i
    fin_cases i
    · simp
    · simp
      ring
  exact apply_one_eq_of_eq_affine hε hD hW

/-- Strictly between the bottom and top edges, a function `g` of the height with
`g' (t x) ≠ 0` has no critical point at `x` in the sense of the inward tangent cone. -/
theorem not_isConeCriticalPoint_comp_tc {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (x : Sq) {g' : ℝ}
    (hg' : HasDerivAt g g' (tc x)) (hne : g' ≠ 0) (h0 : 0 < (tc x : ℝ))
    (h1 : (tc x : ℝ) < 1) :
    ¬IsConeCriticalPoint (modelWithCornersEuclideanQuadrant 2) (fun y : Sq => g (tc y)) x := by
  refine not_not.2 fun s => ⟨(!₂[0, s / g'] : EuclideanSpace ℝ (Fin 2)),
    vertical_mem_inwardTangentCone x h0 h1 _, ?_⟩
  have hm := mfderiv_comp_tc hg x hg'
  have hv : ((mfderiv (modelWithCornersEuclideanQuadrant 2) 𝓘(ℝ, ℝ) (fun y : Sq => g (tc y)) x :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (!₂[0, s / g'] : EuclideanSpace ℝ (Fin 2)) : ℝ) = s := by
    rw [hm]
    show g' * ((chartSign (tc x) : ℝˣ) : ℝ) * (s / g') = s
    rw [chartSign, if_pos h1]
    simp
    field_simp
  exact hv

/-- The chart of the strip at a point of the source interval, by its first coordinate. -/
theorem stripMap_eq_of_lt {q : EuclideanSpace ℝ (Fin 2)} {s : unitInterval} (h : q 0 < 3 / 2)
    (hs : (s : ℝ) = 2 * (q 0 - 3 / 4)) : stripMap q = pt s 0 := by
  rw [stripMap_of_lt h]
  refine ext_coord ?_ rfl
  rw [sc_edgeMap 0 (by rw [← hs]; exact s.2)]
  exact hs.symm

/-- The chart of the strip at a point of the target interval, by its first coordinate. -/
theorem stripMap_eq_of_gt {q : EuclideanSpace ℝ (Fin 2)} {s : unitInterval} (h : 3 / 2 < q 0)
    (hs : (s : ℝ) = 2 * (q 0 - 7 / 4)) : stripMap q = pt s 1 := by
  rw [stripMap_of_not_lt (not_lt.2 h.le)]
  refine ext_coord ?_ rfl
  rw [sc_edgeMap 1 (by rw [← hs]; exact s.2)]
  exact hs.symm

/-- The chart of the strip at the point `(a, 0)` of the source interval: the point of the
bottom edge with first coordinate `2 (a - 3/4)`. -/
theorem strip_chart_mk_of_lt (l r : S) {q : EuclideanSpace ℝ (Fin 2)}
    (h : q ∈ (stringObject l r).blackBoundary (stringObject l r)) {a : ℝ} (e : q = !₂[a, 0])
    {s : unitInterval} (ha : a < 3 / 2) (hs : (s : ℝ) = 2 * (a - 3 / 4)) :
    (strip l r).chart ⟨q, h⟩ = pt s 0 := by
  subst e
  exact stripMap_eq_of_lt (by simpa using ha) (by simpa using hs)

/-- The chart of the strip at the point `(a, 0)` of the target interval: the point of the top
edge with first coordinate `2 (a - 7/4)`. -/
theorem strip_chart_mk_of_gt (l r : S) {q : EuclideanSpace ℝ (Fin 2)}
    (h : q ∈ (stringObject l r).blackBoundary (stringObject l r)) {a : ℝ} (e : q = !₂[a, 0])
    {s : unitInterval} (ha : 3 / 2 < a) (hs : (s : ℝ) = 2 * (a - 7 / 4)) :
    (strip l r).chart ⟨q, h⟩ = pt s 1 := by
  subst e
  exact stripMap_eq_of_gt (by simpa using ha) (by simpa using hs)

/-- Two points of the left edge lie in the same component of the coloured boundary. -/
theorem mk_eq_mk_of_sc_eq_zero (x y : janichStructure.face 1) (hx : sc x.1 = 0)
    (hy : sc y.1 = 0) :
    (ConnectedComponents.mk x : ConnectedComponents (janichStructure.face 1)) = .mk y := by
  have hc : Continuous leftPt :=
    Continuous.subtype_mk (continuous_const.prodMk continuous_id) _
  have hpre : IsPreconnected (range leftPt) := isPreconnected_range hc
  have hx' : x = leftPt (tc x.1) := Subtype.ext (ext_coord (by rw [hx]; rfl) rfl)
  have hy' : y = leftPt (tc y.1) := Subtype.ext (ext_coord (by rw [hy]; rfl) rfl)
  rw [hx', hy']
  exact ConnectedComponents.coe_eq_coe'.2
    (hpre.subset_connectedComponent (mem_range_self _) (mem_range_self _))

/-- Two points of the right edge lie in the same component of the coloured boundary. -/
theorem mk_eq_mk_of_sc_eq_one (x y : janichStructure.face 1) (hx : sc x.1 = 1)
    (hy : sc y.1 = 1) :
    (ConnectedComponents.mk x : ConnectedComponents (janichStructure.face 1)) = .mk y := by
  have hc : Continuous rightPt :=
    Continuous.subtype_mk (continuous_const.prodMk continuous_id) _
  have hpre : IsPreconnected (range rightPt) := isPreconnected_range hc
  have hx' : x = rightPt (tc x.1) := Subtype.ext (ext_coord (by rw [hx]; rfl) rfl)
  have hy' : y = rightPt (tc y.1) := Subtype.ext (ext_coord (by rw [hy]; rfl) rfl)
  rw [hx', hy']
  exact ConnectedComponents.coe_eq_coe'.2
    (hpre.subset_connectedComponent (mem_range_self _) (mem_range_self _))

/-- A point of the left edge and a point of the right edge lie in different components of the
coloured boundary. -/
theorem mk_ne_mk_of_sc (x y : janichStructure.face 1) (hx : sc x.1 = 0) (hy : sc y.1 = 1) :
    (ConnectedComponents.mk x : ConnectedComponents (janichStructure.face 1)) ≠ .mk y := by
  have hx' : x = leftPt (tc x.1) := Subtype.ext (ext_coord (by rw [hx]; rfl) rfl)
  have hy' : y = rightPt (tc y.1) := Subtype.ext (ext_coord (by rw [hy]; rfl) rfl)
  rw [hx', hy']
  exact component_left_ne_right _ _

/-- On a vertical edge of the square the only points of the horizontal edges are its two ends. -/
theorem eq_or_eq_of_mk_eq (a b c : janichStructure.face 1)
    (hc0 : c.1 ∈ janichStructure.face 0)
    (hc : ConnectedComponents.mk c = ConnectedComponents.mk a) (hab : sc a.1 = sc b.1)
    (ha : tc a.1 = 0 ∧ tc b.1 = 1 ∨ tc a.1 = 1 ∧ tc b.1 = 0) : c = a ∨ c = b := by
  have h1 : sc c.1 = sc a.1 := by
    rcases (c.2 : sc c.1 = 0 ∨ sc c.1 = 1) with h | h <;>
      rcases (a.2 : sc a.1 = 0 ∨ sc a.1 = 1) with g | g
    · exact h.trans g.symm
    · exact absurd hc (mk_ne_mk_of_sc c a h g)
    · exact absurd hc.symm (mk_ne_mk_of_sc a c g h)
    · exact h.trans g.symm
  rcases ha with ⟨u, v⟩ | ⟨u, v⟩ <;> rcases (hc0 : tc c.1 = 0 ∨ tc c.1 = 1) with h | h <;>
    first
      | exact Or.inl (Subtype.ext (ext_coord (congrArg _ h1) (congrArg _ (h.trans u.symm))))
      | exact Or.inr (Subtype.ext (ext_coord (congrArg _ (h1.trans hab))
          (congrArg _ (h.trans v.symm))))

end OpenClosedStrip
