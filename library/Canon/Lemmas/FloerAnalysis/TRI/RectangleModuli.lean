/-
The rectangles of a family over all heights, and their readings at the four vertices.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleChainClass
import Canon.Lemmas.FloerAnalysis.TRI.RectangleTurn

/-!
# The space of rectangles of all heights

The rectangles of a class for a family over rectangles form a space of pairs of a positive
height and a map of the closed disc.  An iterated turn carries `i` to each of the four vertices,
continuously in the height, so that a rectangle read through it has that vertex on top (Ozsváth
and Szabó, §8.4.3).

## Main definitions

* `FloerAnalysis.rectangleModuli`: the space of a class.
* `FloerAnalysis.turnMap`, `FloerAnalysis.vertexTurn`: the turns as maps of the closed disc.

## Main results

* `FloerAnalysis.vertexTurn_I`, `FloerAnalysis.vertexTurn_negI`: the vertex on top and the next
  one at the bottom.
* `FloerAnalysis.apply_rectangleVertex`: the values at the vertices.
* `FloerAnalysis.continuous_turnedRectangle`, `FloerAnalysis.continuous_vertexRectangle`: the
  readings depend continuously on the rectangle.
-/

open Complex Set Metric HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X]

/-- The rectangles of all positive heights of the family `J` in the class `R`. -/
def rectangleModuli (J : ℝ × ℂ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    {Ta Tb Tc Td : Set X} {x y z v : X} (R : RectangleClass Ta Tb Tc Td x y z v) :
    Set (ℝ × C(closedBall (0 : ℂ) 1, X)) :=
  {p | ∃ (hh : 0 < p.1)
      (hu : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * p.1)) Ta Tb Tc Td x y z v) p.2),
    IsHolomorphicRectangle Ta Tb Tc Td p.1 (fun ζ => J (p.1, ζ)) (diskExtension p.2) ∧
      rectangleClassAt (tanh_heights hh) p.2 hu = R}

/-- The turn from the rectangle of height `k`, as a map of the closed disc. -/
def turnMap (k : ℝ) : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1) where
  toFun z := ⟨rectangleTurn k z,
    mem_closedBall_zero_iff.2 (norm_rectangleTurn_le k (mem_closedBall_zero_iff.1 z.2))⟩
  continuous_toFun := Continuous.subtype_mk
    (contDiffOn_rectangleTurn.continuousOn.comp_continuous
      (f := fun z : closedBall (0 : ℂ) 1 => (k, (z : ℂ))) (by fun_prop)
      fun z => ⟨mem_univ _, z.2⟩) _

/-- Its values. -/
@[simp] theorem coe_turnMap (k : ℝ) (z : closedBall (0 : ℂ) 1) :
    (turnMap k z : ℂ) = rectangleTurn k z := rfl

/-- It depends continuously on the height. -/
theorem continuous_turnMap : Continuous turnMap :=
  ContinuousMap.continuous_of_continuous_uncurry _ (Continuous.subtype_mk
    (contDiffOn_rectangleTurn.continuousOn.comp_continuous
      (f := fun p : ℝ × closedBall (0 : ℂ) 1 => (p.1, (p.2 : ℂ))) (by fun_prop)
      fun p => ⟨mem_univ _, p.2.2⟩) _)

/-- The automorphism under which the rectangle of height `h` has the vertex of index `m` on
top. -/
def vertexTurn (m : Fin 4) (h : ℝ) : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1) :=
  ![turnMap (dualHeight h),
    (turnMap (dualHeight h)).comp (turnMap h),
    (turnMap (dualHeight h)).comp ((turnMap h).comp (turnMap (dualHeight h))),
    ContinuousMap.id _] m

/-- The vertex on top, in the order `-i`, `-1`, the moving one, `i`. -/
theorem vertexTurn_I (m : Fin 4) {h : ℝ} (hh : 0 < h) {ζ : closedBall (0 : ℂ) 1}
    (hζ : (ζ : ℂ) = I) : vertexTurn m h ζ = rectangleVertex h m := by
  obtain ⟨a₁, a₂, -, a₄⟩ := rectangleTurn_vertices (dualHeight_pos hh)
  obtain ⟨b₁, -, -, b₄⟩ := rectangleTurn_vertices hh
  rw [dualHeight_dualHeight hh] at a₂
  refine Subtype.ext ?_
  fin_cases m <;>
    simp [vertexTurn, rectangleVertex, endVertex, hζ, a₁, a₂, a₄, b₁, b₄, coe_heightPoint_zero]

/-- The next vertex is at the bottom. -/
theorem vertexTurn_negI (m : Fin 4) {h : ℝ} (hh : 0 < h) {ζ : closedBall (0 : ℂ) 1}
    (hζ : (ζ : ℂ) = -I) : vertexTurn m h ζ = rectangleVertex h (m + 1) := by
  obtain ⟨a₁, a₂, a₃, -⟩ := rectangleTurn_vertices (dualHeight_pos hh)
  obtain ⟨b₁, b₂, -, -⟩ := rectangleTurn_vertices hh
  rw [dualHeight_dualHeight hh] at a₂
  refine Subtype.ext ?_
  fin_cases m <;>
    simp [vertexTurn, rectangleVertex, endVertex, hζ, a₁, a₂, a₃, b₁, b₂, coe_heightPoint_zero]

/-- A turn is onto. -/
theorem surjective_turnMap (k : ℝ) : Function.Surjective (turnMap k) := fun z => by
  have hz := mem_closedBall_zero_iff.1 z.2
  exact ⟨⟨stripShift k (vertexShiftFun z),
    mem_closedBall_zero_iff.2 (norm_stripShift_le k (norm_vertexShiftFun_le hz))⟩,
    Subtype.ext (rectangleTurn_stripShift_vertexShiftFun k hz)⟩

/-- The automorphisms are onto. -/
theorem surjective_vertexTurn (m : Fin 4) (h : ℝ) : Function.Surjective (vertexTurn m h) := by
  have hc : ∀ {f g : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)}, Function.Surjective f →
      Function.Surjective g → Function.Surjective (f.comp g) := fun hf hg => by
    rw [ContinuousMap.coe_comp]
    exact hf.comp hg
  have hk := surjective_turnMap (dualHeight h)
  fin_cases m <;>
    simp only [vertexTurn, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · exact hk
  · exact hc hk (surjective_turnMap h)
  · exact hc hk (hc (surjective_turnMap h) hk)
  · exact fun z => ⟨z, rfl⟩

omit [NormedSpace ℝ E] [ChartedSpace E X] in
/-- The values of a rectangle at the vertices. -/
theorem apply_rectangleVertex {Ta Tb Tc Td : Set X} {x y z v : X} {h : ℝ}
    {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h)) Ta Tb Tc Td x y z v) u)
    (m : Fin 4) : u (rectangleVertex h m) = ![x, y, z, v] m := by
  have hn : ∀ c : ℝ, ‖(heightPoint c : ℂ)‖ = 1 ∧ (heightPoint c : ℂ).re ≤ 0 ∧
      (heightPoint c : ℂ).im = Real.tanh (π * c) := fun c => by
    have hn1 : ‖stripMap ((c : ℂ) * I)‖ = 1 := norm_stripMap_of_re_eq_zero (by simp)
    refine ⟨hn1, (re_stripMap_neg_of_re_eq_zero (by simp)).le, ?_⟩
    show (stripMap ((c : ℂ) * I)).im = _
    rw [← discHeight_of_norm_eq_one hn1, discHeight_stripMap (by simp)]
    simp
  fin_cases m
  · exact (hu _ (by simp [rectangleVertex, endVertex])).1 (by simp [rectangleVertex, endVertex])
  · exact (hu _ (hn 0).1).2.1 (hn 0).2.1 (by simpa using (hn 0).2.2)
  · exact (hu _ (hn h).1).2.2.1 (hn h).2.1 (hn h).2.2
  · exact (hu _ (by simp [rectangleVertex, endVertex])).2.2.2.1
      (by simp [rectangleVertex, endVertex])

/-- It depends continuously on the height. -/
theorem continuousOn_vertexTurn (m : Fin 4) :
    ContinuousOn (vertexTurn m) (Ioi 0) := by
  have hk : ContinuousOn (fun h => turnMap (dualHeight h)) (Ioi 0) :=
    continuous_turnMap.comp_continuousOn contDiffOn_dualHeight.continuousOn
  have hh : ContinuousOn turnMap (Ioi 0) := continuous_turnMap.continuousOn
  fin_cases m
  · exact hk
  · exact hk.compCM hh
  · exact hk.compCM (hh.compCM hk)
  · exact continuousOn_const

variable {J : ℝ × ℂ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {Ta Tb Tc Td : Set X} {x y z v : X} {R : RectangleClass Ta Tb Tc Td x y z v}

/-- The height of a rectangle of the space is positive. -/
theorem height_pos_of_mem (a : rectangleModuli J R) : 0 < a.1.1 := a.2.1

/-- The height is continuous. -/
theorem continuous_height : Continuous fun a : rectangleModuli J R => a.1.1 :=
  continuous_fst.comp continuous_subtype_val

/-- A rectangle turned depends continuously on it. -/
theorem continuous_turnedRectangle :
    Continuous fun a : rectangleModuli J R => a.1.2.comp (turnMap (dualHeight a.1.1)) :=
  (continuous_snd.comp continuous_subtype_val).compCM (continuous_turnMap.comp
    (contDiffOn_dualHeight.continuousOn.comp_continuous continuous_height height_pos_of_mem))

/-- A rectangle read with a vertex on top depends continuously on it. -/
theorem continuous_vertexRectangle (m : Fin 4) :
    Continuous fun a : rectangleModuli J R => a.1.2.comp (vertexTurn m a.1.1) :=
  (continuous_snd.comp continuous_subtype_val).compCM
    ((continuousOn_vertexTurn m).comp_continuous continuous_height height_pos_of_mem)

end FloerAnalysis
