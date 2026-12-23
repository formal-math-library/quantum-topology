import Canon.Lemmas.ComplementaryLemmas.UnitCube.Basic
import Canon.Lemmas.Geometry.Manifold.JetBundle.Pi
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# The sides of the unit cube as products

The side `xᵢ = a` of the cube `[0,1]^k`, for `a = 0` or `a = 1`, is the product of the cube of the
coordinates before `i` and the cube of the coordinates after `i`. The product map is a smooth
embedding, and it matches the sides of the two factors with the other sides of the cube.

## Main definitions

* `ComplementaryLemmas.UnitCube.insertAt`: the point of the cube with the given coordinates before `i`,
  at `i` and after `i`.

## Main results

* `ComplementaryLemmas.UnitCube.isSmoothEmbedding_insertAt`: the product map is a smooth embedding.
* `ComplementaryLemmas.UnitCube.range_insertAt`: its image is the side.
* `ComplementaryLemmas.UnitCube.insertAt_mem_side_of_lt`, `ComplementaryLemmas.UnitCube.insertAt_mem_side_of_gt`:
  the other sides, read in the product.
-/

open Set Topology Manifold ChartedSpace
open scoped ContDiff

noncomputable section

namespace ComplementaryLemmas

namespace UnitCube

variable {k : ℕ}

/-- The position of `j > i` among the coordinates after `i`. -/
def after {i j : Fin k} (h : i < j) : Fin (k - 1 - i) :=
  ⟨j - i - 1, by have := j.2; have : (i : ℕ) < j := h; omega⟩

/-- The `l`-th coordinate after `i`. -/
def beyond (i : Fin k) (l : Fin (k - 1 - i)) : Fin k := ⟨i + 1 + l, by have := l.2; omega⟩

/-- The coordinates after `i` come after `i`. -/
theorem lt_beyond (i : Fin k) (l : Fin (k - 1 - i)) : i < beyond i l :=
  show (i : ℕ) < i + 1 + l by omega

/-- The position of the `l`-th coordinate after `i` is `l`. -/
@[simp] theorem after_beyond (i : Fin k) (l : Fin (k - 1 - i)) : after (lt_beyond i l) = l :=
  Fin.ext (show (i : ℕ) + 1 + l - i - 1 = l by omega)

/-- The coordinate after `i` at the position of `j > i` is `j`. -/
@[simp] theorem beyond_after {i j : Fin k} (h : i < j) : beyond i (after h) = j :=
  Fin.ext (show (i : ℕ) + 1 + (j - i - 1) = j by have : (i : ℕ) < j := h; omega)

/-- A family indexed by `Fin k` with given members before `i`, at `i` and after `i`. -/
def insertFamily {α : Type*} (i : Fin k) (p : Fin i → α) (a : α) (q : Fin (k - 1 - i) → α)
    (j : Fin k) : α :=
  if h : j < i then p ⟨j, h⟩ else if h' : i < j then q (after h') else a

/-- The members before `i`. -/
theorem insertFamily_of_lt {α : Type*} {i j : Fin k} (h : j < i) (p : Fin i → α) (a : α)
    (q : Fin (k - 1 - i) → α) : insertFamily i p a q j = p ⟨j, h⟩ := dif_pos h

/-- The members after `i`. -/
theorem insertFamily_of_gt {α : Type*} {i j : Fin k} (h : i < j) (p : Fin i → α) (a : α)
    (q : Fin (k - 1 - i) → α) : insertFamily i p a q j = q (after h) := by
  rw [insertFamily, dif_neg h.not_gt, dif_pos h]

/-- The member at `i`. -/
@[simp] theorem insertFamily_self {α : Type*} (i : Fin k) (p : Fin i → α) (a : α)
    (q : Fin (k - 1 - i) → α) : insertFamily i p a q i = a := by
  rw [insertFamily, dif_neg (lt_irrefl i), dif_neg (lt_irrefl i)]

/-- The point of the cube with given coordinates before `i`, at `i` and after `i`. -/
def insertAt (i : Fin k) (a : unitInterval) (p : UnitCube i × (Fin (k - 1 - i) → unitInterval)) :
    UnitCube k :=
  (insertFamily i p.1.entry a p.2 : Fin k → unitInterval)

/-- The coordinates before `i`. -/
theorem coord_insertAt_of_lt {i j : Fin k} (h : j < i) (a : unitInterval)
    (p : UnitCube i × (Fin (k - 1 - i) → unitInterval)) :
    (insertAt i a p).coord j = p.1.coord ⟨j, h⟩ :=
  congrArg Subtype.val (insertFamily_of_lt h _ _ _)

/-- The coordinates after `i`. -/
theorem coord_insertAt_of_gt {i j : Fin k} (h : i < j) (a : unitInterval)
    (p : UnitCube i × (Fin (k - 1 - i) → unitInterval)) :
    (insertAt i a p).coord j = p.2 (after h) :=
  congrArg Subtype.val (insertFamily_of_gt h _ _ _)

/-- The coordinate at `i`. -/
@[simp] theorem coord_insertAt_self (i : Fin k) (a : unitInterval)
    (p : UnitCube i × (Fin (k - 1 - i) → unitInterval)) : (insertAt i a p).coord i = a :=
  congrArg Subtype.val (insertFamily_self i _ _ _)

/-- The product map to a side is continuous. -/
theorem continuous_insertAt (i : Fin k) (a : unitInterval) : Continuous (insertAt i a) := by
  refine continuous_pi (X := UnitCube i × (Fin (k - 1 - i) → unitInterval))
    (A := fun _ : Fin k => unitInterval) fun j => ?_
  rcases lt_trichotomy j i with h | rfl | h
  · refine Continuous.congr ?_ fun p => (insertFamily_of_lt h _ _ _).symm
    exact (continuous_apply (A := fun _ : Fin i => unitInterval) ⟨j, h⟩).comp continuous_fst
  · exact Continuous.congr continuous_const fun p => (insertFamily_self j _ _ _).symm
  · refine Continuous.congr ?_ fun p => (insertFamily_of_gt h _ _ _).symm
    exact (continuous_apply (A := fun _ : Fin (k - 1 - i) => unitInterval) (after h)).comp
      continuous_snd

/-- The product map to a side is injective. -/
theorem insertAt_injective (i : Fin k) (a : unitInterval) : Function.Injective (insertAt i a) := by
  intro p q h
  refine Prod.ext (ext_coord fun j => ?_) (funext fun l => Subtype.ext ?_)
  · have hj : (⟨j, j.2.trans i.2⟩ : Fin k) < i := j.2
    rw [← coord_insertAt_of_lt hj a p, ← coord_insertAt_of_lt hj a q, h]
  · have h1 := coord_insertAt_of_gt (lt_beyond i l) a p
    have h2 := coord_insertAt_of_gt (lt_beyond i l) a q
    rw [after_beyond] at h1 h2
    rw [← h1, ← h2, h]

/-- The image of the product map is the side. -/
theorem range_insertAt (i : Fin k) (a : unitInterval) : range (insertAt i a) = side i (a : ℝ) := by
  refine Subset.antisymm (range_subset_iff.2 fun p => coord_insertAt_self i a p) fun x hx => ?_
  refine ⟨((fun j : Fin i => x.entry ⟨j, j.2.trans i.2⟩ : Fin i → unitInterval),
    fun l => x.entry (beyond i l)), ext_coord fun j => ?_⟩
  rcases lt_trichotomy j i with h | rfl | h
  · exact coord_insertAt_of_lt h a _
  · exact (coord_insertAt_self j a _).trans hx.symm
  · refine (coord_insertAt_of_gt h a _).trans ?_
    show ((x.entry (beyond i (after h)) : unitInterval) : ℝ) = _
    rw [beyond_after]
    rfl

/-- The sides of the earlier directions, read in the product: they are the sides of the first
factor. -/
theorem insertAt_mem_side_of_lt {i j : Fin k} (h : j < i) (a : unitInterval) (b : ℝ)
    (p : UnitCube i × (Fin (k - 1 - i) → unitInterval)) :
    insertAt i a p ∈ side j b ↔ p.1 ∈ side ⟨j, h⟩ b := by
  show _ = _ ↔ _ = _
  rw [coord_insertAt_of_lt h]

/-- The sides of the later directions, read in the product: they are given by the coordinates of
the second factor. -/
theorem insertAt_mem_side_of_gt {i j : Fin k} (h : i < j) (a : unitInterval) (b : ℝ)
    (p : UnitCube i × (Fin (k - 1 - i) → unitInterval)) :
    insertAt i a p ∈ side j b ↔ (p.2 (after h) : ℝ) = b := by
  show _ = _ ↔ _
  rw [coord_insertAt_of_gt h]

/-- The vector with given coordinates before `i`, at `i` and after `i`. -/
def insertVec (i : Fin k)
    (q : (EuclideanSpace ℝ (Fin i) × (Fin (k - 1 - i) → EuclideanSpace ℝ (Fin 1))) × ℝ) :
    EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (insertFamily i q.1.1 q.2 fun l => q.1.2 l 0)

/-- The coordinates before `i`. -/
theorem insertVec_of_lt {i j : Fin k} (h : j < i)
    (q : (EuclideanSpace ℝ (Fin i) × (Fin (k - 1 - i) → EuclideanSpace ℝ (Fin 1))) × ℝ) :
    insertVec i q j = q.1.1 ⟨j, h⟩ :=
  insertFamily_of_lt h q.1.1.ofLp q.2 fun l => q.1.2 l 0

/-- The coordinates after `i`. -/
theorem insertVec_of_gt {i j : Fin k} (h : i < j)
    (q : (EuclideanSpace ℝ (Fin i) × (Fin (k - 1 - i) → EuclideanSpace ℝ (Fin 1))) × ℝ) :
    insertVec i q j = q.1.2 (after h) 0 :=
  insertFamily_of_gt h q.1.1.ofLp q.2 fun l => q.1.2 l 0

/-- The coordinate at `i`. -/
@[simp] theorem insertVec_self (i : Fin k)
    (q : (EuclideanSpace ℝ (Fin i) × (Fin (k - 1 - i) → EuclideanSpace ℝ (Fin 1))) × ℝ) :
    insertVec i q i = q.2 :=
  insertFamily_self i q.1.1.ofLp q.2 fun l => q.1.2 l 0

/-- The model space of the cube as the product of the model spaces of its side and of the normal
direction. -/
def insertLinear (i : Fin k) :
    ((EuclideanSpace ℝ (Fin i) × (Fin (k - 1 - i) → EuclideanSpace ℝ (Fin 1))) × ℝ) ≃L[ℝ]
      EuclideanSpace ℝ (Fin k) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := insertVec i
      invFun := fun y => ((WithLp.toLp 2 fun j => y ⟨j, j.2.trans i.2⟩,
        fun l => WithLp.toLp 2 fun _ => y (beyond i l)), y i)
      map_add' := fun q r => by
        ext j
        rw [PiLp.add_apply]
        rcases lt_trichotomy j i with h | rfl | h
        · simp only [insertVec_of_lt h]; rfl
        · simp only [insertVec_self]; rfl
        · simp only [insertVec_of_gt h]; rfl
      map_smul' := fun c q => by
        ext j
        rw [PiLp.smul_apply]
        rcases lt_trichotomy j i with h | rfl | h
        · simp only [insertVec_of_lt h]; rfl
        · simp only [insertVec_self]; rfl
        · simp only [insertVec_of_gt h]; rfl
      left_inv := fun q => by
        refine Prod.ext (Prod.ext ?_ ?_) (insertVec_self i q)
        · ext j
          exact insertVec_of_lt (j := ⟨j, j.2.trans i.2⟩) (show _ < i from j.2) q
        · funext l
          ext m
          refine (insertVec_of_gt (lt_beyond i l) q).trans ?_
          rw [after_beyond, Subsingleton.elim m 0]
      right_inv := fun y => by
        ext j
        rcases lt_trichotomy j i with h | rfl | h
        · exact insertVec_of_lt h _
        · exact insertVec_self j _
        · refine (insertVec_of_gt h _).trans ?_
          show y (beyond i (after h)) = y j
          rw [beyond_after] }

/-- The chart of the interval at `z`, applied to `t`: it counts from the end `1` if `z` is this end
and else from the end `0`. -/
theorem chartAt_unitInterval_apply (z t : unitInterval) :
    (chartAt (EuclideanHalfSpace 1) z t).1 0 = flip (decide ((z : ℝ) = 1)) t := by
  rw [Icc_chartedSpaceChartAt]
  by_cases h : (z : ℝ) = 1
  · rw [if_neg (by rw [h]; exact lt_irrefl _)]
    simp [h, flip, IccRightChart_apply]
  · rw [if_pos (lt_of_le_of_ne z.2.2 h)]
    simp [h, flip, IccLeftChart_apply]

/-- The domain of the chart of the interval at `z`. -/
theorem mem_chartAt_unitInterval_source (z t : unitInterval) :
    t ∈ (chartAt (EuclideanHalfSpace 1) z).source ↔ flip (decide ((z : ℝ) = 1)) t < 1 := by
  rw [Icc_chartedSpaceChartAt]
  by_cases h : (z : ℝ) = 1
  · rw [if_neg (by rw [h]; exact lt_irrefl _)]
    show (0 : ℝ) < t ↔ _
    simp [h, flip]
  · rw [if_pos (lt_of_le_of_ne z.2.2 h)]
    show (t : ℝ) < 1 ↔ _
    simp [h, flip]

/-- The vertex of the chart at a point of a side, before `i`. -/
theorem vertex_insertAt_of_lt {i j : Fin k} (h : j < i) (a : unitInterval)
    (p : UnitCube i × (Fin (k - 1 - i) → unitInterval)) :
    (insertAt i a p).vertex j = p.1.vertex ⟨j, h⟩ := by
  rw [vertex, coord_insertAt_of_lt h, vertex]

/-- The vertex of the chart at a point of a side, after `i`. -/
theorem vertex_insertAt_of_gt {i j : Fin k} (h : i < j) (a : unitInterval)
    (p : UnitCube i × (Fin (k - 1 - i) → unitInterval)) :
    (insertAt i a p).vertex j = decide ((p.2 (after h) : ℝ) = 1) := by
  rw [vertex, coord_insertAt_of_gt h]

/-- In the chart at a point of the side `xᵢ = a`, the points of this side have the `i`-th coordinate
`0`. -/
theorem flip_vertex_insertAt_self (i : Fin k) {a : unitInterval}
    (ha : (a : ℝ) = 0 ∨ (a : ℝ) = 1) (p : UnitCube i × (Fin (k - 1 - i) → unitInterval)) :
    flip ((insertAt i a p).vertex i) a = 0 := by
  rw [vertex, coord_insertAt_self]
  rcases ha with h | h <;> simp [h, flip]

/-- The product map to a side sends the domain of the chart at `p` into the domain of the chart at
the image of `p`. -/
theorem insertAt_mem_source (i : Fin k) {a : unitInterval} (ha : (a : ℝ) = 0 ∨ (a : ℝ) = 1)
    (p q : UnitCube i × (Fin (k - 1 - i) → unitInterval))
    (h1 : q.1 ∈ (chartAt (EuclideanQuadrant i) p.1).source)
    (h2 : ∀ l, q.2 l ∈ (chartAt (EuclideanHalfSpace 1) (p.2 l)).source) :
    insertAt i a q ∈ (chartAt (EuclideanQuadrant k) (insertAt i a p)).source := by
  intro j
  have h1 : ∀ j, flip (p.1.vertex j) (q.1.coord j) < 1 := h1
  rcases lt_trichotomy j i with h | rfl | h
  · rw [vertex_insertAt_of_lt h, coord_insertAt_of_lt h]
    exact h1 _
  · rw [coord_insertAt_self, flip_vertex_insertAt_self j ha]
    exact one_pos
  · rw [vertex_insertAt_of_gt h, coord_insertAt_of_gt h]
    exact (mem_chartAt_unitInterval_source _ _).1 (h2 _)

/-- The product map to a side in the charts at `p` and at the image of `p`: the inclusion of a
coordinate hyperplane. -/
theorem chartAt_insertAt (i : Fin k) {a : unitInterval} (ha : (a : ℝ) = 0 ∨ (a : ℝ) = 1)
    (p q : UnitCube i × (Fin (k - 1 - i) → unitInterval)) :
    (chartAt (EuclideanQuadrant k) (insertAt i a p) (insertAt i a q)).1 =
      insertLinear i (((chartAt (EuclideanQuadrant i) p.1 q.1).1,
        fun l => (chartAt (EuclideanHalfSpace 1) (p.2 l) (q.2 l)).1), 0) := by
  ext j
  show flip ((insertAt i a p).vertex j) ((insertAt i a q).coord j) = insertVec i (_, 0) j
  rcases lt_trichotomy j i with h | rfl | h
  · rw [vertex_insertAt_of_lt h, coord_insertAt_of_lt h, insertVec_of_lt h]
    rfl
  · rw [coord_insertAt_self, flip_vertex_insertAt_self j ha, insertVec_self]
  · rw [vertex_insertAt_of_gt h, coord_insertAt_of_gt h, insertVec_of_gt h]
    exact (chartAt_unitInterval_apply _ _).symm

/-- The product map to a side of the cube is a smooth embedding. -/
theorem isSmoothEmbedding_insertAt (i : Fin k) {a : unitInterval}
    (ha : (a : ℝ) = 0 ∨ (a : ℝ) = 1) :
    IsSmoothEmbedding ((modelWithCornersEuclideanQuadrant i).prod
        (ModelWithCorners.pi fun _ : Fin (k - 1 - i) => 𝓡∂ 1))
      (modelWithCornersEuclideanQuadrant k) ∞ (insertAt i a) := by
  have : IsManifold ((modelWithCornersEuclideanQuadrant i).prod
      (ModelWithCorners.pi fun _ : Fin (k - 1 - i) => 𝓡∂ 1)) ∞
      (UnitCube i × (Fin (k - 1 - i) → unitInterval)) := inferInstance
  refine ⟨⟨ℝ, inferInstance, inferInstance, fun p => ?_⟩,
    ((continuous_insertAt i a).isClosedEmbedding (insertAt_injective i a)).isEmbedding⟩
  refine IsImmersionAtOfComplement.mk_of_charts (insertLinear i)
    (chartAt _ p) (chartAt _ (insertAt i a p)) (mem_chart_source _ p)
    (mem_chart_source _ _) (IsManifold.chart_mem_maximalAtlas p)
    (IsManifold.chart_mem_maximalAtlas _)
    (fun q hq => insertAt_mem_source i ha p q hq.1 fun l => hq.2 l (mem_univ l)) ?_
  intro u hu
  rw [OpenPartialHomeomorph.extend_target_eq_image_source] at hu
  obtain ⟨q, hq, rfl⟩ := hu
  rw [Function.comp_apply, Function.comp_apply, OpenPartialHomeomorph.extend_left_inv _ hq]
  exact chartAt_insertAt i ha p q

end UnitCube

end ComplementaryLemmas
