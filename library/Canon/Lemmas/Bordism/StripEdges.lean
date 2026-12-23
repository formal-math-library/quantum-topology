import Canon.Lemmas.Bordism.UnitSquareOrientation
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Two horizontal edges of the unit square as intervals of a plane axis

The bottom and top edges of the unit square, parametrised from left to right by the segments
`[3/4, 5/4] × {0}` and `[7/4, 9/4] × {0}` of the plane.

* `OpenClosedStrip.edgeMap`, `OpenClosedStrip.stripMap`, `OpenClosedStrip.stripInverse`.
* `OpenClosedStrip.mfderivWithin_stripMap_left`: its derivative inside the first segment.
* `OpenClosedStrip.stripMap_spec`: the parametrisation is smooth and, for the turned square,
  induces the boundary orientation that runs against the first segment and along the second.
-/

open Set Topology Manifold SquareTwoBordism ColouredUnitSquare
open scoped ContDiff

noncomputable section

namespace OpenClosedStrip

/-- Reading a coordinate twice in the same chart of `[0, 1]` gives it back. -/
theorem chartCoord_chartCoord_self (u : unitInterval) (r : ℝ) :
    chartCoord u (chartCoord u r) = r := by
  unfold chartCoord
  split_ifs <;> ring

/-- The first coordinate of the square is a smooth function. -/
theorem contMDiff_sc :
    ContMDiff (modelWithCornersEuclideanQuadrant 2) 𝓘(ℝ, ℝ) ∞ fun x : Sq => (sc x : ℝ) := by
  intro x₀
  have hA : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 2) => chartCoord (sc x₀) (w 0) := by
    have h0 : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 2) => w 0 :=
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
    unfold chartCoord
    split_ifs
    · exact h0
    · exact contDiff_const.sub h0
  have he : (fun x : Sq => (sc x : ℝ)) =
      (fun w : EuclideanSpace ℝ (Fin 2) => chartCoord (sc x₀) (w 0)) ∘
        extChartAt (modelWithCornersEuclideanQuadrant 2) x₀ := by
    funext p
    show (sc p : ℝ) = chartCoord (sc x₀) (((chartAt (EuclideanQuadrant 2) x₀).extend
      (modelWithCornersEuclideanQuadrant 2) p) 0)
    rw [extend_chartAt_apply]
    simp [chartCoord_chartCoord_self]
  rw [he]
  exact hA.contMDiff.contMDiffAt.comp x₀ contMDiffAt_extChartAt

/-- The second coordinate of the square is a smooth function. -/
theorem contMDiff_tc :
    ContMDiff (modelWithCornersEuclideanQuadrant 2) 𝓘(ℝ, ℝ) ∞ fun x : Sq => (tc x : ℝ) := by
  intro x₀
  have hA : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 2) => chartCoord (tc x₀) (w 1) := by
    have h1 : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 2) => w 1 :=
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
    unfold chartCoord
    split_ifs
    · exact h1
    · exact contDiff_const.sub h1
  have he : (fun x : Sq => (tc x : ℝ)) =
      (fun w : EuclideanSpace ℝ (Fin 2) => chartCoord (tc x₀) (w 1)) ∘
        extChartAt (modelWithCornersEuclideanQuadrant 2) x₀ := by
    funext p
    show (tc p : ℝ) = chartCoord (tc x₀) (((chartAt (EuclideanQuadrant 2) x₀).extend
      (modelWithCornersEuclideanQuadrant 2) p) 1)
    rw [extend_chartAt_apply]
    simp [chartCoord_chartCoord_self]
  rw [he]
  exact hA.contMDiff.contMDiffAt.comp x₀ contMDiffAt_extChartAt

/-- The edge `{t = b}` of the square, parametrised by the first coordinate of the plane:
`q ↦ (2 (q₀ - c), b)`, clamped to the square. -/
def edgeMap (c : ℝ) (b : unitInterval) (q : EuclideanSpace ℝ (Fin 2)) : Sq :=
  pt (projIcc 0 1 zero_le_one (2 * (q 0 - c))) b

/-- The edge map is continuous. -/
theorem continuous_edgeMap (c : ℝ) (b : unitInterval) : Continuous (edgeMap c b) :=
  (continuous_projIcc.comp (continuous_const.mul
    ((PiLp.continuous_apply 2 _ 0).sub continuous_const))).prodMk continuous_const

/-- Where it is not clamped, the first coordinate of the edge map is `2 (q₀ - c)`. -/
theorem sc_edgeMap {c : ℝ} (b : unitInterval) {q : EuclideanSpace ℝ (Fin 2)}
    (hq : 2 * (q 0 - c) ∈ Icc (0 : ℝ) 1) : (sc (edgeMap c b q) : ℝ) = 2 * (q 0 - c) := by
  show ((projIcc (0 : ℝ) 1 zero_le_one (2 * (q 0 - c)) : unitInterval) : ℝ) = _
  rw [projIcc_of_mem _ hq]

/-- In the chart at `x`, the edge map reads `q ↦ (2 (q₀ - c), b)` in the chart coordinates of
`x`, where it is not clamped. -/
theorem extChartAt_edgeMap (x : Sq) {c : ℝ} (b : unitInterval) {q : EuclideanSpace ℝ (Fin 2)}
    (hq : 2 * (q 0 - c) ∈ Icc (0 : ℝ) 1) :
    extChartAt (modelWithCornersEuclideanQuadrant 2) x (edgeMap c b q) =
      WithLp.toLp 2 ![chartCoord (sc x) (2 * (q 0 - c)), chartCoord (tc x) b] := by
  show (chartAt (EuclideanQuadrant 2) x).extend (modelWithCornersEuclideanQuadrant 2)
    (edgeMap c b q) = _
  rw [extend_chartAt_apply, sc_edgeMap b hq]
  rfl

/-- A map that agrees with an edge map on a set where the edge map is not clamped is smooth
within that set. -/
theorem contMDiffWithinAt_of_eq_edgeMap (c : ℝ) (b : unitInterval)
    {J : Set (EuclideanSpace ℝ (Fin 2))} (hJ : ∀ q ∈ J, 2 * (q 0 - c) ∈ Icc (0 : ℝ) 1)
    {F : EuclideanSpace ℝ (Fin 2) → Sq} (hF : ∀ q ∈ J, F q = edgeMap c b q)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ J) :
    ContMDiffWithinAt (𝓡 2) (modelWithCornersEuclideanQuadrant 2) ∞ F J p := by
  have key : ContMDiffWithinAt (𝓡 2) (modelWithCornersEuclideanQuadrant 2) ∞ (edgeMap c b) J
      p := by
    rw [contMDiffWithinAt_iff_target]
    refine ⟨(continuous_edgeMap c b).continuousWithinAt, ?_⟩
    have h0 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 2) => 2 * (q 0 - c) :=
      contDiff_const.mul (((EuclideanSpace.proj (0 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff).sub contDiff_const)
    have hA : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 2) =>
        (WithLp.toLp 2 ![chartCoord (sc (edgeMap c b p)) (2 * (q 0 - c)),
          chartCoord (tc (edgeMap c b p)) b] : EuclideanSpace ℝ (Fin 2)) := by
      rw [contDiff_euclidean]
      intro i
      fin_cases i
      · show ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 2) =>
          chartCoord (sc (edgeMap c b p)) (2 * (q 0 - c))
        unfold chartCoord
        split_ifs
        · exact h0
        · exact contDiff_const.sub h0
      · exact contDiff_const
    exact hA.contMDiff.contMDiffAt.contMDiffWithinAt.congr
      (fun q hq => extChartAt_edgeMap _ b (hJ q hq)) (extChartAt_edgeMap _ b (hJ p hp))
  exact key.congr hF (hF p hp)

/-- The derivative of `q ↦ D q + v` for a diagonal map `D`. -/
theorem hasFDerivAt_diagonalMap_add_const (d : Fin 2 → ℝ) (v x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) => diagonalMap d q + v) (diagonalMap d) x :=
  (diagonalMap d).hasFDerivAt.add_const v

/-- Two derivatives of a map of the plane within a set agree on the tangent cone of the set. -/
theorem eqOn_tangentConeAt_of_hasFDerivWithinAt
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {f' g' : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    {s : Set (EuclideanSpace ℝ (Fin 2))} {x : EuclideanSpace ℝ (Fin 2)}
    (h1 : HasFDerivWithinAt f f' s x) (h2 : HasFDerivWithinAt f g' s x) :
    EqOn f' g' (tangentConeAt ℝ s x) :=
  h1.unique_on h2

/-- The derivative along a segment of a map that agrees with an edge map: the tangent vector
`v` of the segment goes to `(2 v₀, 0)` in the chart at the image point (away from the end
`s = 1`, where the chart reverses the first coordinate). -/
theorem mfderivWithin_of_eq_edgeMap (c : ℝ) (b : unitInterval)
    {J : Set (EuclideanSpace ℝ (Fin 2))} (hJ : ∀ q ∈ J, 2 * (q 0 - c) ∈ Icc (0 : ℝ) 1)
    {F : EuclideanSpace ℝ (Fin 2) → Sq} (hF : ∀ q ∈ J, F q = edgeMap c b q)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ J) (hp1 : 2 * (p 0 - c) < 1)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : segment ℝ p y ⊆ J) {k : ℝ} (hk : k ≠ 0)
    {v : EuclideanSpace ℝ (Fin 2)} (hyv : y - p = k • v) :
    mfderivWithin (𝓡 2) (modelWithCornersEuclideanQuadrant 2) F J p v =
      diagonalMap ![2, 0] v := by
  have hmd : MDifferentiableWithinAt (𝓡 2) (modelWithCornersEuclideanQuadrant 2) F J p :=
    (contMDiffWithinAt_of_eq_edgeMap c b hJ hF hp).mdifferentiableWithinAt (by simp)
  have hD := hmd.hasMFDerivWithinAt.2
  have hset : (extChartAt (𝓡 2) p).symm ⁻¹' J ∩ range (𝓡 2) = J := by
    simp [chartAt_self_eq]
  rw [hset] at hD
  have hW : ∀ q ∈ J, writtenInExtChartAt (𝓡 2) (modelWithCornersEuclideanQuadrant 2) p F q =
      diagonalMap ![2, 0] q + !₂[-(2 * c), chartCoord b b] := by
    intro q hq
    show (chartAt (EuclideanQuadrant 2) (F p)).extend (modelWithCornersEuclideanQuadrant 2)
      (F q) = _
    rw [hF q hq, hF p hp, extend_chartAt_apply, diagonalMap_apply]
    have e1 : chartCoord (sc (edgeMap c b p)) (sc (edgeMap c b q)) = 2 * (q 0 - c) := by
      have h1 : ((sc (edgeMap c b p)) : ℝ) < 1 := by
        rw [sc_edgeMap b (hJ p hp)]
        exact hp1
      rw [chartCoord, if_pos h1, sc_edgeMap b (hJ q hq)]
    have e2 : chartCoord (tc (edgeMap c b p)) (tc (edgeMap c b q)) = chartCoord b b := rfl
    rw [e1, e2]
    ext i
    fin_cases i
    · simp
      ring
    · simp
  have hA : HasFDerivWithinAt
      (writtenInExtChartAt (𝓡 2) (modelWithCornersEuclideanQuadrant 2) p F)
      (diagonalMap ![2, 0]) J (extChartAt (𝓡 2) p p) :=
    (hasFDerivAt_diagonalMap_add_const _ _ p).hasFDerivWithinAt.congr hW (hW p hp)
  have hD' : HasFDerivWithinAt
      (writtenInExtChartAt (𝓡 2) (modelWithCornersEuclideanQuadrant 2) p F)
      (mfderivWithin (𝓡 2) (modelWithCornersEuclideanQuadrant 2) F J p :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) J (extChartAt (𝓡 2) p p) := hD
  have hU : EqOn (mfderivWithin (𝓡 2) (modelWithCornersEuclideanQuadrant 2) F J p :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (diagonalMap ![2, 0])
      (tangentConeAt ℝ J p) := eqOn_tangentConeAt_of_hasFDerivWithinAt hD' hA
  have hcone : k • v ∈ tangentConeAt ℝ J p :=
    hyv ▸ mem_tangentConeAt_of_segment_subset hy
  have hkv : (mfderivWithin (𝓡 2) (modelWithCornersEuclideanQuadrant 2) F J p :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (k • v) =
      diagonalMap ![2, 0] (k • v) := hU hcone
  have e1 := (mfderivWithin (𝓡 2) (modelWithCornersEuclideanQuadrant 2) F J p).map_smul k v
  have e2 := (diagonalMap ![2, 0]).map_smul k v
  have hsm : k • mfderivWithin (𝓡 2) (modelWithCornersEuclideanQuadrant 2) F J p v =
      k • diagonalMap ![2, 0] v :=
    e1.symm.trans (hkv.trans e2)
  exact smul_right_injective (EuclideanSpace ℝ (Fin 2)) hk hsm

/-- On an open horizontal edge of the square, a basis `(e₀, e₁)` with `e₀` pointing outwards and
`e₁ = (d, 0)` along the edge is negative when `d` has the sign opposite to that of the chart
in the second coordinate: `d < 0` on the bottom edge, `d > 0` on the top edge. -/
theorem orientation_eq_of_edge (x : Sq) (hs0 : 0 < (sc x : ℝ)) (hs1 : (sc x : ℝ) < 1)
    (e : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) (d : ℝ) (he : e 1 = !₂[d, 0])
    (hout : ∃ i, extChartAt (modelWithCornersEuclideanQuadrant 2) x x i = 0 ∧ e 0 i < 0)
    (hsd : ((chartSign (tc x) : ℝˣ) : ℝ) * d < 0) :
    e.orientation = ColouredUnitSquare.orientation.neg.toFun x := by
  have he11 : e 0 1 < 0 := by
    obtain ⟨i, hi, hv⟩ := hout
    have hz : extChartAt (modelWithCornersEuclideanQuadrant 2) x x =
        WithLp.toLp 2 ![chartCoord (sc x) (sc x), chartCoord (tc x) (tc x)] :=
      extend_chartAt_apply x x
    rw [hz] at hi
    fin_cases i
    · have h0 : chartCoord (sc x) (sc x) = sc x := by rw [chartCoord, if_pos hs1]
      have h0' : chartCoord (sc x) (sc x) = 0 := hi
      linarith
    · exact hv
  rcases Module.Basis.orientation_eq_or_eq_neg e
    (stdBasis.unitsSMul (chartSigns x)).orientation with h | h
  swap
  · show e.orientation = -(stdBasis.unitsSMul (chartSigns x)).orientation
    rw [h]
    exact (neg_neg e.orientation).symm
  exfalso
  rw [Module.Basis.orientation_eq_iff_det_pos, Module.Basis.det_unitsSMul,
    AlternatingMap.smul_apply, det_stdBasis, he] at h
  revert h
  simp only [Fin.prod_univ_two, chartSigns, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsc : chartSign (sc x) = 1 := by simp [chartSign, hs1]
  rw [hsc, one_mul]
  unfold chartSign at hsd ⊢
  split_ifs at hsd ⊢ <;> simp at hsd ⊢ <;> nlinarith

/-- A point of a horizontal edge of the square that is of corner index `1` is no corner. -/
theorem sc_mem_Ioo_of_cornerIndex_eq_one {x : Sq} (ht : (tc x : ℝ) = 0 ∨ (tc x : ℝ) = 1)
    (h : ChartedSpace.cornerIndex (m := 2) x = 1) : 0 < (sc x : ℝ) ∧ (sc x : ℝ) < 1 := by
  have h' : edgeCount x = 1 := (cornerIndex_eq_edgeCount _).symm.trans h
  rcases (edgeCount_eq_one_iff _).1 h' with ⟨-, h0, h1⟩ | ⟨h0, h1, -⟩
  · rcases ht with ht | ht <;> linarith
  · exact ⟨h0, h1⟩

/-- The chart of the black boundary of the strip: the interval `[3/4, 5/4] × {0}` goes to the
bottom edge and the interval `[7/4, 9/4] × {0}` to the top edge, both from left to right. -/
def stripMap (q : EuclideanSpace ℝ (Fin 2)) : Sq :=
  if q 0 < 3 / 2 then edgeMap (3 / 4) 0 q else edgeMap (7 / 4) 1 q

/-- The inverse of the chart of the strip: `(s, t) ↦ (3/4 + s/2 + t, 0)`. -/
def stripInverse (x : Sq) : EuclideanSpace ℝ (Fin 2) :=
  !₂[3 / 4 + (sc x : ℝ) / 2 + (tc x : ℝ), 0]

/-- The inverse chart of the strip is smooth on the whole square. -/
theorem contMDiff_stripInverse :
    ContMDiff (modelWithCornersEuclideanQuadrant 2) (𝓡 2) ∞ stripInverse := by
  have hG : ContDiff ℝ ∞ fun z : ℝ × ℝ =>
      (!₂[3 / 4 + z.1 / 2 + z.2, 0] : EuclideanSpace ℝ (Fin 2)) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact (contDiff_const.add (contDiff_fst.div_const 2)).add contDiff_snd
    · exact contDiff_const
  exact hG.contMDiff.comp (contMDiff_sc.prodMk_space contMDiff_tc)

/-- On the source interval the chart of the strip is the edge map of the bottom edge. -/
theorem stripMap_of_lt {q : EuclideanSpace ℝ (Fin 2)} (h : q 0 < 3 / 2) :
    stripMap q = edgeMap (3 / 4) 0 q := if_pos h

/-- On the target interval the chart of the strip is the edge map of the top edge. -/
theorem stripMap_of_not_lt {q : EuclideanSpace ℝ (Fin 2)} (h : ¬q 0 < 3 / 2) :
    stripMap q = edgeMap (7 / 4) 1 q := if_neg h

/-- The chart of the strip on the first segment: `(q₀, 0) ↦ (2 (q₀ - 3/4), 0)`. -/
theorem stripMap_left {q : EuclideanSpace ℝ (Fin 2)} (h : 3 / 4 ≤ q 0 ∧ q 0 ≤ 5 / 4) :
    (sc (stripMap q) : ℝ) = 2 * (q 0 - 3 / 4) ∧ tc (stripMap q) = 0 := by
  rw [stripMap_of_lt (by linarith)]
  exact ⟨sc_edgeMap 0 ⟨by linarith, by linarith⟩, rfl⟩

/-- The chart of the strip on the second segment: `(q₀, 0) ↦ (2 (q₀ - 7/4), 1)`. -/
theorem stripMap_right {q : EuclideanSpace ℝ (Fin 2)} (h : 7 / 4 ≤ q 0 ∧ q 0 ≤ 9 / 4) :
    (sc (stripMap q) : ℝ) = 2 * (q 0 - 7 / 4) ∧ tc (stripMap q) = 1 := by
  rw [stripMap_of_not_lt (by linarith)]
  exact ⟨sc_edgeMap 1 ⟨by linarith, by linarith⟩, rfl⟩

/-- A point of the axis in one of the two segments. -/
def twoSegments : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 1 = 0 ∧ (3 / 4 ≤ p 0 ∧ p 0 ≤ 5 / 4 ∨ 7 / 4 ≤ p 0 ∧ p 0 ≤ 9 / 4)}

/-- The chart of the strip maps the two segments onto the bottom and top edges. -/
theorem range_stripMap_twoSegments {B : Set (EuclideanSpace ℝ (Fin 2))}
    (hB : ∀ p, p ∈ B ↔ p ∈ twoSegments) : range (fun p : B => stripMap p.1) = face0 := by
  ext x
  constructor
  · rintro ⟨⟨q, hq⟩, rfl⟩
    rcases ((hB q).1 hq).2 with h | h
    · exact Or.inl (stripMap_left h).2
    · exact Or.inr (stripMap_right h).2
  · have hs := (sc x).2
    rintro (hx | hx)
    · have h : 3 / 4 ≤ (!₂[3 / 4 + (sc x : ℝ) / 2, 0] : EuclideanSpace ℝ (Fin 2)) 0 ∧
          (!₂[3 / 4 + (sc x : ℝ) / 2, 0] : EuclideanSpace ℝ (Fin 2)) 0 ≤ 5 / 4 := by
        constructor <;> simp <;> linarith [hs.1, hs.2]
      refine ⟨⟨_, (hB _).2 ⟨by simp, Or.inl h⟩⟩, ext_coord ?_ ?_⟩
      · rw [(stripMap_left h).1]
        simp
        ring
      · rw [(stripMap_left h).2, show tc x = 0 from hx]
    · have h : 7 / 4 ≤ (!₂[7 / 4 + (sc x : ℝ) / 2, 0] : EuclideanSpace ℝ (Fin 2)) 0 ∧
          (!₂[7 / 4 + (sc x : ℝ) / 2, 0] : EuclideanSpace ℝ (Fin 2)) 0 ≤ 9 / 4 := by
        constructor <;> simp <;> linarith [hs.1, hs.2]
      refine ⟨⟨_, (hB _).2 ⟨by simp, Or.inr h⟩⟩, ext_coord ?_ ?_⟩
      · rw [(stripMap_right h).1]
        simp
        ring
      · rw [(stripMap_right h).2, show tc x = 1 from hx]

/-- The inverse chart undoes the chart of the strip on the two segments. -/
theorem stripInverse_stripMap_of_mem {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ twoSegments) :
    stripInverse (stripMap q) = q := by
  rcases hq.2 with h' | h'
  · have h := stripMap_left h'
    ext i
    fin_cases i <;> simp [stripInverse, h.1, h.2, hq.1]
  · have h := stripMap_right h'
    ext i
    fin_cases i <;> simp [stripInverse, h.1, h.2, hq.1]
    ring

/-- A segment between two points of the horizontal axis stays on the axis, between any bounds
on the first coordinates of its end points. -/
theorem segment_coord {p y z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ segment ℝ p y) {lo hi : ℝ}
    (hp : p 1 = 0) (hy : y 1 = 0) (h1 : lo ≤ p 0) (h2 : p 0 ≤ hi) (h3 : lo ≤ y 0)
    (h4 : y 0 ≤ hi) : z 1 = 0 ∧ lo ≤ z 0 ∧ z 0 ≤ hi := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hp, hy, mul_zero, add_zero]
  have elo : lo = a * lo + b * lo := by rw [← add_mul, hab, one_mul]
  have ehi : hi = a * hi + b * hi := by rw [← add_mul, hab, one_mul]
  refine ⟨trivial, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h3 hb]
  · linarith [mul_le_mul_of_nonneg_left h2 ha, mul_le_mul_of_nonneg_left h4 hb]

/-- The derivative of the chart of the strip within the two segments: a vector `(1, 0)` at an
inner point of the first segment goes to `(2, 0)` in the chart at the image point. -/
theorem mfderivWithin_stripMap_left {B : Set (EuclideanSpace ℝ (Fin 2))}
    (hB : ∀ p, p ∈ B ↔ p ∈ twoSegments) (p : B) (h : 3 / 4 < p.1 0 ∧ p.1 0 < 5 / 4) :
    mfderivWithin (𝓡 2) (modelWithCornersEuclideanQuadrant 2)
      (Function.extend Subtype.val (fun q : B => stripMap q.1) fun _ => stripMap p.1) B p
      (-!₂[1, 0]) = (!₂[-2, 0] : EuclideanSpace ℝ (Fin 2)) := by
  have hlt : p.1 0 < 3 / 2 := by linarith [h.2]
  have hpB := (hB p.1).1 p.2
  have hU : {q : EuclideanSpace ℝ (Fin 2) | q 0 < 3 / 2} ∈ 𝓝 p.1 :=
    (isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const).mem_nhds hlt
  have hJ : ∀ q ∈ B ∩ {q : EuclideanSpace ℝ (Fin 2) | q 0 < 3 / 2},
      2 * (q 0 - 3 / 4) ∈ Icc (0 : ℝ) 1 := by
    rintro q ⟨hq, hq'⟩
    have hq'' : q 0 < 3 / 2 := hq'
    rcases ((hB q).1 hq).2 with h | h
    · exact ⟨by linarith, by linarith⟩
    · linarith [h.1]
  have hy : segment ℝ p.1 (!₂[(3 : ℝ) / 4, 0]) ⊆
      B ∩ {q : EuclideanSpace ℝ (Fin 2) | q 0 < 3 / 2} := by
    intro z hz
    have hc := segment_coord hz (lo := 3 / 4) (hi := 5 / 4) hpB.1 (by simp) h.1.le h.2.le
      (by simp) (by simp; norm_num)
    exact ⟨(hB z).2 ⟨hc.1, Or.inl hc.2⟩, by show z 0 < 3 / 2; linarith [hc.2.2]⟩
  have hyv : (!₂[(3 : ℝ) / 4, 0] : EuclideanSpace ℝ (Fin 2)) - p.1 =
      (p.1 0 - 3 / 4) • (-!₂[(1 : ℝ), 0]) := by
    ext i
    fin_cases i <;> simp [hpB.1]
  have hd := mfderivWithin_of_eq_edgeMap (3 / 4) 0 hJ
    (F := Function.extend Subtype.val (fun q : B => stripMap q.1) fun _ => stripMap p.1)
    (fun q hq => (Subtype.val_injective.extend_apply (fun q : B => stripMap q.1)
      (fun _ => stripMap p.1) ⟨q, hq.1⟩).trans (stripMap_of_lt hq.2))
    ⟨p.2, hlt⟩ (by linarith [h.2]) hy (k := p.1 0 - 3 / 4) (by linarith [h.1]) hyv
  rw [mfderivWithin_inter hU] at hd
  have e : diagonalMap ![2, 0] (-!₂[(1 : ℝ), 0]) = !₂[(-2 : ℝ), 0] := by
    rw [diagonalMap_apply]
    ext i
    fin_cases i <;> simp
  exact hd.trans e

/-- The chart of the strip is smooth within the two segments, and at the points that are no
corners it carries a tangent field that is `-(1, 0)` on the first segment and `(1, 0)` on the
second to a vector that, after an outward vector, is a positive basis for the turned square. -/
theorem stripMap_spec {B : Set (EuclideanSpace ℝ (Fin 2))} (hB : ∀ p, p ∈ B ↔ p ∈ twoSegments)
    {τ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hs : ∀ p ∈ B, p 0 < 3 / 2 → τ p = -!₂[1, 0]) (ht : ∀ p ∈ B, 3 / 2 < p 0 → τ p = !₂[1, 0])
    (p : B) :
    ContMDiffWithinAt (𝓡 2) (modelWithCornersEuclideanQuadrant 2) ∞
        (Function.extend Subtype.val (fun q : B => stripMap q.1) fun _ => stripMap p.1) B p ∧
      (ChartedSpace.cornerIndex (m := 2) (stripMap p.1) = 1 →
        ∀ b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)),
          b 1 = mfderivWithin (𝓡 2) (modelWithCornersEuclideanQuadrant 2)
            (Function.extend Subtype.val (fun q : B => stripMap q.1) fun _ => stripMap p.1)
            B p (τ p) →
          (∃ i, extChartAt (modelWithCornersEuclideanQuadrant 2) (stripMap p.1) (stripMap p.1) i = 0
            ∧ b 0 i < 0) →
          b.orientation = ColouredUnitSquare.orientation.neg.toFun (stripMap p.1)) := by
  have hF : ∀ q ∈ B,
      Function.extend Subtype.val
        (fun q : B => stripMap q.1)
        (fun _ => stripMap p.1) q = stripMap q := fun q hq =>
    Subtype.val_injective.extend_apply
      (fun q : B => stripMap q.1) _ ⟨q, hq⟩
  have hpB := (hB p.1).1 p.2
  by_cases hlt : p.1 0 < 3 / 2
  · have hU : {q : EuclideanSpace ℝ (Fin 2) | q 0 < 3 / 2} ∈ 𝓝 p.1 :=
      (isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const).mem_nhds hlt
    have hJ : ∀ q ∈ B ∩
        {q : EuclideanSpace ℝ (Fin 2) | q 0 < 3 / 2}, 2 * (q 0 - 3 / 4) ∈ Icc (0 : ℝ) 1 := by
      rintro q ⟨hq, hq'⟩
      have hq'' : q 0 < 3 / 2 := hq'
      rcases ((hB q).1 hq).2 with h | h
      · exact ⟨by linarith, by linarith⟩
      · linarith [h.1]
    have hFJ : ∀ q ∈ B ∩
        {q : EuclideanSpace ℝ (Fin 2) | q 0 < 3 / 2},
        Function.extend Subtype.val
          (fun q : B => stripMap q.1)
          (fun _ => stripMap p.1) q = edgeMap (3 / 4) 0 q := fun q hq =>
      (hF q hq.1).trans (stripMap_of_lt hq.2)
    have hpJ : p.1 ∈ B ∩
        {q : EuclideanSpace ℝ (Fin 2) | q 0 < 3 / 2} := ⟨p.2, hlt⟩
    refine ⟨(contMDiffWithinAt_inter hU).1
      (contMDiffWithinAt_of_eq_edgeMap (3 / 4) 0 hJ hFJ hpJ), fun hc b hb hout => ?_⟩
    have hp0 : 3 / 4 ≤ p.1 0 ∧ p.1 0 ≤ 5 / 4 := by
      rcases hpB.2 with h | h
      · exact h
      · linarith [h.1]
    have hx := stripMap_left hp0
    obtain ⟨h0, h1⟩ := sc_mem_Ioo_of_cornerIndex_eq_one (Or.inl (by rw [hx.2]; rfl)) hc
    rw [hx.1] at h0 h1
    have hb' : b 1 = !₂[(-2 : ℝ), 0] := by
      rw [hb, hs p.1 p.2 hlt]
      exact mfderivWithin_stripMap_left hB p ⟨by linarith, by linarith⟩
    refine orientation_eq_of_edge _ (by rw [hx.1]; exact h0) (by rw [hx.1]; exact h1) b (-2)
      hb' hout ?_
    rw [hx.2]
    simp [chartSign]
  · have hp0 : 7 / 4 ≤ p.1 0 ∧ p.1 0 ≤ 9 / 4 := by
      rcases hpB.2 with h | h
      · exact absurd (by linarith [h.2]) hlt
      · exact h
    have hgt : 3 / 2 < p.1 0 := by linarith [hp0.1]
    have hU : {q : EuclideanSpace ℝ (Fin 2) | 3 / 2 < q 0} ∈ 𝓝 p.1 :=
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).mem_nhds hgt
    have hJ : ∀ q ∈ B ∩
        {q : EuclideanSpace ℝ (Fin 2) | 3 / 2 < q 0}, 2 * (q 0 - 7 / 4) ∈ Icc (0 : ℝ) 1 := by
      rintro q ⟨hq, hq'⟩
      have hq'' : 3 / 2 < q 0 := hq'
      rcases ((hB q).1 hq).2 with h | h
      · linarith [h.2]
      · exact ⟨by linarith, by linarith⟩
    have hFJ : ∀ q ∈ B ∩
        {q : EuclideanSpace ℝ (Fin 2) | 3 / 2 < q 0},
        Function.extend Subtype.val
          (fun q : B => stripMap q.1)
          (fun _ => stripMap p.1) q = edgeMap (7 / 4) 1 q := fun q hq =>
      (hF q hq.1).trans (stripMap_of_not_lt (not_lt.2 (le_of_lt hq.2)))
    have hpJ : p.1 ∈ B ∩
        {q : EuclideanSpace ℝ (Fin 2) | 3 / 2 < q 0} := ⟨p.2, hgt⟩
    refine ⟨(contMDiffWithinAt_inter hU).1
      (contMDiffWithinAt_of_eq_edgeMap (7 / 4) 1 hJ hFJ hpJ), fun hc b hb hout => ?_⟩
    have hx := stripMap_right hp0
    obtain ⟨h0, h1⟩ := sc_mem_Ioo_of_cornerIndex_eq_one (Or.inr (by rw [hx.2]; rfl)) hc
    rw [hx.1] at h0 h1
    have hy : segment ℝ p.1 (!₂[(9 : ℝ) / 4, 0]) ⊆
        B ∩
          {q : EuclideanSpace ℝ (Fin 2) | 3 / 2 < q 0} := by
      intro z hz
      have h := segment_coord hz (lo := 7 / 4) (hi := 9 / 4) hpB.1 (by simp) hp0.1 hp0.2
        (by simp; norm_num) (by simp)
      exact ⟨(hB z).2 ⟨h.1, Or.inr h.2⟩, by
        show 3 / 2 < z 0
        linarith [h.2.1]⟩
    have hyv : (!₂[(9 : ℝ) / 4, 0] : EuclideanSpace ℝ (Fin 2)) - p.1 =
        (9 / 4 - p.1 0) • (!₂[(1 : ℝ), 0]) := by
      ext i
      fin_cases i <;> simp [hpB.1]
    have hd := mfderivWithin_of_eq_edgeMap (7 / 4) 1 hJ hFJ hpJ (by linarith) hy
      (k := 9 / 4 - p.1 0) (by linarith) hyv
    rw [mfderivWithin_inter hU] at hd
    have hb' : b 1 = !₂[(2 : ℝ), 0] := by
      rw [hb, ht p.1 p.2 hgt, hd, diagonalMap_apply]
      ext i
      fin_cases i <;> simp
    refine orientation_eq_of_edge _ (by rw [hx.1]; exact h0) (by rw [hx.1]; exact h1) b 2
      hb' hout ?_
    rw [hx.2]
    simp [chartSign]

end OpenClosedStrip
