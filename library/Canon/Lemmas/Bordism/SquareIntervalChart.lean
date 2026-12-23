import Canon.Lemmas.Bordism.OpenClosedStrip

/-!
# Interval charts of the horizontal edges of the unit square

The standard interval of the plane, the segment from `(3/4, 0)` to `(5/4, 0)`, parametrises each
horizontal edge of the unit square from left to right. This file records the derivative of these
charts, the sign rule that decides when a basis `(outward vector, tangent vector)` at a point of
a horizontal edge is positive, and the two vertical squeezes of the square onto its lower and
its upper half.

* `OpenClosedStrip.intervalChart`: the chart of the edge `{t = b}`.
* `OpenClosedStrip.orientation_eq_iff_of_outward_first`: the sign rule.
* `OpenClosedStrip.intervalChart_orientation_iff`: the sign rule for the interval charts.
* `OpenClosedStrip.squeeze`: the vertical squeezes.
-/

open Set Topology Manifold SquareTwoBordism ColouredUnitSquare
open scoped ContDiff

noncomputable section

namespace OpenClosedStrip

/-- The chart of the horizontal edge `{t = b}` of the unit square by the standard interval:
the point `(x, 0)` with `3/4 ≤ x ≤ 5/4` goes to `(2 (x - 3/4), b)`. -/
def intervalChart (b : unitInterval) (p : stdOneManifold 0 ![1]) : Sq :=
  edgeMap (3 / 4) b p.1

/-- On the standard interval the parameter `2 (x - 3/4)` lies in `[0, 1]`. -/
theorem intervalParam_mem {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ stdOneManifold 0 ![1]) :
    2 * (q 0 - 3 / 4) ∈ Icc (0 : ℝ) 1 := by
  have h := (mem_stdOneManifold_interval 0 q).1 hq
  norm_num at h
  exact ⟨by linarith [h.2.1], by linarith [h.2.2]⟩

/-- The first coordinate of the interval chart. -/
theorem sc_intervalChart (b : unitInterval) (p : stdOneManifold 0 ![1]) :
    (sc (intervalChart b p) : ℝ) = 2 * (p.1 0 - 3 / 4) :=
  sc_edgeMap b (intervalParam_mem p.2)

/-- The second coordinate of the interval chart. -/
theorem tc_intervalChart (b : unitInterval) (p : stdOneManifold 0 ![1]) :
    tc (intervalChart b p) = b := rfl

/-- Every point of the edge `{t = b}` is in the image of the interval chart. -/
theorem exists_intervalChart_eq (b s : unitInterval) :
    ∃ p : stdOneManifold 0 ![1], intervalChart b p = pt s b := by
  have hs0 := s.2.1
  have hs1 := s.2.2
  have hp : (!₂[(s : ℝ) / 2 + 3 / 4, 0] : EuclideanSpace ℝ (Fin 2)) ∈ stdOneManifold 0 ![1] := by
    rw [mem_stdOneManifold_interval]
    refine ⟨by simp, ?_, ?_⟩ <;> simp <;> linarith
  refine ⟨⟨_, hp⟩, ext_coord ?_ rfl⟩
  rw [sc_intervalChart]
  show 2 * ((!₂[(s : ℝ) / 2 + 3 / 4, 0] : EuclideanSpace ℝ (Fin 2)) 0 - 3 / 4) = s
  simp
  ring

/-- Extended to the plane by any constant, the interval chart is the edge map on the standard
interval. -/
theorem extend_intervalChart (b : unitInterval) (x : Sq) {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ stdOneManifold 0 ![1]) :
    Function.extend Subtype.val (intervalChart b) (fun _ => x) q = edgeMap (3 / 4) b q :=
  Subtype.val_injective.extend_apply (intervalChart b) (fun _ => x) ⟨q, hq⟩

/-- The derivative of the interval chart along the interval: away from the right end, the
vector `(ε, 0)` goes to `(2 ε, 0)` in the chart of the square at the image point. -/
theorem mfderivWithin_extend_intervalChart (b : unitInterval) (p : stdOneManifold 0 ![1])
    (hp0 : 0 < (sc (intervalChart b p) : ℝ)) (hp1 : (sc (intervalChart b p) : ℝ) < 1) (ε : ℝ) :
    mfderivWithin (𝓡 2) (modelWithCornersEuclideanQuadrant 2)
        (Function.extend Subtype.val (intervalChart b) fun _ => intervalChart b p)
        (stdOneManifold 0 ![1]) p !₂[ε, 0] = !₂[2 * ε, 0] := by
  rw [sc_intervalChart] at hp0 hp1
  have hpm := (mem_stdOneManifold_interval 0 p.1).1 p.2
  norm_num at hpm
  have hy : (!₂[(3 : ℝ) / 4, 0] : EuclideanSpace ℝ (Fin 2)) ∈ stdOneManifold 0 ![1] := by
    rw [mem_stdOneManifold_interval]
    norm_num
  have hseg : segment ℝ p.1 (!₂[(3 : ℝ) / 4, 0] : EuclideanSpace ℝ (Fin 2)) ⊆
      stdOneManifold 0 ![1] := by
    intro z hz
    obtain ⟨u, w, hu, hw, huw, rfl⟩ := hz
    rw [mem_stdOneManifold_interval]
    norm_num
    refine ⟨by simp [hpm.1], ?_, ?_⟩
    · have : 0 ≤ u * (p.1 0 - 3 / 4) := mul_nonneg hu (by linarith)
      have hw' : w = 1 - u := by linarith
      rw [hw']
      nlinarith
    · have : 0 ≤ w * (5 / 4 - 3 / 4 : ℝ) := mul_nonneg hw (by norm_num)
      have hu' : u = 1 - w := by linarith
      rw [hu']
      nlinarith [mul_nonneg hu (show (0 : ℝ) ≤ 5 / 4 - p.1 0 by linarith)]
  have hk : (3 / 4 - p.1 0 : ℝ) ≠ 0 := by linarith
  have hyv : (!₂[(3 : ℝ) / 4, 0] : EuclideanSpace ℝ (Fin 2)) - p.1 =
      (3 / 4 - p.1 0 : ℝ) • (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) := by
    ext i
    fin_cases i <;> simp [hpm.1]
  have h1 := mfderivWithin_of_eq_edgeMap (3 / 4) b (J := stdOneManifold 0 ![1])
    (fun q hq => intervalParam_mem hq)
    (F := Function.extend Subtype.val (intervalChart b) fun _ => intervalChart b p)
    (fun q hq => extend_intervalChart b _ hq) p.2 hp1 hseg hk hyv
  have hε : (!₂[ε, 0] : EuclideanSpace ℝ (Fin 2)) = ε • (!₂[(1 : ℝ), 0] :
      EuclideanSpace ℝ (Fin 2)) := by
    ext i
    fin_cases i <;> simp
  have e1 := (mfderivWithin (𝓡 2) (modelWithCornersEuclideanQuadrant 2)
    (Function.extend Subtype.val (intervalChart b) fun _ => intervalChart b p)
    (stdOneManifold 0 ![1]) p).map_smul ε (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))
  have e2 : ε • diagonalMap ![2, 0] (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) =
      (!₂[2 * ε, 0] : EuclideanSpace ℝ (Fin 2)) := by
    rw [diagonalMap_apply]
    ext i
    fin_cases i <;> simp
    ring
  rw [hε]
  exact e1.trans ((congrArg (fun w : EuclideanSpace ℝ (Fin 2) => ε • w) h1).trans e2)

/-- The sign rule with the outward vector first: at a point of an open horizontal edge of the
square, a basis `(e₀, e₁)` with `e₀` pointing outwards and `e₁ = (d, 0)` along the edge is
positive exactly when `d` has the sign of the chart in the second coordinate: `d > 0` on the
bottom edge and `d < 0` on the top edge. -/
theorem orientation_eq_iff_of_outward_first (x : Sq) (hs0 : 0 < (sc x : ℝ))
    (hs1 : (sc x : ℝ) < 1) (e : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) (d : ℝ)
    (he : e 1 = !₂[d, 0])
    (hout : EuclideanQuadrant.IsOutward
      (extChartAt (modelWithCornersEuclideanQuadrant 2) x x) (e 0)) :
    e.orientation = ColouredUnitSquare.orientation.toFun x ↔
      0 < ((chartSign (tc x) : ℝˣ) : ℝ) * d := by
  have he01 : e 0 1 < 0 := by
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
  show e.orientation = (stdBasis.unitsSMul (chartSigns x)).orientation ↔ _
  rw [eq_comm, Module.Basis.orientation_eq_iff_det_pos, Module.Basis.det_unitsSMul,
    AlternatingMap.smul_apply, det_stdBasis, he]
  simp only [Fin.prod_univ_two, chartSigns, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsc : chartSign (sc x) = 1 := by simp [chartSign, hs1]
  rw [hsc, one_mul]
  unfold chartSign
  split_ifs <;> simp <;> constructor <;> intro h <;> nlinarith

/-- At a point of a horizontal edge of the square the vector `(0, -1)` of the chart points out
of the square. -/
theorem isOutward_down (x : Sq) (ht : tc x = 0 ∨ tc x = 1) :
    EuclideanQuadrant.IsOutward (extChartAt (modelWithCornersEuclideanQuadrant 2) x x)
      (!₂[(0 : ℝ), -1] : EuclideanSpace ℝ (Fin 2)) := by
  refine ⟨1, ?_, by simp⟩
  have hz : extChartAt (modelWithCornersEuclideanQuadrant 2) x x =
      WithLp.toLp 2 ![chartCoord (sc x) (sc x), chartCoord (tc x) (tc x)] :=
    extend_chartAt_apply x x
  rw [hz]
  rcases ht with h | h <;> simp [h, chartCoord]

/-- A basis of the plane whose first vector is `(0, -1)` and whose second vector is `(d, 0)`. -/
theorem exists_basis_down_along {d : ℝ} (hd : d ≠ 0) :
    ∃ e : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)),
      e 0 = !₂[(0 : ℝ), -1] ∧ e 1 = !₂[d, 0] := by
  refine ⟨(stdBasis.reindex (Equiv.swap 0 1)).unitsSMul ![-1, Units.mk0 d hd], ?_, ?_⟩
  · rw [Module.Basis.unitsSMul_apply]
    ext i
    fin_cases i <;> simp [stdBasis, Units.smul_def]
  · rw [Module.Basis.unitsSMul_apply]
    ext i
    fin_cases i <;> simp [stdBasis, Units.smul_def]

/-- The sign rule for the interval charts: at a point of the edge `{t = b}` that is no corner,
the bases `(outward vector, image of (ε, 0))` are positive for the orientation of the square
exactly when `ε` has the sign of the chart at `b`: `ε > 0` on the bottom edge, `ε < 0` on the
top edge. -/
theorem intervalChart_orientation_iff {S : Type} (l r : S) (b : unitInterval)
    (hb : b = 0 ∨ b = 1) (p : stdOneManifold 0 ![1])
    (hp : ChartedSpace.cornerIndex (m := 2) (intervalChart b p) = 1) {ε : ℝ} (hε : ε ≠ 0) :
    (∀ e : Module.Basis (Fin 2) ℝ
        (TangentSpace (modelWithCornersEuclideanQuadrant 2) (intervalChart b p)),
      EuclideanQuadrant.IsOutward (extChartAt (modelWithCornersEuclideanQuadrant 2)
        (intervalChart b p) (intervalChart b p)) (e 0) →
      e 1 = mfderivWithin (𝓡 2) (modelWithCornersEuclideanQuadrant 2)
        (Function.extend Subtype.val (intervalChart b) fun _ => intervalChart b p)
        (stdOneManifold 0 ![1]) p !₂[ε, 0] →
      e.orientation = (square l r).orientation.toFun (intervalChart b p)) ↔
    0 < ((chartSign b : ℝˣ) : ℝ) * ε := by
  have ht : ((tc (intervalChart b p) : unitInterval) : ℝ) = 0 ∨
      ((tc (intervalChart b p) : unitInterval) : ℝ) = 1 := by
    rw [tc_intervalChart]
    rcases hb with h | h <;> simp [h]
  obtain ⟨h0, h1⟩ := sc_mem_Ioo_of_cornerIndex_eq_one ht hp
  have hD := mfderivWithin_extend_intervalChart b p h0 h1 ε
  constructor
  · intro h
    obtain ⟨e, e0, e1⟩ := exists_basis_down_along (d := 2 * ε) (mul_ne_zero two_ne_zero hε)
    have hout : EuclideanQuadrant.IsOutward (extChartAt (modelWithCornersEuclideanQuadrant 2)
        (intervalChart b p) (intervalChart b p)) (e 0) := by
      rw [e0]
      exact isOutward_down _ hb
    have h2 := (orientation_eq_iff_of_outward_first _ h0 h1 e (2 * ε) e1 hout).1
      (h e hout (e1.trans hD.symm))
    rw [tc_intervalChart] at h2
    nlinarith
  · intro h e hout he1
    refine (orientation_eq_iff_of_outward_first _ h0 h1 e (2 * ε) (he1.trans hD) hout).2 ?_
    rw [tc_intervalChart]
    nlinarith

/-- The middle of each horizontal edge is a point of the interval chart that is no corner. -/
theorem exists_cornerIndex_intervalChart_eq_one (b : unitInterval) (hb : b = 0 ∨ b = 1) :
    ∃ p : stdOneManifold 0 ![1],
      ChartedSpace.cornerIndex (m := 2) (intervalChart b p) = 1 := by
  obtain ⟨p, hp⟩ := exists_intervalChart_eq b half
  refine ⟨p, ?_⟩
  rw [hp, cornerIndex_eq_edgeCount, edgeCount_eq_one_iff]
  refine Or.inr ⟨by norm_num [sc, pt, half], by norm_num [sc, pt, half], ?_⟩
  rcases hb with h | h <;> simp [h, tc, pt]

/-- The vertical squeeze of the unit square onto a half of it: `(s, t) ↦ (s, t / 2 + d)`,
clamped to the square. For `d = 0` it is the inclusion of the square as the lower half, for
`d = 1/2` the inclusion as the upper half. -/
def squeeze (d : ℝ) (p : Sq) : Sq := pt (sc p) (projIcc 0 1 zero_le_one ((tc p : ℝ) / 2 + d))

/-- A squeeze keeps the first coordinate. -/
theorem sc_squeeze (d : ℝ) (p : Sq) : sc (squeeze d p) = sc p := rfl

/-- The second coordinate of a squeeze. -/
theorem tc_squeeze {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 2) (p : Sq) :
    (tc (squeeze d p) : ℝ) = (tc p : ℝ) / 2 + d := by
  have h0 := (tc p).2.1
  have h1 := (tc p).2.2
  show ((projIcc (0 : ℝ) 1 zero_le_one ((tc p : ℝ) / 2 + d) : unitInterval) : ℝ) = _
  rw [projIcc_of_mem _ ⟨by linarith, by linarith⟩]

/-- The top edge of the lower half is the bottom edge of the upper half. -/
theorem squeeze_top_eq_squeeze_bottom (s : unitInterval) :
    squeeze 0 (pt s 1) = squeeze (1 / 2) (pt s 0) := by
  refine ext_coord rfl ?_
  rw [tc_squeeze le_rfl (by norm_num), tc_squeeze (by norm_num) le_rfl]
  simp [tc, pt]

/-- The two squeezes agree along the interval charts of the top and of the bottom edge. -/
theorem squeeze_intervalChart (p : stdOneManifold 0 ![1]) :
    squeeze 0 (intervalChart 1 p) = squeeze (1 / 2) (intervalChart 0 p) :=
  squeeze_top_eq_squeeze_bottom _

end OpenClosedStrip
