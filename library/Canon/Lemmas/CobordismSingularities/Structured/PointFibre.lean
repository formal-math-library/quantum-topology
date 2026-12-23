import Canon.CobordismSingularities.Structured.Product
import Canon.Lemmas.CobordismSingularities.Structured.SimpleData
import Canon.Lemmas.Bordism.Higher.FramedPoint

/-!
# The smoothed fibre over a point

The datum in dimension one with a point as link has one frame, and its fibre, left at the origin,
is a smoothing.  The product of the framed point with this fibre is not empty.

## Main definitions

* `CobordismSingularities.SimpleData.restFrame`: the frame with the fibre at rest.
* `CobordismSingularities.SimpleData.pointCell`: the framed point among the suspended bordisms.

## Main results

* `CobordismSingularities.SimpleData.nonempty_product_pointCell`: their product has a point.
-/

namespace CobordismSingularities.SimpleData

open CategoryTheory MonoidalCategory Simplicial Opposite Bundle HigherBord HigherCat

open scoped ContDiff

/-- The frame of the bundle of rank `0` under the point. -/
noncomputable def onlyFrame : pointDatum.TopFrame :=
  OrthonormalFrameB.mk PUnit.unit (EuclideanSpace.basisFun _ ℝ)

/-- The group of rotations of the bundle of rank `0` is trivial. -/
theorem rotation_eq_one (g : Matrix.orthogonalGroup (Fin (1 - (0 + 1))) ℝ) : g = 1 :=
  Subtype.ext (Matrix.ext fun a => absurd a.isLt (by omega))

/-- The fibre left at the origin. -/
def restingGraph (l : ℕ) : SmoothingGraph 0 l := fun _ => {w | w.1.2 = 0 ∧ w.2 = 0}

/-- The fibre at the origin is a smoothing. -/
theorem isSmoothing_restingGraph :
    pointDatum.IsSmoothing (ContinuousMap.const _ onlyFrame) (restingGraph 0) := by
  refine ⟨fun j => ?_, ?_⟩
  · obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    have hD : pointDatum.smoothingDomain (ContinuousMap.const _ onlyFrame) 0 =
        {p : ExtSimplex 0 × PointVector | p.2 = 0} :=
      Set.ext fun p => linkVectors_pointShape _ p.2
    rw [hD]
    refine ⟨fun _ => (0 : PointVector), ?_, continuousOn_const, fun p hp q hq h => ?_,
      fun _ _ _ => ⟨rfl, rfl⟩,
      fun s₀ => ⟨Set.univ, isOpen_univ, trivial, 0, 0, fun _ _ => 0,
        isSmoothFamily_origin _ 0 0, fun p hp _ => ?_⟩⟩
    · ext w
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨w.1, h1, Prod.ext rfl h2.symm⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨hp, rfl⟩
    · exact Prod.ext (congrArg Prod.fst h :) (Eq.trans hp hq.symm)
    · have e : ∀ v : Fin 0 → ℝ, extendZero 0 v = 0 := fun v =>
        funext fun i => by simp [extendZero]
      exact ⟨0, 0, Eq.trans hp (Prod.ext (e 0).symm (e 0).symm),
        Prod.ext (funext fun i => by simp [extendZero]) (funext fun i => by simp [extendZero])⟩
  · refine (StructuredShape.isTuple_zero_iff _ _ _ _).2 ?_
    have hI : StructuredSingularityDatum.linkIntervalsOver 1 0 0 = linkIntervals 1 0 :=
      funext fun d =>
      (congrArg (linkIntervals 1 0 d).spatial
        (funext fun _ => Subsingleton.elim _ _ : (fun _ : Fin 1 => (0 : Fin 1)) = id)).trans
          (IntSimplex.spatial_id _)
    have e : pointDatum.smoothedCylinder (ContinuousMap.const (ExtSimplex 0) onlyFrame)
        (restingGraph 0) 0 = pointShape.frameCylinder 0 onlyFrame 0 := by
      ext z
      constructor
      · rintro ⟨hb, hh, e, ⟨he, he'⟩, b, v, hv, hl⟩
        refine ⟨hI ▸ hb, hh, b, v, hv, ?_⟩
        have : e = (z.1.1.1, z.1.2.1) := Eq.trans he he'.symm
        rw [this] at hl
        exact hl
      · rintro ⟨hb, hh, b, v, hv, hl⟩
        have h1 : (z.1.1.1, z.1.2.1) = (0 : PointVector) := hl.1
        exact ⟨hI.symm ▸ hb, hh, _, ⟨h1, h1⟩, b, v, hv, hl⟩
    rw [hI]
    show IsBundleStratum 0 _ fun _ : Fin 1 => _
    rw [e]
    exact (StructuredShape.isStratified_zero_iff _ _ _ _).1
        (pointDatum.isLink (Fin.last 0) onlyFrame)

/-- The only frame with its fibre at rest. -/
noncomputable def restFrame : pointDatum.smoothFrames _⦋0⦌ :=
  ⟨(ContinuousMap.const _ onlyFrame, restingGraph 0), isSmoothing_restingGraph⟩

/-- The framed point as a simplex of the suspension in no direction. -/
noncomputable def pointCell :
    ((framedSuspension 0 0 pointDatum.length_eq ⋙ Mod.forget _).obj
      ((1 : ℕ), op (morphismIndex 1 0))) _⦋0⦌ :=
  ⟨(𝟙 _, ((PBordFrGamma 1 1).obj (1 : ℕ)).map
      (Quiver.Hom.op fun _ => SimplexCategory.const _ _ 0) |>.app _ (PBordFrGamma.point 1)),
    fun h => by obtain ⟨j, hj, -⟩ := h; exact absurd hj (Nat.not_lt_zero _)⟩

/-- The framed point has a point. -/
theorem exists_mem_pointCell :
    ∃ y : GraphInf (EuclideanSpace ℝ (Fin 1)) (Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 0,
      y ∈ pointCell.1.2.1.2 (0 : Fin 1) := by
  let y : GraphInf (EuclideanSpace ℝ (Fin 1)) (Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 0 :=
    (((0, ((fun _ => 1 / 2), ExtSimplex.vertex 0)), (0, 0)), ⟨PUnit.unit, 0⟩)
  have hy : y ∈ (PBordFrGamma.point 1).1.2 0 := by
    refine (PBordFrGamma.mem_point_graph 1 y).2 ?_
    refine ⟨rfl, fun i => ?_, rfl, ?_⟩
    · norm_num [y]
    · simp [y]
  have hy' : y ∈ pointCell.1.2.1.2 (0 : Fin 1) := by
    refine ⟨hy, fun i => ?_⟩
    norm_num [y, IntSimplex.reindex, PBordFrGamma.point, IntSimplex.unitFamily, boxFamily,
      SimplexCategory.const]
  exact ⟨y, hy'⟩

/-- The product of the framed point with the fibre has a point. -/
theorem nonempty_product_pointCell :
    (((pointDatum.product.1.app ((1 : ℕ), op (morphismIndex 1 0))).app (op ⦋0⦌)
      (pointCell, restFrame)).1.2.1 0 0).Nonempty := by
  obtain ⟨y, hy'⟩ := exists_mem_pointCell
  refine ⟨(productVector (n := 1) (k := 0) (bodySlotEmb 0) y.1 0,
      (⟨PUnit.unit, WithLp.toLp 2 fun _ => (splitLast (d := 0) y.2.snd).1⟩ :
        (pointShape.bundle 0).Total)), y, hy', 0, 0, ⟨rfl, rfl⟩, ?_, rfl, rfl⟩
  rfl

end CobordismSingularities.SimpleData
