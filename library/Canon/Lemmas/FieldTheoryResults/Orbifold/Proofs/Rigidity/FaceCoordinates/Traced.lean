/-
A graph of dual shape traced in charts that are once differentiable.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.Shown
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.SystemChange

/-!
# Graphs traced in charts of the tetrahedra

Before coordinates are smooth a graph of dual shape is given in each tetrahedron by a once
differentiable coupon and by framed traces to the faces.  A trace to a common face runs with the
parameter of its ribbon; a trace to a free face may run anew.

## Main definitions

* `FieldTheoryResults.Orbifold.Rigidity.IsTracedBy`: the graph in such charts.
-/

open Set Filter Function CategoryTheory MonoidalCategory
open scoped Manifold ContDiff Topology
open DGGPR DefectTQFT DefectTQFT.TetraSystem DefectTQFT.DualModel RibbonGraphB BordismB
open DefectTQFT.SpecialOrbifoldDatum

noncomputable section

universe w v u

namespace FieldTheoryResults.Orbifold.Rigidity

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}
  {S S' : BordismB.ExtendedSurface} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
  {t : BordismTriangulation W τ τ'}
  (G : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W)
  (ribbonAt : Fin G.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2)

/-- **The graph `G` is traced by the squares `κ` and the framed curves `z`, `n`** in the charts
`T`, the crossing of the ribbon to the face `a` being `v a` away from the coupon and the point
`z a l` being that of the parameter `μ a l`. -/
structure IsTracedBy (couponAt : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3)
    (T : Fin (orbifoldSystem t).card → ℝ × ℝ × ℝ → W.carrier)
    (κ : Fin (orbifoldSystem t).card → ℝ × ℝ → ℝ × ℝ × ℝ)
    (z n : Fin (orbifoldSystem t).card × Fin 4 → ℝ → ℝ × ℝ × ℝ)
    (v : Fin (orbifoldSystem t).card × Fin 4 → ℝ)
    (μ : Fin (orbifoldSystem t).card × Fin 4 → ℝ → ℝ) : Prop where
  /-- The squares are once differentiable. -/
  contDiffOn : ∀ a, ContDiffOn ℝ 1 (κ a) unitSquare
  /-- The squares lie in the open tetrahedra. -/
  mem : ∀ a, ∀ q ∈ unitSquare, κ a q ∈ openTetrahedron
  /-- The squares are upright. -/
  upright : ∀ a, ∀ q ∈ unitSquare, ∀ w : ℝ × ℝ, w ≠ 0 →
    0 < w.1 * (frontView (fderivWithin ℝ (κ a) unitSquare q w)).1 +
      w.2 * (frontView (fderivWithin ℝ (κ a) unitSquare q w)).2
  /-- The squares are the coupons. -/
  coupon : ∀ (h : G.nhd.Nonempty) a, ∀ q ∈ unitSquare,
    G.chart h (G.diagram.plaque (couponAt.symm (orbifoldTet t a)) q) =
      T a (κ a (q.1, if (orbifoldSystem t).positive a then q.2 else 1 - q.2))
  /-- The curves are traces from the squares to the faces. -/
  isLegTrace : ∀ a, IsLegTrace (κ a.1 '' unitSquare) a.2 (v a) (z a) (n a)
  /-- The crossings are inside the ribbons, where the two sides meet. -/
  crossing : ∀ a, v a ≤ 1 ∧ ∀ b, (orbifoldSystem t).mate a = some b → v a + v b = 1 ∧ v a < 1
  /-- The crossing of a free face is the free end. -/
  free : ∀ a, (orbifoldSystem t).mate a = none → v a = 1
  /-- The parameters run forwards from the coupon to the crossing. -/
  parameter : ∀ a, ContinuousOn (μ a) (Icc 0 (v a)) ∧ StrictMonoOn (μ a) (Icc 0 (v a)) ∧
    μ a 0 = 0 ∧ μ a (v a) = v a
  /-- Towards a common face the parameter is that of the ribbon. -/
  parameter_eq : ∀ a b, (orbifoldSystem t).mate a = some b → ∀ l ∈ Icc 0 (v a), μ a l = l
  /-- The points are those of the ribbons, up to a common face included. -/
  point : ∀ (h : G.nhd.Nonempty) a, ∀ l ∈ Icc 0 (v a), μ a l < 1 →
    T a.1 (z a l) =
      G.chart h (G.diagram.strand (legRibbon G ribbonAt a) (legParam G ribbonAt a (μ a l)))
  /-- The velocities point as those of the ribbons. -/
  velocity : ∀ (h : G.nhd.Nonempty) a, ∀ l ∈ Ico 0 (v a), ∃ c > (0 : ℝ),
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T a.1) (z a l) (derivWithin (z a) (Icc 0 (v a)) l) :
        EuclideanSpace ℝ (Fin (2 + 1))) =
      c • (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart h)
        (G.diagram.strand (legRibbon G ribbonAt a) (legParam G ribbonAt a (μ a l)))
        (deriv (fun l => G.diagram.strand (legRibbon G ribbonAt a) (legParam G ribbonAt a l))
          (μ a l)) : EuclideanSpace ℝ (Fin (2 + 1)))
  /-- The framings are those of the ribbons. -/
  framing : ∀ (h : G.nhd.Nonempty) a, ∀ l ∈ Ico 0 (v a),
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T a.1) (z a l) (n a l) :
        EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart h)
        (G.diagram.strand (legRibbon G ribbonAt a) (legParam G ribbonAt a (μ a l)))
        (G.diagram.framing (legRibbon G ribbonAt a) (legParam G ribbonAt a (μ a l)))

end FieldTheoryResults.Orbifold.Rigidity

end
