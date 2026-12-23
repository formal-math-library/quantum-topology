/-
The figures of dual graphs, from regular coordinates of their shapes.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.Assembly
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualGluing.Exponents
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualGluing.Systems
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.OwnerLabel
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.Assembly.Figures

/-!
# Dual graphs have the figures of their systems

A graph of dual shape has regular coordinates when a change of the space, the end of smoothing
tracks at the boundary, carries the system of its triangulation to one in whose charts, smooth
along them, it shows squares and traces of legs and meets the seams at its crossings.  Where this
holds of every shape, dual graphs have the figures of their systems.

## Main definitions

* `FieldTheoryResults.Orbifold.Rigidity.HasRegularCoordinates`: the coordinates.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.hasFigures_of_regularCoordinates`: the figures of the systems.
-/

open Set Function Filter CategoryTheory MonoidalCategory
open scoped Manifold ContDiff Topology
open DGGPR DefectTQFT DefectTQFT.TetraSystem DefectTQFT.DualModel RibbonGraphB BordismB
open DefectTQFT.SpecialOrbifoldDatum

noncomputable section

universe w v u

namespace FieldTheoryResults.Orbifold.Rigidity

/-- **Regular coordinates of a graph of dual shape**: a change `e` of the system of `t` in whose
charts, regular along them and at the faces, the graph shows squares and traces of legs and
crosses at the seams, `e` being at the boundary the end of smoothing tracks that keep the marks. -/
def HasRegularCoordinates {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}
    {S S' : BordismB.ExtendedSurface} {W : BordismB S.surface S'.surface}
    {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
    {t : BordismTriangulation W τ τ'}
    (G : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W)
    (ribbonAt : Fin G.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2)
    (couponAt : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3) : Prop :=
  ∃ (e : W.carrier ≃ₜ W.carrier)
    (hB : e '' (𝓡∂ (2 + 1)).boundary W.carrier = (𝓡∂ (2 + 1)).boundary W.carrier)
    (q : ℝ → S.surface.carrier → S.surface.carrier)
    (q' : ℝ → S'.surface.carrier → S'.surface.carrier)
    (κ : Fin (orbifoldSystem t).card → ℝ × ℝ → ℝ × ℝ × ℝ)
    (γ f : Fin (orbifoldSystem t).card → Fin 4 → ℝ → ℝ × ℝ × ℝ)
    (v : Fin (orbifoldSystem t).card × Fin 4 → ℝ),
    (IsSmoothingTrack (halfDualSurface D S τ) q ∧ IsSmoothingTrack (halfDualSurface D S' τ') q' ∧
      (∀ y, e (W.inEnd y) = W.inEnd (q 1 y)) ∧ (∀ y, e (W.outEnd y) = W.outEnd (q' 1 y)) ∧
      ∀ a, (orbifoldSystem t).mate a = none →
        ((orbifoldSystem t).map e hB).legFrame a 1 = (orbifoldSystem t).legFrame a 1) ∧
    (∀ a b, (orbifoldSystem t).mate a = some b →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞
        (((orbifoldSystem t).map e hB).sew a b) 0) ∧
    (∀ a, (orbifoldSystem t).mate a = none → ∃ δ > 0,
      (∃ g : ℝ × ℝ → S.surface.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
        ∀ u v s : ℝ, |u| < δ → |v| < δ → 0 ≤ s → s < δ →
          ((orbifoldSystem t).map e hB).chart a.1 (inward a.2 u v s) =
            W.inCollar (Manifold.halfLineMk s, g (u, v))) ∨
      ∃ g : ℝ × ℝ → S'.surface.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
        ∀ u v s : ℝ, |u| < δ → |v| < δ → 0 ≤ s → s < δ →
          ((orbifoldSystem t).map e hB).chart a.1 (inward a.2 u v s) =
            W.outCollar (Manifold.halfLineMk s, g (u, v))) ∧
    IsShownBy G ribbonAt couponAt ((orbifoldSystem t).map e hB).chart κ γ f v ∧
    (∀ a, ∀ p ∈ κ a '' unitSquare ∪ ⋃ j, γ a j '' Ico (0 : ℝ) 1,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞
          (((orbifoldSystem t).map e hB).chart a) p ∧
        (if (orbifoldSystem t).positive a then
            Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation
          else -Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
            W.orientation (((orbifoldSystem t).map e hB).chart a) p) ∧
    ∀ (hn : G.nhd.Nonempty) a b, (orbifoldSystem t).mate a = some b →
      (orbifoldSystem t).outgoing a = true →
      pointRays (G.chart hn) (G.diagram.strand (legRibbon G ribbonAt a)
            (legParam G ribbonAt a (v a)))
          (outward (G.diagram.graph.dir (legRibbon G ribbonAt a)) •
            deriv (G.diagram.strand (legRibbon G ribbonAt a)) (legParam G ribbonAt a (v a)))
          (G.diagram.framing (legRibbon G ribbonAt a) (legParam G ribbonAt a (v a))) () =
        pointRays (((orbifoldSystem t).map e hB).sew a b) 0 (0, 0, 1) (1, 0, 0) ()

/-- **Dual graphs have the figures of their systems** where graphs of dual shape have regular
coordinates. -/
theorem hasFigures_of_regularCoordinates {k : Type v} [Field k] [IsAlgClosed k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
    [RigidCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {r : k}
    {D : SpecialOrbifoldDatum k θ} (Z : RTTheory k θ r) (hθ : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ)
    (hcoord : ∀ {S S' : BordismB.ExtendedSurface} {W : BordismB S.surface S'.surface}
      {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
      {t : BordismTriangulation W τ τ'}
      {G : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W}
      {ribbonAt : Fin G.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2}
      {couponAt : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3},
      IsDualShape t G ribbonAt couponAt → HasRegularCoordinates G ribbonAt couponAt) :
    HasFigures D Z := by
  intro S S' W τ τ' t G hG
  obtain ⟨ribbonAt, couponAt, hs, owner, ho, hc⟩ := isDualGraph_iff.1 hG
  obtain ⟨e, hB, q, q', κ, γ, f, v, ⟨hq, hq', hin, hout, hleg⟩, hsew, hcol, hshown, hreg,
    hcross⟩ := hcoord hs
  have hlabel : ∀ c, Arrow.mk (G.diagram.colouring.coupon c) = Arrow.mk
      ((orbifoldData D t (ownerExponent t owner)).coupon ((orbifoldTet t).symm (couponAt c))) :=
    fun c => by rw [hc, tetrahedronLabel_eq, orbifoldData_coupon, Equiv.apply_symm_apply]
  obtain ⟨G₀, hfig, hmap⟩ := exists_isGraphMap_of_isShownBy Z hθ hr hs.hasDualLegs
    (orbifoldData D t (ownerExponent t owner)) (fun _ => hs.colour _) hlabel
    (hfin := (halfDualSurface D S τ).finite_marks) (hinj := (halfDualSurface D S τ).injOn_pt)
    (sameRays_halfDualSurface D S τ).symm
    (hfin' := (halfDualSurface D S' τ').finite_marks) (hinj' := (halfDualSurface D S' τ').injOn_pt)
    (sameRays_halfDualSurface D S' τ').symm hq hq' hin hout
    ((hasSmoothEnds_datumData D t _).marksMatch.map_of_legFrame_eq e hB hleg) hsew hcol hshown hreg
    hcross W.weight
  exact ⟨_, G₀, hasDualWeights_ownerExponent t ho, hfig, hmap⟩

end FieldTheoryResults.Orbifold.Rigidity

end
