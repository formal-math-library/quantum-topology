/-
Graphs of which some tetrahedra show pieces.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.Assembly.ShownGraph

/-!
# Graphs that show pieces in some tetrahedra

While the legs of a graph shown in regular coordinates are straightened, tetrahedron by
tetrahedron, it shows pieces in those done and traces of legs in the others.

## Main definitions

* `FieldTheoryResults.Orbifold.Rigidity.IsPartlyPieced`: these graphs.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.isPartlyPieced_of_isShownBy`: none is done.
* `FieldTheoryResults.Orbifold.Rigidity.IsPartlyPieced.isPiecedBy`: all are done.
* `FieldTheoryResults.Orbifold.Rigidity.deriv_strand_legParam`: velocities away from a coupon.
-/

open Set Function Filter CategoryTheory MonoidalCategory
open scoped Manifold ContDiff Topology
open DGGPR DefectTQFT DefectTQFT.TetraSystem DefectTQFT.DualModel RibbonGraphB BordismB
open DefectTQFT.SpecialOrbifoldDatum

noncomputable section

universe v u

namespace FieldTheoryResults.Orbifold.Rigidity

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {R R' : DecoratedSurface C} {W : BordismB R.surface R'.surface}
  {F F' : BordismB.ClosedOrientedManifold 2} {X : BordismB F F'} {τ : OrderedTriangulation F}
  {τ' : OrderedTriangulation F'} {t : BordismTriangulation X τ τ'}

/-- **The graph `G` shows pieces in the tetrahedra of `done`** and traces of legs in the others,
in the charts `T`, regular at them, with its crossings where `sew` says. -/
structure IsPartlyPieced
    (G : CobordismGraph (S := R) (S' := R') W)
    (ribbonAt : Fin G.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2)
    (couponAt : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3)
    (T : Fin (orbifoldSystem t).card → ℝ × ℝ × ℝ → W.carrier)
    (sew : Fin (orbifoldSystem t).card × Fin 4 → Fin (orbifoldSystem t).card × Fin 4 →
      ℝ × ℝ × ℝ → W.carrier)
    (κ : Fin (orbifoldSystem t).card → ℝ × ℝ → ℝ × ℝ × ℝ)
    (h : Fin (orbifoldSystem t).card → ℝ × ℝ → ℝ)
    (γ f : Fin (orbifoldSystem t).card → Fin 4 → ℝ → ℝ × ℝ × ℝ)
    (v : Fin (orbifoldSystem t).card × Fin 4 → ℝ)
    (done : Finset (Fin (orbifoldSystem t).card)) : Prop where
  /-- The squares are upright. -/
  upright : ∀ a, IsUprightSquare (κ a)
  /-- The squares are the coupons. -/
  coupon : ∀ (hn : G.nhd.Nonempty) a, ∀ q ∈ unitSquare,
    G.chart hn (G.diagram.plaque (couponAt.symm (orbifoldTet t a)) q) =
      T a (κ a (q.1, if (orbifoldSystem t).positive a then q.2 else 1 - q.2))
  /-- The crossings are inside the ribbons, where the two sides meet. -/
  crossing : ∀ a, v a ∈ Ioc (0 : ℝ) 1 ∧ ∀ b, (orbifoldSystem t).mate a = some b → v a + v b = 1
  /-- The crossing of a free face is the free end. -/
  free : ∀ a, (orbifoldSystem t).mate a = none → v a = 1
  /-- A leg is the ribbon from the coupon to the crossing with its directions. -/
  shown : ∀ (hn : G.nhd.Nonempty) (a : Fin (orbifoldSystem t).card) (j : Fin 4), ∃ θ : ℝ → ℝ,
    ContinuousOn θ (Icc 0 1) ∧ StrictMonoOn θ (Icc 0 1) ∧ θ 0 = 0 ∧ θ 1 = v (a, j) ∧
    ∀ u ∈ Ico (0 : ℝ) 1,
      pointRays (G.chart hn) (G.diagram.strand (legRibbon G ribbonAt (a, j))
            (legParam G ribbonAt (a, j) (θ u)))
          (outward (G.diagram.graph.dir (legRibbon G ribbonAt (a, j))) •
            deriv (G.diagram.strand (legRibbon G ribbonAt (a, j)))
              (legParam G ribbonAt (a, j) (θ u)))
          (G.diagram.framing (legRibbon G ribbonAt (a, j)) (legParam G ribbonAt (a, j) (θ u)))
          () =
        pointRays (T a) (γ a j u)
          (outward ((orbifoldSystem t).positive a == isUpper j) • deriv (γ a j) u) (f a j u) ()
  /-- The tetrahedra still open show traces of legs, smooth and with the ends of the model. -/
  isLegTrace : ∀ a ∉ done, ∀ j, IsLegTrace (κ a '' unitSquare) j 1 (γ a j) (f a j) ∧
    (ContDiff ℝ ∞ (γ a j) ∧ ContDiff ℝ ∞ (f a j)) ∧
    ∀ᶠ u in 𝓝[≤] (1 : ℝ), γ a j u = leg j u ∧ f a j u = legFraming j u
  /-- The tetrahedra done show pieces. -/
  pieced : ∀ a ∈ done, IsRowMap (h a) ∧ (∀ b ∈ Icc (0 : ℝ) 1, h a (0, b) = 0 ∧ h a (1, b) = 1) ∧
    ∀ j, IsPieceLeg (κ a ∘ rowMap (h a)) j (γ a j) (f a j)
  /-- The charts are regular at squares and legs. -/
  regular : ∀ a, ∀ p ∈ κ a '' unitSquare ∪ ⋃ j, γ a j '' Ico (0 : ℝ) 1,
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (T a) p ∧
      (if (orbifoldSystem t).positive a then
          Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation
        else -Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
          W.orientation (T a) p
  /-- At the crossing the ribbon runs as the two tetrahedra are sewn. -/
  crossed : ∀ (hn : G.nhd.Nonempty) a b, (orbifoldSystem t).mate a = some b →
    (orbifoldSystem t).outgoing a = true →
    pointRays (G.chart hn) (G.diagram.strand (legRibbon G ribbonAt a)
          (legParam G ribbonAt a (v a)))
        (outward (G.diagram.graph.dir (legRibbon G ribbonAt a)) •
          deriv (G.diagram.strand (legRibbon G ribbonAt a)) (legParam G ribbonAt a (v a)))
        (G.diagram.framing (legRibbon G ribbonAt a) (legParam G ribbonAt a (v a))) () =
      pointRays (sew a b) 0 (0, 0, 1) (1, 0, 0) ()

variable {G : CobordismGraph (S := R) (S' := R') W}
  {ribbonAt : Fin G.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2}
  {couponAt : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3}
  {T : Fin (orbifoldSystem t).card → ℝ × ℝ × ℝ → W.carrier}
  {sew : Fin (orbifoldSystem t).card × Fin 4 → Fin (orbifoldSystem t).card × Fin 4 →
    ℝ × ℝ × ℝ → W.carrier}
  {κ : Fin (orbifoldSystem t).card → ℝ × ℝ → ℝ × ℝ × ℝ}
  {h : Fin (orbifoldSystem t).card → ℝ × ℝ → ℝ}
  {γ f : Fin (orbifoldSystem t).card → Fin 4 → ℝ → ℝ × ℝ × ℝ}
  {v : Fin (orbifoldSystem t).card × Fin 4 → ℝ}

/-- **A graph shown by squares and traces** shows pieces in none of the tetrahedra. -/
theorem isPartlyPieced_of_isShownBy (hs : IsShownBy G ribbonAt couponAt T κ γ f v)
    (hreg : ∀ a, ∀ p ∈ κ a '' unitSquare ∪ ⋃ j, γ a j '' Ico (0 : ℝ) 1,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (T a) p ∧
        (if (orbifoldSystem t).positive a then
            Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation
          else -Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
            W.orientation (T a) p)
    (hcross : ∀ (hn : G.nhd.Nonempty) a b, (orbifoldSystem t).mate a = some b →
      (orbifoldSystem t).outgoing a = true →
      pointRays (G.chart hn) (G.diagram.strand (legRibbon G ribbonAt a)
            (legParam G ribbonAt a (v a)))
          (outward (G.diagram.graph.dir (legRibbon G ribbonAt a)) •
            deriv (G.diagram.strand (legRibbon G ribbonAt a)) (legParam G ribbonAt a (v a)))
          (G.diagram.framing (legRibbon G ribbonAt a) (legParam G ribbonAt a (v a))) () =
        pointRays (sew a b) 0 (0, 0, 1) (1, 0, 0) ()) :
    IsPartlyPieced G ribbonAt couponAt T sew κ h γ f v ∅ where
  upright := hs.upright
  coupon := hs.coupon
  crossing := hs.crossing
  free := hs.free
  shown := hs.shown
  isLegTrace a _ j := ⟨hs.isLegTrace a j, hs.contDiff a j, hs.finish a j⟩
  pieced a ha := absurd ha (Finset.notMem_empty a)
  regular := hreg
  crossed := hcross

/-- **A graph with all tetrahedra done** shows pieces. -/
theorem IsPartlyPieced.isPiecedBy
    (hs : IsPartlyPieced G ribbonAt couponAt T sew κ h γ f v Finset.univ) :
    IsPiecedBy G ribbonAt couponAt T κ h γ f v where
  upright := hs.upright
  rows a := (hs.pieced a (Finset.mem_univ a)).1
  ends a := (hs.pieced a (Finset.mem_univ a)).2.1
  coupon := hs.coupon
  leg a := (hs.pieced a (Finset.mem_univ a)).2.2
  crossing := hs.crossing
  free := hs.free
  shown := hs.shown

/-- The velocity of a ribbon read away from the coupon of a face. -/
theorem deriv_strand_legParam (a : Fin (orbifoldSystem t).card × Fin 4) {S : ℝ → ℝ × ℝ × ℝ}
    (hS : Differentiable ℝ S) (l : ℝ) :
    outward ((orbifoldSystem t).outgoing a) • deriv (fun x => S (legParam G ribbonAt a x)) l =
      outward (G.diagram.graph.dir (legRibbon G ribbonAt a)) •
        deriv S (legParam G ribbonAt a l) := by
  set e := G.diagram.graph.dir (legRibbon G ribbonAt a) == !(orbifoldSystem t).outgoing a with he
  have hd : HasDerivAt (fun x => legParam G ribbonAt a x) (-outward e) l := by
    have := ((hasDerivAt_id l).const_mul (outward e)).const_sub (level e)
    simpa [legParam, ← he] using this
  rw [show deriv (fun x => S (legParam G ribbonAt a x)) l = _ from
    ((hS _).hasDerivAt.scomp l hd).deriv, smul_smul]
  congr 1
  rw [he]
  cases G.diagram.graph.dir (legRibbon G ribbonAt a) <;> cases (orbifoldSystem t).outgoing a <;>
    simp [outward]

end FieldTheoryResults.Orbifold.Rigidity

end
