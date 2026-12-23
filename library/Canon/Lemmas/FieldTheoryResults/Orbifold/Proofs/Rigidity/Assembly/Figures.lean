/-
The figures of graphs shown in regular coordinates.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.Assembly.HalfGraph
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.Assembly.Step

/-!
# Graphs shown in regular coordinates have the maps of their systems

A graph with the legs of a dual graph that is shown by squares and traces in regular coordinates
of its triangulation can be straightened tetrahedron by tetrahedron with the same map.  At the end
it shows pieces, so a graph with the same figure between surfaces on which the system ends smoothly
has the map of the system with the colours of the graph.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.exists_pieced_graph`: the straightened graph.
* `FieldTheoryResults.Orbifold.Rigidity.exists_isGraphMap_of_isShownBy`: the map of the system.
-/

open Set Function Filter CategoryTheory MonoidalCategory
open scoped Manifold ContDiff Topology
open DGGPR DefectTQFT DefectTQFT.TetraSystem DefectTQFT.DualModel RibbonGraphB BordismB
open DefectTQFT.MappingCylinder

noncomputable section

universe v u

namespace FieldTheoryResults.Orbifold.Rigidity

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {r : k} {R R' : DecoratedSurface C}
  {W : BordismB R.surface R'.surface} {τ : OrderedTriangulation R.surface}
  {τ' : OrderedTriangulation R'.surface} {t : BordismTriangulation W τ τ'}
  {G : CobordismGraph (S := R) (S' := R') W}
  {ribbonAt : Fin G.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2}
  {couponAt : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3}
  {κ : Fin (orbifoldSystem t).card → ℝ × ℝ → ℝ × ℝ × ℝ}
  {γ f : Fin (orbifoldSystem t).card → Fin 4 → ℝ → ℝ × ℝ × ℝ}
  {v : Fin (orbifoldSystem t).card × Fin 4 → ℝ}

/-- **A graph with all legs straightened**: a graph shown by squares and traces has the map of a
graph with the same legs and colours that shows pieces in the same charts. -/
theorem exists_pieced_graph (Z : RTTheory k θ r) (hθ : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (hG : HasDualLegs G ribbonAt couponAt)
    {M : t.toTriangulation.Simplex 2 → C}
    (hM : ∀ ρ, G.diagram.colouring.ribbon ρ = M (ribbonAt ρ))
    {label : t.toTriangulation.Simplex 3 → Arrow C}
    (hlabel : ∀ c, Arrow.mk (G.diagram.colouring.coupon c) = label (couponAt c))
    {T : Fin (orbifoldSystem t).card → ℝ × ℝ × ℝ → W.carrier}
    {sew : Fin (orbifoldSystem t).card × Fin 4 → Fin (orbifoldSystem t).card × Fin 4 →
      ℝ × ℝ × ℝ → W.carrier}
    {h : Fin (orbifoldSystem t).card → ℝ × ℝ → ℝ}
    (hs : IsPartlyPieced G ribbonAt couponAt T sew κ h γ f v ∅) (n : ℤ) :
    ∃ (G' : CobordismGraph (S := R) (S' := R') W)
      (ribbonAt' : Fin G'.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2)
      (couponAt' : Fin G'.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3)
      (h' : Fin (orbifoldSystem t).card → ℝ × ℝ → ℝ)
      (γ' f' : Fin (orbifoldSystem t).card → Fin 4 → ℝ → ℝ × ℝ × ℝ),
      HasDualLegs G' ribbonAt' couponAt' ∧
      (∀ ρ, G'.diagram.colouring.ribbon ρ = M (ribbonAt' ρ)) ∧
      (∀ c, Arrow.mk (G'.diagram.colouring.coupon c) = label (couponAt' c)) ∧
      IsPartlyPieced G' ribbonAt' couponAt' T sew κ h' γ' f' v Finset.univ ∧
      Z.map (⟨W, G', n⟩ : DecoratedCobordism R R') =
        Z.map (⟨W, G, n⟩ : DecoratedCobordism R R') := by
  classical
  induction (Finset.univ : Finset (Fin (orbifoldSystem t).card)) using Finset.induction_on with
  | empty => exact ⟨G, ribbonAt, couponAt, h, γ, f, hG, hM, hlabel, hs, rfl⟩
  | insert a done ha ih =>
    obtain ⟨G₁, r₁, c₁, h₁, γ₁, f₁, hG₁, hM₁, hl₁, hs₁, hmap₁⟩ := ih
    obtain ⟨G₂, r₂, c₂, h₂, γ₂, f₂, hG₂, hM₂, hl₂, hs₂, hmap₂⟩ :=
      exists_pieced_step Z hθ hr hG₁ hM₁ hl₁ hs₁ ha n
    exact ⟨G₂, r₂, c₂, h₂, γ₂, f₂, hG₂, hM₂, hl₂, hs₂, hmap₂.trans hmap₁⟩

/-- **A graph shown in regular coordinates has the map of its system**: a graph with the same
figure between surfaces on which the system ends smoothly does. -/
theorem exists_isGraphMap_of_isShownBy (Z : RTTheory k θ r) (hθ : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (hG : HasDualLegs G ribbonAt couponAt)
    (d : (orbifoldSystem t).DualData C)
    (hobj : ∀ a, G.diagram.colouring.ribbon (legRibbon G ribbonAt a) = d.obj a)
    (hcoupon : ∀ c, Arrow.mk (G.diagram.colouring.coupon c) =
      Arrow.mk (d.coupon ((orbifoldTet t).symm (couponAt c))))
    {m : Set (MarkedPoint C R.surface)} {hfin : m.Finite} {hinj : InjOn MarkedPoint.pt m}
    (hm : SameRays R.marks m) {m' : Set (MarkedPoint C R'.surface)} {hfin' : m'.Finite}
    {hinj' : InjOn MarkedPoint.pt m'} (hm' : SameRays R'.marks m') {e : W.carrier ≃ₜ W.carrier}
    {hB : e '' (𝓡∂ (2 + 1)).boundary W.carrier = (𝓡∂ (2 + 1)).boundary W.carrier}
    {q : ℝ → R.surface.carrier → R.surface.carrier}
    {q' : ℝ → R'.surface.carrier → R'.surface.carrier}
    (hq : IsSmoothingTrack (withMarks R m hfin hinj) q)
    (hq' : IsSmoothingTrack (withMarks R' m' hfin' hinj') q')
    (hin : ∀ y, e (W.inEnd y) = W.inEnd (q 1 y))
    (hout : ∀ y, e (W.outEnd y) = W.outEnd (q' 1 y))
    (hd : (d.map e hB).MarksMatch (S := withMarks R m hfin hinj)
      (S' := withMarks R' m' hfin' hinj'))
    (hsew : ∀ a b, (orbifoldSystem t).mate a = some b →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞
        (((orbifoldSystem t).map e hB).sew a b) 0)
    (hcol : ∀ a, (orbifoldSystem t).mate a = none → ∃ δ > 0,
      (∃ g : ℝ × ℝ → R.surface.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
        ∀ u v s : ℝ, |u| < δ → |v| < δ → 0 ≤ s → s < δ →
          ((orbifoldSystem t).map e hB).chart a.1 (inward a.2 u v s) =
            W.inCollar (Manifold.halfLineMk s, g (u, v))) ∨
      ∃ g : ℝ × ℝ → R'.surface.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
        ∀ u v s : ℝ, |u| < δ → |v| < δ → 0 ≤ s → s < δ →
          ((orbifoldSystem t).map e hB).chart a.1 (inward a.2 u v s) =
            W.outCollar (Manifold.halfLineMk s, g (u, v)))
    (hshown : IsShownBy G ribbonAt couponAt ((orbifoldSystem t).map e hB).chart κ γ f v)
    (hreg : ∀ a, ∀ p ∈ κ a '' unitSquare ∪ ⋃ j, γ a j '' Ico (0 : ℝ) 1,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞
          (((orbifoldSystem t).map e hB).chart a) p ∧
        (if (orbifoldSystem t).positive a then
            Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation
          else -Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
            W.orientation (((orbifoldSystem t).map e hB).chart a) p)
    (hcross : ∀ (hn : G.nhd.Nonempty) a b, (orbifoldSystem t).mate a = some b →
      (orbifoldSystem t).outgoing a = true →
      pointRays (G.chart hn) (G.diagram.strand (legRibbon G ribbonAt a)
            (legParam G ribbonAt a (v a)))
          (outward (G.diagram.graph.dir (legRibbon G ribbonAt a)) •
            deriv (G.diagram.strand (legRibbon G ribbonAt a)) (legParam G ribbonAt a (v a)))
          (G.diagram.framing (legRibbon G ribbonAt a) (legParam G ribbonAt a (v a))) () =
        pointRays (((orbifoldSystem t).map e hB).sew a b) 0 (0, 0, 1) (1, 0, 0) ())
    (n : ℤ) :
    ∃ G₀ : CobordismGraph (S := withMarks R m hfin hinj) (S' := withMarks R' m' hfin' hinj') W,
      G.figure = G₀.figure ∧
      d.IsGraphMap (S := withMarks R m hfin hinj) (S' := withMarks R' m' hfin' hinj') Z.map n
        (Z.map (⟨W, G₀, n⟩ :
          DecoratedCobordism (withMarks R m hfin hinj) (withMarks R' m' hfin' hinj'))) := by
  obtain ⟨G', r', c', h', γ', f', hG', hM', hl', hs', hmap⟩ := exists_pieced_graph Z hθ hr hG
    (M := fun F => G.diagram.colouring.ribbon (ribbonAt.symm F))
    (fun ρ => by rw [Equiv.symm_apply_apply])
    (label := fun s => Arrow.mk (d.coupon ((orbifoldTet t).symm s))) hcoupon
    (isPartlyPieced_of_isShownBy (h := fun _ _ => 0) hshown hreg hcross) n
  obtain ⟨G₀, hfig⟩ := exists_reframedGraph (hfin := hfin) (hinj := hinj) (hfin' := hfin')
    (hinj' := hinj') hm hm' G
  obtain ⟨G₀', hfig'⟩ := exists_reframedGraph (hfin := hfin) (hinj := hinj) (hfin' := hfin')
    (hinj' := hinj') hm hm' G'
  refine ⟨G₀, hfig, map_reframedGraph_eq Z.isGraphTQFT.1 hm hm' hfig' hfig hmap ▸ ?_⟩
  refine isGraphMap_of_shownGraph (obj := Z.obj) (map := Z.map) hG' d (fun a => ?_) hl' hq hq' hin
    hout hd hsew hcol hs'.isPiecedBy hs'.regular hs'.crossed G₀' hfig' n
  rw [hM', legRibbon, Equiv.apply_symm_apply]
  exact hobj a

end FieldTheoryResults.Orbifold.Rigidity

end
