/-
The legs of the coupons of a ribbon graph in a bordism.
-/
import Canon.Lemmas.DGGPR.GraphPoints
import Canon.Lemmas.RibbonGraph.LegsOnCoupon

/-!
# The coupons of a ribbon graph in a bordism

A ribbon graph in a bordism is given by a drawing, but its coupons with the ribbons attached to them
do not depend on it.  So a part of a graph has coupons of the whole graph, and diffeomorphic graphs
have the same coupons.

## Main results

* `DGGPR.CobordismGraph.map_legs_eq_of_isSameCoupon`: the legs of a coupon in another drawing.
* `DGGPR.CobordismGraph.exists_coupon_of_map`: the coupons of a graph that a map carries into
  another one.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set

noncomputable section

universe v u

namespace DGGPR.CobordismGraph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' R R' : DecoratedSurface C} {W : BordismB S.surface S'.surface}
  {W' : BordismB R.surface R'.surface}

/-- The coupons of the drawing are in the neighbourhood of the embedding. -/
theorem plaque_mem_nhd_inter (G : CobordismGraph (S := S) (S' := S') W)
    (c : Fin G.diagram.graph.coupons) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    G.diagram.plaque c q ∈ G.nhd ∩ openCube :=
  have h := G.diagram.plaque_mem_openCube c q hq
  ⟨G.support_subset_nhd ⟨Or.inr (mem_iUnion.2 ⟨c, q, hq, rfl⟩), h⟩, h⟩

/-- **The legs of a coupon of a graph in a bordism, in another drawing**: the drawing `D` is placed
in the bordism by `ψ`, and on its coupon `c` the graph consists of the images of the points of `D`
in `N`. -/
theorem map_legs_eq_of_isSameCoupon (G : CobordismGraph (S := S) (S' := S') W)
    {A B : Boundary C} {D : Diagram A B} {ψ : ℝ × ℝ × ℝ → W.carrier} {N : Set (ℝ × ℝ × ℝ)}
    {c : Fin D.graph.coupons} (hN : ∀ q ∈ unitSquare, D.plaque c q ∈ N) (hinj : InjOn ψ N)
    (hψ : ∀ q ∈ unitSquare, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ψ (D.plaque c q))
    (hfig : ∀ q ∈ unitSquare,
      ∀ y : (Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C),
        y.1 = ψ (D.plaque c q) →
          (y ∈ G.figure.1 ↔ ∃ z ∈ D.figure.1, z.1 ∈ N ∧ pushPoint ψ z = y))
    {h : G.nhd.Nonempty} {c' : Fin G.diagram.graph.coupons}
    (hsame : IsSameCoupon (G.chart h ∘ unitSquare.domRestrict (G.diagram.plaque c'))
      (ψ ∘ unitSquare.domRestrict (D.plaque c))) (top : Bool) :
    (D.graph.legs c top).map (fun b => (D.colouring.ribbon b.1, D.graph.upward b !top)) =
      (G.diagram.graph.legs c' top).map fun b =>
        (G.diagram.colouring.ribbon b.1, G.diagram.graph.upward b !top) := by
  have hG := fun q (hq : q ∈ unitSquare) => G.plaque_mem_nhd_inter c' hq
  refine Diagram.map_legs_eq_of_isSameCoupon (g := id) hsame hG
    ((G.injOn_chart h).mono inter_subset_left) hN hinj
    (fun q hq => ⟨G.mdifferentiableAt_chart h (hG q hq).1,
      (G.bijective_mfderiv_chart h (hG q hq).1).injective⟩) hψ ?_ ?_ top
  · rintro z hz hzN ⟨q, hq, hqz⟩
    obtain ⟨z', hz', hzN', e⟩ := (hfig q hq (pushPoint (G.chart h) z) hqz.symm).1
      ((G.mem_figure_fst_iff _).2 ⟨h, z, hz, hzN.2, rfl⟩)
    exact ⟨z', hz', hzN', congrArg Sigma.fst e⟩
  · rintro z hz hzN ⟨q, hq, hqz⟩
    obtain ⟨q', hq'⟩ := hsame.range_eq.superset (mem_range_self ⟨q, hq⟩)
    obtain ⟨h', w, hw, hcube, e⟩ := (G.mem_figure_fst_iff _).1
      ((hfig q' q'.2 (pushPoint ψ z) (hqz.symm.trans hq'.symm)).2 ⟨z, hz, hzN, rfl⟩)
    refine ⟨w, hw, ⟨G.mem_nhd_of_mem_figure hw hcube, hcube⟩, congrArg Sigma.fst e, ?_, ?_⟩
    · show ((pushPoint (G.chart h') w).2.1 : EuclideanSpace ℝ (Fin (2 + 1))) = (pushPoint ψ z).2.1
      rw [e]
    · show (pushPoint (G.chart h') w).2.2.2 = (pushPoint ψ z).2.2.2
      rw [e]

/-- **The legs of a coupon that a map carries onto one of another graph**, when the second graph is,
on the image of the interior, the image of the first. -/
theorem map_legs_eq_of_map (G : CobordismGraph (S := S) (S' := S') W)
    (G' : CobordismGraph (S := R) (S' := R') W') {j : W.carrier → W'.carrier}
    (hj : Function.Injective j)
    (hd : ∀ x ∉ (𝓡∂ (2 + 1)).boundary W.carrier,
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j x)
    (hfig : ∀ x ∉ (𝓡∂ (2 + 1)).boundary W.carrier,
      ∀ y : (Σ x : W'.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C),
        y.1 = j x → (y ∈ G'.figure.1 ↔ y ∈ (G.figure.map j).1))
    {c : Fin G.diagram.graph.coupons} {c' : Fin G'.diagram.graph.coupons} {h : G.nhd.Nonempty}
    {h' : G'.nhd.Nonempty}
    (hsame : IsSameCoupon (G'.chart h' ∘ unitSquare.domRestrict (G'.diagram.plaque c'))
      (j ∘ G.chart h ∘ unitSquare.domRestrict (G.diagram.plaque c))) (top : Bool) :
    (G.diagram.graph.legs c top).map
        (fun b => (G.diagram.colouring.ribbon b.1, G.diagram.graph.upward b !top)) =
      (G'.diagram.graph.legs c' top).map fun b =>
        (G'.diagram.colouring.ribbon b.1, G'.diagram.graph.upward b !top) := by
  have hc := fun q (hq : q ∈ unitSquare) => G.plaque_mem_nhd_inter c hq
  have hb : ∀ p ∈ G.nhd, G.chart h p ∉ (𝓡∂ (2 + 1)).boundary W.carrier := fun p hp hb => by
    rw [← W.range_boundaryMap] at hb
    obtain ⟨y, hy⟩ := hb
    exact G.chart_ne_boundaryMap h hp y hy.symm
  refine G'.map_legs_eq_of_isSameCoupon (ψ := j ∘ G.chart h) hc
    (hj.comp_injOn ((G.injOn_chart h).mono inter_subset_left))
    (fun q hq => (hd _ (hb _ (hc q hq).1)).comp _ (G.mdifferentiableAt_chart h (hc q hq).1))
    (fun q hq y hy => (hfig _ (hb _ (hc q hq).1) y hy).trans ⟨?_, ?_⟩) hsame top
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨-, w, hw, hcube, rfl⟩ := (G.mem_figure_fst_iff x).1 hx
    have hwN := G.mem_nhd_of_mem_figure hw hcube
    exact ⟨w, hw, ⟨hwN, hcube⟩, (map_pushPoint w (hd _ (hb _ hwN))
      (G.mdifferentiableAt_chart h hwN)).symm⟩
  · rintro ⟨w, hw, ⟨hwN, hcube⟩, rfl⟩
    exact ⟨pushPoint (G.chart h) w, (G.mem_figure_fst_iff _).2 ⟨h, w, hw, hcube, rfl⟩,
      map_pushPoint w (hd _ (hb _ hwN)) (G.mdifferentiableAt_chart h hwN)⟩

/-- **The coupons of a graph that a map carries into another one.** If the graph `G'` of the
bordism `W'` is, on the image of an injective map `j` of `W`, the image of the graph `G`, then the
coupons of `G` are coupons of `G'`, with their legs. -/
theorem exists_coupon_of_map (G : CobordismGraph (S := S) (S' := S') W)
    (G' : CobordismGraph (S := R) (S' := R') W') {j : W.carrier → W'.carrier}
    (hj : Function.Injective j)
    (hd : ∀ x ∉ (𝓡∂ (2 + 1)).boundary W.carrier,
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j x)
    (h₁ : {z ∈ G'.figure.1 | z.1 ∈ range j} = (G.figure.map j).1)
    (h₂ : (G.figure.map j).2 ⊆ G'.figure.2) (c : Fin G.diagram.graph.coupons) :
    ∃ c' : Fin G'.diagram.graph.coupons,
      Arrow.mk (G.diagram.colouring.coupon c) = Arrow.mk (G'.diagram.colouring.coupon c') ∧
      ∀ top, (G.diagram.graph.legs c top).map
          (fun b => (G.diagram.colouring.ribbon b.1, G.diagram.graph.upward b !top)) =
        (G'.diagram.graph.legs c' top).map fun b =>
          (G'.diagram.colouring.ribbon b.1, G'.diagram.graph.upward b !top) := by
  have h : G.nhd.Nonempty :=
    ⟨_, (G.plaque_mem_nhd_inter c (q := (0, 0)) (by simp [unitSquare])).1⟩
  obtain ⟨h', _, ⟨c', rfl⟩, harr, hsame⟩ := (G'.mem_figure_snd_iff
      (j ∘ G.chart h ∘ unitSquare.domRestrict (G.diagram.plaque c),
        Arrow.mk (G.diagram.colouring.coupon c))).1
    (h₂ ((G.mem_figure_map_snd_iff j _).2 ⟨h, _, ⟨c, rfl⟩, rfl, IsSameCoupon.refl _⟩))
  exact ⟨c', harr, G.map_legs_eq_of_map G' hj hd (fun x _ y hy =>
    ⟨fun hyG => h₁.subset ⟨hyG, x, hy.symm⟩, fun hyG => (h₁.superset hyG).1⟩) hsame⟩

end DGGPR.CobordismGraph
end
