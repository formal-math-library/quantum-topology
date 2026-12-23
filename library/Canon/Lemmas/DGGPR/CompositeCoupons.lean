/-
The coupons and colours of composites and parts of decorated cobordisms.
-/
import Canon.Lemmas.DGGPR.CouponLegs
import Canon.Lemmas.DGGPR.LawsHold.Support
import Canon.Lemmas.DGGPR.Parts
import Canon.Lemmas.RibbonDiagram.DrawnParts

/-!
# The graphs of composites

The coupons of a composite of decorated cobordisms are those of its two pieces, with the edges
attached to them.  When the surface between the pieces has no marked points, the colours of the
edges are those of the pieces as well.

## Main results

* `DGGPR.DecoratedCobordism.IsGluing.exists_couponRow_eq`: the coupons of a composite.
* `DGGPR.DecoratedCobordism.IsGluing.exists_mem_figure`: colours.
* `DGGPR.DecoratedCobordism.IsPart.exists_couponRow_eq`: the coupons of a part.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set

noncomputable section

universe v u

namespace DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A coupon of a graph in a bordism is one of its figure. -/
theorem CobordismGraph.exists_mem_figure_snd {S S' : DecoratedSurface C}
    {W : BordismB S.surface S'.surface} (G : CobordismGraph (S := S) (S' := S') W)
    (c : Fin G.diagram.graph.coupons) :
    ∃ h, (G.chart h ∘ unitSquare.domRestrict (G.diagram.plaque c),
      Arrow.mk (G.diagram.colouring.coupon c)) ∈ G.figure.2 :=
  have h : G.nhd.Nonempty := ⟨_, (G.plaque_mem_nhd_inter c (q := (0, 0)) (by simp [unitSquare])).1⟩
  ⟨h, (G.mem_figure_snd_iff _).2 ⟨h, _, ⟨c, rfl⟩, rfl, IsSameCoupon.refl _⟩⟩

/-- A coupon of a graph which is one of the image of another graph is a coupon of that graph. -/
theorem CobordismGraph.exists_couponRow_eq_of_mem_map {S S' R R' : DecoratedSurface C}
    {W : BordismB S.surface S'.surface} {W' : BordismB R.surface R'.surface}
    (G : CobordismGraph (S := S) (S' := S') W) (G' : CobordismGraph (S := R) (S' := R') W')
    {j : W.carrier → W'.carrier} (hj : Function.Injective j)
    (hd : ∀ x ∉ (𝓡∂ (2 + 1)).boundary W.carrier,
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j x)
    (hfig : ∀ x ∉ (𝓡∂ (2 + 1)).boundary W.carrier,
      ∀ y : (Σ x : W'.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C),
        y.1 = j x → (y ∈ G'.figure.1 ↔ y ∈ (G.figure.map j).1))
    {h' : G'.nhd.Nonempty} {c' : Fin G'.diagram.graph.coupons}
    (hc : (G'.chart h' ∘ unitSquare.domRestrict (G'.diagram.plaque c'),
      Arrow.mk (G'.diagram.colouring.coupon c')) ∈ (G.figure.map j).2) :
    ∃ c, G.diagram.couponRow c = G'.diagram.couponRow c' := by
  obtain ⟨h, _, ⟨c, rfl⟩, harr, hsame⟩ := (G.mem_figure_map_snd_iff j _).1 hc
  have key := G.map_legs_eq_of_map G' hj hd hfig hsame.symm
  exact ⟨c, Prod.ext (key false) (Prod.ext (key true) harr.symm)⟩

namespace DecoratedCobordism

variable {R S T : DecoratedSurface C} {M : DecoratedCobordism R S} {N : DecoratedCobordism S T}
  {X : DecoratedCobordism R T}

/-- **The coupons of a composite** are those of its two pieces, with the edges attached to them. -/
theorem IsGluing.exists_couponRow_eq (h : M.IsGluing N X) (c : Fin X.graph.diagram.graph.coupons) :
    (∃ a, M.graph.diagram.couponRow a = X.graph.diagram.couponRow c) ∨
      ∃ a, N.graph.diagram.couponRow a = X.graph.diagram.couponRow c := by
  obtain ⟨j₁, j₂, hg, -, hf₁, hf₂, -⟩ := h
  obtain ⟨hX, hc⟩ := X.graph.exists_mem_figure_snd c
  have hM : ∀ y, M.toBordismB.outEnd y ∈ (𝓡∂ (2 + 1)).boundary M.toBordismB.carrier := fun y =>
    M.toBordismB.range_boundaryMap ▸ ⟨Sum.inr y, rfl⟩
  have hN : ∀ y, N.toBordismB.inEnd y ∈ (𝓡∂ (2 + 1)).boundary N.toBordismB.carrier := fun y =>
    N.toBordismB.range_boundaryMap ▸ ⟨Sum.inl y, rfl⟩
  rcases hf₂.subset hc with hc | hc
  · refine .inl (M.graph.exists_couponRow_eq_of_mem_map X.graph hg.injective_left
      (fun x hx => (hg.isLocalDiffeomorphAt_left x fun h => hx
        (M.toBordismB.boundary_eq.ge (.inr h))).mdifferentiableAt (by simp))
      (fun x hx y hy => ⟨fun hyX => ?_, fun h => (hf₁.ge (.inl h)).1⟩) hc)
    have hs : y.1 ∉ range (j₁ ∘ M.toBordismB.outEnd) := fun ⟨a, ha⟩ =>
      hx (hg.injective_left (ha.trans hy) ▸ hM a)
    refine (hf₁.le ⟨hyX, hs⟩).resolve_right ?_
    rintro ⟨w, -, rfl⟩
    obtain ⟨a, rfl, -⟩ := (hg.eq_iff x w.1).1 hy.symm
    exact hx (hM a)
  · refine .inr (N.graph.exists_couponRow_eq_of_mem_map X.graph hg.injective_right
      (fun x hx => (hg.isLocalDiffeomorphAt_right x fun h => hx
        (N.toBordismB.boundary_eq.ge (.inl h))).mdifferentiableAt (by simp))
      (fun x hx y hy => ⟨fun hyX => ?_, fun h => (hf₁.ge (.inr h)).1⟩) hc)
    have hs : y.1 ∉ range (j₁ ∘ M.toBordismB.outEnd) := fun ⟨a, ha⟩ => by
      obtain ⟨b, -, rfl⟩ := (hg.eq_iff _ x).1 (ha.trans hy)
      exact hx (hN b)
    refine (hf₁.le ⟨hyX, hs⟩).resolve_left ?_
    rintro ⟨w, -, rfl⟩
    obtain ⟨a, -, rfl⟩ := (hg.eq_iff w.1 x).1 hy
    exact hx (hN a)

/-- **The colours of a composite** are those of its pieces when the surface between them has no
marked points. -/
theorem IsGluing.exists_mem_figure (h : M.IsGluing N X) (hS : S.marks = ∅)
    {z : Σ x : X.toBordismB.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C}
    (hz : z ∈ X.graph.figure.1) :
    (∃ w ∈ M.graph.figure.1, w.2.2.2 = z.2.2.2) ∨ ∃ w ∈ N.graph.figure.1, w.2.2.2 = z.2.2.2 := by
  obtain ⟨j₁, j₂, hg, hsupp, hf₁, -⟩ := h
  have hs : z.1 ∉ range (j₁ ∘ M.toBordismB.outEnd) := by
    rintro ⟨y, hy⟩
    rcases hsupp.subset (X.graph.fst_mem_of_mem_figure hz).1 with ⟨w, hw, e⟩ | ⟨w, hw, e⟩
    · have h := (M.graph.outEnd_mem_support_iff y).1 (hg.injective_left (e.trans hy.symm) ▸ hw)
      simp [hS] at h
    · obtain ⟨y', -, rfl⟩ := (hg.eq_iff _ w).1 (hy.trans e.symm)
      have h := (N.graph.inEnd_mem_support_iff y').1 hw
      simp [hS] at h
  rcases hf₁.subset ⟨hz, hs⟩ with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
  exacts [.inl ⟨w, hw, rfl⟩, .inr ⟨w, hw, rfl⟩]

/-- **The coupons of a part** of a closed decorated cobordism are coupons of the whole. -/
theorem IsPart.exists_couponRow_eq
    {X P : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty}
    {j : P.toBordismB.carrier → X.toBordismB.carrier} (h : X.IsPart P j)
    (c : Fin P.graph.diagram.graph.coupons) :
    ∃ a, X.graph.diagram.couponRow a = P.graph.diagram.couponRow c := by
  obtain ⟨a, harr, hl⟩ := P.graph.exists_coupon_of_map X.graph h.injective
    (fun x _ => (h.isLocalDiffeomorph x).mdifferentiableAt (by simp)) (congrArg Prod.fst h.figure)
    ((congrArg Prod.snd h.figure).superset.trans fun _ hw => hw.1) c
  exact ⟨a, Prod.ext (hl false).symm (Prod.ext (hl true).symm harr.symm)⟩

end DecoratedCobordism

end DGGPR

end
