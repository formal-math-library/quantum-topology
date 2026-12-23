import Canon.Lemmas.BordismPresentation.StringNet.Marked.BentDisc
import Canon.Lemmas.BordismPresentation.StringNet.Marked.SameLegs

/-!
# Graphs that agree outside a rectangle above a marked point

Two graphs that have the same legs in a rectangle above a marked point, bent down on both sides,
agree outside it when they agree outside the disc and coincide in the rest of the disc.

## Main definitions and results

* `BordismPresentation.StringNets.IsFoldRest`: the points and vertices in the rest of the disc.
* `BordismPresentation.StringNets.agreeOutside_of_isFoldRest`: the agreement.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u

/-- The ends of the edge from the marked point and the middle of the lower side of the loop, below
and above the bent rectangle. -/
def foldRest (β : ℝ) : Set ℂ :=
  {w | w.re = 1 / 2 ∧ (w.im ∈ Icc (1 / 2) (1 / 2 + β / 2) ∨ w.im ∈ Icc (7 / 8) 1) ∨
    w.im = 1 / 2 - β ∧ |w.re - 1 / 2| ≤ 3 * β / 2}

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}

/-- Outside the bent rectangle the graph in the disc consists of the ends of the edge from the
marked point and the middle of the lower side of the loop, with the marked point as only vertex. -/
structure IsFoldRest (G : GraphData C S) (g : ℂ → S) (β : ℝ) : Prop where
  support_iff : ∀ w ∈ unitSquare, w.im + |w.re - 1 / 2| ∉ Icc (1 / 2 + β / 2) (7 / 8) →
    (g w ∈ G.support ↔ w ∈ foldRest β)
  vertex_iff : ∀ w ∈ unitSquare, w.im + |w.re - 1 / 2| ∉ Icc (1 / 2 + β / 2) (7 / 8) →
    (g w ∈ range G.vertex ↔ w = squareCentre)

variable [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S} {g : ℂ → S} {β : ℝ}

/-- **Graphs that agree outside a rectangle above a marked point.** -/
theorem agreeOutside_of_isFoldRest [PivotalCategoryB C] {G G' : ColouredGraph C σ U}
    (hd : IsEmbeddedDisc σ univ g) (hβ : 0 < β) {E : ℂ ≃ᵃ[ℝ] ℂ}
    (hE : 0 < LinearMap.det (E.linear : ℂ →ₗ[ℝ] ℂ)) (hdE : IsEmbeddedDisc σ U (bentDisc g ∘ E))
    (himg : E '' unitSquare = Icc 0 1 ×ℂ Icc (1 / 2 + β / 2) (7 / 8)) {L : List (Leg C)}
    {c c' : 𝟙_ C ⟶ legsObj L} (hv : HasValue G.toGraphData (bentDisc g) (E '' unitSquare) L c)
    (hv' : HasValue G'.toGraphData (bentDisc g) (E '' unitSquare) L c')
    (hag : G.AgreeOutside G'.toGraphData (g '' unitSquare)) (h : IsFoldRest G.toGraphData g β)
    (h' : IsFoldRest G'.toGraphData g β)
    (hp : ∀ v v', G.vertex v = g squareCentre → G'.vertex v' = g squareCentre →
      SameStar G.toGraphData G'.toGraphData v v') :
    G.AgreeOutside G'.toGraphData (bentDisc g '' (E '' unitSquare)) := by
  have hK : IsClosed (g '' unitSquare) := isClosed_image_piece hd isPiece_unitSquare
  have hout : ∀ {w}, w ∈ unitSquare → g w ∉ bentDisc g '' (E '' unitSquare) →
      w.im + |w.re - 1 / 2| ∉ Icc (1 / 2 + β / 2) (7 / 8) := fun {w} hw hn hm => hn (by
    rw [himg, mem_bentDisc_iff hd le_rfl le_rfl (by linarith) (by norm_num) hw]
    exact ⟨hw.1, hm⟩)
  have key : ∀ {X X' : ColouredGraph C σ U}, X.AgreeOutside X'.toGraphData (g '' unitSquare) →
      IsFoldRest X.toGraphData g β → IsFoldRest X'.toGraphData g β →
        X.support \ bentDisc g '' (E '' unitSquare) ⊆ X'.support \ bentDisc g '' (E '' unitSquare) ∧
          range X.vertex \ bentDisc g '' (E '' unitSquare) ⊆
            range X'.vertex \ bentDisc g '' (E '' unitSquare) := by
    intro X X' hX hr hr'
    constructor
    · rintro x ⟨hx, hn⟩
      refine ⟨?_, hn⟩
      by_cases hxg : x ∈ g '' unitSquare
      · obtain ⟨w, hw, rfl⟩ := hxg
        exact (hr'.support_iff w hw (hout hw hn)).2 ((hr.support_iff w hw (hout hw hn)).1 hx)
      · exact support_sdiff_subset hK hX.1 ⟨hx, hxg⟩
    · rintro x ⟨hx, hn⟩
      refine ⟨?_, hn⟩
      by_cases hxg : x ∈ g '' unitSquare
      · obtain ⟨w, hw, rfl⟩ := hxg
        exact (hr'.vertex_iff w hw (hout hw hn)).2 ((hr.vertex_iff w hw (hout hw hn)).1 hx)
      · obtain ⟨v, rfl⟩ := hx
        obtain ⟨v', hv', -⟩ := hX.1.2 v hxg
        exact ⟨v', hv'⟩
  have H : HasLegs G.toGraphData (bentDisc g ∘ E) unitSquare (L.map (moveLeg E.symm)) :=
    hasLegs_of_hasValue G hdE ((hasValue_comp_affine_iff E hE).2 hv) isPiece_unitSquare
  have H' : HasLegs G'.toGraphData (bentDisc g ∘ E) unitSquare (L.map (moveLeg E.symm)) :=
    hasLegs_of_hasValue G' hdE ((hasValue_comp_affine_iff E hE).2 hv') isPiece_unitSquare
  rw [← image_comp] at hout key ⊢
  refine agreeOutside_of_hasLegs G G' hdE (c ≫ castLine (map_colour_moveLeg E.symm L).symm) H H'
    ((key hag h h').1.antisymm (key ⟨hag.2, hag.1⟩ h' h).1)
    ((key hag h h').2.antisymm (key ⟨hag.2, hag.1⟩ h' h).2) fun v v' hvv hn => ?_
  by_cases hvg : G.vertex v ∈ g '' unitSquare
  · obtain ⟨w, hw, hwv⟩ := hvg
    have hn' := hout hw (hwv ▸ hn)
    obtain rfl := (h.vertex_iff w hw hn').1 ⟨v, hwv.symm⟩
    exact hp v v' hwv.symm (hvv.symm.trans hwv.symm)
  · exact SameStar.of_agreeOutside G' hag hvv hvg

end BordismPresentation.StringNets
