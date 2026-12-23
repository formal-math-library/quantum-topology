/-
Maps of labelled states between the diagrams before and after a saddle.
-/
import Canon.Bridge.Proofs.KhRTwo.AddedCircle
import Canon.Bridge.Proofs.KhRTwo.CirclesOver
import Canon.Bridge.Proofs.KhRTwo.Degrees
import Canon.Bridge.Proofs.KhRTwo.SaddleStates

/-!
# Diagrams before and after a saddle

If the diagram of one link is that of another after a saddle, up to relabelling, then the chain maps
between their labelled states that keep what lies off the saddle, and have its degree, are the
multiples of the map of the saddle.

## Main definitions

* `KhRTwo.IsSaddled`: the second drawn link is the first after a saddle.
* `KhRTwo.saddleMap`: the map of the saddle between the two diagrams.

## Main results

* `KhRTwo.IsSaddled.exists_eq_smul_saddleMap`: chain maps are its multiples.
-/

noncomputable section

open Canon Canon.LinkHomology

namespace KhRTwo

variable {Z W : Canon.DrawnDiagram} {C : LinkDiagram} {b : C.SaddleBand}

/-- The map of a saddle between two diagrams, through their relabellings. -/
def saddleMap (pre : Z.diagram.Relabelling C) (post : (C.saddle b).Relabelling W.diagram) :
    Chains ℤ Z.diagram →ₗ[ℤ] Chains ℤ W.diagram :=
  relabelChains ℤ post ∘ₗ saddleChains ℤ 0 0 b ∘ₗ relabelChains ℤ pre

/-- The drawn link `W` is `Z` after the saddle `b`, up to relabelling: the crossings lie over the
same points, and marked points over one point have one colour and keep their place, or are an end of
the band and a side. -/
structure IsSaddled (pre : Z.diagram.Relabelling C) (post : (C.saddle b).Relabelling W.diagram) :
    Prop where
  crossing : ∀ x, W.drawing.crossingPoint (post.crossing (pre.crossing x)) =
    Z.drawing.crossingPoint x
  place : ∀ y q p', IsOver Z q y → IsOver W (post.point p') y →
    (C.saddle b).SamePlace (b.point (pre.point q)) p' ∨
      b.IsEndPlace (pre.point q) ∧ b.IsSidePlace p'
  colour : ∀ y q p', IsOver Z q y → IsOver W (post.point p') y →
    windingColour W (post.point p') = windingColour Z q

variable {pre : Z.diagram.Relabelling C} {post : (C.saddle b).Relabelling W.diagram}
  {S : Set (ℝ × ℝ)}

/-- The marked points over one point match, if every circle of every state has one over `S`. -/
theorem IsSaddled.matchesPoints (h : IsSaddled pre post)
    (hC : (VirtualTangleDiagram.ofLinkDiagram C).IsPlanar)
    (hC' : (VirtualTangleDiagram.ofLinkDiagram (C.saddle b)).IsPlanar)
    (hZ : ∀ B (k : Z.diagram.toUnorientedDiagram.Circle B), ∃ q, ∃ y ∈ S, IsOver Z q y ∧
      markedCircle q B = k)
    (hW : ∀ B (k : W.diagram.toUnorientedDiagram.Circle B), ∃ q, ∃ y ∈ S, IsOver W q y ∧
      markedCircle q B = k)
    (hZW : ∀ y ∈ S, (∃ q, IsOver Z q y) ↔ ∃ q, IsOver W q y) :
    MatchesPoints b fun p p' =>
      ∃ y ∈ S, IsOver Z (pre.inverse.point p) y ∧ IsOver W (post.point p') y where
  samePlace p p' := fun ⟨y, _, hp, hp'⟩ => by
    have := h.place y _ _ hp hp'
    rwa [pre.point_point_inverse] at this
  before B k := by
    obtain ⟨p₀, rfl⟩ := markedCircle_surjective B k
    obtain ⟨q, y, hy, hq, hk⟩ := hZ (B.image pre.inverse.crossing)
      (markedCircle (pre.inverse.point p₀) _)
    obtain ⟨q', hq'⟩ := (hZW y hy).1 ⟨q, hq⟩
    refine ⟨pre.point q, post.inverse.point q', ⟨y, hy, ?_, ?_⟩, ?_⟩
    · rwa [pre.point_inverse_point]
    · rwa [post.point_point_inverse]
    · refine (markedCircle_relabelling_eq_iff pre.inverse hC
        Z.drawing.isPlanar_ofLinkDiagram B _ _).1 ?_
      rwa [pre.point_inverse_point]
  after B k := by
    obtain ⟨p₀, rfl⟩ := markedCircle_surjective B k
    obtain ⟨q, y, hy, hq, hk⟩ := hW (B.image post.crossing) (markedCircle (post.point p₀) _)
    obtain ⟨q', hq'⟩ := (hZW y hy).2 ⟨q, hq⟩
    refine ⟨pre.point q', post.inverse.point q, ⟨y, hy, ?_, ?_⟩, ?_⟩
    · rwa [pre.point_inverse_point]
    · rwa [post.point_point_inverse]
    · refine (markedCircle_relabelling_eq_iff post hC'
        W.drawing.isPlanar_ofLinkDiagram B _ _).1 ?_
      rwa [post.point_point_inverse]

/-- **Chain maps along a saddle** that keep what lies off it and lower the degree by one are
multiples of its map. -/
theorem IsSaddled.exists_eq_smul_saddleMap {L L' : Link} (h : IsSaddled pre post)
    (V : C.Drawing L) (V' : (C.saddle b).Drawing L')
    (hcross : ∀ x, Z.drawing.crossingPoint x ∈ S)
    (hZ : ∀ B (k : Z.diagram.toUnorientedDiagram.Circle B), ∃ q, ∃ y ∈ S, IsOver Z q y ∧
      markedCircle q B = k)
    (hW : ∀ B (k : W.diagram.toUnorientedDiagram.Circle B), ∃ q, ∃ y ∈ S, IsOver W q y ∧
      markedCircle q B = k)
    (hZW : ∀ y ∈ S, (∃ q, IsOver Z q y) ↔ ∃ q, IsOver W q y)
    {E : Chains ℤ Z.diagram →ₗ[ℤ] Chains ℤ W.diagram} (hE : KeepsOutside Z W id S E)
    (hdeg : RaisesDegree Z W (-1) E)
    (hd : khovanovDifferential ℤ W.diagram ∘ₗ E = E ∘ₗ khovanovDifferential ℤ Z.diagram) :
    ∃ n : ℤ, E = n • saddleMap pre post := by
  have hC := V.isPlanar_ofLinkDiagram
  have hC' := V'.isPlanar_ofLinkDiagram
  have hZ₀ := Z.drawing.isPlanar_ofLinkDiagram
  have hW₀ := W.drawing.isPlanar_ofLinkDiagram
  have key := (h.matchesPoints hC hC' hZ hW hZW).exists_eq_smul_saddleChains V V'
    (E := relabelChains ℤ post.inverse ∘ₗ E ∘ₗ relabelChains ℤ pre.inverse)
  refine (key ?_ ?_ ?_ ?_).imp fun n hn => ?_
  · rintro p p' ⟨y, hy, hp, hp'⟩
    have hdot : pointDot ℤ W.diagram (post.point p') ∘ₗ E =
        E ∘ₗ pointDot ℤ Z.diagram (pre.inverse.point p) := by
      have e := hE.dot y hy _ _ hp hp'
      rw [signedDot, signedDot, h.colour y _ _ hp hp', LinearMap.smul_comp,
        LinearMap.comp_smul] at e
      split_ifs at e <;> simpa using e
    have h₁ := relabelChains_comp_pointDot (R := ℤ) pre.inverse hC hZ₀ p
    have h₂ := relabelChains_comp_pointDot (R := ℤ) post.inverse hW₀ hC' (post.point p')
    rw [post.point_inverse_point] at h₂
    calc _ = (pointDot ℤ (C.saddle b) p' ∘ₗ relabelChains ℤ post.inverse) ∘ₗ E ∘ₗ
          relabelChains ℤ pre.inverse := rfl
      _ = relabelChains ℤ post.inverse ∘ₗ (pointDot ℤ W.diagram (post.point p') ∘ₗ E) ∘ₗ
          relabelChains ℤ pre.inverse := by rw [← h₂]; rfl
      _ = relabelChains ℤ post.inverse ∘ₗ E ∘ₗ (pointDot ℤ Z.diagram (pre.inverse.point p) ∘ₗ
          relabelChains ℤ pre.inverse) := by rw [hdot]; rfl
      _ = _ := by rw [← h₁]; rfl
  · intro v g' hv
    obtain ⟨g₁, hg₁, hs₁, -⟩ := exists_of_relabelChains_ne_zero post.inverse hC' hv
    obtain ⟨g₂, hg₂, hs₂⟩ := hE.state _ _ hg₁
    obtain ⟨g₃, hg₃, hs₃, -⟩ := exists_of_relabelChains_ne_zero pre.inverse hZ₀ hg₂
    refine ⟨g₃, hg₃, Finset.ext fun x => ?_⟩
    have hx := h.crossing (pre.inverse.crossing x)
    rw [show pre.crossing (pre.inverse.crossing x) = x from pre.crossing.apply_symm_apply x] at hx
    rw [hs₃, hs₂ _ _ (hcross _) hx, hs₁]
    exact iff_of_eq (congrArg (· ∈ g'.state) (post.crossing.symm_apply_apply x))
  · intro v g' hv
    obtain ⟨g₁, hg₁, -, -, hq₁⟩ := exists_of_relabelChains_ne_zero post.inverse hC' hv
    obtain ⟨g₂, hg₂, -, hq₂⟩ := hdeg _ _ hg₁
    obtain ⟨g₃, hg₃, -, -, hq₃⟩ := exists_of_relabelChains_ne_zero pre.inverse hZ₀ hg₂
    exact ⟨g₃, hg₃, by omega⟩
  · have h₁ := khovanovDifferential_comp_relabelChains pre.inverse hC hZ₀
    have h₂ := khovanovDifferential_comp_relabelChains post.inverse hW₀ hC'
    calc _ = (khovanovDifferential ℤ (C.saddle b) ∘ₗ relabelChains ℤ post.inverse) ∘ₗ E ∘ₗ
          relabelChains ℤ pre.inverse := rfl
      _ = relabelChains ℤ post.inverse ∘ₗ (khovanovDifferential ℤ W.diagram ∘ₗ E) ∘ₗ
          relabelChains ℤ pre.inverse := by rw [h₂]; rfl
      _ = relabelChains ℤ post.inverse ∘ₗ E ∘ₗ (khovanovDifferential ℤ Z.diagram ∘ₗ
          relabelChains ℤ pre.inverse) := by rw [hd]; rfl
      _ = _ := by rw [h₁]; rfl
  · have hpost : relabelChains ℤ post ∘ₗ relabelChains ℤ post.inverse = LinearMap.id :=
      relabelChains_inverse_comp post.inverse hW₀ hC'
    calc E = (relabelChains ℤ post ∘ₗ relabelChains ℤ post.inverse) ∘ₗ E ∘ₗ
          (relabelChains ℤ pre.inverse ∘ₗ relabelChains ℤ pre) := by
            rw [hpost, relabelChains_inverse_comp pre hZ₀ hC]
            rfl
      _ = relabelChains ℤ post ∘ₗ (relabelChains ℤ post.inverse ∘ₗ E ∘ₗ
            relabelChains ℤ pre.inverse) ∘ₗ relabelChains ℤ pre := rfl
      _ = n • saddleMap pre post := by
            rw [hn, LinearMap.smul_comp, LinearMap.comp_smul]
            rfl

end KhRTwo

end
