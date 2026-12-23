/-
Ribbons and coupons embedded in a bordism.
-/
import Canon.DGGPR.DecoratedCobordism

/-!
# Ribbons and coupons in a bordism

A graph in a bordism may be given by maps into the manifold in place of a drawing in the cube:
smooth framed curves and squares, attached as in diagrams, whose free ends run along the collars
into the marked points.

## Main definitions

* `DefectTQFT.BordismRibbons S S' W`: such data, with its figure
  `DefectTQFT.BordismRibbons.figure`.
-/

open Set CategoryTheory MonoidalCategory BordismB DGGPR RibbonGraphB
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C}

variable (S S') in
/-- Framed curves and squares in the bordism `W` forming a coloured ribbon graph: smooth,
immersed, embedded, attached at their bases, inside the manifold except at the free ends, which
run straight along the collars into the marked points. -/
structure BordismRibbons (W : BordismB S.surface S'.surface) where
  /-- The ribbon graph. -/
  graph : RibbonGraphB
  /-- Its colouring. -/
  colouring : graph.Colouring C
  /-- The cores of the ribbons. -/
  strand : Fin graph.ribbons → ℝ → W.carrier
  /-- The framings. -/
  framing : ∀ (r : Fin graph.ribbons) (s : ℝ), TangentSpace (𝓡∂ (2 + 1)) (strand r s)
  /-- The squares of the coupons. -/
  plaque : Fin graph.coupons → ℝ × ℝ → W.carrier
  /-- There is no annulus. -/
  annular_eq : ∀ r, graph.annular r = false
  strand_contMDiffOn : ∀ r, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) ∞ (strand r) (Icc 0 1)
  framing_contMDiffOn : ∀ r, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)).tangent ∞
    (fun s => (⟨strand r s, framing r s⟩ : TangentBundle (𝓡∂ (2 + 1)) W.carrier)) (Icc 0 1)
  framing_independent : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
    ![mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (strand r) (Icc 0 1) s (1 : ℝ), framing r s]
  plaque_contMDiffOn : ∀ c, ∃ O, IsOpen O ∧ unitSquare ⊆ O ∧
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (plaque c) O
  plaque_immersion : ∀ c, ∀ q ∈ unitSquare,
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (plaque c) q)
  plaque_interior : ∀ c, ∀ q ∈ unitSquare,
    plaque c q ∈ (𝓡∂ (2 + 1)).interior W.carrier
  strand_interior : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (∀ e, graph.IsFree (r, e) → s ≠ level e) →
    strand r s ∈ (𝓡∂ (2 + 1)).interior W.carrier
  strand_injective : ∀ r r', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
    strand r s = strand r' s' → r = r' ∧ s = s'
  plaque_injective : ∀ c c', ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare,
    plaque c q = plaque c' q' → c = c' ∧ q = q'
  strand_plaque : ∀ r c, ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ unitSquare, strand r s = plaque c q →
    ∃ e top, (r, e) ∈ graph.legs c top ∧ s = level e ∧ q.2 = level top
  /-- Legs are attached in their order, leaving across their base, framed on the front side. -/
  legs_attached : ∀ c top, ∃ xs : List ℝ, xs.SortedLT ∧ (∀ x ∈ xs, x ∈ Ioo (0 : ℝ) 1) ∧
    List.Forall₂ (fun b x => strand b.1 (level b.2) = plaque c (x, level top) ∧
      ∃ (a : ℝ) (β : ℝ) (v₁ v₂ : EuclideanSpace ℝ (Fin (2 + 1))),
        v₁ = mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (plaque c) (x, level top) ((1 : ℝ), (0 : ℝ)) ∧
        v₂ = mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (plaque c) (x, level top) ((0 : ℝ), (1 : ℝ)) ∧
        0 < β ∧ (-outward b.2) •
          (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (strand b.1) (Icc 0 1) (level b.2) (1 : ℝ) :
            EuclideanSpace ℝ (Fin (2 + 1))) = a • v₁ + (β * outward top) • v₂ ∧
        ∃ φ : ℝ × ℝ × ℝ → W.carrier, φ 0 = strand b.1 (level b.2) ∧
          MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ 0 ∧
          (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
            W.orientation φ 0 ∧
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ 0 ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = v₁ ∧
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ 0 ((0 : ℝ), (1 : ℝ), (0 : ℝ)) = v₂ ∧
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ 0 ((0 : ℝ), (0 : ℝ), (1 : ℝ)) =
            (framing b.1 (level b.2) : EuclideanSpace ℝ (Fin (2 + 1))))
      (graph.legs c top) xs
  /-- A free end runs straight and evenly along a collar into a marked point, with its framing; the point is
  positive when the ribbon is directed upwards there, into the manifold at the incoming end and
  out of it at the outgoing one. -/
  free_end : ∀ b, graph.IsFree b → ∃ top : Bool, match top with
    | false => ∃ p ∈ S.marks, p.colour = colouring.ribbon b.1 ∧
        p.positive = graph.upward b false ∧ strand b.1 (level b.2) = W.inEnd p.pt ∧
        ∃ δ > 0, ∃ k > 0, ∀ s ∈ Icc (0 : ℝ) 1, |s - level b.2| < δ →
          (⟨strand b.1 s, framing b.1 s⟩ : TangentBundle (𝓡∂ (2 + 1)) W.carrier) =
            tangentMap (𝓡 2) (𝓡∂ (2 + 1))
              (fun y => W.inCollar (Manifold.halfLineMk (k * |s - level b.2|), y)) ⟨p.pt, p.vec⟩
    | true => ∃ p ∈ S'.marks, p.colour = colouring.ribbon b.1 ∧
        p.positive = graph.upward b true ∧ strand b.1 (level b.2) = W.outEnd p.pt ∧
        ∃ δ > 0, ∃ k > 0, ∀ s ∈ Icc (0 : ℝ) 1, |s - level b.2| < δ →
          (⟨strand b.1 s, framing b.1 s⟩ : TangentBundle (𝓡∂ (2 + 1)) W.carrier) =
            tangentMap (𝓡 2) (𝓡∂ (2 + 1))
              (fun y => W.outCollar (Manifold.halfLineMk (k * |s - level b.2|), y)) ⟨p.pt, p.vec⟩
  marks_bottom : ∀ p ∈ S.marks, ∃ b, graph.IsFree b ∧ strand b.1 (level b.2) = W.inEnd p.pt
  marks_top : ∀ p ∈ S'.marks, ∃ b, graph.IsFree b ∧ strand b.1 (level b.2) = W.outEnd p.pt

namespace BordismRibbons

variable {W : BordismB S.surface S'.surface} (T : BordismRibbons S S' W)

/-- The figure inside the manifold. -/
def figure : BordismFigure C W.carrier :=
  ({z | ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
      T.strand r s ∈ (𝓡∂ (2 + 1)).interior W.carrier ∧
      z = ⟨T.strand r s,
        ((a * outward (T.graph.dir r)) •
          mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (T.strand r) (Icc 0 1) s (1 : ℝ),
        b • T.framing r s +
          c • mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (T.strand r) (Icc 0 1) s (1 : ℝ),
        T.colouring.ribbon r)⟩},
    {w | ∃ c, w.2 = Arrow.mk (T.colouring.coupon c) ∧
      IsSameCoupon (unitSquare.domRestrict (T.plaque c)) w.1})

end BordismRibbons

end DefectTQFT

end
