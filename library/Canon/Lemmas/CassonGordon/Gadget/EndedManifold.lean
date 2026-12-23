/-
Free manifolds with three legs and a cylindrical end.
-/
import Canon.Lemmas.CassonGordon.Gadget.TipEnd

/-!
# Free manifolds with legs and an end

A free oriented four-manifold with three legs openly embedded and one end, equivariantly the
cylinder over a free three-manifold `E`, which misses the unit balls of the legs.  Off a tail of
the end and small balls round the missing origins of the legs it is compact.  A gadget with the
maps of its end is one, and so is the space induced from it along a larger group.

## Main definitions

* `CassonGordon.EndedManifold`.
-/

open Set Function Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace CassonGordon

/-- A free manifold with three legs and one end over `E`. -/
structure EndedManifold {G : Type} [CommGroup G] (L : Fin 3 → Leg G) (E A : Type)
    [TopologicalSpace E] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) E] [MulAction G E]
    [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) A] [IsManifold (𝓡 4) ∞ A]
    [MulAction G A] where
  /-- The action is free. -/
  free : ∀ (g : G) (x : A), g • x = x → g = 1
  /-- The action is smooth. -/
  contMDiff_smul : ∀ g : G, ContMDiff (𝓡 4) (𝓡 4) ∞ (g • · : A → A)
  /-- The orientation. -/
  orientation : Manifold.Orientation (𝓡 4) A
  /-- The action keeps it. -/
  preserves_smul : ∀ g : G, orientation.Preserves orientation (g • · : A → A)
  /-- The legs. -/
  leg : ∀ i, (L i).Space → A
  /-- They are open. -/
  isOpenEmbedding_leg : ∀ i, IsOpenEmbedding (leg i)
  /-- Their class maps are local diffeomorphisms. -/
  isLocalDiffeomorph_leg : ∀ i g,
    IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (leg i ∘ inducedClass (L i).char g)
  /-- They are equivariant. -/
  leg_smul : ∀ i (g : G) (q : (L i).Space), leg i (g • q) = g • leg i q
  /-- They are disjoint. -/
  disjoint_leg : ∀ i j, i ≠ j → Disjoint (range (leg i)) (range (leg j))
  /-- On them the orientation is that of `ℂ²`. -/
  preserves_leg : ∀ i g, ((Manifold.Orientation.euclidean 4).restrictOpens (L i).points).Preserves
    orientation (leg i ∘ inducedClass (L i).char g)
  /-- The tails at the tips are closed. -/
  isClosed_tail_tip : ∀ i, (L i).order ≠ 1 → ∀ {ρ : ℝ} (hρ : 0 < ρ), ρ ≤ 1 → ∀ t : ℝ,
    IsClosed ((fun p => leg i ((L i).tipCylinder hρ p)) '' (univ ×ˢ Ici t))
  /-- The end. -/
  endMap : E × ℝ → A
  /-- It is open. -/
  isOpenEmbedding_endMap : IsOpenEmbedding endMap
  /-- It is a local diffeomorphism. -/
  isLocalDiffeomorph_endMap : IsLocalDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞ endMap
  /-- It is equivariant. -/
  endMap_smul : ∀ (g : G) (y : E) (t : ℝ), endMap (g • y, t) = g • endMap (y, t)
  /-- It misses the unit balls of the legs. -/
  endMap_ne_leg : ∀ (p : E × ℝ) i g (v : (L i).Plane), ‖(v : EuclideanSpace ℝ (Fin 4))‖ < 1 →
    endMap p ≠ leg i (inducedClass (L i).char g v)
  /-- Its tails are closed. -/
  isClosed_tail : ∀ t : ℝ, IsClosed (endMap '' (univ ×ˢ Ici t))
  /-- What is below a height and off small balls at the tips is compact. -/
  isCompact_rest : ∀ (t δ : ℝ), 0 < δ → δ ≤ 1 → IsCompact (endMap '' (univ ×ˢ Ioi t) ∪
    ⋃ (i : Fin 3) (_ : (L i).order ≠ 1) (g : G), (fun v => leg i (inducedClass (L i).char g v)) ''
      {v : (L i).Plane | ‖(v : EuclideanSpace ℝ (Fin 4))‖ < δ})ᶜ

end CassonGordon

end
