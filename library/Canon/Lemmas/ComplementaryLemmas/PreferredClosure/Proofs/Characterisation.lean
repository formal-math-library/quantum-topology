/-
Which closures of a knot that bounds a surface are preferred.
-/
import Canon.Lemmas.ComplementaryLemmas.PreferredClosure.Proofs.Converse
import Canon.Lemmas.ComplementaryLemmas.PreferredClosure.Proofs.General

/-!
# The preferred closures of a knot

Let a knot in a closed oriented 3-manifold bound a surface.  The preferred closures of the knot are
those whose closed manifold is, relative to the exterior of the knot, this exterior with a product
of a punctured torus and a circle attached, the circles to the meridians and the boundary of the
punctured torus to a longitude.

## Main results

* `ComplementaryLemmas.PreferredClosure.isPreferredClosure_iff_union`: the preferred closures, as unions of
  two pieces.
* `ComplementaryLemmas.PreferredClosure.isPreferredClosure_tfae`: the same up to diffeomorphism.
-/

open Set Topology
open scoped ContDiff Manifold

namespace ComplementaryLemmas.PreferredClosure

open GaugeAnalysis GaugeAnalysis.KnotClosure FurtherProofs.InstantonKnot Sutured

variable {Z : Type} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [IsManifold (𝓡 3) ∞ Z] [T2Space Z] [CompactSpace Z] [ConnectedSpace Z]
  {oZ : Manifold.Orientation (𝓡 3) Z} {K : Knot.Link (𝓡 3) Z 1}

/-- **The preferred closures of a knot that bounds a surface**: the closed manifold is the union of
the exterior of a tube, by the inclusion, and of `F × S¹` for a torus `F` with one hole.  The two
meet in their boundaries.  The meridians of the tube are attached to the circles and its longitudes,
one of which is where the Seifert surface leaves the tube, to `∂F`.  The capped surface has the
class of the Seifert surface together with `F`. -/
theorem isPreferredClosure_iff_union (hK : ∃ F, Knot.IsSeifertSurface K F) (G : KnotClosure K oZ) :
    IsPreferredClosure G ↔ ∃ (T : Knot.Tube K) (F : Type) (_ : TopologicalSpace F) (δ : Circle → F)
      (i : T.exterior → G.Y) (k : F × Circle → G.Y) (η : G.Y → ℂ) (r : G.Y → ℝ),
      T.exterior ⊆ G.inclusion '' (𝓡∂ 3).interior G.M ∧
      (∀ x h, i ⟨G.inclusion x, h⟩ = G.closure.inclM x) ∧
      Surface.IsOfType F 1 1 0 ∧ IsEmbedding δ ∧ range δ = TopManifold.boundary 2 F ∧
      IsEmbedding i ∧ IsEmbedding k ∧ range i ∪ range k = univ ∧
      range i ∩ range k = k '' (range δ ×ˢ univ) ∧
      (∀ t (z : Circle) h, i ⟨T 0 (t, z), h⟩ = k (δ (Circle.exp t), z)) ∧
      (∀ t (z : Circle), T 0 (t, z) ∈ G.seifertSurface ↔ z = 1) ∧
      Continuous η ∧ (∀ y, η y = 1 ↔ (∃ x, x.1 ∈ G.seifertSurface ∧ i x = y) ∨ ∃ p, k (p, 1) = y) ∧
      Continuous r ∧ ∀ y, ‖η y‖ = 1 ∧ G.cappedDual y = η y * Complex.exp (r y * Complex.I) := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Z
  have : PathConnectedSpace Z := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  constructor
  · intro h
    obtain ⟨T, F, _, δ, i, k, η, h, hT, hi, hs, hη, hn, h1, r, hr, hc⟩ :=
      exists_isProductAttached_of_isPreferredClosure hK h
    refine ⟨T, F, _, δ, i, k, η, r, hT, hi, h.isOfType, h.isEmbedding_boundary, h.range_boundary,
      h.isEmbedding_exterior, h.isEmbedding_product, h.range_union, h.range_inter, h.attached, hs,
      hη, fun y => ?_, continuousOn_univ.1 hr, fun y => ⟨hn y, hc y trivial⟩⟩
    exact (Set.ext_iff.1 h1 y).trans (by simp [Set.mem_range])
  · rintro ⟨T, F, _, δ, i, k, η, r, hT, hi, h1, h2, h3, h4, h5, h6, h7, h8, -⟩
    exact isPreferredClosure_of_isProductAttached hK ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ hT hi

/-- **The preferred closures of a knot that bounds a surface** in a closed connected oriented
3-manifold.  For a closure `G` of the exterior the following are equivalent.

1. It is preferred.
2. Its closed manifold is diffeomorphic, relative to the exterior of a tube of the knot, to this
  exterior with `F × S¹` attached for a punctured torus `F`.  The circles are attached to the
  meridians and `∂F` to the longitudes of the tube, one of which is where the Seifert surface `Σ`
  leaves it, and the capped surface has the class of `Σ ∪ F`.
3. Its closed manifold consists of the exterior of a tube and of some `F × S¹` that is attached
  along the meridians and a longitude. -/
theorem isPreferredClosure_tfae (hK : ∃ F, Knot.IsSeifertSurface K F) (G : KnotClosure K oZ) :
    List.TFAE [IsPreferredClosure G,
      ∃ (T : Knot.Tube K) (f : Closed T ≃ₘ⟮𝓡 3, 𝓡 3⟯ G.Y) (η : Closed T → ℂ),
        (thickTube T).exterior ⊆ G.inclusion '' (𝓡∂ 3).interior G.M ∧
        (∀ x h, f (thinExterior T ⟨G.inclusion x, h⟩) = G.closure.inclM x) ∧
        (∀ t (z : Circle), thickTube T 0 (t, z) ∈ G.seifertSurface ↔ z = 1) ∧
        Continuous η ∧ (∀ y, ‖η y‖ = 1) ∧
        {y | η y = 1} = thinExterior T '' {x | x.1 ∈ G.seifertSurface} ∪
          range (fun p => attachedProduct T (p, 1)) ∧
        SameClassOn univ η (G.cappedDual ∘ f),
      ∃ (T : Knot.Tube K) (F : Type) (_ : TopologicalSpace F) (δ : Circle → F)
        (i : T.exterior → G.Y) (k : F × Circle → G.Y),
        T.exterior ⊆ G.inclusion '' (𝓡∂ 3).interior G.M ∧
        (∀ x h, i ⟨G.inclusion x, h⟩ = G.closure.inclM x) ∧ IsProductAttached T δ i k] := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Z
  have : PathConnectedSpace Z := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  tfae_have 1 → 2 := exists_diffeomorph_of_isPreferredClosure hK
  tfae_have 2 → 3 := fun ⟨T, f, _, hT, hf, _⟩ =>
    ⟨thickTube T, puncturedTorus, inferInstance, puncturedTorusCircle, f ∘ thinExterior T,
      f ∘ attachedProduct T, hT, hf, (isProductAttached_closed T).comp_homeomorph f.toHomeomorph⟩
  tfae_have 3 → 1 := fun ⟨_, _, _, _, _, _, hT, hi, h⟩ =>
    isPreferredClosure_of_isProductAttached hK h hT hi
  tfae_finish

end ComplementaryLemmas.PreferredClosure
