/-
The closed manifolds of the preferred closures of a knot.
-/
import Canon.Lemmas.ComplementaryLemmas.PreferredClosure.General.AttachedUnique
import Canon.Lemmas.ComplementaryLemmas.PreferredClosure.Proofs.General
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.SeifertPreferred

/-!
# Preferred closures as exteriors with a product attached

The closed manifolds of the preferred closures of a knot in a closed, connected, oriented 3-manifold
are the spaces that consist of the exterior of the knot and of the product of a punctured torus and
a circle, the circles being attached to the meridians and the boundary of the punctured torus to the
longitude that a Seifert surface provides.

## Main result

* `ComplementaryLemmas.PreferredClosure.exists_isPreferredClosure_iff`: the closed manifolds of the
  preferred closures.
-/

open scoped ContDiff Manifold

namespace ComplementaryLemmas.PreferredClosure

open GaugeAnalysis FurtherProofs.InstantonKnot

/-- **The closed manifolds of the preferred closures** of a knot in a closed, connected, oriented
3-manifold are the spaces that consist of the exterior of the knot and of `S × S¹`, for a surface
`S` of genus one with one boundary circle `δ`.  The circles `{p} × S¹` are attached to the meridians
of a tube `T` of the knot, and the circles `δ × {q}` to its longitudes, one of which is where a
Seifert surface `F` meets the boundary of the tube. -/
theorem exists_isPreferredClosure_iff {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] (o : Manifold.Orientation (𝓡 3) M) (K : Knot.Link (𝓡 3) M 1) (Z : Type)
    [TopologicalSpace Z] [T2Space Z] :
    (∃ G : Sutured.KnotClosure K o, IsPreferredClosure G ∧ Nonempty (G.Y ≃ₜ Z)) ↔
      ∃ (T : Knot.Tube K) (F : Set M),
        Knot.IsSeifertSurface K F ∧ (∀ t (z : Circle), T 0 (t, z) ∈ F ↔ z = 1) ∧
          ∃ (S : Type) (_ : TopologicalSpace S) (δ : Circle → S) (i : T.exterior → Z)
            (k : S × Circle → Z), IsProductAttached T δ i k := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hne {T : Knot.Tube K} {F : Set M} (hT : ∀ t (z : Circle), T 0 (t, z) ∈ F ↔ z = 1) (t : ℝ) :
      T 0 (t, -1) ∉ F := fun ht => by
    have h1 := congrArg Subtype.val ((hT t (-1)).1 ht)
    norm_num at h1
  constructor
  · rintro ⟨G, hG, ⟨e⟩⟩
    obtain ⟨T₀, a, -, -, -, -, ha, -⟩ := exists_isCappedFibre_of_isSeifertCapping hG.2.2.1
    obtain ⟨T, S, _, δ, i, k, η, h, -, -, hF, -⟩ :=
      exists_isProductAttached_of_isPreferredClosure ⟨_, ha.isSeifertSurface⟩ hG
    exact ⟨T, _, ha.isSeifertSurface, hF, S, _, δ, _, _, h.comp_homeomorph e⟩
  · rintro ⟨T₀, F, hF, hT₀, S, _, δ, i, k, hi⟩
    obtain ⟨T, ε, θ, h⟩ := Supplements.SeifertMap.exists_seifertMap o hF
    have h' : IsSeifertMap T F ε θ o := ⟨h.1, hF, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
      h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
    have hG := isPreferredClosure_seifertClosure h'
    obtain ⟨T', S', _, δ', i', k', η, hi', -, -, hT', -⟩ :=
      exists_isProductAttached_of_isPreferredClosure ⟨F, hF⟩ hG
    exact ⟨seifertClosure h', hG, hi'.nonempty_homeomorph o hi hF (hne hT') hF (hne hT₀)⟩

end ComplementaryLemmas.PreferredClosure
