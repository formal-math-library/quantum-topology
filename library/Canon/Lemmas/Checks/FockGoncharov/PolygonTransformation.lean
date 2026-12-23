/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Checks.FockGoncharov.TrivialPolygons
import Canon.Lemmas.Cluster.SaturatedMorphism.PolygonInverse

/-!
# Polygon transformations are trivial cluster transformations

The relation (20) of Fock and Goncharov says that `(σ_ij ∘ μ_i) ^ (h + 2)` is the identity on feeds
and a trivial cluster transformation, one that does not move the points of the feed tori.

## Main results

* `Checks.FeedTori.isPolygonTransformation_trivial`: the relation for
  `Cluster.IsPolygonTransformation`.
-/

open CategoryTheory Cluster ClusterAlgebra

namespace Checks.FeedTori

universe u v

attribute [local instance] FintypeCat.fintype in
/-- **The `(h + 2)`-gon relation.** The transformation `(σ_ij ∘ μ_i) ^ (h + 2)` ends at the feed at
which it starts, and it is the identity of the feed `X`-torus and of the feed `A`-torus. -/
theorem isPolygonTransformation_trivial (P : Type v) [CoefficientSemifield P] {I : FintypeCat.{u}}
    [DecidableEq I] {i j : I} {p : Fin 4} {f g : RationalFeed I}
    {w : Quiver.Path (⟨I, f⟩ : IndexedFeed.{u}) ⟨I, g⟩} (hw : IsPolygonTransformation i j p f g w) :
    g = f ∧ (∀ x : I → P, mapX P w x = x) ∧ ∀ a : I → P, mapA P w a = a := by
  obtain ⟨hij, h1, h2, hwalk⟩ := hw
  obtain ⟨s, hs, hsp⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ f.ε i j = s * ((p : ℕ) : ℤ) :=
    (eq_or_eq_neg_of_abs_eq h2).elim (fun h => ⟨1, .inl rfl, by simpa using h⟩)
      fun h => ⟨-1, .inr rfl, by simpa using h⟩
  obtain rfl : g = f := ((gonLength_eq p ▸ hwalk).exists_phase one_pos
    (isGonPair_of_saturated f hij p h1 hs hsp)).1
  have h := map_eq_of_isSameMorphism (P := P) (c := w) (c' := Quiver.Path.nil)
    ((hwalk.map_eq_id_of_abs p h1 h2).trans (CategoryTheory.Functor.map_id _ _).symm)
  exact ⟨rfl, fun x => (h.1 x).trans (mapX_id (f := ⟨I, _⟩) x),
    fun a => (h.2 a).trans (mapA_id (f := ⟨I, _⟩) a)⟩

end Checks.FeedTori
