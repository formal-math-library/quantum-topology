/-
Preservation of orientation at a point in terms of windows and matchings.
-/
import Canon.Export.Manifold.Orientation
import Canon.Lemmas.Export.LocalDegreeAgree

/-!
# Preservation of orientation and matchings

The condition `Export.Manifold.PreservesOrientationAt` is the existence of a window with
prescribed images, so on an open set where the map is continuous and injective it is a matching
of the open embedding given by invariance of domain.

## Main results

* `Export.preservesOrientationAt_iff_window`, `Export.preservesOrientationAt_iff_matches`.
* `Export.isLocallyConsistent_toFun`: an orientation is a locally consistent family.
-/

open AlgebraicTopology CategoryTheory Set Topology TopManifold

universe u

namespace Export

variable {n : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]

/-- The generators of an orientation form a locally consistent family. -/
theorem isLocallyConsistent_toFun (o : ROrientation ℤ n M) :
    IsLocallyConsistent ℤ n fun x => (o.toFun x).val := fun x => by
  obtain ⟨U, hU, hx, z, -, hz⟩ := o.locally_consistent x
  exact ⟨U, hU, hx, z, hz⟩

/-- Preservation at a point is a window with the prescribed images. -/
theorem preservesOrientationAt_iff_window (o : ROrientation ℤ n M) (o' : ROrientation ℤ n N)
    (f : M → N) (y : M) :
    Manifold.PreservesOrientationAt o o' f y ↔
      ∃ (V : Set M) (_ : IsOpen V) (hyV : y ∈ V) (gV : C(V, N)) (_ : ∀ p : V, gV p = f p)
        (hne : MapsTo gV ({(⟨y, hyV⟩ : V)}ᶜ : Set V) ({f y}ᶜ : Set N))
        (α : homologyAlong ℤ ({(⟨y, hyV⟩ : V)} : Set V) n),
          (inclMap V hyV n).hom α = (o.toFun y).val ∧
            (pointMap gV (⟨y, hyV⟩ : V) hne n).hom α = (o'.toFun (f y)).val := by
  constructor
  · rintro ⟨U, hU, hy, hc, hne, α, h₁, h₂⟩
    exact ⟨U, hU, hy, ⟨fun p => f p.1, hc.domRestrict⟩, fun _ => rfl,
      fun p hp h => hp (show p = ⟨y, hy⟩ from Subtype.ext (hne p.1 p.2 (mem_singleton_iff.1 h))),
      α, h₁, h₂⟩
  · rintro ⟨V, hV, hy, g, hg, hne, α, h₁, h₂⟩
    have hc : ContinuousOn f V :=
      continuousOn_iff_continuous_domRestrict.2 (g.continuous.congr hg)
    obtain rfl : g = ⟨fun p => f p.1, hc.domRestrict⟩ := ContinuousMap.ext hg
    exact ⟨V, hV, hy, hc, fun p hp h => by
      by_contra hpy
      exact hne (show (⟨p, hp⟩ : V) ∈ ({(⟨y, hy⟩ : V)}ᶜ : Set V) from
        fun e => hpy (congrArg Subtype.val e)) h, α, h₁, h₂⟩

/-- On an open set where the map restricts to an open embedding, preservation is matching. -/
theorem preservesOrientationAt_iff_matches [T2Space M] {f : M → N} {U : Set M} (hU : IsOpen U)
    (he : IsOpenEmbedding (U.domRestrict f)) (o : ROrientation ℤ n M)
    (o' : ROrientation ℤ n N) {y : M} (hy : y ∈ U) :
    Manifold.PreservesOrientationAt o o' f y ↔
      Matches (Subtype.val : U → M) hU.isOpenEmbedding_subtypeVal (U.domRestrict f) he
        (fun x => (o.toFun x).val) (fun x => (o'.toFun x).val) ⟨y, hy⟩ :=
  (preservesOrientationAt_iff_window o o' f y).trans
    (exists_window_iff_matches hU he (fun x => (o.toFun x).val) (fun x => (o'.toFun x).val) hy)

end Export
