/-
Preservation on some window agrees with matching on a given injective window.
-/
import Canon.Lemmas.Export.LocalDegreeSign
import Canon.Lemmas.Export.LocalDegreeWindow

/-!
# Windows and open embeddings

Where a map is continuous and injective on an open set, a class on some window with prescribed
images is the same thing as a matching of the open embedding given by invariance of domain.

## Main results

* `Export.exists_window_iff_matches`: the two formulations agree.
* `Export.not_window_neg`: no map carries an orientation and its opposite to one generator.
-/

open AlgebraicTopology CategoryTheory Set Topology TopManifold

universe u

namespace Export

variable {n : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] [T2Space M]

/-- A map continuous and injective on an open set has at each of its points a window with the
prescribed images exactly when its restriction matches them there. -/
theorem exists_window_iff_matches {f : M → N} {U : Set M} (hU : IsOpen U)
    (he : IsOpenEmbedding (U.domRestrict f))
    (μ : ∀ x : M, homologyAlong ℤ ({x} : Set M) n)
    (μ' : ∀ y : N, homologyAlong ℤ ({y} : Set N) n) {y : M} (hy : y ∈ U) :
    (∃ (V : Set M) (_ : IsOpen V) (hyV : y ∈ V) (gV : C(V, N)) (_ : ∀ p : V, gV p = f p)
      (hne : MapsTo gV ({(⟨y, hyV⟩ : V)}ᶜ : Set V) ({f y}ᶜ : Set N))
      (α : homologyAlong ℤ ({(⟨y, hyV⟩ : V)} : Set V) n),
        (inclMap V hyV n).hom α = μ y ∧ (pointMap gV (⟨y, hyV⟩ : V) hne n).hom α = μ' (f y)) ↔
      Matches (Subtype.val : U → M) hU.isOpenEmbedding_subtypeVal (U.domRestrict f) he μ μ'
        ⟨y, hy⟩ := by
  constructor
  · rintro ⟨V, hV, hyV, gV, hgV, hne, α, h₁, h₂⟩
    obtain ⟨β, hβ⟩ := exists_window_class hV hU hyV hy (gV := ⟨U.domRestrict f, he.continuous⟩) hgV
      (fun _ => rfl) hne (fun _ hp h => hp (he.injective h)) α h₁ h₂
    exact ⟨β, hβ.1, hβ.2⟩
  · rintro ⟨α, h₁, h₂⟩
    exact ⟨U, hU, hy, ⟨U.domRestrict f, he.continuous⟩, fun _ => rfl,
      fun _ hp h => hp (he.injective h), α, h₁, h₂⟩

/-- No map carries an orientation and its opposite at a point to one generator. -/
theorem not_window_neg [T2Space N] {f : M → N} {x : M}
    (hN : ∃ e : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin n)), f x ∈ e.source)
    {U V : Set M} (hU : IsOpen U) (hV : IsOpen V) (hxU : x ∈ U) (hxV : x ∈ V) {gU : C(U, N)}
    {gV : C(V, N)} (hgU : ∀ p : U, gU p = f p) (hgV : ∀ p : V, gV p = f p)
    (hneU : MapsTo gU ({(⟨x, hxU⟩ : U)}ᶜ : Set U) ({f x}ᶜ : Set N))
    (hneV : MapsTo gV ({(⟨x, hxV⟩ : V)}ᶜ : Set V) ({f x}ᶜ : Set N))
    {a : homologyAlong ℤ ({x} : Set M) n} (ν : LocalOrientation ℤ n N (f x))
    (α : homologyAlong ℤ ({(⟨x, hxU⟩ : U)} : Set U) n)
    (β : homologyAlong ℤ ({(⟨x, hxV⟩ : V)} : Set V) n)
    (ha : (inclMap U hxU n).hom α = a)
    (hb : (pointMap gU (⟨x, hxU⟩ : U) hneU n).hom α = ν.val)
    (ha' : (inclMap V hxV n).hom β = -a) :
    (pointMap gV (⟨x, hxV⟩ : V) hneV n).hom β ≠ ν.val := fun hb' =>
  localOrientation_ne_neg hN ν
    (window_image_neg hU hV hxU hxV hgU hgV hneU hneV α β ha hb ha' hb')

end Export
