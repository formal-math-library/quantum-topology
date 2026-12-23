import Canon.Geometry.Manifold.Corners

/-!
# Compatible charts of a manifold with corners

A chart of a manifold with corners is a homeomorphism `φ` from a subset `U` of a space `X` onto a
subset of the quadrant `ℝ^m_+ = [0, ∞)^m`. Two charts are compatible when the transition map
between them is a diffeomorphism from the image of the overlap in the first chart onto its image
in the second, smoothness of a map on a subset of `ℝ^m_+` meaning that it extends to a smooth map
on an open subset of `ℝ^m`.

The charts here are homeomorphisms `U ≃ₜ S` between a subset `U` of `X` and a subset `S` of
`EuclideanQuadrant m`, so their images are arbitrary subsets of the quadrant. For charts with open
domain and open image the relation is `OpenPartialHomeomorph.CornerCompatible`, which atlases use.
-/

open scoped ContDiff

namespace EuclideanQuadrant

variable {X : Type*} {m : ℕ}

/-- For maps `f : U → ℝ^m_+` and `f' : U' → ℝ^m_+` defined on subsets of `X`, the assignment
`f x ↦ f' x`, for `x` in `U ∩ U'`, is *smooth* on the subset `f (U ∩ U')` of `ℝ^m_+`: some open
subset `W` of `ℝ^m` containing `f (U ∩ U')` carries a `C^∞` map `g` with `g (f x) = f' x` for all
`x` in `U ∩ U'`. When `f` is injective this says that `f' ∘ f⁻¹` is smooth on `f (U ∩ U')`. -/
def SmoothTransition {U U' : Set X} (f : U → EuclideanQuadrant m)
    (f' : U' → EuclideanQuadrant m) : Prop :=
  ∃ (W : Set (EuclideanSpace ℝ (Fin m))) (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)),
    IsOpen W ∧ ContDiffOn ℝ ∞ g W ∧
      ∀ (x : X) (hx : x ∈ U) (hx' : x ∈ U'),
        (f ⟨x, hx⟩).1 ∈ W ∧ g (f ⟨x, hx⟩).1 = (f' ⟨x, hx'⟩).1

end EuclideanQuadrant

namespace Homeomorph

variable {X : Type*} [TopologicalSpace X] {m : ℕ}

/-- Two charts `φ : U → ℝ^m_+` and `φ' : U' → ℝ^m_+` on a space `X`, homeomorphisms from the
subsets `U` and `U'` of `X` onto subsets `S` and `S'` of the quadrant, are *compatible* if the
transition map `φ' ∘ φ⁻¹` is a diffeomorphism from `V = φ (U ∩ U')` onto its image
`φ' (U ∩ U')`: it is smooth on `V`, and its inverse `φ ∘ φ'⁻¹` is smooth on `φ' (U ∩ U')`. Here a
map defined on a subset of `ℝ^m_+` is smooth if it agrees there with a `C^∞` map defined on an open
subset of `ℝ^m` containing the subset (`EuclideanQuadrant.SmoothTransition`). Charts are
injective, so the transition map is injective on `V`. Charts with disjoint domains are compatible.
Convention: `X` is any topological space and the domains `U`, `U'` are any subsets of it, where the source has open subsets of a topological manifold; the images `S`, `S'` are arbitrary subsets of `ℝ^m_+`.
See more: schommer-pries-thesis-2d-extended-tqft p.204 -/
def IsCornerCompatible {U U' : Set X} {S S' : Set (EuclideanQuadrant m)} (φ : U ≃ₜ S)
    (φ' : U' ≃ₜ S') : Prop :=
  EuclideanQuadrant.SmoothTransition (fun u => (φ u : EuclideanQuadrant m))
      (fun u => (φ' u : EuclideanQuadrant m)) ∧
    EuclideanQuadrant.SmoothTransition (fun u => (φ' u : EuclideanQuadrant m))
      (fun u => (φ u : EuclideanQuadrant m))

end Homeomorph
