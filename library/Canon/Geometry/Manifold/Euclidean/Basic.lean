import Canon.Geometry.Manifold.Euclidean.Defs

open Set

namespace CoordinateSpace

variable {A B : Type*}

/-- The tangent manifold `DM` of `M ⊆ ℝ^A`: the set of pairs `(x, v)` with `x ∈ M` and `v` in the
tangent space `DM_x`, as a subset of `ℝ^A × ℝ^A = ℝ^(A ⊕ A)` (the point is `p ∘ Sum.inl`, the
vector `p ∘ Sum.inr`). For `M` a smooth `n`-manifold it is a smooth `2n`-manifold.
Original citation: Milnor, Stasheff, Characteristic Classes, §1.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, §2.2.
Catalogue: ht-con-tangent-manifold. -/
def tangentManifold (M : Set (A → ℝ)) : Set (A ⊕ A → ℝ) :=
  {p | p ∘ Sum.inl ∈ M ∧ p ∘ Sum.inr ∈ tangentSpace M (p ∘ Sum.inl)}

/-- A map `f : M → ℝ^B` on `M ⊆ ℝ^A` is smooth at `x ∈ M` if for some local parametrization
`(U, V, h)` of `M` with `x = h(x₀)`, `x₀ ∈ U`, the composite `f ∘ h` is smooth (coordinatewise
`C^∞`) throughout an open neighbourhood `W ⊆ U` of `x₀`. A map into `N ⊆ ℝ^B` is smooth at `x`
when its composite with `N ↪ ℝ^B` is.
Original citation: Milnor, Stasheff, Characteristic Classes, §1.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Chapter 2, Definition 2.1.
Catalogue: ht-def-smooth-map-at-a-point. -/
def SmoothAt (M : Set (A → ℝ)) (f : M → B → ℝ) (x : M) : Prop :=
  ∃ (n : ℕ) (φ : LocalParametrization M n), x ∈ φ.target ∧
    ∃ W : Set (Fin n → ℝ), IsOpen W ∧ φ.chart x ∈ W ∧ W ⊆ φ.source ∧
      SmoothOn (fun u => f (φ.toOpenPartialHomeomorph u)) W

/-- The set `F = C^∞(M, ℝ)` of smooth real valued functions on `M ⊆ ℝ^A`, the index set of the
canonical embedding `M → ℝ^F`.
Original citation: Milnor, Stasheff, Characteristic Classes, p. 14.
See more: Dziewa-Dawidczyk–Pasternak-Winiarski, On differential completions and compactifications of a
differential space, arXiv:1103.5567, §2, after Proposition 2.2.
Catalogue: ht-con-canonical-embedding-of-a-smooth-manifold-into-r-f. -/
def smoothFunctions (M : Set (A → ℝ)) : Set (M → ℝ) :=
  {f | ∀ x, SmoothAt M (fun x (_ : Unit) => f x) x}

/-- The canonical (evaluation) map `i : X → ℝ^F` of a family `F` of real valued functions on a
set `X`, `i(x)(f) = f(x)`. For a smooth manifold `M ⊆ ℝ^A` and `F = smoothFunctions M` it is the
canonical embedding of `M` into `ℝ^F`, with image `M₁ = i(M)`.
Original citation: Milnor, Stasheff, Characteristic Classes, p. 14.
See more: Dziewa-Dawidczyk–Pasternak-Winiarski, On differential completions and compactifications of a
differential space, arXiv:1103.5567, §2, after Proposition 2.2.
Catalogue: ht-con-canonical-embedding-of-a-smooth-manifold-into-r-f. -/
def canonicalEmbedding {X : Type*} (F : Set (X → ℝ)) : X → F → ℝ :=
  fun x f => (f : X → ℝ) x

/-- A family `F` of real valued functions on a set `X` is a basis for a smoothness structure if it
separates points (the canonical map `i : X → ℝ^F` is injective) and `i(X) ⊆ ℝ^F` is a smooth
manifold (of some dimension). `F` need not be all smooth functions on `i(X)`.
Original citation: Milnor, Stasheff, Characteristic Classes, p. 14.
See more: Dziewa-Dawidczyk–Pasternak-Winiarski, On differential completions and compactifications of a
differential space, arXiv:1103.5567.
Catalogue: ht-def-basis-for-a-smoothness-structure. -/
def IsSmoothnessBasis {X : Type*} (F : Set (X → ℝ)) : Prop :=
  Function.Injective (canonicalEmbedding F) ∧
    ∃ n, IsSmoothManifold (range (canonicalEmbedding F)) n

/-- A family `F` of real valued functions on a set `X` is a smoothness structure on `X` if it
separates points, `i(X) ⊆ ℝ^F` is a smooth manifold, and `F` is precisely the set of functions
`g ∘ i` with `g` a smooth real valued function on the manifold `i(X)`.
Original citation: Milnor, Stasheff, Characteristic Classes, §1.
See more: Dziewa-Dawidczyk–Pasternak-Winiarski, On differential completions and compactifications of a
differential space, arXiv:1103.5567, Definition 2.3.
Catalogue: ht-def-smooth-structure. -/
def IsSmoothnessStructure {X : Type*} (F : Set (X → ℝ)) : Prop :=
  IsSmoothnessBasis F ∧
    F = (fun g => g ∘ rangeFactorization (canonicalEmbedding F)) ''
      smoothFunctions (range (canonicalEmbedding F))

/-- The canonical map evaluates: `i(x)(f) = f(x)`.
Original citation: Milnor, Stasheff, Characteristic Classes, p. 14.
See more: Dziewa-Dawidczyk–Pasternak-Winiarski, On differential completions and compactifications of a
differential space, arXiv:1103.5567, §2, after Proposition 2.2.
Catalogue: ht-con-canonical-embedding-of-a-smooth-manifold-into-r-f. -/
@[simp]
theorem canonicalEmbedding_apply {X : Type*} (F : Set (X → ℝ)) (x : X) (f : F) :
    canonicalEmbedding F x f = (f : X → ℝ) x :=
  rfl

end CoordinateSpace
