import Canon.AlgebraicTopology.HQFT.Basic
import Canon.AlgebraicTopology.HQFT.Cohomological
import Mathlib.Algebra.Module.LinearMap.Star
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.SesquilinearForm.Basic

open CategoryTheory
open scoped TensorProduct

universe u v w

noncomputable section

namespace HQFT

variable {X : Type v} [TopologicalSpace X] {x : X} {n : ℕ} {K : Type w} [CommRing K] [StarRing K]

/-- A Hermitian structure on HQFT data `(A, τ)`: a non-degenerate Hermitian pairing
`⟨·, ·⟩_M` on every `A_M` (conjugate linear in the first variable, `conj ⟨a, b⟩ = ⟨b, a⟩`, with
bijective adjoint `A_M → Hom_K(A_M, K)`), invariant under X-homeomorphisms (1.7.1) and with
`⟨τ(W) a, b⟩ = ⟨a, τ(-W) b⟩` for every X-cobordism `W` (1.7.2). The multiplicativity and unit
parts of (1.7.1) need the monoidal structure of an HQFT; see `HQFT.HermitianStructure`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §1.7, Definition.
Catalogue: qt-def-hermitian-tqft. -/
structure Data.HermitianStructure (D : Data.{u} X x n K) where
  /-- The pairing `⟨·, ·⟩_M`. -/
  pairing : ∀ M, D.space M →ₗ⋆[K] D.space M →ₗ[K] K
  isSymm : ∀ M, (pairing M).IsSymm
  bijective : ∀ M, Function.Bijective (pairing M)
  pairing_act : ∀ {M N : XManifold.{u} X x n} (f : M.XHomeomorph N) (a b : D.space M),
    pairing N (D.act f a) (D.act f b) = pairing M a b
  pairing_τ : ∀ (W : XCobordism.{u} X x n) (a : D.space W.xBase₀) (b : D.space W.xBase₁),
    pairing W.xBase₁ (D.τ W a) b = pairing W.xBase₀ a (D.τ W.reverse b)

/-- A Hermitian structure on an HQFT `(A, τ)`: a Hermitian structure on its data that is moreover
multiplicative under disjoint union, `⟨a ⊗ b, a' ⊗ b'⟩_{M ⊔ N} = ⟨a, a'⟩_M ⟨b, b'⟩_N` under
`A_{M ⊔ N} ≅ A_M ⊗ A_N`, and is the unit `1 × 1`-matrix `⟨k, l⟩ = k̄ l` on `A_∅ = K` (1.7.1).
See more: Turaev, HQFTs in dimension 2 and group algebras, §1.7, Definition.
Catalogue: qt-def-hermitian-tqft. -/
structure HermitianStructure (H : HQFT.{u} X x n K) extends Data.HermitianStructure H.toData where
  pairing_tensor : ∀ {M N L : XManifold.{u} X x n} (D : M.DisjointUnion N L) (a a' : H.space M)
    (b b' : H.space N), pairing L ((H.tensorIso D).symm (a ⊗ₜ b))
      ((H.tensorIso D).symm (a' ⊗ₜ b')) = pairing M a a' * pairing N b b'
  pairing_unit : ∀ (M : XManifold.{u} X x n) (h : IsEmpty M.M) (a b : H.space M),
    pairing M a b = star (H.unitIso M h a) * H.unitIso M h b

end HQFT

open HQFT

/-- An `(n+1)`-dimensional Hermitian HQFT with target `(X, x)` over a ring with involution `K`:
an HQFT together with a Hermitian structure.
See more: Turaev, HQFTs in dimension 2 and group algebras, §1.7, Definition.
Catalogue: qt-def-hermitian-tqft. -/
structure HermitianHQFT (X : Type v) [TopologicalSpace X] (x : X) (n : ℕ) (K : Type w) [CommRing K]
    [StarRing K] where
  /-- The underlying HQFT. -/
  toHQFT : HQFT.{u} X x n K
  /-- The Hermitian structure. -/
  hermitian : toHQFT.HermitianStructure

namespace HermitianHQFT

variable {X : Type v} [TopologicalSpace X] {x : X} {n : ℕ}

/-- A Hermitian HQFT over `ℂ` (with complex conjugation) is unitary if every Hermitian form
`⟨·, ·⟩_M` is positive definite: `⟨a, a⟩_M > 0` for `a ≠ 0` (`⟨a, a⟩_M` is real by symmetry).
See more: Turaev, HQFTs in dimension 2 and group algebras, §1.7, unnumbered.
Catalogue: qt-def-unitary-tqft-2. -/
def IsUnitary (H : HermitianHQFT.{u} X x n ℂ) : Prop :=
  ∀ (M : XManifold.{u} X x n) (a : H.toHQFT.space M), a ≠ 0 → 0 < (H.hermitian.pairing M a a).re

variable {K : Type w} [CommRing K] [StarRing K]

/-- A morphism of Hermitian HQFTs: a morphism `{ρ_M}` of the underlying HQFTs in
`Q_{n+1}(X, x)` preserving the Hermitian pairings, `⟨ρ_M a, ρ_M b⟩'_M = ⟨a, b⟩_M`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §1.7, unnumbered.
Catalogue: qt-def-categories-of-hermitian-and-unitary-hqft-s. -/
@[ext]
structure Hom (H H' : HermitianHQFT.{u} X x n K) where
  /-- The underlying morphism of HQFTs. -/
  toHom : H.toHQFT ⟶ H'.toHQFT
  pairing_app : ∀ (M : XManifold.{u} X x n) (a b : H.toHQFT.space M),
    H'.hermitian.pairing M (HQFT.Hom.app toHom M a) (HQFT.Hom.app toHom M b) =
      H.hermitian.pairing M a b

/-- The category `HQ_{n+1}(X)` of `(n+1)`-dimensional Hermitian HQFTs with target `(X, x)`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §1.7, unnumbered.
Catalogue: qt-def-categories-of-hermitian-and-unitary-hqft-s. -/
instance : Category (HermitianHQFT.{u} X x n K) where
  Hom := Hom
  id H := ⟨𝟙 H.toHQFT, fun _ _ _ => rfl⟩
  comp ρ σ := ⟨ρ.toHom ≫ σ.toHom, fun M a b => (σ.pairing_app M _ _).trans (ρ.pairing_app M a b)⟩
  id_comp ρ := Hom.ext (Category.id_comp ρ.toHom)
  comp_id ρ := Hom.ext (Category.comp_id ρ.toHom)
  assoc ρ σ τ := Hom.ext (Category.assoc ρ.toHom σ.toHom τ.toHom)

end HermitianHQFT

variable (X : Type v) [TopologicalSpace X] (x : X) (n : ℕ) in
/-- The category `UQ_{n+1}(X)` of `(n+1)`-dimensional unitary HQFTs with target `(X, x)`: the full
subcategory of `HQ_{n+1}(X)` (over `ℂ`) on the unitary ones.
See more: Turaev, HQFTs in dimension 2 and group algebras, §1.7, unnumbered.
Catalogue: qt-def-categories-of-hermitian-and-unitary-hqft-s. -/
abbrev UnitaryHQFT :=
  ObjectProperty.FullSubcategory (C := HermitianHQFT.{u} X x n ℂ) HermitianHQFT.IsUnitary

namespace HQFT

variable {n : ℕ} {X : Type u} [TopologicalSpace X] {x : X} (K : Type u) [CommRing K] [StarRing K]
  (Φ : FundamentalClasses.{u} n) (θ : (TopCat.of X).singularCocycles (Additive Kˣ) (n + 1))

/-- The Hermitian pairing on `A^θ_M` of the primitive cohomological HQFT: the sesquilinear form
with `⟨⟨a⟩, ⟨a⟩⟩_M = 1` for every fundamental cycle `a` of `M` (zero if no such form exists).
It is unique, `A^θ_M` being generated by any one `⟨a⟩`; it exists, and is a Hermitian structure,
when `θ` takes values in `S = {k ∈ K* | k k̄ = 1}`, since then `⟨a⟩ = θ(c) ⟨b⟩` preserves it.
See more: Turaev, HQFTs in dimension 2 and group algebras, §1.7, unnumbered.
Catalogue: qt-con-hermitian-structure-on-the-primitive-cohomological-hqft-via. -/
def primitivePairing (M : XManifold.{u} X x n) :
    primitiveSpace K Φ θ M →ₗ⋆[K] primitiveSpace K Φ θ M →ₗ[K] K := by
  classical
  exact if h : ∃ B : primitiveSpace K Φ θ M →ₗ⋆[K] primitiveSpace K Φ θ M →ₗ[K] K,
      ∀ a : Φ.cycles M.toPointedClosedManifold, B (primitiveGen K Φ θ a) (primitiveGen K Φ θ a) = 1
    then h.choose else 0

end HQFT

end
