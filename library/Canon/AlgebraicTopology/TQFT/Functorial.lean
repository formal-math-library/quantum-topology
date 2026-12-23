import Canon.AlgebraicTopology.TQFT.LinearRepresentation
import Canon.CategoryTheory.Monoidal.Functor.Strong
import Canon.Geometry.Manifold.Bordism.TwoCob
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Geometry.Manifold.Instances.Sphere

open CategoryTheory MonoidalCategory Set Manifold TopologicalSpace
open scoped ContDiff

noncomputable section

universe u v u₁ v₁

namespace ClosedOrientedManifold

variable {n : ℕ}

/-- The symmetric monoidal category `(Cob(n + 1), ⊔, ∅, T)`: the disjoint-union monoidal structure
together with a symmetry `Y ⊔ Y' ≅ Y' ⊔ Y` whose forward map is the class of every twist cobordism
`T_{Y,Y'}`, one of which exists for each pair `Y`, `Y'`.
See more: Kock, Frobenius algebras and 2D topological quantum field theories, §3.1.11.
Catalogue: qt-def-category-of-n-dimensional-topological-quantum-field-theories. -/
structure DisjointUnionBraiding (C : OrientedBordismCategory.{u} n) where
  /-- The disjoint-union monoidal structure `(Cob(n + 1), ⊔, ∅)`. -/
  toDisjointUnionMonoidal : DisjointUnionMonoidal C
  /-- The symmetry of `(Cob(n + 1), ⊔, ∅)`. -/
  symmetric : @SymmetricCategory (ClosedOrientedManifold.{u} n) C.toCategory
    toDisjointUnionMonoidal.monoidal
  exists_isTwist : ∀ Y Y' : ClosedOrientedManifold.{u} n,
    ∃ W : Cobordism (toDisjointUnionMonoidal.monoidal.tensorObj Y Y')
      (toDisjointUnionMonoidal.monoidal.tensorObj Y' Y), toDisjointUnionMonoidal.IsTwist W
  braiding_eq : ∀ (Y Y' : ClosedOrientedManifold.{u} n)
    (W : Cobordism (toDisjointUnionMonoidal.monoidal.tensorObj Y Y')
      (toDisjointUnionMonoidal.monoidal.tensorObj Y' Y)), toDisjointUnionMonoidal.IsTwist W →
    @Iso.hom _ C.toCategory _ _ (symmetric.braiding Y Y') = W.toClass

namespace DisjointUnionBraiding

variable {C : OrientedBordismCategory.{u} n}

/-- The symmetric monoidal category `(Cob(n + 1), ⊔, ∅, T)` carried by `S`: a type synonym of
`ClosedOrientedManifold n` carrying the category `C`, the monoidal structure and the symmetry of
`S`.
See more: Kock, Frobenius algebras and 2D topological quantum field theories, §3.1.11.
Catalogue: qt-def-category-of-n-dimensional-topological-quantum-field-theories. -/
def Cob (_ : DisjointUnionBraiding C) : Type (u + 1) := ClosedOrientedManifold.{u} n

variable (S : DisjointUnionBraiding C)

/-- The category structure of `C` (composition by gluing) on `S.Cob`.
See more: Kock, Frobenius algebras and 2D topological quantum field theories, §3.1.11.
Catalogue: qt-def-category-of-n-dimensional-topological-quantum-field-theories. -/
instance category : Category S.Cob := C.toCategory

/-- The disjoint-union monoidal structure of `S` on `S.Cob`.
See more: Kock, Frobenius algebras and 2D topological quantum field theories, §3.1.11.
Catalogue: qt-def-category-of-n-dimensional-topological-quantum-field-theories. -/
instance monoidalCategory : MonoidalCategory S.Cob := S.toDisjointUnionMonoidal.monoidal

/-- The symmetry of `S` (twist cobordisms) on `S.Cob`.
See more: Kock, Frobenius algebras and 2D topological quantum field theories, §3.1.11.
Catalogue: qt-def-category-of-n-dimensional-topological-quantum-field-theories. -/
instance symmetricCategory : SymmetricCategory S.Cob := S.symmetric

end DisjointUnionBraiding

end ClosedOrientedManifold

open ClosedOrientedManifold in
/-- The category `(n + 1)TQFT_K = Repr_K(Cob(n + 1)) = SymMonCat(Cob(n + 1), Vect_K)` of
`(n + 1)`-dimensional topological quantum field theories over `K`: symmetric monoidal functors from
the oriented bordism category `(Cob(n + 1), ⊔, ∅, T)` of `S` (objects closed oriented
`n`-manifolds) to `Vect_K`, with monoidal natural transformations as arrows. Kock's indexing of
`nCob` differs from ours by one. Dictionary: Lean's `n` is Kock's `n - 1`;
`RepresentationCat K S` over `OrientedBordismCategory n` is Kock's `(n + 1)TQFT_K`
(`n = 0`: `1TQFT_K`; `n = 1`: `2TQFT_K`).
Kock's `τ_{X,Y}F = τ'_{XF,YF}` is read strongly, as in `LinearRepresentation`. Not claimed: that
`RepresentationCat K S` is independent of the chosen `S` (no equivalence
`RepresentationCat K S ≌ RepresentationCat K S'` is proved here). `S.Cob` is non-skeletal;
Kock's `2Cob` (§3.1.12) is the skeleton; equivalence not claimed.
See more: Kock, Frobenius algebras and 2D topological quantum field theories, §3.1.11.
Catalogue: qt-def-category-of-n-dimensional-topological-quantum-field-theories. -/
abbrev RepresentationCat (K : Type v) [Field K] {n : ℕ} {C : OrientedBordismCategory.{u} n}
    (S : DisjointUnionBraiding C) : Type _ :=
  LinearRepresentation K S.Cob

namespace ClosedOrientedManifold

variable {n : ℕ}

/-- `P` is a connected sum `M # N` of closed oriented `n`-manifolds: ball charts `β`, `β'` (open
smooth embeddings of `ℝⁿ`) and orientation-preserving `e`, `e'`, smooth embeddings off the centres
`β 0`, `β' 0`, covering `P`, meeting exactly in the punctured balls, glued by the inversion
`e (β x) = e' (β' (x / ‖x‖²))`.
See more: Juhász, Defining and classifying TQFTs via surgery, §7, unnumbered, prose (Proof of
Proposition 1.1).
Catalogue: qt-def-multiplicative-3-manifold-invariant-funar. -/
def IsConnectedSumOf (M N P : ClosedOrientedManifold.{u} n) : Prop :=
  ∃ (β : EuclideanSpace ℝ (Fin n) → M) (β' : EuclideanSpace ℝ (Fin n) → N) (e : M → P)
    (e' : N → P),
    IsSmoothEmbedding (𝓡 n) (𝓡 n) ∞ β ∧ IsOpen (range β) ∧
    IsSmoothEmbedding (𝓡 n) (𝓡 n) ∞ β' ∧ IsOpen (range β') ∧
    IsSmoothEmbedding (𝓡 n) (𝓡 n) ∞
      (fun x : (⟨{β 0}ᶜ, isOpen_compl_singleton⟩ : Opens M) => e x) ∧
    IsSmoothEmbedding (𝓡 n) (𝓡 n) ∞
      (fun x : (⟨{β' 0}ᶜ, isOpen_compl_singleton⟩ : Opens N) => e' x) ∧
    e '' {β 0}ᶜ ∪ e' '' {β' 0}ᶜ = univ ∧ e '' {β 0}ᶜ ∩ e' '' {β' 0}ᶜ = e '' (β '' {0}ᶜ) ∧
    (∀ x ≠ 0, e (β x) = e' (β' ((‖x‖ ^ 2)⁻¹ • x))) ∧
    M.orientation.IsPreservedBy P.orientation e ∧ N.orientation.IsPreservedBy P.orientation e'

/-- A multiplicative invariant of oriented 3-manifolds (Funar): a complex-valued invariant `f` of
closed oriented smooth 3-manifolds under orientation-preserving diffeomorphism with
`f(M # N) = f(M) f(N)` for connected `M`, `N`, `f(-M) = conj f(M)` (`-M`: reversed orientation)
and `f(S³) = 1`. Three departures from the source's wording: (1) invariance is under
orientation-preserving diffeomorphism of smooth manifolds, not homeomorphism; not claimed: the
equivalence of the two, which needs Moise and Munkres (orientation-preservingly homeomorphic closed
smooth 3-manifolds are orientation-preservingly diffeomorphic); (2) `f(M # N) = f(M) f(N)` is asked
for connected summands `M`, `N` only; (3) multiplicativity does not bind values on disconnected or
empty manifolds (invariance and `map_neg` still do), so ⸤f uniquely extends⸥ can hold on connected
`M` only. The condition `f(-M) = conj f(M)` is our reading.
See more: Juhász, Defining and classifying TQFTs via surgery, §7, unnumbered, prose (Proof of
Proposition 1.1).
Catalogue: qt-def-multiplicative-3-manifold-invariant-funar. -/
structure MultiplicativeInvariant where
  /-- The invariant `f`. -/
  toFun : ClosedOrientedManifold.{u} 3 → ℂ
  map_eq_of_diffeomorph : ∀ (M N : ClosedOrientedManifold.{u} 3)
    (φ : Diffeomorph (𝓡 3) (𝓡 3) M N ∞), M.orientation.IsPreservedBy N.orientation φ →
      toFun M = toFun N
  map_connectedSum : ∀ M N P : ClosedOrientedManifold.{u} 3, ConnectedSpace M →
    ConnectedSpace N → M.IsConnectedSumOf N P → toFun P = toFun M * toFun N
  map_neg : ∀ M : ClosedOrientedManifold.{u} 3,
    toFun { M with orientation := M.orientation.neg } = starRingEnd ℂ (toFun M)
  map_sphere : ∀ M : ClosedOrientedManifold.{u} 3,
    Nonempty (Diffeomorph (𝓡 3) (𝓡 3) M (Metric.sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1) ∞) →
      toFun M = 1

end ClosedOrientedManifold
