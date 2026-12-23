/-
The skein module of a system of fields and local relations.
-/
import Canon.BlobComplex.LocalRelations
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The skein module

The linear combinations of fields on a manifold with fixed boundary value, modulo those obtained
by gluing a local relation on an embedded ball to a field on the rest.

## Main definitions

* `BlobComplex.SystemOfFields.LocalRelations.SkeinModule U M c`: the module `A(M; c)`.
-/

open Set

universe w

noncomputable section

namespace BlobComplex.SystemOfFields

instance {n k : ℕ} (S : SystemOfFields n) (K : Type w) [CommRing K] (X : Manifold (k + 1))
    (c : S.Field X.boundary) : AddCommGroup ↥(S.withBoundary K X c) :=
  (S.withBoundary K X c).addCommGroup

namespace LocalRelations

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [CommRing K] (U : S.LocalRelations K)
  (M : Manifold (n + 1)) (c : S.Field M.boundary)

/-- A combination `u • r`: a local relation `u` on an embedded ball glued to a field `r` on the
rest. -/
def IsGluedRelation (y : S.LinearFields K M) : Prop :=
  ∃ (P R : Manifold (n + 1)) (hP : P.IsBall) (h : GluingSequence (P.sum R) M),
    Function.Injective (fun p => h.proj (Sum.inl p)) ∧
    ∃ (b : S.Field P.boundary) (u : S.LinearFields K P) (r : S.Field R),
      u ∈ U.rel P hP b ∧ y = S.glueLinear K h (S.withField K r u)

/-- The span of the glued relations with boundary value `c`. -/
def skeinRelations : Submodule K (S.LinearFields K M) :=
  Submodule.span K {y | y ∈ S.withBoundary K M c ∧ U.IsGluedRelation M y}

/-- The **skein module** `A(M; c)`: linear combinations of fields on `M` with boundary value `c`,
modulo those obtained by gluing a local relation on an embedded ball to a field on the rest.

See more: morrison-walker-blob-complex p.19
Convention: the boundary value `c` is fixed, the case of empty boundary having a single one; the rest of `M` is a manifold glued to the ball by a gluing decomposition, as the closure of the complement need not be a manifold. -/
def SkeinModule : Type w :=
  ↥(S.withBoundary K M c) ⧸ (U.skeinRelations M c).comap (S.withBoundary K M c).subtype

instance : AddCommGroup (U.SkeinModule M c) :=
  inferInstanceAs (AddCommGroup (↥(S.withBoundary K M c) ⧸ _))

instance : Module K (U.SkeinModule M c) :=
  inferInstanceAs (Module K (↥(S.withBoundary K M c) ⧸ _))

/-- The quotient map onto the skein module. -/
def skeinMk : ↥(S.withBoundary K M c) →ₗ[K] U.SkeinModule M c :=
  Submodule.mkQ _

end LocalRelations

end BlobComplex.SystemOfFields

end
