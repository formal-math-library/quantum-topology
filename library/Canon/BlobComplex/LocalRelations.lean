/-
Local relations for a system of fields.
-/
import Canon.BlobComplex.Fields
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.Supported

/-!
# Local relations

Linear combinations of fields are elements of the free module on the fields.  A local relation
is a family of submodules of linear combinations of fields on balls with given boundary value,
which is functorial, contains the differences of extended isotopic fields and is an ideal for
gluing.

## Main definitions

* `BlobComplex.SystemOfFields.LocalRelations S K`: the local relations with coefficients in `K`.
-/

open Set

universe w

noncomputable section

namespace BlobComplex.SystemOfFields

section

variable {n k : ℕ} (S : SystemOfFields n) (K : Type w) [CommRing K]

/-- The linear combinations of fields. -/
abbrev LinearFields (X : Manifold k) : Type w := S.Field X →₀ K

/-- The linear combinations of fields with boundary value `c`. -/
abbrev withBoundary (X : Manifold (k + 1)) (c : S.Field X.boundary) :
    Submodule K (S.LinearFields K X) :=
  Finsupp.supported K K {x | S.bd x = c}

/-- The action of a homeomorphism on linear combinations of fields. -/
abbrev mapLinear {X Y : Manifold k} (e : X ≃ₜ Y) : S.LinearFields K X →ₗ[K] S.LinearFields K Y :=
  Finsupp.lmapDomain K K (S.map e)

/-- Gluing linear combinations of fields term by term; a term that does not glue gives zero. -/
def glueLinear {X W : Manifold k} (h : GluingSequence X W) :
    S.LinearFields K X →ₗ[K] S.LinearFields K W :=
  Finsupp.linearCombination K fun x => (S.glueAlong h x).elim 0 fun w => Finsupp.single w 1

/-- The combination `u` on `P` together with the field `r` on `R`. -/
def withField {P R : Manifold k} (r : S.Field R) :
    S.LinearFields K P →ₗ[K] S.LinearFields K (P.sum R) :=
  Finsupp.lmapDomain K K fun p => S.sumEquiv P R (p, r)

/-- The coefficient of the field `r` on `R` in a combination on `P ⊔ R`. -/
def slice {P R : Manifold k} (r : S.Field R) :
    S.LinearFields K (P.sum R) →ₗ[K] S.LinearFields K P :=
  Finsupp.lcomapDomain (fun p => S.sumEquiv P R (p, r))
    fun _ _ h => (Prod.ext_iff.1 ((S.sumEquiv P R).injective h)).1

end

section

variable {n : ℕ} (S : SystemOfFields (n + 1)) (K : Type w) [CommRing K]

/-- The combinations on `Z` whose restriction to the component `P` lies in the sum over the
boundary values of `U`. -/
def restrictionMem (U : ∀ B : Manifold (n + 1), B.IsBall → S.Field B.boundary →
      Submodule K (S.LinearFields K B))
    {P R Z : Manifold (n + 1)} (hP : P.IsBall) (e : P.sum R ≃ₜ Z) :
    Submodule K (S.LinearFields K Z) :=
  ⨅ r, (⨆ b, U P hP b).comap (S.slice K r ∘ₗ S.mapLinear K e.symm)

/-- A **local relation** for a system of fields: for every ball of top dimension and boundary
value a submodule of the linear combinations of fields with that boundary value, preserved by
homeomorphisms, containing the differences of extended isotopic fields, and an ideal for gluing.

See more: morrison-walker-blob-complex p.18
See more: morrison-walker-blob-complex p.22
Convention: coefficients are in any commutative ring; a union of a ball `P` and a manifold `R` to a ball `Q` is a gluing decomposition of `Q` starting at their disjoint union, as on p.22, so the boundary of `P` may be glued to itself, as the twigs of p.23 need; the glued relation splits by boundary values. -/
structure LocalRelations where
  /-- The relations on a ball with given boundary value. -/
  rel : ∀ B : Manifold (n + 1), B.IsBall → S.Field B.boundary →
    Submodule K (S.LinearFields K B)
  rel_le : ∀ B hB b, rel B hB b ≤ S.withBoundary K B b
  map_rel : ∀ (B B' : Manifold (n + 1)) hB hB' (f : B ≃ₜ B') b,
    (rel B hB b).map (S.mapLinear K f) = rel B' hB' (S.map (Manifold.boundaryMap f) b)
  sub_mem_of_extendedIsotopic : ∀ (B : Manifold (n + 1)) hB (x y : S.Field B),
    S.ExtendedIsotopic x y →
      Finsupp.single x 1 - Finsupp.single y 1 ∈ rel B hB (S.bd x)
  ideal : ∀ {P R Q : Manifold (n + 1)} (hP : P.IsBall) (hQ : Q.IsBall)
    (h : GluingSequence (P.sum R) Q) (b : S.Field P.boundary) (u : S.LinearFields K P)
    (r : S.Field R), u ∈ rel P hP b →
      S.glueLinear K h (S.withField K r u) ∈ ⨆ b', rel Q hQ b'

end

end BlobComplex.SystemOfFields

end
