/-
Self-duality and symmetric and skew invariant forms, as properties of a representation.
-/
import Canon.RingTheory.HopfAlgebra.FrobeniusSchur
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# The properties in the Frobenius–Schur theorem

Let `ρ` be a representation of a Hopf algebra `H` over a field on a vector space `V`.

* `RefAgreement.Hopf.IsSelfDualRep ρ`: `V` is isomorphic to its dual as a representation.
* `RefAgreement.Hopf.HasSymmetricInvariantForm ρ`, `RefAgreement.Hopf.HasSkewInvariantForm ρ`:
  `V` carries a non-degenerate invariant bilinear form that is symmetric, respectively
  skew-symmetric.
-/

namespace RefAgreement.Hopf

variable {k H V : Type*} [Field k] [Ring H] [HopfAlgebra k H] [AddCommGroup V] [Module k V]

/-- A representation `ρ` of a Hopf algebra on `V` is *self-dual* when some linear isomorphism
`V ≃ Module.Dual k V` intertwines `ρ` with its dual representation, on which `h` acts by the
transpose of `ρ (S h)`.

See more: linchenko-montgomery-frobenius-schur-theorem-hopf p.2
Convention: any Hopf algebra over a field and any space, whether irreducible or not. -/
def IsSelfDualRep (ρ : H →ₐ[k] Module.End k V) : Prop :=
  ∃ e : V ≃ₗ[k] Module.Dual k V, _root_.Hopf.IsRepHom ρ (_root_.Hopf.dualRep ρ) e.toLinearMap

/-- The representation `ρ` admits a symmetric non-degenerate invariant bilinear form: some `β`
on `V` is non-degenerate, has `β v w = β w v` and is invariant under `ρ`.

See more: linchenko-montgomery-frobenius-schur-theorem-hopf p.2
Convention: any Hopf algebra over a field and any space; non-degenerate means that only `0` pairs to zero with every vector, in either argument. -/
def HasSymmetricInvariantForm (ρ : H →ₐ[k] Module.End k V) : Prop :=
  ∃ β : LinearMap.BilinForm k V,
    β.Nondegenerate ∧ (∀ v w, β v w = β w v) ∧ _root_.Hopf.IsInvariantForm ρ β

/-- The representation `ρ` admits a skew-symmetric non-degenerate invariant bilinear form: some
`β` on `V` is non-degenerate, has `β w v = -β v w` and is invariant under `ρ`.

See more: linchenko-montgomery-frobenius-schur-theorem-hopf p.2
Convention: any Hopf algebra over a field and any space; skew-symmetric means `β w v = -β v w`, not alternating, so in characteristic two, which the source excludes, it is the same as symmetric; on the zero space the zero form qualifies. -/
def HasSkewInvariantForm (ρ : H →ₐ[k] Module.End k V) : Prop :=
  ∃ β : LinearMap.BilinForm k V,
    β.Nondegenerate ∧ (∀ v w, β w v = -β v w) ∧ _root_.Hopf.IsInvariantForm ρ β

end RefAgreement.Hopf
