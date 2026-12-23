import Canon.FurtherNotions.GeometricCanonicalBasis.FlagScheme
import Canon.FurtherNotions.GeometricCanonicalBasis.Perverse
import Canon.FurtherNotions.GeometricCanonicalBasis.ShiftSums
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.DirectSum.Module

/-!
# Lusztig's sheaves on the spaces of representations of a quiver

Let `I` be the set of vertices of a finite quiver, `k` an algebraically closed field and `ℓ` a prime
number that is invertible in `k`. On the space `E_d` of representations of dimension vector `d : I →
ℕ` we define the complexes `L_ν`, the simple perverse sheaves that occur in them, the finite direct
sums of shifts of these, and the direct sum `K` over all `d` of the Grothendieck groups of these
categories. The definitions make sense for every field and every prime number.

## Main definitions

* `flagDirectImage out inn k ℓ d ν`: the complex `L_ν`, the direct image of the constant sheaf of
  the variety of stable flags of type `ν`.
* `lusztigSheaves out inn k ℓ d`: the set `P_V` of simple perverse sheaves.
* `lusztigCategory out inn k ℓ d`: the category `Q_V`.
* `LusztigModule out inn k ℓ`: the module `K` over `ℤ[v, v⁻¹]`.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KTheory

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {I Ω : Type u} [Finite I] (out inn : Ω → I) (k : Type u) [Field k]
  (ℓ : ℕ) [Fact ℓ.Prime]

open Classical in
/-- The dimension vectors `a_r i_r` of the successive quotients of the flags whose type is the
sequence of the pairs `(i_r, a_r)`. -/
noncomputable def flagType {m : ℕ} (ν : Fin m → I × ℕ) (r : Fin m) : I → ℕ :=
  Pi.single (ν r).1 (ν r).2

/-- The complex `L_ν` on the space `E_d` of representations of dimension vector `d`: the direct
image of the constant sheaf `ℚ̄_ℓ` along the projection to `E_d` of the variety of stable flags of
type `ν`. The projection is proper, so that the direct image is also the one with proper supports.
If the variety is empty, the complex is zero.

Convention: the sheaves are `ℓ`-adic; the source has sheaves of complex vector spaces.

See more: kashiwara-saito-geometric-crystal p.16 -/
noncomputable def flagDirectImage (d : I → ℕ) {m : ℕ} (ν : Fin m → I × ℕ) :
    AdicComplex ℓ (repSpace out inn k d) :=
  (AdicComplex.pushforward ℓ (flagMap out inn k d (flagType ν))).obj (AdicComplex.constant ℓ _)

/-- The set `P_V` of Lusztig's simple perverse sheaves on the space `E_d` of representations of
dimension vector `d`: those that occur, up to shift, as a direct summand of `L_ν` for some sequence
`ν` of pairs `(i_r, a_r)` with `∑ a_r i_r = d`.

Convention: meant for an algebraically closed field `k` in which `ℓ` is invertible.

See more: kashiwara-saito-geometric-crystal p.16 -/
def lusztigSheaves (d : I → ℕ) : ObjectProperty (AdicComplex ℓ (repSpace out inn k d)) := fun P =>
  P.IsSimplePerverse ∧ ∃ (m : ℕ) (ν : Fin m → I × ℕ),
    ∑ r, flagType ν r = d ∧ OccursUpToShift P (flagDirectImage out inn k ℓ d ν)

/-- The category `Q_V` of the complexes that are isomorphic to a finite direct sum of shifts of
members of `P_V`.

See more: kashiwara-saito-geometric-crystal p.16 -/
abbrev lusztigCategory (d : I → ℕ) : ObjectProperty (AdicComplex ℓ (repSpace out inn k d)) :=
  shiftSums (lusztigSheaves out inn k ℓ d)

/-- The module `K` over `ℤ[v, v⁻¹]`: the direct sum over all dimension vectors `d` of the
Grothendieck groups of the additive categories `Q_V`, on which `v` acts by the shift.

Convention: meant for an algebraically closed field `k` in which `ℓ` is invertible.

See more: kashiwara-saito-geometric-crystal p.17 -/
noncomputable def LusztigModule : ModuleCat.{u + 2} (LaurentPolynomial ℤ) :=
  .of (LaurentPolynomial ℤ)
    (DirectSum (I → ℕ) fun d => SplitK0 (lusztigCategory out inn k ℓ d).FullSubcategory)

variable {out inn k ℓ} in
open Classical in
/-- The element of `K` attached to an object of one of the categories `Q_V`: its class in the
Grothendieck group.

See more: kashiwara-saito-geometric-crystal p.17 -/
noncomputable def LusztigModule.of {d : I → ℕ} (A : AdicComplex ℓ (repSpace out inn k d))
    (hA : lusztigCategory out inn k ℓ d A) : LusztigModule out inn k ℓ :=
  DirectSum.of (fun d => SplitK0 (lusztigCategory out inn k ℓ d).FullSubcategory) d
    (SplitK0.of ⟨A, hA⟩)

end ComparisonTheorems.GeometricCanonicalBasis
