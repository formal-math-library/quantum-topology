import Canon.ClassicalLanglands.BunBorel
import Canon.ClassicalLanglands.Representation.Character
import Canon.ClassicalLanglands.TorsorBundle
import Canon.ClassicalLanglands.VectorBundle

/-!
# The torus bundle `ρ(ω)`

Let `T` be the maximal torus of a group with a Borel subgroup and let `θ` be a square root of the
canonical bundle of a curve.  The torus bundle `ρ(ω)` is the push-out of `θ` along the cocharacter
`2ρ`, the sum of the positive coroots: the line bundle it gives for a character `χ` is the power
`θ^{⊗⟨χ, 2ρ⟩}`.  This determines it up to isomorphism, as the torus is split.

## Main definitions

* `LanglandsStatement.IsRhoTorsor P θ F`: the torsor `F` is the push-out of `θ` along the sum of
  the positive coroots.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra

namespace LanglandsStatement

/-- The tensor power of a module with an integral exponent, a negative power being a power of the
dual. -/
def integralPower {Y : Scheme.{u}} (M : Y.Modules) : ℤ → Y.Modules
  | Int.ofNat n => Scheme.Modules.tensorPower M n
  | Int.negSucc n => Scheme.Modules.tensorPower (Scheme.Modules.dual M) (n + 1)

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (P : BorelTorus k H X)
  {C : Over (Spec (CommRingCat.of k))}

/-- The torsor `F` under the maximal torus is the push-out of the line `θ` along the sum of the
positive coroots: for each character `χ` the line bundle of `F` and `χ` is the tensor power of
`θ` with exponent the sum of the values of the positive coroots at `χ`.

See more: glc-i-construction-functor p.12
Convention: defined for any module θ, the source's case being the chosen square root of the canonical bundle of a curve, and for every affine group, the case of interest being connected reductive ones, whose positive coroots are finite in number; in characteristic zero, where coroots are defined. -/
def IsRhoTorsor (θ : C.left.Modules) (F : SchemeTorsor P.torusGroup C) : Prop :=
  ∀ χ : X, Nonempty (F.associatedBundle (FDComod.character k χ) ≅
    integralPower θ (∑ᶠ l ∈ P.positiveCoroots, l χ))

end LanglandsStatement

end
