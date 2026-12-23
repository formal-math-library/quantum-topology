import Canon.ChainFactorization.HigherCentre
import Canon.FurtherTheory.CubesProduct
import Canon.FurtherTheory.IntervalModules
import Canon.InfinityCat.ClassifyingDiagram
import Canon.InfinityCat.EquivalentOver

/-!
# Higher Hochschild cohomology, read on symmetric monoidal envelopes

The centre of an algebra over the little `d`-cubes, as an algebra over the little `(d + 1)`-cubes,
with actions read on symmetric monoidal envelopes: on families of unions of intervals and of unions
of `d`-cubes.

## Main definitions

* `ChainFactorization.IsEnvelopeHigherCentre q d B Z`.
* `ChainFactorization.IsEnvelopeHochschildCohomology q d HC`.
-/

universe u

open CategoryTheory MonoidalCategory Opposite Simplicial SSet InfinityCat FactorizationHomology

noncomputable section

namespace ChainFactorization

variable {V : SSet.{u}} (q : V ⟶ NFin.{u}) (d : ℕ)

/-- The algebra `Z` over the little `(d + 1)`-cubes is the centre of the algebra `B` over the little
`d`-cubes, read on envelopes: the algebra part of an action on `B` that is final among all of them
is naturally equivalent to `Z` on the products of unions of intervals with unions of cubes. -/
def IsEnvelopeHigherCentre (B : (FunTensor (cubeFamilies.proj.{u} d) q : SSet.{u}) _⦋0⦌)
    (Z : (FunTensor (cubeFamilies.proj.{u} (d + 1)) q : SSet.{u}) _⦋0⦌) : Prop :=
  ∃ F, IsCentre (cubeFamilies.proj.{u} d) q B F ∧
      AreNaturallyEquivalentOver q
        ((FurtherTheory.intervalModules ▷ (cubeFamilies.{u} d : SSet.{u})) ≫
          (homVertexEquiv _ V).symm F.1)
        (FurtherTheory.cubesProduct (Nat.add_comm 1 d) ≫ (homVertexEquiv _ V).symm Z.1)

/-- `HC` is higher Hochschild cohomology of algebras over the little `d`-cubes, read on envelopes: a
family of final actions, functorial in equivalences of algebras, has algebra parts that are
naturally equivalent, naturally also in the algebra, to `HC` on the products of unions of intervals
with unions of cubes. -/
def IsEnvelopeHochschildCohomology
    (HC : (core (FunTensor (cubeFamilies.proj.{u} d) q : SSet.{u}) : SSet.{u}) ⟶
      (core (FunTensor (cubeFamilies.proj.{u} (d + 1)) q : SSet.{u}) : SSet.{u})) : Prop :=
  ∃ S : (core (FunTensor (cubeFamilies.proj.{u} d) q : SSet.{u}) : SSet.{u}) ⟶
      (ihom (nerve ModuleFamily.{u} ⊗ (cubeFamilies.{u} d : SSet.{u}))).obj V,
    Subcomplex.range S ≤ FunBitensor moduleEnvelope (cubeFamilies.proj.{u} d) q ∧
      S ≫ (MonoidalClosed.pre (moduleInclusion (cubeFamilies.{u} d : SSet.{u}))).app V =
        (core _).ι ≫ (FunTensor (cubeFamilies.proj.{u} d) q).ι ∧
      (∀ B : (core (FunTensor (cubeFamilies.proj.{u} d) q : SSet.{u}) : SSet.{u}) _⦋0⦌,
        ∃ F, IsCentre (cubeFamilies.proj.{u} d) q B.1 F ∧ S.app _ B = F.1) ∧
      AreNaturallyEquivalentOver q
        (MonoidalClosed.uncurry (S ≫ (MonoidalClosed.pre
          (FurtherTheory.intervalModules ▷ (cubeFamilies.{u} d : SSet.{u}))).app V))
        (MonoidalClosed.uncurry (HC ≫ (core _).ι ≫
          (FunTensor (cubeFamilies.proj.{u} (d + 1)) q).ι ≫
            (MonoidalClosed.pre (FurtherTheory.cubesProduct (Nat.add_comm 1 d))).app V))

end ChainFactorization
