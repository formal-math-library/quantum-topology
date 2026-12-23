/-
Reshetikhin–Turaev theories close under generalised orbifolds in every characteristic.
-/
import Canon.FurtherTheorems.GeneralisedOrbifolds.GraphTheory

/-!
# Reshetikhin–Turaev theories close under generalised orbifolds

* `FurtherTheorems.GeneralisedOrbifolds.orbifold_isMonoidallyIsomorphic`: over an algebraically closed
  field of any characteristic the orbifold of the graph theory of a modular category by a simple
  special orbifold datum is the graph theory of the category of bimodules with crossings of that
  datum, by exactly one monoidal isomorphism.
-/

open CategoryTheory MonoidalCategory DefectTQFT

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

/-- **Reshetikhin–Turaev theories close under generalised orbifolds, in every characteristic.**

Let `C` be a modular category over an algebraically closed field, `r` a square root of its dimension
and `D` a simple special orbifold datum in `C`.  Then the category `C_A` of bimodules with
crossings, with the structure of the bubble diagrams, is modular and `r / (φ⁴ tr ψ⁴)` is a square
root of its dimension.  Both categories have Reshetikhin–Turaev theories.  The orbifold graph theory
of the one of `C` by `D` exists, and there is exactly one monoidal isomorphism from it to the one of
`C_A`, on all surfaces with punctures and all bordisms with ribbon graphs coloured by `C_A`.

Catalogue: qt-thm-w-part-generalised-orbifolds-1
Convention: the theories of the two categories and the orbifold are quantified over all data satisfying their descriptions, existence being claimed. -/
theorem orbifold_isMonoidallyIsomorphic {k : Type v} [Field k] [IsAlgClosed k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
    [RigidCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C)
    (hC : TensorCat.IsModular k θ) (r : k) (hr : r ^ 2 = TensorCat.premodularDim k θ)
    (D : SpecialOrbifoldDatum k θ) (hD : D.IsSimple) :
    ∃ (_ : MonoidalCategory D.CrossingObject) (_ : BraidedCategory D.CrossingObject)
      (_ : RightRigidCategory D.CrossingObject) (θ' : 𝟭 D.CrossingObject ≅ 𝟭 D.CrossingObject)
      (L : (SpecialOrbifoldDatum.CrossingObject.forget D).LaxMonoidal)
      (hL : D.IsCanonicalStructure θ' L), TensorCat.IsModular k θ' ∧
      D.sqrtDim r ≠ 0 ∧ D.sqrtDim r ^ 2 = TensorCat.premodularDim k θ' ∧
      Nonempty (RTTheory k θ r) ∧ Nonempty (RTTheory k θ' (D.sqrtDim r)) ∧
      ∀ (Z : RTTheory k θ r) (Z' : RTTheory k θ' (D.sqrtDim r)),
        Nonempty (OrbifoldGraphTheory hL Z) ∧
          ∀ O : OrbifoldGraphTheory hL Z, ∃! e : ∀ S, O.obj S ≅ Z'.obj S,
            IsMonoidalIso O.map O.μ O.unit Z'.map Z'.μ Z'.unit e :=
  sorry

end FurtherTheorems.GeneralisedOrbifolds
