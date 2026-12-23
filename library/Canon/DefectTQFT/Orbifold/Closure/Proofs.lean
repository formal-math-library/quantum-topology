/-
The proof that generalised orbifolds of Reshetikhin–Turaev theories are Reshetikhin–Turaev theories.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.FromReferences
import Canon.DefectTQFT.Orbifold.Closure.Proofs.Inputs
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Assembly
import Canon.DefectTQFT.Orbifold.Closure.Statements

/-!
# Reshetikhin–Turaev theories close under generalised orbifolds

## Main results

* `DefectTQFT.orbifold_reshetikhinTuraev_isReshetikhinTuraev_proved`: the theorem.
-/

open CategoryTheory MonoidalCategory
open FieldTheoryResults.Orbifold

universe v u

namespace DefectTQFT

/-- **Generalised orbifolds of Reshetikhin–Turaev theories are again Reshetikhin–Turaev theories.**

The categorical conclusions and both theories come first; the orbifold exists as the maps of dual
graphs are invariant under the elementary changes of triangulations; it is the theory of the
bimodules with crossings as both have vectors with the same closings that span their spaces.

Route: the modular structure and dimension of the bimodules with crossings:
`FieldTheoryResults.Orbifold.exists_structure`; the independence of the triangulation:
`FieldTheoryResults.Orbifold.exists_values_of_inputs`; the criterion for an isomorphism of monoidal functors
(funct_iso): `FieldTheoryResults.Orbifold.IsStateSum.isMonoidallyIsomorphic_of_partners`; the equality of
closed invariants (invariants_equal, ZCA_formula): `FurtherProofs.Orbifold.exists_bookSide` and
`FurtherProofs.Orbifold.exists_hasLeafNumbers`; the Gauss sums of the two categories
(C_CA_anomalies): `FurtherProofs.Orbifold.gaussSum_relation_of_excursion`; the dimensions of the
spaces: `FieldTheoryResults.Orbifold.finrank_le_of_closed_values`.  Departures: the closed invariants are
computed on open books pushed off lenses with layered collars, in place of skeleta built from the
projection of a surgery link, and the dimensions follow from closed values, as the characteristic
is zero. -/
theorem orbifold_reshetikhinTuraev_isReshetikhinTuraev_proved {k : Type v} [Field k]
    [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C) (hC : TensorCat.IsModular k θ) (r : k)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (D : SpecialOrbifoldDatum k θ)
    (hD : D.IsSimple) :
    ∃ (_ : MonoidalCategory D.CrossingObject) (_ : BraidedCategory D.CrossingObject)
      (_ : RightRigidCategory D.CrossingObject) (θ' : 𝟭 D.CrossingObject ≅ 𝟭 D.CrossingObject)
      (L : (SpecialOrbifoldDatum.CrossingObject.forget D).LaxMonoidal),
      D.IsCanonicalStructure θ' L ∧ TensorCat.IsModular k θ' ∧
      D.sqrtDim r ≠ 0 ∧ D.sqrtDim r ^ 2 = TensorCat.premodularDim k θ' ∧
      Nonempty (RTTheory k θ r) ∧ Nonempty (RTTheory k θ' (D.sqrtDim r)) ∧
      ∀ (Z : RTTheory k θ r) (Z' : RTTheory k θ' (D.sqrtDim r)),
        Nonempty (OrbifoldRTTheory D Z) ∧ ∀ O : OrbifoldRTTheory D Z,
          (∀ S, Module.Finite k (O.obj S)) ∧ O.IsMonoidallyIsomorphic Z' :=
  isReshetikhinTuraev_of_partners θ hC r hr D hD
    (fun Z V hV hcomp Z' =>
      FurtherProofs.Orbifold.hasPartners_of_references hC hr hD hV hcomp Z' fun g =>
        (FurtherProofs.Orbifold.eventually_exists_leafValue D hC.1.2 g).mono
          fun _ hN _ hδe _ _ A v hlayer G =>
          exists_leafReference D A v G fun G₁ G' hG' => hN hδe A v hlayer G₁ G' hG')
    fun _ _ _ Z' _ H heq g => finrank_le_of_closed_values Z' H heq (atomSurface g)

end DefectTQFT
