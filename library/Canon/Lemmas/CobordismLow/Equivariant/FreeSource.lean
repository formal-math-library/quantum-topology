import Canon.Lemmas.CobordismLow.Equivariant.FibreLiftEquivalence
import Canon.Lemmas.CobordismLow.Equivariant.OrbitLift

/-!
# Equivariant maps out of free simplicial sets are homotopy invariant

For a simplicial group `G` acting freely on `P`, the equivariant maps from `P` into a Kan complex
are the derived ones.

## Main results

* `CobordismLow.isWeakEquivalence_precomp`: restriction along an equivariant map inducing a weak
  homotopy equivalence on orbits is a weak homotopy equivalence.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra
  Opposite HigherCat

open scoped SSet.modelCategoryQuillen

namespace CobordismLow

variable {G P P' Y : SSet.{u}} [GrpObj G] [ModObj G P] [ModObj G P'] [ModObj G Y]

/-- The identity is equivariant. -/
theorem isModHom_id : IsModHom G (𝟙 P) :=
  (isModHom_iff_smulApp G P P _).2 fun _ _ _ => rfl

variable (hfree : ∀ (c : SimplexCategoryᵒᵖ) (p : P.obj c),
  Function.Injective fun g : G.obj c => smulApp G P g p)

include hfree

/-- **Restriction of equivariant maps along an equivariant map into a free simplicial set that
induces a weak homotopy equivalence on orbits is a weak homotopy equivalence**, for a Kan complex
of orbits and a Kan complex as target. -/
theorem isWeakEquivalence_precomp (v : P' ⟶ P) [IsModHom G v]
    (hv : HigherCat.IsWeakEquivalence (orbitMap (G := G) v))
    [SSet.KanComplex (orbitSSet G P)] [SSet.KanComplex Y] :
    HigherCat.IsWeakEquivalence (equivariantHom.precomp (Y := Y) (equivariantVertex (G := G) v))
        := by
  have := isModHom_id (G := G) (P := P)
  have := isIso_orbitLift (Y := Y) (𝟙 P) hfree
  have := isIso_orbitLift (Y := Y) (v ≫ 𝟙 P) hfree
  have := fibration_orbitFst (Y := Y) hfree
  refine (isWeakEquivalence_of_isIso (orbitLift Y (v ≫ 𝟙 P))).of_comp_right ?_
  rw [precomp_comp_orbitLift (𝟙 P) v (orbitMap_comp v (𝟙 P))]
  exact (isWeakEquivalence_of_isIso _).comp
    (isWeakEquivalence_liftSpace_precomp _ hv _ _)

end CobordismLow
