import Canon.CobordismGeneral.Values.Proofs.Exchange.HoPullbackTrivialFibration
import Canon.CobordismGeneral.Values.Proofs.Exchange.Dictionary.Lifting
import Canon.CobordismGeneral.Values.Proofs.Exchange.Dictionary.Objects

/-!
# Restriction of columns of fibres over chains

The columns of the fibres over chains of objects restrict by trivial fibrations when those of the
space do, as in a globular fibrant space.  So a pin of an end of a column extends to the column.

## Main results

* `CobordismGeneral.Exchange.rlp_chainFibre_map_zero`
* `CobordismGeneral.Exchange.rlp_chainFibre_diagramTriple`: the columns of the fibres of a complete
  target read in three directions.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow

noncomputable section

namespace CobordismGeneral.Exchange

variable {W : SimplicialObject (SimplicialObject (SimplicialObject SSet.{0}))}

/-- **The columns of a fibre restrict by a trivial fibration** when those of the space and of its
objects do. -/
theorem rlp_chainFibre_map_zero (c : ChainShape (Objects W)) {q q' : SimplexCategoryᵒᵖ}
    (ψ : q ⟶ q')
    (hc : (MorphismProperty.monomorphisms SSet.{0}).rlp (((W.obj (op ⦋c.len⦌)) _⦋0⦌).map ψ))
    (h0 : (MorphismProperty.monomorphisms SSet.{0}).rlp (((W _⦋0⦌) _⦋0⦌).map ψ)) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp ((((chainFibre W).obj c) _⦋0⦌).map ψ) :=
  rlp_hoPullback_map _ _ _ (((objectLeg W (op ⦋c.len⦌)).app (op ⦋0⦌)).naturality ψ).symm
    (((pointRows (chainPoint c)).app (op ⦋0⦌)).naturality ψ).symm hc
    (fun {_ _} _ _ => ⟨fun {_ t} _ => CommSq.HasLift.mk' ⟨t,
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩)
    (rlp_vertexPower_map _ h0)

variable {Z : Local.Diagram 3}

/-- **Pins of an end of a column extend** in the fibres over chains of an injectively fibrant
complete target read in three directions. -/
theorem rlp_chainFibre_diagramTriple (hF : Canon.IsInjectivelyFibrant Z)
    (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
    (c : ChainShape (Objects (tripleCells ((Functor.curry.obj Z).obj (1 : ℕ))))) (i : Fin 2) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp
      ((((chainFibre (tripleCells ((Functor.curry.obj Z).obj (1 : ℕ)))).obj c) _⦋0⦌).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op) := by
  have hi : Function.Injective (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).toOrderHom :=
    Function.injective_of_subsingleton (α := Fin 1) _
  refine rlp_chainFibre_map_zero c _ ?_ (rlp_tripleCells_inner hF hZ (op ⦋0⦌) _ hi)
  refine rlp_map_of_mono hF _ (fun j => ?_) ?_
  · fin_cases j
    exacts [inferInstanceAs (Mono (𝟙 (⦋c.len⦌ : SimplexCategory))),
      inferInstanceAs (Mono (𝟙 (⦋0⦌ : SimplexCategory))),
      SimplexCategory.mono_iff_injective.2 hi]
  · refine DualPart.isWeakEquivalence_map_of_globular ((hZ.2 (1 : ℕ)).1.2 (1 : Fin 3)) _
      (fun m hm => ?_) rfl rfl
    obtain rfl : m = 0 := Fin.ext (by have := Fin.lt_def.1 hm; simp at this; omega)
    exact inferInstanceAs (IsIso (𝟙 (⦋c.len⦌ : SimplexCategory)))

end CobordismGeneral.Exchange
