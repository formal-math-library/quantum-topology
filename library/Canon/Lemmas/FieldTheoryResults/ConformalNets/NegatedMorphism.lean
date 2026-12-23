/-
The negative of a morphism of sectors.
-/
import Canon.FieldTheoryResults.ConformalNets.Basic

/-!
# The negative of a morphism of sectors

A morphism of sectors with the opposite operator is a morphism again, and this is compatible with
composition.

## Main definitions

* `FieldTheoryResults.ConformalNets.negHom`: the negative of a morphism of sectors.
-/

open CategoryTheory ConformalNet VonNeumannAlgebra

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- A morphism of sectors with the opposite operator. -/
def negHom {H K : SectorObj} (f : H ⟶ K) : H ⟶ K :=
  ({ f with
    toCLM := -f.toCLM
    comm_white := fun J h x => by
      rw [ContinuousLinearMap.neg_comp, f.comm_white, ContinuousLinearMap.comp_neg]
    comm_black := fun J h x => by
      rw [ContinuousLinearMap.neg_comp, f.comm_black, ContinuousLinearMap.comp_neg]
    comm_upper := fun I h x => by
      rw [ContinuousLinearMap.neg_comp, f.comm_upper, ContinuousLinearMap.comp_neg]
    comm_lower := fun I h x => by
      rw [ContinuousLinearMap.neg_comp, f.comm_lower, ContinuousLinearMap.comp_neg] } :
    SectorHom H K)

/-- A negative followed by a morphism is the negative of the composite. -/
theorem negHom_comp {H K L : SectorObj} (f : H ⟶ K) (g : K ⟶ L) :
    negHom f ≫ g = negHom (f ≫ g) :=
  SectorHom.ext rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (ContinuousLinearMap.comp_neg _ _)

/-- A morphism followed by a negative is the negative of the composite. -/
theorem comp_negHom {H K L : SectorObj} (f : H ⟶ K) (g : K ⟶ L) :
    f ≫ negHom g = negHom (f ≫ g) :=
  SectorHom.ext rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (ContinuousLinearMap.neg_comp _ _)

/-- Negating twice changes nothing. -/
theorem negHom_negHom {H K : SectorObj} (f : H ⟶ K) : negHom (negHom f) = f :=
  SectorHom.ext rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (neg_neg _)

end FieldTheoryResults.ConformalNets

end
