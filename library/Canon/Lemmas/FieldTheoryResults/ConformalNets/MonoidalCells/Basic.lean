/-
Chosen tensor products of sectors between given defects.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalVacuum

/-!
# Chosen tensor products of sectors between given defects

The chosen tensor product, read on defects and sectors whose nets are given.

## Main definitions

* `FieldTheoryResults.ConformalNets.tensorDefect`, `FieldTheoryResults.ConformalNets.tensorSector`: the products.
* `FieldTheoryResults.ConformalNets.tensorSpace`: the identification of the space.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.exists_boundedVector`: morphisms over identities move bounded
  vectors.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

variable {A A' B B' : FiniteNet}

/-- The chosen tensor product of two defects. -/
abbrev tensorDefect (D : Defect A B) (D' : Defect A' B') :
    Defect (A.tensor A') (B.tensor B') :=
  (DefectObj.tensor ⟨A, B, D⟩ ⟨A', B', D'⟩).defect

variable {D E : Defect A B} {D' E' : Defect A' B'}

/-- The chosen tensor product of two sectors. -/
abbrev tensorSector (H : DefectSector D E) (H' : DefectSector D' E') :
    DefectSector (tensorDefect D D') (tensorDefect E E') :=
  (SectorObj.tensor ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩).sector

/-- The identification of its space with the tensor product of the two spaces. -/
abbrev tensorSpace (H : DefectSector D E) (H' : DefectSector D' E') :
    (tensorSector H H').sector.space ≃ₗᵢ[ℂ] HilbertTensor H.sector.space H'.sector.space :=
  SectorObj.space ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩

namespace Operations

variable {O : Operations}

open SectorObj (lowerFunctor)

/-- A morphism of sectors over the identity of the lower defect carries bounded vectors to bounded
vectors. -/
theorem exists_boundedVector {P Q : FiniteNet} {F G : Defect P Q} {L L' : DefectSector F G}
    {c : (⟨P, Q, F, G, L⟩ : SectorObj) ⟶ ⟨P, Q, F, G, L'⟩}
    (hc : lowerFunctor.map c = 𝟙 (⟨P, Q, G⟩ : DefectObj))
    (ξ : (O.standard G).boundedVectors L.sector.toBimodule) :
    ∃ ξ' : (O.standard G).boundedVectors L'.sector.toBimodule, ∀ v, ξ'.1 v = c.toCLM (ξ.1 v) := by
  have hid : ∀ y, c.lower.hom BiInterval.standard y = y := fun y =>
    congrArg (fun q : DefectHom _ _ => q.iso.hom BiInterval.standard y) hc
  refine ⟨(O.standard G).boundedVectorsComp c.toCLM (fun y => ?_) ξ, fun v => rfl⟩
  exact (c.comm_right y).trans
    (congrArg (fun z => (L'.sector.toBimodule.right z).unop ∘L c.toCLM) (hid y))

end Operations

end FieldTheoryResults.ConformalNets
