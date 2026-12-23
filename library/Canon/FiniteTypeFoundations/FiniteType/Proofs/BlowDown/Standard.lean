/-
A twisted circle round some strands does not change the presented class.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.TubeUnique.Unique
import Canon.Lemmas.StatementNotions.BlowDown.StandardEnds

/-!
# Blowing down a twisted circle

Two morphisms that differ by a twisted circle round some strands present the same class.

Route: surgery on some tangles of the two classes gives one tangle, and isotopic tangles present one
class.

## Main results

* `FiniteTypeFoundations.BlowDown.isPresentedClass_eq_of_twistedCircle`
-/

open CategoryTheory MonoidalCategory
open TangleB (FramedHom)
open TangleB.RibbonCat (ofList twistedCircle)

namespace FiniteTypeFoundations.BlowDown

variable {g f k : ℕ} {ε : ℤ} {v w p u : List Bool}

/-- **The tangle with a twisted circle of a presented tangle.**  If a tangle in the class of
`L ≫ U` presents `y`, so does some tangle in the class with a twisted circle put in the middle. -/
theorem exists_withCircle_isPresentedClass (hε : ε = 1 ∨ ε = -1)
    (L : ofList v ⟶ ofList w ⊗ ofList p) (U : ofList w ⊗ ofList p ⟶ ofList u)
    {S' : FramedTangleB (g + f) k} {y : CobordismClass g f} (hy : IsPresentedClass S' y)
    (hcl : (FramedHom.stacking.real (L ≫ U)).IsClassOf S') :
    ∃ S : FramedTangleB (g + f) (k + 1),
      (FramedHom.stacking.real (L ≫ twistedCircle ε w ▷ ofList p ≫ U)).IsClassOf S ∧
        IsPresentedClass S y := by
  have hS' : HasStandardEnds S' := by
    obtain ⟨B, M, hB, -⟩ := hy
    exact hB.hasStandardEnds
  obtain ⟨S, T, hS, ⟨B, B', F, hB, hB', hF, hFt⟩, hT⟩ :=
    StatementNotions.BlowDown.exists_withCircle hε L U hS' hcl
  obtain ⟨M, hM⟩ := B.exists_presents
  obtain rfl : Quot.mk _ M = y := IsPresentedClass.eq_of_freeEndIsotopic hT
    ⟨B', M, hB', hM.of_homeomorph F hF hFt, rfl⟩ hy
  exact ⟨S, hS, B, M, hB, hM, rfl⟩

/-- **Blowing down a twisted circle keeps the presented class.** -/
theorem isPresentedClass_eq_of_twistedCircle (hε : ε = 1 ∨ ε = -1)
    (L : ofList v ⟶ ofList w ⊗ ofList p) (U : ofList w ⊗ ofList p ⟶ ofList u) {k' : ℕ}
    {S : FramedTangleB (g + f) k'} {S' : FramedTangleB (g + f) k} {x y : CobordismClass g f}
    (hx : IsPresentedClass S x) (hy : IsPresentedClass S' y)
    (hS : (FramedHom.stacking.real (L ≫ twistedCircle ε w ▷ ofList p ≫ U)).IsClassOf S)
    (hS' : (FramedHom.stacking.real (L ≫ U)).IsClassOf S') : x = y := by
  obtain ⟨R, hR, hRy⟩ := exists_withCircle_isPresentedClass hε L U hy hS'
  obtain ⟨he, hm⟩ := hR
  obtain ⟨he', hm'⟩ := hS
  obtain ⟨-, rfl⟩ := FramedHom.mk_components he' he (hm'.symm.trans hm)
  exact IsPresentedClass.eq_of_freeEndIsotopic
    ((FramedHom.mk_eq_mk_iff he' he).1 (hm'.symm.trans hm)) hx hRy

end FiniteTypeFoundations.BlowDown
