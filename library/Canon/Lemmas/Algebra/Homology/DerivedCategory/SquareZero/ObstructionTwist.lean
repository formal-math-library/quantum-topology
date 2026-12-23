/-
Obstruction classes commute with the twist.
-/
import Canon.Lemmas.Algebra.Homology.DerivedCategory.SquareZero.Commute

/-!
# Obstruction classes commute with the twist

When the action on a twisted object is the twist of the action, the twist lifts to the thickening
and keeps flat objects, and so the obstruction on the derived category commutes with it.

## Main definitions and results

* `CategoryTheory.SquareZeroThickening.twistLift`, `SquareZeroThickening.isFlat_twist`
* `CategoryTheory.SquareZeroThickening.Cover.obstruction_twist`
-/

universe w v v' u u'

open CategoryTheory Category Limits DerivedCategory

noncomputable section

namespace CategoryTheory.SquareZeroThickening

variable {B : Type u} [Category.{v} B] [Abelian B] {B' : Type u'} [Category.{v'} B'] [Abelian B']
  (𝔗 : SquareZeroThickening B B') (hε : ∀ X, 𝔗.ε.app (𝔗.T'.obj X) = 𝔗.T'.map (𝔗.ε.app X))

/-- The twist, lifted to a thickening. -/
def twistLift : Lift 𝔗 𝔗 where
  G := 𝔗.T
  G' := 𝔗.T'
  incl := 𝔗.twistIso
  twist' := 𝟙 _
  epi_twist' _ := inferInstance
  twist := 𝟙 _
  map_ε X := (id_comp _).trans (hε X)
  twist_comp N := by
    simp only [NatTrans.id_app]
    rw [show (𝔗.i.map (𝟙 ((𝔗.T ⋙ 𝔗.T).obj N))) = 𝟙 (𝔗.i.obj _) from 𝔗.i.map_id _]
    exact (congrArg (_ ≫ ·) (comp_id _)).trans (id_comp _).symm

include hε in
/-- The twist keeps flat objects. -/
theorem isFlat_twist {X : B'} (hX : 𝔗.IsFlat X) : 𝔗.IsFlat (𝔗.T'.obj X) := by
  intro A z hz
  rw [hε] at hz
  let κ := kernel.ι (𝔗.ε.app X)
  have hκ : κ ≫ 𝔗.T'.map (𝔗.unit.app X) = 0 := hX κ (kernel.condition _)
  let K := isLimitForkMapOfIsLimit' 𝔗.T' (kernel.condition (𝔗.ε.app X))
    (kernelIsKernel (𝔗.ε.app X))
  obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' K z hz
  have hex := (𝔗.exact X).map_of_epi_of_preservesCokernel 𝔗.T' (𝔗.epi_unit X) inferInstance
  have : Epi ((ShortComplex.mk (𝔗.ε.app X) (𝔗.unit.app X) (𝔗.zero X)).map 𝔗.T').g :=
    inferInstanceAs (Epi (𝔗.T'.map (𝔗.unit.app X)))
  let φ : 𝔗.T'.obj ((𝔗.red ⋙ 𝔗.i).obj X) ⟶ (𝔗.red ⋙ 𝔗.i).obj (𝔗.T'.obj X) :=
    hex.desc (𝔗.unit.app (𝔗.T'.obj X))
    (by
      show 𝔗.T'.map (𝔗.ε.app X) ≫ _ = 0
      rw [← hε]
      exact 𝔗.zero _)
  have hφ : 𝔗.T'.map (𝔗.unit.app X) ≫ φ = 𝔗.unit.app (𝔗.T'.obj X) := hex.g_desc _ _
  rw [← hφ, ← hl]
  simp only [assoc]
  show l ≫ 𝔗.T'.map κ ≫ 𝔗.T'.map (𝔗.T'.map (𝔗.unit.app X) ≫ φ) = 0
  rw [← Functor.map_comp, ((assoc _ _ _).symm.trans (congrArg (· ≫ φ) hκ)).trans zero_comp,
    Functor.map_zero, comp_zero]

variable [HasDerivedCategory.{w} B] (𝔠 : 𝔗.Cover)
  {Td : DerivedCategory B ⥤ DerivedCategory B} [Td.CommShift ℤ]
  (e : Q ⋙ Td ≅ 𝔗.T.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q)
  [NatTrans.CommShift e.hom ℤ]

set_option backward.isDefEq.respectTransparency false in
include hε in
/-- **The obstruction commutes with the twist.** -/
theorem Cover.obstruction_twist (M : DerivedCategory B) :
    ((𝔠.mapComplexes (ComplexShape.up ℤ)).obstruction Td e).app (Td.obj M) =
      Td.map (((𝔠.mapComplexes (ComplexShape.up ℤ)).obstruction Td e).app M) ≫
        (Td.commShiftIso (2 : ℤ)).hom.app (Td.obj M) := by
  let 𝔗' := 𝔗.mapComplexes (ComplexShape.up ℤ)
  let 𝔠' := 𝔠.mapComplexes (ComplexShape.up ℤ)
  have hε' : ∀ X, 𝔗'.ε.app (𝔗'.T'.obj X) = 𝔗'.T'.map (𝔗'.ε.app X) := fun X => by
    ext k
    exact hε (X.X k)
  let N := Q.objPreimage M
  let P := 𝔠'.presentation N
  have : IsIso (e.hom.app N ≫
      Q.map (NatTrans.app (𝟙 (𝔗.T.mapHomologicalComplex (ComplexShape.up ℤ))) N)) :=
    IsIso.comp_isIso' inferInstance inferInstance
  have h := (𝔗'.twistLift hε').map_obstruction 𝔠' 𝔠'
    (CochainComplex.mapsConnectingMaps_mapHomologicalComplex 𝔗.T) e.hom
    (fun S hS => hS.map_of_exact _) (𝟙 _) P (𝔗'.isFlat_twist hε' P.isFlat) e e (𝟙 _) ?_
    (Q.objObjPreimageIso M)
  · refine h.symm.trans ?_
    rw [NatTrans.id_app]
    exact congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) ((shiftFunctor _ (2 : ℤ)).map_id _)).trans
      (comp_id _))
  · have h₁ {X₁ X₂ : DerivedCategory B} (i : X₁ ≅ X₂) : Td.map i.inv ≫ Td.map i.hom = 𝟙 _ := by
      rw [← Functor.map_comp, i.inv_hom_id, Functor.map_id]
    simp only [twistLift, NatTrans.id_app]
    erw [id_comp, comp_id, Q.map_id, Q.map_id, comp_id, comp_id, Iso.hom_inv_id_app]
    exact h₁ (e.app N)

end CategoryTheory.SquareZeroThickening

end
