import Canon.Lemmas.DefectTQFT.Orbifold.GroupModel

/-!
# The bimodules with crossings of the group of order two

For `c` in `ℤ/2` the shifted bimodule has a basis on which a function acts from the left by its
value at `i + c` and from the right by its value at `i`.  It crosses the line `T` of the datum of
`ℤ/2` onto either sheet by adding `c` to the entry of that sheet.  For `c = 0` it is the algebra
itself.
-/

noncomputable section

namespace DefectTQFT.RelationModel

open CategoryTheory MonoidalCategory MonObj ComonObj

attribute [local instance] RelationModel.braided RelationModel.rightRigid

/-- The functions on `ℤ/2` act on their copy shifted by `c`. -/
def shiftBimodule (c : Fin 2) : BimoduleStructure twoAlg twoAlg twoAlg := by
  refine
    { actLeft := leftRel fun e => e + c
      actRight := rel fun p : Fin 2 × Fin 2 => if p.2 = p.1 then {p.1} else 0
      one_actLeft := ?_
      mul_actLeft := ?_
      actRight_one := ?_
      actRight_mul := ?_
      actLeft_actRight := ?_ }
  all_goals simp only [leftRel, one_twoAlg, mul_twoAlg, oneRel, mulRel]
  all_goals apply eq_of_isRel
  all_goals repeat' (first
    | exact isRel_rel _
    | exact isRel_id _
    | exact isRel_associator_hom _ _ _
    | exact isRel_associator_inv _ _ _
    | exact isRel_leftUnitor_hom _
    | exact isRel_rightUnitor_hom _
    | apply IsRel.comp
    | apply IsRel.whiskerLeft
    | apply IsRel.whiskerRight
    | apply IsRel.tensor)
  all_goals revert c
  all_goals decide +kernel

/-- The crossings of the shifted bimodule onto the two sheets. -/
def shiftTau (c : Fin 2) : Fin 2 → (twoAlg ⊗ twoLine ⟶ twoLine ⊗ twoAlg) :=
  ![rel fun p : Fin 2 × Fin 2 × Fin 2 =>
      if p.1 = p.2.1 + p.2.2 then {((p.2.1 + c, p.2.2), p.2.1)} else 0,
    rel fun p : Fin 2 × Fin 2 × Fin 2 =>
      if p.1 = p.2.1 + p.2.2 then {((p.2.1, p.2.2 + c), p.2.2)} else 0]

/-- The crossings of the shifted bimodule back from the two sheets. -/
def shiftTauBar (c : Fin 2) : Fin 2 → (twoLine ⊗ twoAlg ⟶ twoAlg ⊗ twoLine) :=
  ![rel fun p : (Fin 2 × Fin 2) × Fin 2 =>
      if p.1.1 = p.2 + c then {(p.2 + p.1.2, (p.2, p.1.2))} else 0,
    rel fun p : (Fin 2 × Fin 2) × Fin 2 =>
      if p.1.2 = p.2 + c then {(p.1.1 + p.2, (p.1.1, p.2))} else 0]

end DefectTQFT.RelationModel

end
