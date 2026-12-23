import Canon.Lemmas.CobordismLow.Equivariant.OrbitLift

/-!
# Subcomplexes stable under a simplicial group

A subcomplex of a simplicial set with an action of a simplicial group which contains the
translates of its simplices carries the action, and the inclusions are equivariant.

## Main definitions

* `CobordismLow.IsStable`: the subcomplexes stable under the action.
* `CobordismLow.IsStable.modObj`: the action on such a subcomplex.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite HigherCat

namespace CobordismLow

variable (G : SSet.{u}) {P : SSet.{u}} [GrpObj G] [ModObj G P]

/-- A subcomplex contains the translates of its simplices. -/
def IsStable (A : P.Subcomplex) : Prop :=
  ∀ ⦃c : SimplexCategoryᵒᵖ⦄ (g : G.obj c) (p : P.obj c), p ∈ A.obj c → smulApp G P g p ∈ A.obj c

variable {G} {A B : P.Subcomplex}

/-- The action on a stable subcomplex. -/
@[reducible]
def IsStable.modObj (hA : IsStable G A) : ModObj G A.toSSet where
  smul := SSet.Subcomplex.lift (G ◁ A.ι ≫ ModObj.smul (M := G) (X := P)) (by
    rintro c _ ⟨⟨g, p⟩, rfl⟩
    exact hA g p.1 p.2)
  one_smul := by
    ext c ⟨⟨⟩, p⟩
    exact Subtype.ext (oneApp_smulApp G P p.1)
  mul_smul := by
    ext c ⟨⟨a, b⟩, p⟩
    exact Subtype.ext (mulApp_smulApp G P a b p.1)

/-- The inclusion of a stable subcomplex is equivariant. -/
theorem IsStable.isModHom_ι (hA : IsStable G A) :
    letI := hA.modObj
    IsModHom G A.ι :=
  letI := hA.modObj
  (isModHom_iff_smulApp G _ _ _).2 fun _ _ _ => rfl

/-- An inclusion of stable subcomplexes is equivariant. -/
theorem IsStable.isModHom_homOfLE (hA : IsStable G A) (hB : IsStable G B) (h : A ≤ B) :
    letI := hA.modObj
    letI := hB.modObj
    IsModHom G (SSet.Subcomplex.homOfLE h) :=
  letI := hA.modObj
  letI := hB.modObj
  (isModHom_iff_smulApp G _ _ _).2 fun _ _ _ => rfl

end CobordismLow
