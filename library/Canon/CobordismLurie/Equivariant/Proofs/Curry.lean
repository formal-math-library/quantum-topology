import Canon.CobordismLurie.Equivariant

/-!
# Naturality of the exponential law for equivariant maps

The exponential law `Map_G(E × P, Y) ≅ Map_G(E, Map(P, Y))` is natural in `P`, for the
conjugation actions on the mapping spaces.

## Main results

* `CobordismLurie.Equivariant.isModHom_ihomPrecomp`: restriction along an equivariant map is
  equivariant for the conjugation actions.
* `CobordismLurie.Equivariant.equivariantCurryIso_hom_naturality`: naturality in `P`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  CobordismLow

namespace CobordismLurie.Equivariant

variable {G P P' : SSet.{u}} [GrpObj G] [ModObj G P] [ModObj G P'] (E Y : SSet.{u}) [ModObj G E]
  [ModObj G Y]

/-- Restriction along an equivariant map is equivariant for the conjugation actions. -/
theorem isModHom_ihomPrecomp (v : P' ⟶ P) [IsModHom G v] :
    letI := mappingSpaceModObj G P Y
    letI := mappingSpaceModObj G P' Y
    IsModHom G (ihomPrecomp v Y) := by
  let _ := mappingSpaceModObj G P Y
  let _ := mappingSpaceModObj G P' Y
  refine (isModHom_iff_smulApp G _ _ _).2 fun n g f => ?_
  refine Functor.HomObj.ext (funext fun c => funext fun b => ?_)
  ext p
  exact congrArg (fun q => smulApp G Y (G.map b g) (f.app c b q))
    (app_smulApp v (invApp G (G.map b g)) p).symm

/-- The product of an identity with an equivariant map is equivariant for the diagonal actions. -/
theorem isModHom_whiskerLeft (v : P' ⟶ P) [IsModHom G v] :
    letI := tensorModObj G E P
    letI := tensorModObj G E P'
    IsModHom G (E ◁ v) := by
  let _ := tensorModObj G E P
  let _ := tensorModObj G E P'
  exact (isModHom_iff_smulApp G _ _ _).2 fun c g x => Prod.ext rfl (app_smulApp v g x.2)

/-- **Naturality of the exponential law**: restricting along `E ◁ v` is composing with the
restriction along `v`. -/
theorem equivariantCurryIso_hom_naturality (v : P' ⟶ P) [IsModHom G v] :
    letI := tensorModObj G E P
    letI := tensorModObj G E P'
    letI := mappingSpaceModObj G P Y
    letI := mappingSpaceModObj G P' Y
    haveI := isModHom_whiskerLeft (G := G) E v
    haveI := isModHom_ihomPrecomp (G := G) Y v
    equivariantPrecompose (G := G) (E ◁ v) Y ≫ (equivariantCurryIso G E P' Y).hom =
      (equivariantCurryIso G E P Y).hom ≫
        equivariantPostcompose (G := G) E (ihomPrecomp v Y) := by
  let _ := tensorModObj G E P
  let _ := tensorModObj G E P'
  ext n a
  refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
  ext e
  refine Functor.HomObj.ext (funext fun d => funext fun b' => ?_)
  ext p
  rfl

end CobordismLurie.Equivariant
