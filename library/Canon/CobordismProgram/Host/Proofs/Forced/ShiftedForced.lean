import Canon.CobordismGeneral.Values.Proofs.Forced.ShiftedForced
import Canon.CobordismProgram.Host.Proofs.Exports.ShiftedCorner
import Canon.CobordismProgram.Host.Proofs.Forced.ShiftedMember
import Canon.CobordismProgram.Host.Proofs.Instances.FirstFamily

/-!
# Handles in the shifted placement carry counits, in a host

The configuration of a pair in the shifted placement and the one over the framing with the last
vector negated, read backwards, are two members with one corner. So in every theory with adjoints
their upper boxes of higher index, handles of index one above the number of the negative vectors,
carry counits. This is shown here in the classes of a host, for models level in the last coordinate.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow

open CobordismLow.DimensionTwo.DualPart

open CobordismLow.Local (part)

open Matrix

open Canon (mapSpace)

open CobordismGeneral.Generation (FramingSpace cubeRegion flipLast flipLast_orthonormal cutDir)

open CobordismGeneral.CriticalData (isSlopeFree_isInFiltration)

noncomputable section

open CobordismGeneral CobordismGeneral.Values

namespace CobordismProgram.Host

variable [Host]

variable {j c : ℕ} {P : Type} [TopologicalSpace P] [T2Space P]
  (V : C(P, FramingSpace (c + 2) (j + 3))) (hc : c ≤ j + 1)
  (hV : ∀ p i l, (V p).1 i ⬝ᵥ (V p).1 l = if i = l then 1 else 0) (hVl : IsLevelFraming V)
  {S : SSet.{0}} (Rd : DimensionOne.SimplexReading S P) (s : S _⦋0⦌)

/-- The configuration of the shifted placement at a parameter, times the cube. -/
abbrev shiftedCube :
    cubePart (j + 1) Local.pairRegion ⟶ (filtration (j + 2) (c + 2)).toDiagram :=
  cubeAll Local.pairRegion (j + 1) ≫
    Local.insertParam (part (cubeRegion (j + 1))).toDiagram s ≫ shiftedMap V hc hV hVl Rd

/-- The configuration with the time before the last reversed, read backwards. -/
abbrev shiftedReversed : cubePart (j + 1) Local.pairRegion ⟶
    revIndex (⟨j + 1, by omega⟩ : Fin (j + 1 + 2)) ⋙ (filtration (j + 2) (c + 2)).toDiagram :=
  cubeAll Local.pairRegion (j + 1) ≫
    Local.insertParam (part (cubeRegion (j + 1))).toDiagram s ≫ shiftedMap V hc hV hVl Rd ≫
      reversedCritical (i := cutDir (j + 1)) (Fin.castSucc_lt_last _).ne (Q := (c + 2))

/-- **The reversed configurations are members of births.** -/
theorem isBirthMember_reversed_shiftedMap :
    IsBirthMember (toLastTwo (j + 1) (shiftedReversed V hc hV hVl Rd s))
      (Functor.whiskerLeft (lastTwo (j + 1))
        (Functor.whiskerLeft (revIndex (⟨j + 1, by omega⟩ : Fin (j + 1 + 2)))
          (Local.Sub.homOfLE (monotone_filtration (c + 2).zero_le)))) :=
  (isBirthMember_shiftedMap V hc hV hVl Rd s).comp
    (φ := Functor.whiskerLeft (lastTwo (j + 1)) (reversedCritical (i := cutDir (j + 1))
      (Fin.castSucc_lt_last _).ne (Q := (c + 2))))
    (r := Functor.whiskerLeft (lastTwo (j + 1)) (reversedCritical (i := cutDir (j + 1))
      (Fin.castSucc_lt_last _).ne (Q := 0)))
    (NatTrans.ext (funext fun _ ↦ SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
      Subtype.ext rfl))

/-- **The mirrored reading of the reversed configuration is a mirrored member.** -/
theorem isMirroredMember_shiftedMap :
    IsMirroredMember (mirroredReading (shiftedReversed V hc hV hVl Rd s))
      (Functor.whiskerLeft (lastTwo (j + 1))
        (Local.Sub.homOfLE (monotone_filtration (c + 2).zero_le))) :=
  isMirroredMember_mirroredReading (isBirthMember_reversed_shiftedMap V hc hV hVl Rd s)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 1 + 2)}
  (hC : IsSymmetricMonoidalComplete C) (hA : HasAdjoints (C.obj (1 : ℕ)))
  (f : (filtration (j + 2) (c + 2)).toDiagram ⟶ Local.model C)

include hA in
/-- **Handles in the shifted placement carry counits** in every theory with adjoints: the upper
left box of the configuration, and the upper right one of the mirrored one over the framing with
the last vector negated. -/
theorem isCounit_shiftedMap [IsConstantHost] :
    IsCounitUpperLeft (isSymmetricMonoidalComplete_lastTwo_model hC)
        ((mapSpace.precomp (toLastTwo (j + 1) (shiftedCube V hc hV hVl Rd s))
            (lastTwo (j + 1) ⋙ Local.model C)).app (op ⦋0⦌)
          (mapSpace.ofHom (Functor.whiskerLeft (lastTwo (j + 1)) f))) ∧
      IsCounitUpperRight (isSymmetricMonoidalComplete_lastTwo_model hC)
        ((mapSpace.precomp (mirroredReading
            (shiftedReversed (flipLast V) hc (flipLast_orthonormal V hV) (isLevelFraming_flipLast
                hVl) Rd s))
            (lastTwo (j + 1) ⋙ Local.model C)).app (op ⦋0⦌)
          (mapSpace.ofHom (Functor.whiskerLeft (lastTwo (j + 1)) f))) :=
  isCounit_of_members_lastTwo hC hA (isConstantLast_filtration_zero (j + 2))
    (isBirthMember_shiftedMap V hc hV hVl Rd s)
    (isMirroredMember_shiftedMap (flipLast V) hc (flipLast_orthonormal V hV)
        (isLevelFraming_flipLast hVl) Rd s)
    (π₀_mk_cornerShift_shifted hc V hV hVl Rd (shiftedMap V hc hV hVl Rd)
      (shiftedMap (flipLast V) hc (flipLast_orthonormal V hV) (isLevelFraming_flipLast hVl) Rd)
      (shiftedMap_app V hc hV hVl Rd) (shiftedMap_app (flipLast V) hc (flipLast_orthonormal V hV)
          (isLevelFraming_flipLast hVl) Rd) s)
    f

end CobordismProgram.Host

end
