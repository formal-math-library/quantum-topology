import Canon.AlgebraicTopology.TQFT.Defect.Functor
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

open CategoryTheory MonoidalCategory

noncomputable section

namespace DefectTQFTWidening

/-- The constant family: every `Bord^def_1(D)` is `FGModuleCat ℚ` and every `h_*` is the identity
functor. It satisfies every field of `DefectBordismFamily` and is not the print's decorated defect
bordism category: it does not depend on `D`, and `h_*` relabels nothing.
See more: Carqueville–Runkel–Schaumann, Orbifolds of defect TQFTs, Definition 2.8, pdf p. 19.

Catalogue: qt-def-defect-tqft-2. -/
def constFamily : DefectBordismFamily.{0, 1, 0} 0 where
  Bord _ := FGModuleCat.{0} ℚ
  rigid _ := BraidedCategory.rigidCategoryOfRightRigidCategory
  map _ := 𝟭 _
  braided _ := inferInstance
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  isMonoidal_mapId _ := ⟨by simp, fun _ _ => by simp⟩
  isMonoidal_mapComp _ _ := ⟨by simp, fun _ _ => by simp⟩
  mapId_app _ _ := ⟨rfl, rfl⟩
  mapComp_app _ _ _ := ⟨rfl, rfl⟩

/-- `1`-dimensional defect data: line labels `Bool`, no point labels.
See more: Carqueville–Runkel–Schaumann, Orbifolds of defect TQFTs, Definition 2.8, pdf p. 19.

Catalogue: qt-def-defect-tqft-2. -/
def boolLine : DefectData.{0} 1 :=
  (⟨(⟨Bool, ⟨true⟩⟩ : {L : Type // Nonempty L}), PEmpty,
    ⟨PEmpty.elim, fun x => x.elim⟩⟩ : (defectLevel 0).NextData)

/-- The morphism `boolLine → boolLine` that negates the line labels (there are no points, so it
meets no adjacency condition).
See more: Carqueville–Runkel–Schaumann, Orbifolds of defect TQFTs, Definition 2.8, pdf p. 19.

Catalogue: qt-def-defect-tqft-2. -/
def notHom : boolLine ⟶ boolLine :=
  ⟨fun j => match j with
    | 0 => fun x => x
    | 1 => fun x => (!x : Bool)
    | _ + 2 => fun x => x, ⟨trivial, fun x => (x : PEmpty).elim⟩⟩

/-- The defect TQFT over the constant family with data `boolLine`: the inclusion
`FGModuleCat ℚ → Vect_ℚ`, symmetric monoidal.
See more: Carqueville–Runkel–Schaumann, Orbifolds of defect TQFTs, Definition 2.8, pdf p. 19.
Catalogue: qt-def-defect-tqft-2. -/
def inclusionTQFT : DefectTQFT constFamily ℚ where
  data := boolLine
  toFunctor := (ModuleCat.isFG ℚ).ι
  monoidal := ObjectProperty.monoidalι _
  isBraided X Y := Functor.LaxBraided.braided (F := (ModuleCat.isFG.{0} ℚ).ι) X Y

/-- The declaration holds of the instance: `inclusionTQFT` is a defect TQFT whose functor is
symmetric (`Functor.IsBraidedMonoidal`), and it is not degenerate: it sends the object `ℚ²` of
`constFamily.Bord boolLine` to a space of dimension `2`, and the hom-space `End(𝟙_)` of that
category is not a subsingleton.
See more: Carqueville–Runkel–Schaumann, Orbifolds of defect TQFTs, Definition 2.8, pdf p. 19.
Catalogue: qt-def-defect-tqft-2. -/
theorem inclusionTQFT_isBraided_finrank :
    inclusionTQFT.toFunctor.IsBraidedMonoidal ∧
      Module.finrank ℚ (inclusionTQFT.toFunctor.obj
        (FGModuleCat.of ℚ (Fin 2 → ℚ) : constFamily.Bord boolLine)) = 2 ∧
      ¬ Subsingleton (𝟙_ (constFamily.Bord boolLine) ⟶ 𝟙_ (constFamily.Bord boolLine)) := by
  refine ⟨inclusionTQFT.isBraided, ?_, ?_⟩
  · exact Module.finrank_fin_fun ℚ
  · intro h
    have e := congrArg (fun f : (𝟙_ (FGModuleCat.{0} ℚ) ⟶ 𝟙_ (FGModuleCat.{0} ℚ)) =>
      f.hom.hom (1 : ℚ)) (@Subsingleton.elim _ h (𝟙 (𝟙_ (FGModuleCat.{0} ℚ)))
        (0 : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ 𝟙_ (FGModuleCat.{0} ℚ)))
    simp at e
    exact one_ne_zero (α := ℚ) e

/-- The assumption that is dropped fails at the instance: in the print `h_*` applies `h` to the
decorations of the strata, so `h ≠ h'` gives `h_* ≠ h'_*` (the line label `true` decorates a
line, which `𝟙_*` keeps and `notHom_*` turns to `false`); in `constFamily` the identity and
`notHom` are different morphisms with the same `h_*`.
See more: Carqueville–Runkel–Schaumann, Orbifolds of defect TQFTs, Eq. (2.43)-(2.44), p. 20, prose.
Catalogue: qt-def-defect-tqft-2. -/
theorem map_not_relabelling :
    notHom ≠ 𝟙 boolLine ∧ constFamily.map notHom = constFamily.map (𝟙 boolLine) := by
  refine ⟨fun h => ?_, rfl⟩
  have e := congrFun (congrFun (congrArg Subtype.val h) 1) (true : Bool)
  exact Bool.noConfusion e

end DefectTQFTWidening
