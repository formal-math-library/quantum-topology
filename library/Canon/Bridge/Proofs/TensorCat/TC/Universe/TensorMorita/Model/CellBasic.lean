import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CellCollage
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.CellData
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.MoritaCondition
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.StringExtension

/-!
# Finite tensor categories and bimodule categories as strings of length zero

In the diagram of strings of the Morita 3-category a finite tensor category gives the constant
string at the diagram of its collage on `[0]`, a finite bimodule category that at the diagram of
its collage on `[1]`; restrictions of constant strings are constant, on the nose.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

universe w

noncomputable section

open CategoryTheory Simplicial Opposite

namespace Canon

variable {k : Type w} [Field k]

namespace LevelCondition

variable {C : LevelCondition k} {m m' : ℕ} {P Q R R' : Type} [Preorder P] [Preorder Q] [Preorder R]
  [Preorder R']

/-- The constant string at a diagram, as a string with any vertices. -/
def constString (L : C.Obj m P) : C.StringCat m P R :=
  ⟨fun _ ↦ L, LevelString.const L.1⟩

/-- Restrictions of constant strings are constant. -/
theorem restrictStrings_constString (L : C.Obj m P) (φ : ColourMap m' m) (f : Q →o P)
    (g : R' →o R) :
    (restrictStrings (C := C) φ f g).obj (constString (R := R) L) = constString (L.pullback φ f) :=
  rfl

/-- Restriction in the first direction, as a restriction of strings. -/
theorem restrA_obj {m a a' b : ℕ} (f : (⦋a'⦌ : SimplexCategory) ⟶ ⦋a⦌)
    (x : C.stringDiagram.cat m a b) :
    (C.stringDiagram.restrA m f b).obj x =
      (restrictStrings (C := C) (P := Fin (a + 1)) (Q := Fin (a' + 1)) (R := Fin (b + 1))
        (ColourMap.id m) f.toOrderHom OrderHom.id).obj x :=
  rfl

/-- Restrictions of constant strings in the second direction are constant. -/
theorem restrB_constString {m a b b' : ℕ}
    (L : C.Obj m (Fin ((⦋a⦌ : SimplexCategory).len + 1)))
    (f : (⦋b'⦌ : SimplexCategory) ⟶ ⦋b⦌) :
    (C.stringDiagram.restrB m a f).obj (constString L) = constString L := by
  refine (restrictStrings_constString L _ _ _).trans (congrArg constString ?_)
  rfl

/-- Restrictions of constant strings in the first direction are constant. -/
theorem restrA_constString {m a a' b : ℕ}
    (L : C.Obj m (Fin ((⦋a⦌ : SimplexCategory).len + 1)))
    (f : (⦋a'⦌ : SimplexCategory) ⟶ ⦋a⦌) :
    (C.stringDiagram.restrA m f b).obj (constString L) =
      constString (L.pullback (ColourMap.id m) f.toOrderHom) := by
  refine (restrictStrings_constString L _ _ _).trans (congrArg constString ?_)
  rfl

end LevelCondition

variable (k) in
/-- The diagram of strings of the Morita 3-category. -/
abbrev moritaStrings : TensorMoritaDiagram :=
  (moritaCondition k).stringDiagram

open LevelCondition

/-- The object of a finite tensor category. -/
def FiniteTensorCat.moritaObj (S : FiniteTensorCat.{w, w, w + 1} k) : (moritaStrings k).cat 1 0 0 :=
  constString (moritaCondition.ofCollage S.collage S.isMoritaDiagram_collage)

namespace FiniteBimoduleCat

variable {S T : FiniteTensorCat.{w, w, w + 1} k}
  (M : FiniteBimoduleCat.{w, w, w + 1} k S.carrier T.carrier)

/-- The diagram on an edge of a finite bimodule category. -/
def moritaLevel : (moritaCondition k).Obj 1 (Fin ((⦋1⦌ : SimplexCategory).len + 1)) :=
  moritaCondition.ofCollage M.collage M.isMoritaDiagram_collage

/-- The edge of a finite bimodule category. -/
def moritaEdge : (moritaStrings k).cat 1 1 0 :=
  constString M.moritaLevel

/-- The edge of a bimodule category begins at the object of its source. -/
theorem moritaEdge_source :
    ((moritaStrings k).restrA 1 (SimplexCategory.δ 1) 0).obj M.moritaEdge = S.moritaObj :=
  congrArg (constString (R := Fin 1))
    (show M.moritaLevel.pullback (ColourMap.id 1) (SimplexCategory.δ 1).toOrderHom = _ from
    Subtype.ext
    ((LevelData.pullback_id_ofCollage M.collage (SimplexCategory.δ 1).toOrderHom).trans
      (congrArg LevelData.ofCollage M.collage_source)))

/-- The edge of a bimodule category ends at the object of its target. -/
theorem moritaEdge_target :
    ((moritaStrings k).restrA 1 (SimplexCategory.δ 0) 0).obj M.moritaEdge = T.moritaObj :=
  congrArg (constString (R := Fin 1))
    (show M.moritaLevel.pullback (ColourMap.id 1) (SimplexCategory.δ 0).toOrderHom = _ from
    Subtype.ext
    ((LevelData.pullback_id_ofCollage M.collage (SimplexCategory.δ 0).toOrderHom).trans
      (congrArg LevelData.ofCollage M.collage_target)))

end FiniteBimoduleCat

end Canon

end
