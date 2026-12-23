import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.CellBasic
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.StringEnds
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.UnitHom

/-!
# Bimodule functors as strings of length one

A bimodule functor gives the string of length `1` of the morphism of its collages and a
transformation an icon, functorially; the ends of the string are the two edges, on the nose.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2; Lack,
*Icons*.
-/

universe w

noncomputable section

open CategoryTheory Simplicial Opposite

namespace Canon

variable {k : Type w} [Field k]

namespace LevelString

variable {m : ℕ} {P : Type} [Preorder P] {W : Fin 2 → LevelData k m P}

/-- Morphisms between the two vertices as strings of length `1`, functorially. -/
def ofHomFunctor : LevelHom (W 0) (W 1) ⥤ LevelString W where
  obj := ofHom
  map := ofHomMap
  map_id F := hom_ext fun {β γ} h ↦ by
    fin_cases β <;> fin_cases γ <;> (try exact absurd h (by decide)) <;> rfl
  map_comp η θ := hom_ext fun {β γ} h ↦ by
    fin_cases β <;> fin_cases γ <;> (try exact absurd h (by decide))
    · exact (Category.id_comp _).symm
    · rfl
    · exact (Category.id_comp _).symm

end LevelString

namespace LevelCondition

variable {C : LevelCondition k} {m : ℕ} {P : Type} [Preorder P]

/-- The string of length `1` of a morphism of diagrams, functorially. -/
def homString (L L' : C.Obj m P) : LevelHom L.1 L'.1 ⥤ C.StringCat m P (Fin 2) :=
  LevelString.ofHomFunctor (W := fun β : Fin 2 ↦ ((![L, L'] : Fin 2 → C.Obj m P) β).1) ⋙
    C.stringIncl ![L, L']

/-- The string of a morphism starts at the constant string of its source. -/
theorem homString_source {L L' : C.Obj m P} (F : LevelHom L.1 L'.1) :
    (restrictStrings (ColourMap.id m) OrderHom.id (SimplexCategory.δ 1).toOrderHom).obj
      ((homString L L').obj F) = constString (R := Fin 1) L := by
  refine Sigma.ext (funext fun β ↦ ?_)
    (LevelString.heq_of_subsingleton (R := Fin 1) (funext fun β ↦ ?_) (fun β ↦ ?_) fun β ↦ ?_) <;>
    fin_cases β
  all_goals rfl

/-- The string of a morphism ends at the constant string of its target. -/
theorem homString_target {L L' : C.Obj m P} (F : LevelHom L.1 L'.1) :
    (restrictStrings (ColourMap.id m) OrderHom.id (SimplexCategory.δ 0).toOrderHom).obj
      ((homString L L').obj F) = constString (R := Fin 1) L' := by
  refine Sigma.ext (funext fun β ↦ ?_)
    (LevelString.heq_of_subsingleton (R := Fin 1) (funext fun β ↦ ?_) (fun β ↦ ?_) fun β ↦ ?_) <;>
    fin_cases β
  all_goals rfl

end LevelCondition

open LevelCondition

namespace FiniteBimoduleCat

variable {S T : FiniteTensorCat.{w, w, w + 1} k}
  (M N : FiniteBimoduleCat.{w, w, w + 1} k S.carrier T.carrier)

/-- The strings of bimodule functors and the icons of their transformations. -/
def moritaFunctor :
    BimoduleFunctor k S.carrier T.carrier M.carrier N.carrier ⥤ (moritaStrings k).cat 1 1 1 :=
  M.collageMap N ⋙ LevelHom.ofCollageHomFunctor ⋙ homString M.moritaLevel N.moritaLevel

/-- The string of a bimodule functor starts at the edge of its source. -/
theorem moritaFunctor_source
    (F : BimoduleFunctor k S.carrier T.carrier M.carrier N.carrier) :
    ((moritaStrings k).restrB 1 1 (SimplexCategory.δ 1)).obj ((M.moritaFunctor N).obj F) =
      M.moritaEdge :=
  homString_source _

/-- The string of a bimodule functor ends at the edge of its target. -/
theorem moritaFunctor_target
    (F : BimoduleFunctor k S.carrier T.carrier M.carrier N.carrier) :
    ((moritaStrings k).restrB 1 1 (SimplexCategory.δ 0)).obj ((M.moritaFunctor N).obj F) =
      N.moritaEdge :=
  homString_target _

end FiniteBimoduleCat

end Canon

end
