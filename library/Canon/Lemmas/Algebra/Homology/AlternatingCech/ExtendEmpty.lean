/-
Diagrams on finite sets with a new value at the empty set.
-/
import Canon.Lemmas.Algebra.Homology.AlternatingCech.Augmentation
import Canon.Lemmas.Algebra.Homology.AlternatingCech.QuasiIso
import Mathlib.Algebra.Homology.DerivedCategory.Basic

/-!
# Diagrams on finite sets with a new value at the empty set

A compatible family of maps from an object to the values of a diagram at the non-empty finite sets
gives a diagram with that object at the empty set.  The alternating Čech complex does not see the
value at the empty set, so an object whose augmentation is a quasi-isomorphism represents the Čech
complex in the derived category.

## Main definitions and results

* `CategoryTheory.FinsetComplex.extendEmpty`: the diagram.
* `CategoryTheory.AlternatingCech.nonempty_Q_obj_iso_cech`: the isomorphism.
-/

universe w v u

open CategoryTheory Limits

noncomputable section

namespace CategoryTheory

variable {ι : Type} [LinearOrder ι]

namespace FinsetComplex

variable {C : Type u} [Category.{v} C] (G : Finset ι ⥤ C) {L : C}
  (ψ : ∀ S : Finset ι, S.Nonempty → (L ⟶ G.obj S))
  (hψ : ∀ {S T : Finset ι} (hS : S.Nonempty) (h : S ⊆ T),
    ψ S hS ≫ G.map (homOfLE h) = ψ T (hS.mono h))

variable (L) in
/-- The value at the set. -/
def extendObj (S : Finset ι) : C :=
  if S.Nonempty then G.obj S else L

variable (L) in
/-- At a non-empty set the value is the old one. -/
def extendObjIso {S : Finset ι} (hS : S.Nonempty) : extendObj G L S ≅ G.obj S :=
  eqToIso (if_pos hS)

variable (L) in
/-- At the empty set it is the new one. -/
def extendObjEmptyIso {S : Finset ι} (hS : ¬S.Nonempty) : extendObj G L S ≅ L :=
  eqToIso (if_neg hS)

/-- The transition maps. -/
def extendMap {S T : Finset ι} (h : S ⊆ T) : extendObj G L S ⟶ extendObj G L T :=
  if hS : S.Nonempty then
    (extendObjIso G L hS).hom ≫ G.map (homOfLE h) ≫ (extendObjIso G L (hS.mono h)).inv
  else if hT : T.Nonempty then
    (extendObjEmptyIso G L hS).hom ≫ ψ T hT ≫ (extendObjIso G L hT).inv
  else (extendObjEmptyIso G L hS).hom ≫ (extendObjEmptyIso G L hT).inv

/-- **The diagram with a new value at the empty set.** -/
def extendEmpty : Finset ι ⥤ C where
  obj := extendObj G L
  map f := extendMap G ψ (leOfHom f)
  map_id S := by
    by_cases hS : S.Nonempty
    · simp [extendMap, hS]
    · simp [extendMap, hS]
  map_comp {S T W} f f' := by
    by_cases hS : S.Nonempty
    · have hT := hS.mono (leOfHom f)
      simp [extendMap, hS, hT, ← G.map_comp_assoc]
    by_cases hT : T.Nonempty
    · have hW := hT.mono (leOfHom f')
      simp [extendMap, hS, hT, hW, reassoc_of% (hψ hT (leOfHom f'))]
    · by_cases hW : W.Nonempty
      · simp [extendMap, hS, hT, hW]
      · simp [extendMap, hS, hT, hW]

omit [LinearOrder ι] in
/-- A map from the empty set to a non-empty one is the given map. -/
theorem extendEmpty_trans_empty {T : Finset ι} (hT : T.Nonempty) :
    trans (extendEmpty G ψ hψ) (Finset.empty_subset T) =
      (extendObjEmptyIso G L Finset.not_nonempty_empty).hom ≫ ψ T hT ≫
        (extendObjIso G L hT).inv := by
  show extendMap G ψ (leOfHom (homOfLE (Finset.empty_subset T))) = _
  simp [extendMap, hT]

variable [HasZeroMorphisms C] (h0 : IsZero (G.obj ∅))

/-- A diagram vanishing at the empty set maps to its extension. -/
def toExtendEmpty : G ⟶ extendEmpty G ψ hψ where
  app S := if hS : S.Nonempty then (extendObjIso G L hS).inv else 0
  naturality {S T} f := by
    by_cases hS : S.Nonempty
    · have hT := hS.mono (leOfHom f)
      simp [extendEmpty, extendMap, hS, hT]
      rfl
    · refine IsZero.eq_of_src ?_ _ _
      rwa [Finset.not_nonempty_iff_eq_empty.1 hS]

omit [LinearOrder ι] in
theorem isIso_toExtendEmpty_app {S : Finset ι} (hS : S.Nonempty) :
    IsIso ((toExtendEmpty G ψ hψ h0).app S) := by
  rw [show (toExtendEmpty G ψ hψ h0).app S = (extendObjIso G L hS).inv from dif_pos hS]
  exact (extendObjIso G L hS).isIso_inv

end FinsetComplex

namespace AlternatingCech

variable [Fintype ι] {A : Type u} [Category.{v} A] [Abelian A]
  [HasDerivedCategory.{w} A] (G : Finset ι ⥤ CochainComplex A ℤ) {L : CochainComplex A ℤ}
  (ψ : ∀ S : Finset ι, S.Nonempty → (L ⟶ G.obj S))
  (hψ : ∀ {S T : Finset ι} (hS : S.Nonempty) (h : S ⊆ T),
    ψ S hS ≫ G.map (homOfLE h) = ψ T (hS.mono h))

/-- **An object with exact augmentation represents the Čech complex.** -/
theorem nonempty_Q_obj_iso_cech (h0 : IsZero (G.obj ∅))
    [QuasiIso (augmentation (FinsetComplex.extendEmpty G ψ hψ))] :
    Nonempty (DerivedCategory.Q.obj L ≅ DerivedCategory.Q.obj ((cech ι A).obj G)) := by
  let E := FinsetComplex.extendEmpty G ψ hψ
  let β := FinsetComplex.toExtendEmpty G ψ hψ h0
  have : QuasiIso ((cech ι A).map β) := quasiIso_mapTotal _ β fun S hS =>
    have : IsIso (β.app S) := FinsetComplex.isIso_toExtendEmpty_app G ψ hψ h0
      (mem_nonemptyFamily.1 hS)
    inferInstance
  have ha : IsIso (DerivedCategory.Q.map (augmentation E)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (C := A) _).2 inferInstance
  have : IsIso (DerivedCategory.Q.map ((cech ι A).map β)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (C := A) _).2 inferInstance
  exact ⟨DerivedCategory.Q.mapIso
      (FinsetComplex.extendObjEmptyIso G L Finset.not_nonempty_empty).symm ≪≫
    @asIso _ _ _ _ (DerivedCategory.Q.map (augmentation E)) ha ≪≫
    (asIso (DerivedCategory.Q.map ((cech ι A).map β))).symm⟩

end AlternatingCech

end CategoryTheory

end
