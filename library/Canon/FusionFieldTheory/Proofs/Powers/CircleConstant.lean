/-
Families over the circle with trivial monodromy.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CapPointwise
import Canon.FusionFieldTheory.Proofs.Extension.PartPowerArrows
import Canon.FusionFieldTheory.Proofs.Powers.CircleEndomorphisms
import Canon.FusionFieldTheory.Proofs.Powers.CircleMorphisms

/-!
# Families over the circle with trivial monodromy

In a complete Segal space a morphism of families is invertible when its values at the vertices
are, and the circle has one vertex. So a family over the circle whose loop has the identity as
arrow is isomorphic to the constant family at its value at the base point; conversely, a family
isomorphic to a constant one has the identity as arrow of its loop.

## Main results

* `FusionFieldTheory.Powers.ihomVertex_const`: constant maps as constant families.
* `FusionFieldTheory.Powers.isIso_of_forall_isIso_evalPower`: pointwise invertible morphisms.
* `FusionFieldTheory.Powers.nonempty_iso_constant`: **families with trivial monodromy.**
* `FusionFieldTheory.Powers.nonempty_hoCat_iso_constObj`: the same in complete fold Segal spaces.
* `FusionFieldTheory.Powers.pathArrow_map_eq_id_of_iso_constObj`: **the converse.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionOne (evalPower constPower)
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Dualizable (zeroFunctor)

noncomputable section

namespace FusionFieldTheory.Powers

/-- The vertex of a constant map is the image of its value under the constant families. -/
theorem ihomVertex_const {K T : SSet.{0}} (v : T _⦋0⦌) :
    Canon.ihomVertex (SSet.const v : K ⟶ T) =
      (Canon.constantFamilyMaps K T).app (op ⦋0⦌) v := by
  obtain ⟨g, rfl⟩ := SSet.yonedaEquiv.surjective v
  rw [← SSet.yonedaEquiv_comp, Canon.ihomVertex, SSet.comp_const,
    ← MonoidalClosed.curry_natural_left]
  refine congrArg (SSet.yonedaEquiv ∘ MonoidalClosed.curry) ?_
  rw [CartesianMonoidalCategory.whiskerLeft_snd]
  exact (SSet.comp_const _ _).symm.trans
    (congrArg (_ ≫ ·) (SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _)))

section Segal

variable {V : SimplicialObject SSet.{0}} (hV : IsCompleteSegalSpace V)

include hV in
/-- A morphism of families in a complete Segal space is invertible when its values at the vertices
are. -/
theorem isIso_of_forall_isIso_evalPower {K : SSet.{0}} {hK : IsSegalSpace (V ⋙ ihom K)}
    {p q : HoPoint hK} (θ : p ⟶ q)
    (h : ∀ k : K _⦋0⦌, IsIso ((HoPoint.map (hZ' := hV.1) (evalPower V k)).map θ)) : IsIso θ := by
  have h' : ∀ k, ((HoPoint.arrow θ).map (evalPower V k)).IsIso := fun k ↦ by
    rw [← HoPoint.arrow_map (hZ' := hV.1)]
    exact (HoPoint.isIso_iff _).1 (h k)
  refine (HoPoint.isIso_iff θ).2 ?_
  revert h'
  generalize HoPoint.arrow θ = c
  intro h'
  obtain ⟨x, y, c⟩ := c
  obtain ⟨t, rfl⟩ := SSet.π₀.mk_surjective c
  refine isIso_of_isInvertible_fst hK.1 t ?_
  obtain ⟨u, hu⟩ := Canon.ihomVertex_surjective
    ((hoPullback.fst _ _).app (op ⦋0⦌) t : ((ihom K).obj (V _⦋1⦌)) _⦋0⦌)
  refine (congrArg (IsInvertible (V ⋙ ihom K)) hu).mp
    (CobordismLow.DimensionOne.isInvertible_ihomVertex hV hK.1 u fun k ↦ ?_)
  have e := isInvertible_of_isIso_arrow hV.1.1
    ((mapSpace.map (evalPower V k) x y).app (op ⦋0⦌) t) (h' k)
  rw [fst_app_map] at e
  rw [← Canon.evalVertex_ihomVertex u k, hu]
  exact e

include hV in
/-- **Families with trivial monodromy.** A family over the circle whose loop has the identity as
arrow is isomorphic to the constant family at its value at the base point. -/
theorem nonempty_iso_constant {hK : IsSegalSpace (V ⋙ ihom circle)} (l : circle ⟶ V _⦋0⦌)
    (h : (pathArrow (circleProj ≫ l)).map (constMap V) = HoArrow.id (l.app (op ⦋0⦌) circleBase)) :
    Nonempty ((⟨Canon.ihomVertex l⟩ : HoPoint hK) ≅
      ⟨Canon.ihomVertex (SSet.const (l.app (op ⦋0⦌) circleBase))⟩) := by
  have := hV.1.1 0
  let E := HoPoint.map (hZ := hK) (hZ' := hV.1) (evalPower V circleBase)
  let c := l.app (op ⦋0⦌) circleBase
  let x : HoPoint hK := ⟨Canon.ihomVertex l⟩
  let y : HoPoint hK := ⟨Canon.ihomVertex (SSet.const c)⟩
  have hc : (SSet.const c : circle ⟶ V _⦋0⦌).app (op ⦋0⦌) circleBase = c :=
    HigherCat.const_app_vertex _ _
  have hx : (E.obj x).point = c := Canon.evalVertex_ihomVertex l circleBase
  have hy : (E.obj y).point = c := (Canon.evalVertex_ihomVertex _ circleBase).trans hc
  have ha : HoPoint.arrow (𝟙 (E.obj x)) =
      (pathSpaceArrow (circleLoop x.point)).map (constMap V) := by
    rw [pathSpaceArrow_circleRestrict l, HoPoint.arrow_id]
    exact (congrArg HoArrow.id hx).trans h.symm
  have hb : HoPoint.arrow (𝟙 (E.obj y)) =
      (pathSpaceArrow (circleLoop y.point)).map (constMap V) := by
    rw [pathSpaceArrow_circleRestrict (SSet.const c), SSet.comp_const, pathArrow_const,
      HoArrow.map_id_arrow, constMap_app_zero_apply, HoPoint.arrow_id]
    exact congrArg HoArrow.id hy
  have e : E.obj x = E.obj y := congrArg HoPoint.mk (hx.trans hy.symm)
  obtain ⟨f, hf⟩ := exists_map_eq_of_monodromy_comm _ _ ha hb (eqToHom e)
    ((Category.id_comp _).trans (Category.comp_id _).symm)
  have : IsIso f := isIso_of_forall_isIso_evalPower hV f fun k ↦ by
    rw [eq_circleBase k, hf]
    infer_instance
  exact ⟨asIso f⟩

end Segal

/-- **Families with trivial monodromy** in a complete fold Segal space are isomorphic to constant
families in the homotopy category. -/
theorem nonempty_hoCat_iso_constObj {m : ℕ} {W : NUpleSimplicialSpace.{0} (m + 1)}
    (hW : IsCompleteNFoldSegal W) (hWc : IsCompleteNFoldSegal (powerSpace circle W))
    (l : circle ⟶ W.core)
    (h : (pathArrow (circleProj ≫ l ≫
        W.map (toZero ((consFunctor m).obj (⦋0⦌, zeroIndex m))).op)).map (constMap W.zeroSlice) =
      HoArrow.id (W.objZero (l.app (op ⦋0⦌) circleBase))) :
    Nonempty (hoCat.mk (n := m) (Canon.ihomVertex l : (powerSpace circle W).Obj) ≅
      hoCat.mk (constObj circle (l.app (op ⦋0⦌) circleBase))) := by
  have hK : IsSegalSpace (W.zeroSlice ⋙ ihom circle) := (isCompleteSegalSpace_zeroSlice hWc).1
  obtain ⟨i⟩ := nonempty_iso_constant (hK := hK) (isCompleteSegalSpace_zeroSlice hW) _ h
  let Z := zeroFunctor hWc
  refine ⟨Z.preimageIso (eqToIso ?_ ≪≫ i ≪≫ eqToIso ?_)⟩
  · exact congrArg HoPoint.mk (CobordismLow.DimensionOne.ihom_map_ihomVertex l _)
  · refine congrArg HoPoint.mk (Eq.trans ?_ (objZero_objMap (constPower W circle) _).symm)
    exact ihomVertex_const _

/-- **Families isomorphic to constant ones have trivial monodromy.** -/
theorem pathArrow_map_eq_id_of_iso_constObj {m : ℕ} {W : NUpleSimplicialSpace.{0} (m + 1)}
    [SSet.KanComplex (W.zeroSlice _⦋0⦌)] (hW : IsCompleteNFoldSegal W)
    (hWc : IsCompleteNFoldSegal (powerSpace circle W)) (l : circle ⟶ W.core) {v : W.Obj}
    (i : hoCat.mk (n := m) (Canon.ihomVertex l : (powerSpace circle W).Obj) ≅
      hoCat.mk (constObj circle v)) :
    (pathArrow (circleProj ≫ l ≫
        W.map (toZero ((consFunctor m).obj (⦋0⦌, zeroIndex m))).op)).map (constMap W.zeroSlice) =
      HoArrow.id (W.objZero (l.app (op ⦋0⦌) circleBase)) := by
  obtain ⟨μ, hμ⟩ := exists_monodromy hW (Canon.ihomVertex l : (powerSpace circle W).Obj)
  obtain ⟨ν, hν⟩ := exists_monodromy hW (constObj circle v)
  obtain rfl := monodromy_constObj hν
  let θ := (hoCat.map (evalPower W circleBase)).mapIso i
  have e : μ = 𝟙 _ := (cancel_mono θ.hom).1
    (((exists_map_eq_iff hWc hμ hν θ.hom).1 ⟨i.hom, rfl⟩).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm))
  rw [← arrow_circleLoop_objZero, ← hμ, e, CategoryTheory.Functor.map_id, HoPoint.arrow_id]
  exact congrArg (fun z ↦ HoArrow.id (W.objZero z)) (Canon.evalVertex_ihomVertex l circleBase)

end FusionFieldTheory.Powers
