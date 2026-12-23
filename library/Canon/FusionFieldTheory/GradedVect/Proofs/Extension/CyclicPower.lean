/-
Cyclic permutations at all boundaries of a power of the fibrant model.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.CyclicTransfer
import Canon.FusionFieldTheory.Proofs.Extension.IdleEdges
import Canon.FusionFieldTheory.Proofs.Extension.PartCyclic
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.FusionFieldTheory.Proofs.Powers.HomSpace

/-!
# Cyclic permutations between boundaries of a power of the fibrant model

In a 3-fold target every 1-morphism between two labelled objects is the edge of one of the space
of 1-morphisms between them. So two different arrows are symmetric at identities and kept by
cyclic permutation between them, when in that space the morphisms of classes of 2-morphisms have
this property and some morphism between any two endomorphisms is fixed by the automorphisms of its
ends. In a power this passes to boundaries in the components of their images in the power of the
fibrant model, which then have the inputs of a pair of births: this holds of constant families,
which are in the components of those of objects of the target.

## Main results

* `FusionFieldTheory.Extension.isCyclicArrows_of_classes`: cyclic permutations from classes.
* `FusionFieldTheory.Extension.hasCyclicArrows_power`: **the inputs in a power of the model.**
* `FusionFieldTheory.Extension.exists_constObj_mark`: constant families.
* `FusionFieldTheory.Extension.hasCyclicArrows_constPower`: boundaries at constant families.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
  CobordismLow.DimensionTwo.DualPart
open CobordismLow.DimensionOne (constPower)
open CobordismLow.Local (model)

noncomputable section

namespace FusionFieldTheory.Extension

variable (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) (x y : (D.obj oneLabel).Obj)

/-- The morphisms of classes of 2-morphisms of the space of 1-morphisms between two objects have a
fixed one between endomorphisms, are symmetric at identities and are kept by cyclic permutation. -/
structure HasCyclicClassesAt : Prop where
  /-- Between two endomorphisms a morphism is fixed by the automorphisms of its ends. -/
  fixed : ∀ (u : ((D.obj oneLabel).homSpace x y).Obj)
    (P Q : (((D.obj oneLabel).homSpace x y).homSpace u u).Obj), ∃ z : hoCat.mk P ⟶ hoCat.mk Q,
      ∀ (i : hoCat.mk P ≅ hoCat.mk P) (j : hoCat.mk Q ≅ hoCat.mk Q), i.hom ≫ z ≫ j.hom = z
  /-- The symmetry at identities. -/
  swap : ∀ (u : ((D.obj oneLabel).homSpace x y).Obj)
    (c : (((D.obj oneLabel).homSpace x y).homSpace u u).Obj),
    Nontrivial (hoCat.mk c ⟶ hoCat.mk (((D.obj oneLabel).homSpace x y).idHom u)) ↔
      Nontrivial (hoCat.mk (((D.obj oneLabel).homSpace x y).idHom u) ⟶ hoCat.mk c)
  /-- The cyclic permutation. -/
  cyclic : ∀ (u v : ((D.obj oneLabel).homSpace x y).Obj)
    (d : (((D.obj oneLabel).homSpace x y).homSpace u v).Obj)
    (e : (((D.obj oneLabel).homSpace x y).homSpace v u).Obj)
    (c : (((D.obj oneLabel).homSpace x y).homSpace u u).Obj)
    (c' : (((D.obj oneLabel).homSpace x y).homSpace v v).Obj),
    hoCat.homMk c = hoCat.homMk d ≫ hoCat.homMk e →
      hoCat.homMk c' = hoCat.homMk e ≫ hoCat.homMk d →
      (Nontrivial (hoCat.mk c ⟶ hoCat.mk (((D.obj oneLabel).homSpace x y).idHom u)) ↔
        Nontrivial (hoCat.mk c' ⟶ hoCat.mk (((D.obj oneLabel).homSpace x y).idHom v)))

variable {D x y}

/-- **Cyclic permutations from classes.** They hold at all 1-morphisms between two labelled
objects. -/
theorem isCyclicArrows_of_classes (hD : IsSymmetricMonoidalComplete D)
    {hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1)}
    {hA : IsSymmetricMonoidalComplete (arrows D)} (h : HasCyclicClassesAt D x y)
    {a b : LabelBicat hC oneLabel} (hx : a.mark = labelMark x) (hy : b.mark = labelMark y) :
    IsCyclicArrows (hA := hA) (identityArrow_arrowSource D) (identityArrow_arrowTarget D)
      fun _ : a ⟶ b => True := by
  refine ⟨fun {F} _ w => ?_, fun {F H} _ _ v w => ?_⟩
  · obtain ⟨u, hu⟩ := exists_labelEdge_eq D hD hx hy F
    exact hasTwoCells_swap_id_iff hD hx hy hu (h.fixed u) (h.swap u) w
  · obtain ⟨u, hu⟩ := exists_labelEdge_eq D hD hx hy F
    obtain ⟨u', hu'⟩ := exists_labelEdge_eq D hD hx hy H
    exact hasTwoCells_comp_id_iff_of_cyclic hD hx hy hu hu' (h.fixed u) (h.fixed u')
      (h.cyclic u u') v w

/-- The mark of the image of a label with a given mark is the image of that mark. -/
theorem mark_targetMap_mk {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (hC : IsSymmetricMonoidalComplete C) (hC' : IsSymmetricMonoidalComplete C') (Φ : C ⟶ C')
    (z : levelPoint ((C.obj oneLabel).cells 1) 0) :
    ((targetMap hC hC' Φ oneLabel).obj ⟨z⟩).mark = mapPoint (cellsMap 1 (Φ.app oneLabel)) z :=
  rfl

variable (K : SSet.{0}) (D)
  {hM : IsSymmetricMonoidalComplete
    (Functor.curry.obj (model (D ⋙ truncation 2 1) ⋙ ihom K))}
  {hMA : IsSymmetricMonoidalComplete (Functor.curry.obj (model (arrows D) ⋙ ihom K))}

/-- The mark in the power of the fibrant model of an object of the power. -/
abbrev powerMark (x : (((powerTarget K).obj D).obj oneLabel).Obj) :=
  mapPoint (cellsMap 1 ((truncationPowerUnit K D).app oneLabel))
    (labelMark (D := (powerTarget K).obj D) x)

/-- **In a power of the fibrant model** two boundaries with marks in the components of the images
of objects have the inputs of a pair of births, when the morphisms of classes of 2-morphisms
between these objects have fixed ones and are kept by cyclic permutation. -/
theorem hasCyclicArrows_power (hD : IsSymmetricMonoidalComplete D)
    {x y : (((powerTarget K).obj D).obj oneLabel).Obj}
    (h : HasCyclicClassesAt ((powerTarget K).obj D) x y)
    {e a b : LabelBicat hM oneLabel} (hx : SSet.π₀.mk e.mark = SSet.π₀.mk (powerMark D K x))
    (hy : SSet.π₀.mk a.mark = SSet.π₀.mk (powerMark D K y)) (F : e ⟶ a) (G : e ⟶ b)
    (Q : (a ⟶ b) → (b ⟶ a) → Prop) :
    HasCyclicArrows (hA := hMA) (modelPowerHom_comp_eq_id K (identityArrow_arrowSource D))
      (modelPowerHom_comp_eq_id K (identityArrow_arrowTarget D)) F G Q := by
  have hP := isSymmetricMonoidalComplete_powerTarget K hD
  let hC : IsSymmetricMonoidalComplete ((powerTarget K).obj D ⋙ truncation 2 1) :=
    (fixLast_zero _) ▸ isSymmetricMonoidalComplete_fixLast hP ⦋0⦌
  let T := targetMap hC hM (truncationPowerUnit K D) oneLabel
  obtain ⟨j, hj, -⟩ := exists_isInvertible_idle
    (hrows := isSegalSpace_cells_row hM oneLabel)
    (hcols := isSegalSpace_cells_column hM oneLabel) (a := T.obj ⟨labelMark x⟩) (b := e)
    ((congrArg SSet.π₀.mk (mark_targetMap_mk hC hM _ _)).trans hx.symm)
  obtain ⟨k, hk, -⟩ := exists_isInvertible_idle
    (hrows := isSegalSpace_cells_row hM oneLabel)
    (hcols := isSegalSpace_cells_column hM oneLabel) (a := T.obj ⟨labelMark y⟩) (b := a)
    ((congrArg SSet.π₀.mk (mark_targetMap_mk hC hM _ _)).trans hy.symm)
  have hmark : ∀ z, (⟨z⟩ : LabelBicat hC oneLabel).mark = z := fun _ => rfl
  have key : IsCyclicArrows (hA := hMA)
      (modelPowerHom_comp_eq_id K (identityArrow_arrowSource D))
      (modelPowerHom_comp_eq_id K (identityArrow_arrowTarget D)) fun _ : e ⟶ a => True :=
    isCyclicArrows_of_image (Φ := truncationPowerUnit K D)
      (isWeakEquivalence_powerTargetUnit K
        ((fixLast_zero D) ▸ isSymmetricMonoidalComplete_fixLast hD ⦋0⦌))
      (powerTargetUnit K (arrows D) : arrows ((powerTarget K).obj D) ⟶ _)
      ((congrArg (· ≫ _) (powerTarget_map_identityArrow K D).symm).trans
        (powerTargetUnit_naturality K (identityArrow D)).symm)
      ((powerTargetUnit_naturality K (arrowSource D)).trans
        (congrArg (· ≫ _) (powerTarget_map_arrowSource K D)))
      ((powerTargetUnit_naturality K (arrowTarget D)).trans
        (congrArg (· ≫ _) (powerTarget_map_arrowTarget K D)))
      (isWeakEquivalence_powerTargetUnit K (isSymmetricMonoidalComplete_fixLast hD ⦋1⦌)) hj hk
      (isCyclicArrows_of_classes (hC := hC)
        (hA := isSymmetricMonoidalComplete_fixLast hP ⦋1⦌) hP h (hmark _) (hmark _))
  exact hasCyclicArrows_of_cyclic _ _ F G (key.swap trivial)
    fun _ _ _ _ u v => key.cyclic trivial trivial u v

/-- Constant families keep the operators, on points. -/
theorem constPower_app_map_apply {n : ℕ} (X : NUpleSimplicialSpace.{0} n)
    {J J' : (Fin n → SimplexCategory)ᵒᵖ} (f : J ⟶ J') (z : (X.obj J) _⦋0⦌) :
    ((constPower X K).app J').app (op ⦋0⦌) ((X.map f).app (op ⦋0⦌) z) =
      ((powerSpace K X).map f).app (op ⦋0⦌) (((constPower X K).app J).app (op ⦋0⦌) z) :=
  congrArg (fun t => t.app (op ⦋0⦌) z) ((constPower X K).naturality f)

/-- Constant points are natural, on points. -/
theorem constantFamilyMaps_app_apply {A B : SSet.{0}} (u : A ⟶ B) (a : A _⦋0⦌) :
    (Canon.constantFamilyMaps K B).app (op ⦋0⦌) (u.app (op ⦋0⦌) a) =
      ((ihom K).map u).app (op ⦋0⦌) ((Canon.constantFamilyMaps K A).app (op ⦋0⦌) a) :=
  congrArg (fun t => t.app (op ⦋0⦌) a)
    (CobordismLow.DimensionOne.constantFamilyMaps_naturality K u)

/-- The mark of a constant family is the constant family on the mark. -/
theorem constantFamilyMaps_app_labelMark (X : NUpleSimplicialSpace.{0} 3) (x : X.Obj) :
    (Canon.constantFamilyMaps K (((truncation 2 1).obj X).obj (op (cellIndex 0 0)))).app (op ⦋0⦌)
        (mapPoint (Dualizable.truncationCells X).hom (Dualizable.objMark X x)) =
      mapPoint (Dualizable.truncationCells (powerSpace K X)).hom
        (Dualizable.objMark (powerSpace K X) (constObj (K := K) x)) :=
  (constPower_app_map_apply K X _ _).trans (congrArg _ (constPower_app_map_apply K X _ _))

/-- **Constant families.** The constant family on a vertex of the fibrant model is in the component
of the image of the constant family on an object. -/
theorem exists_constObj_mark (hD : IsSymmetricMonoidalComplete D)
    (q : ((model (D ⋙ truncation 2 1)).obj
      (CobordismLow.Local.Index.mk 1 (cellIndex 0 0))) _⦋0⦌) :
    ∃ x : (D.obj oneLabel).Obj,
      SSet.π₀.mk (((constPower (model (D ⋙ truncation 2 1)) K).app
          (CobordismLow.Local.Index.mk 1 (cellIndex 0 0))).app (op ⦋0⦌) q) =
        SSet.π₀.mk (powerMark D K (constObj (K := K) x)) := by
  let hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1) :=
    (fixLast_zero D) ▸ isSymmetricMonoidalComplete_fixLast hD ⦋0⦌
  obtain ⟨c, hc⟩ := (isWeakEquivalence_modelUnit (D ⋙ truncation 2 1) oneLabel
    (op (cellIndex 0 0))).bijective_mapπ₀.2 (SSet.π₀.mk q)
  obtain ⟨q₀, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨x, hx⟩ := Dualizable.exists_labelMark_eq (hC := hC) ⟨q₀⟩
  refine ⟨x, ?_⟩
  have hx : q₀ = labelMark x := hx
  rw [SSet.mapπ₀_mk] at hc
  refine (SSet.mapπ₀_mk _ q).symm.trans ((congrArg _ hc.symm).trans
    ((SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk ?_)))
  subst hx
  refine (constantFamilyMaps_app_apply K
    (((modelUnit (D ⋙ truncation 2 1)).app oneLabel).app (op (cellIndex 0 0))) _).trans ?_
  refine Eq.trans ?_ (?h : ((((truncationPowerUnit K D).app oneLabel).app (op (cellIndex 0 0))).app
    (op ⦋0⦌) (labelMark (D := (powerTarget K).obj D) (constObj (K := K) x))) = _)
  case h => rfl
  rw [Dualizable.labelMark_eq, Dualizable.labelMark_eq]
  have key : ((truncationPowerUnit K D).app oneLabel).app (op (cellIndex 0 0)) =
      (ihom K).map (((modelUnit (D ⋙ truncation 2 1)).app oneLabel).app (op (cellIndex 0 0))) := rfl
  rw [key]
  refine congrArg _ ?_
  exact constantFamilyMaps_app_labelMark K (D.obj oneLabel) x

/-- **At constant families.** Two boundaries in the power of the fibrant model with marks in the
components of values of constant families have the inputs of a pair of births, when between any two
constant families of objects the morphisms of classes of 2-morphisms have fixed ones and are kept
by cyclic permutation. -/
theorem hasCyclicArrows_constPower (hD : IsSymmetricMonoidalComplete D)
    (h : ∀ x y : (D.obj oneLabel).Obj,
      HasCyclicClassesAt ((powerTarget K).obj D) (constObj (K := K) x) (constObj (K := K) y))
    {Y : CobordismLow.Local.Diagram 2} (G : Y ⟶ model (D ⋙ truncation 2 1))
    {e a b : LabelBicat hM oneLabel}
    (he : ∃ q, SSet.π₀.mk e.mark = SSet.π₀.mk (((constPower (model (D ⋙ truncation 2 1)) K).app
      (CobordismLow.Local.Index.mk 1 (cellIndex 0 0))).app (op ⦋0⦌) q))
    (ha : ∃ d, SSet.π₀.mk a.mark = SSet.π₀.mk (((G ≫ constPower (model (D ⋙ truncation 2 1)) K).app
      (CobordismLow.Local.Index.mk 1 (cellIndex 0 0))).app (op ⦋0⦌) d))
    (F : e ⟶ a) (F' : e ⟶ b) (Q : (a ⟶ b) → (b ⟶ a) → Prop) :
    HasCyclicArrows (hA := hMA) (modelPowerHom_comp_eq_id K (identityArrow_arrowSource D))
      (modelPowerHom_comp_eq_id K (identityArrow_arrowTarget D)) F F' Q := by
  obtain ⟨q, hq⟩ := he
  obtain ⟨d, hd⟩ := ha
  obtain ⟨x, hx⟩ := exists_constObj_mark D K hD q
  obtain ⟨y, hy⟩ := exists_constObj_mark D K hD
    ((G.app (CobordismLow.Local.Index.mk 1 (cellIndex 0 0))).app (op ⦋0⦌) d)
  exact hasCyclicArrows_power D K hD (h x y) (hq.trans hx) (hd.trans hy) F F' Q

end FusionFieldTheory.Extension
