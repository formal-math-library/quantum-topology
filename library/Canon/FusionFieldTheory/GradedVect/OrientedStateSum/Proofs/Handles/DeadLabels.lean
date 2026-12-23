/-
The discs of an oriented theory are not dead in the labels of a circle.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.DiscSplit
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.LabelPairs

/-!
# Discs are not dead

Call a morphism of labels of a circle dead in any sense that passes to composites and to the folds
of pairs from one circle twice with a dead first part and an invertible second one.  The death of
an oriented theory beside the identity of its circle folds to a split epimorphism, and the birth to
a split monomorphism.  The death is from the circle, and so is the death followed by the birth.
So if either is dead, so is the identity of the circle.

## Main results

* `FusionFieldTheory.Handles.dead_id_of_death`: **a dead death.**
* `FusionFieldTheory.Handles.dead_id_of_birth`: **a dead birth.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open Canon.Bordism CobordismLow.DimensionTwo.DualPart CobordismGeneral.Values
open CobordismLow.Opens (fieldBord)
open FusionFieldTheory.Extension (Signs squareMember)
open FusionFieldTheory.RotationSphere (discIndex)
open Canon (mapSpace)
open HigherCat.Bridge (levelPoint)
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.Handles

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)}
  (hC : IsSymmetricMonoidalComplete C) (hd : HasDuals C)
  (W : (coherentNat (fieldBord (structureClassType 2 (Signs 2))) (Functor.uncurry.obj C)) _⦋0⦌)
  (e : (C.obj (0 : ℕ)).Obj)
  {x y : (homSpace (n := 0 + 1) (C.obj (1 : ℕ)) (gammaBase C e (1 : ℕ))
    (gammaBase C e (1 : ℕ))).Obj}
  (f : (homSpace (n := 0) (homSpace (n := 0 + 1) (C.obj (1 : ℕ)) (gammaBase C e (1 : ℕ))
    (gammaBase C e (1 : ℕ))) x y).Obj)
  {Dead : ∀ {u v : labelCat (n := 0) e 1}, (u ⟶ v) → Prop}
  (hcomp : ∀ {u v w : labelCat (n := 0) e 1} (g : u ⟶ v) (g' : v ⟶ w),
    Dead g ∨ Dead g' → Dead (g ≫ g'))
  (hfold : ∀ {z z' : labelCat (n := 0) e 2} (P : z ⟶ z'),
    Nonempty ((hoCat.map (labelHubMap (j := 0 + 1) e (SegalGamma.segalMorphism 2 0))).obj z ≅
      (hoCat.map (labelHubMap (j := 0 + 1) e (SegalGamma.segalMorphism 2 1))).obj z) →
    IsIso ((hoCat.map (labelHubMap (j := 0 + 1) e (SegalGamma.segalMorphism 2 1))).map P) →
    Dead ((hoCat.map (labelHubMap (j := 0 + 1) e (SegalGamma.segalMorphism 2 0))).map P) →
      Dead ((hoCat.map (labelHubMap (j := 0 + 1) e SegalGamma.fold)).map P))

include hcomp in
/-- Being dead passes along isomorphisms of arrows. -/
theorem dead_of_arrowIso {u v u' v' : labelCat (n := 0) e 1} {g : u ⟶ v} {g' : u' ⟶ v'}
    (i : Arrow.mk g ≅ Arrow.mk g') (h : Dead g) : Dead g' := by
  have w : g ≫ i.hom.right = i.hom.left ≫ g' := i.hom.w.symm
  have e₁ : g' = i.inv.left ≫ g ≫ i.hom.right := by
    rw [w, ← Category.assoc, ← Arrow.comp_left, i.inv_hom_id]
    exact (Category.id_comp g').symm
  rw [e₁]
  exact hcomp _ _ (Or.inr (hcomp _ _ (Or.inl h)))

include hcomp in
/-- A dead identity passes along isomorphisms of objects. -/
theorem dead_id_of_iso {u v : labelCat (n := 0) e 1} (i : u ≅ v) (h : Dead (𝟙 u)) :
    Dead (𝟙 v) :=
  dead_of_arrowIso e hcomp (Arrow.isoMk i i (by simp)) h

include hC hd hcomp hfold in
/-- **A dead death**: then the identity of its circle is dead, given a birth at that circle. -/
theorem dead_id_of_death
    (i : hoCat.mk y ≅ hoCat.mk ((C.obj (1 : ℕ)).idHom (gammaBase C e (1 : ℕ))))
    (h : SSet.π₀.mk (loopSquare e f) = SSet.π₀.mk (discValue W reversedDisc))
    {x' : (homSpace (n := 0 + 1) (C.obj (1 : ℕ)) (gammaBase C e (1 : ℕ))
      (gammaBase C e (1 : ℕ))).Obj}
    (f' : (homSpace (n := 0) (homSpace (n := 0 + 1) (C.obj (1 : ℕ)) (gammaBase C e (1 : ℕ))
      (gammaBase C e (1 : ℕ))) x' x).Obj)
    (i' : hoCat.mk ((C.obj (1 : ℕ)).idHom (gammaBase C e (1 : ℕ))) ≅ hoCat.mk x')
    (h' : SSet.π₀.mk (loopSquare e f') = SSet.π₀.mk (discValue W orientedDisc))
    (hdead : Dead (hoCat.homMk f :)) : Dead (𝟙 (hoCat.mk x : labelCat (n := 0) e 1)) := by
  obtain ⟨z, z', P, S, ⟨a⟩, -, ⟨β⟩, hP, -, hepi, -, ⟨j⟩⟩ :=
    exists_foldPair (n := 0) hC.1 e hC.2 (c := hoCat.mk x) ((hoCat.homMk f :) ≫ i.hom)
      (i'.hom ≫ (hoCat.homMk f' :)) (isSplitEpi_labelLoop_of_reversedDisc hC hd W e f i h)
      (isSplitMono_labelLoop_of_orientedDisc hC hd W e f' i' h')
  beta_reduce at a hP β
  have hF := hfold P ⟨Arrow.leftFunc.mapIso a ≪≫ β.symm⟩ hP (dead_of_arrowIso e hcomp a.symm (hcomp _ i.hom (Or.inl hdead)))
  obtain ⟨⟨r, hr⟩⟩ := hepi.exists_splitEpi
  exact dead_id_of_iso e hcomp j (hr ▸ hcomp r _ (Or.inr hF))

include hC hd hcomp hfold in
/-- **A dead birth**: then the identity of its circle is dead, given a death at that circle. -/
theorem dead_id_of_birth
    (i : hoCat.mk y ≅ hoCat.mk ((C.obj (1 : ℕ)).idHom (gammaBase C e (1 : ℕ))))
    (h : SSet.π₀.mk (loopSquare e f) = SSet.π₀.mk (discValue W reversedDisc))
    {x' : (homSpace (n := 0 + 1) (C.obj (1 : ℕ)) (gammaBase C e (1 : ℕ))
      (gammaBase C e (1 : ℕ))).Obj}
    (f' : (homSpace (n := 0) (homSpace (n := 0 + 1) (C.obj (1 : ℕ)) (gammaBase C e (1 : ℕ))
      (gammaBase C e (1 : ℕ))) x' x).Obj)
    (i' : hoCat.mk ((C.obj (1 : ℕ)).idHom (gammaBase C e (1 : ℕ))) ≅ hoCat.mk x')
    (h' : SSet.π₀.mk (loopSquare e f') = SSet.π₀.mk (discValue W orientedDisc))
    (hdead : Dead (hoCat.homMk f' :)) : Dead (𝟙 (hoCat.mk x : labelCat (n := 0) e 1)) := by
  obtain ⟨z, z', P, S, ⟨b⟩, ⟨a⟩, ⟨β⟩, hP, hS, ⟨⟨r, hr⟩⟩, ⟨⟨r', hr'⟩⟩, ⟨j⟩⟩ :=
    exists_foldPair (n := 0) hC.1 e hC.2 (c := hoCat.mk x) ((hoCat.homMk f :) ≫ i.hom)
      (i'.hom ≫ (hoCat.homMk f' :)) (isSplitEpi_labelLoop_of_reversedDisc hC hd W e f i h)
      (isSplitMono_labelLoop_of_orientedDisc hC hd W e f' i' h')
  beta_reduce at a b β hP hS
  have hF := hfold (P ≫ S) ⟨Arrow.leftFunc.mapIso b ≪≫ β.symm⟩
    (by rw [Functor.map_comp]; exact IsIso.comp_isIso' hP hS) (by
      rw [Functor.map_comp]
      exact hcomp _ _ (Or.inr (dead_of_arrowIso e hcomp a.symm (hcomp i'.hom _ (Or.inr hdead)))))
  rw [Functor.map_comp] at hF
  refine dead_id_of_iso e hcomp j (hr' ▸ hcomp _ r' (Or.inl ?_))
  rw [← Category.id_comp ((hoCat.map (labelHubMap (j := 0 + 1) e SegalGamma.fold)).map S), ← hr,
    Category.assoc]
  exact hcomp r _ (Or.inr hF)

end FusionFieldTheory.Handles
