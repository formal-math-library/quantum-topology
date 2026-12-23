/-
The loop of the site at the marked point, in the model by the action.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedDotLifts
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedSiteModel
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.PunctureAttachments

/-!
# The loop at the marked point in the model

An isomorphism of a loop of morphisms that reads as a cell acts on the values through given
products as that cell; so the anticlockwise loop at the marked point acts on the model of the
marked plane by the inverse of the braiding of the module category.

* `FactorizationHomology.Bridge.cellApp_castIn_loop`: a loop cell on given products.
* `point_loop_eq`: the loop at the marked point.
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite InfinityCat InfinityCat.OperadicNerve
  PrTensor PrTensor.PrOp.Fam
open scoped MonoidalRightAction

noncomputable section

namespace FactorizationHomology.Bridge

open MarkedPointSurface DiskFunctor DiskFunctor.Elements

section Cells

variable {k : Type w} [CommRing k] {X X₀ Y Y₀ : PrOp.Fam.{w} k} {C : Type*} [Category C]

/-- A loop of an edge read over an identity as a cell, on given products. -/
theorem cellApp_castIn_loop {f : X ⟶ Y} {i : Y ⟶ Y} (hi : i = 𝟙 Y) {p : f ⟶ f}
    {p' : f ⟶ f ≫ i} (hfi : f = f ≫ i) (hp : p' = p ≫ eqToHom hfi) {f₀ : X₀ ⟶ Y₀} {p₀ : f₀ ⟶ f₀}
    (hT : (⟨X, Y, Y, f, i, f, p'⟩ : Tri k) =
      ⟨X₀, Y₀, Y₀, f₀, 𝟙 Y₀, f₀, p₀ ≫ eqToHom (Category.comp_id f₀).symm⟩)
    (hX : X = X₀) (hY : Y = Y₀) (hf : (⟨X, Y, f⟩ : Arr k) = ⟨X₀, Y₀, f₀⟩) {G : C ⥤ X₀.total}
    {H : C ⥤ Y₀.total} (hG : G ⋙ Hom.functor f₀ = H) (c : C) (ζ : H.obj c ⟶ H.obj c)
    (hζ : cellApp p₀ (G.obj c) ≫ eqToHom (Functor.congr_obj hG c) =
      eqToHom (Functor.congr_obj hG c) ≫ ζ) :
    cellApp p ((totalCast hX.symm).obj (G.obj c)) ≫ (castIn hf hX hY hG).hom.app c =
      (castIn hf hX hY hG).hom.app c ≫ (totalCast hY.symm).map ζ := by
  subst hX hY hG
  obtain rfl : f = f₀ := by simpa using hf
  obtain ⟨-, hc⟩ : i = 𝟙 Y ∧ HEq p' (p₀ ≫ eqToHom (Category.comp_id f).symm) := by simpa using hT
  subst hi
  obtain rfl : p = p₀ := (cancel_mono (eqToHom hfi)).1 (hp.symm.trans (eq_of_heq hc))
  change cellApp p (G.obj c) ≫ 𝟙 _ ≫ 𝟙 _ = (𝟙 _ ≫ 𝟙 _) ≫ ζ
  simpa using hζ

end Cells

variable {k : Type w} [Field k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k}
  {A M : CategoryTheory.Pr.{w, w, w + 1} k} [MonoidalCategory A.carrier]
  [BraidedCategory A.carrier] [MonoidalRightAction A.carrier M.carrier]
  {E : TensorCat.BraidedModuleCategory A.carrier M.carrier}
  (hM : IsMarkedPointModuleOf ((Disk2MkdOp.{w + 1}).ι ≫ 𝔾) A M E)

/-- The monodromy, on given products. -/
theorem singleIn_map_monodromy
    (hact : IsCocontinuousMultilinear k
      (uncurry₂ (MonoidalRightAction.curriedAction A.carrier M.carrier).flip))
    (m : M.carrier) (a : A.carrier)
    (u : (Hom.functor (actionHom A M hact)).obj ((pairFunctor M A).obj (m, a)) =
      (singleIn M).obj (m ⊙ᵣ a)) :
    cellApp (monodromyCell A M hact E) ((pairFunctor M A).obj (m, a)) ≫ eqToHom u =
      eqToHom u ≫ (singleIn M).map (E.aut m a).hom := by
  funext i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  change (E.aut m a).hom ≫ (eqToHom u) 0 = (eqToHom u) 0 ≫ (E.aut m a).hom
  rw [eqToHom_member]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The loop round the marked point, read over an identity. -/
theorem readCell_centreLoopHom
    (hfi : readHom (markedData 𝔾) (X := markedPlaneDisk) (Y := markedPlaneObj) dotHom.{w + 1} =
      readHom (markedData 𝔾) (X := markedPlaneDisk) (Y := markedPlaneObj) dotHom.{w + 1} ≫
        readHom (markedData 𝔾) (X := markedPlaneObj) (Y := markedPlaneObj) (𝟙 _)) :
    readCell (markedData 𝔾) (X := markedPlaneDisk) (Y := markedPlaneObj) (Z := markedPlaneObj)
        dotHom.{w + 1} (𝟙 _) (centreLoopHom.cast rfl (Category.comp_id _)) =
      readPath (markedData 𝔾) (X := markedPlaneDisk) (Y := markedPlaneObj) centreLoopHom ≫
        eqToHom hfi :=
  (readCell_eq (markedData 𝔾) (X := markedPlaneDisk) (Y := markedPlaneObj) (Z := markedPlaneObj)
    (Category.comp_id dotHom.{w + 1}) _ centreLoopHom (Path.Homotopic.refl _)).trans
    (congrArg (_ ≫ ·) (readCell_id_right (markedData 𝔾) (X := markedPlaneDisk)
      (Y := markedPlaneObj) dotHom _ (fun _ => (Category.comp_id _).symm) hfi))

/-- Round the marked point, attaching is attaching then the braiding. -/
theorem point_centreLoop (m : M.carrier) (a : A.carrier) :
    cellApp (readPath (markedData 𝔾) (X := markedPlaneDisk) (Y := markedPlaneObj) centreLoopHom)
        ((totalCast (readObj_markedPlaneDisk hM).symm).obj ((pairFunctor M A).obj (m, a))) ≫
      (pointAttachIso hM).hom.app (m, a) =
    (pointAttachIso hM).hom.app (m, a) ≫
      (totalCast (readObj_markedPlane hM).symm).map ((singleIn M).map (E.aut m a).hom) :=
  cellApp_castIn_loop (readHom_id _)
    (readHom_comp_id (markedData 𝔾) (X := markedPlaneDisk) (Y := markedPlaneObj) dotHom).symm
    (readCell_centreLoopHom _) (tri_markedLoop hM centreLoopHom forgetFam_centreLoopHom)
    (readObj_markedPlaneDisk hM) (readObj_markedPlane hM) (arr_dotHom hM)
    (G := pairFunctor M A) (H := actPair A.carrier M.carrier ⋙ singleIn M) rfl (m, a)
    ((singleIn M).map (E.aut m a).hom) (singleIn_map_monodromy hM.act m a _)

omit [MonoidalCategory A.carrier] [BraidedCategory A.carrier]
  [MonoidalRightAction A.carrier M.carrier] in
/-- The anticlockwise loop backwards reads as the loop round the marked point. -/
theorem readPath_dotLoopPath_symm :
    readPath (markedData 𝔾) (X := markedPlaneDisk) (Y := markedPlaneObj) dotLoopPath.{w}.symm =
      readPath (markedData 𝔾) (X := markedPlaneDisk) (Y := markedPlaneObj) centreLoopHom := by
  refine readPath_congr _ ?_
  have h := dotLoopPath_homotopic.{w}.symm₂
  rwa [Path.symm_symm] at h

/-- A comparison taken out after a loop. -/
theorem loop_comp_inv {D : Type*} [Category D] {x y z : D} {c : x ⟶ x} {l : x ⟶ y} {ζ : y ⟶ z}
    {l' : x ⟶ z} {ζ' : z ⟶ y} (h : c ≫ l' = l ≫ ζ) (hζ : ζ ≫ ζ' = 𝟙 y) :
    (c ≫ l') ≫ ζ' = l := by
  rw [h, Category.assoc, hζ, Category.comp_id]

/-- Along the loop at the marked point, attaching is attaching up to the inverse braiding. -/
theorem point_loop_eq (m : M.carrier) (a : A.carrier) :
    Elements.move (pointAttachMor hM m a) dotLoopPath ≫
        Elements.lift ((pointIn hM).map (E.aut m a).inv) = pointAttachMor hM m a := by
  refine (comp_lift _ _).trans (congrArg (Hom.mk _) ?_)
  have key := point_centreLoop hM m a
  rw [← readPath_dotLoopPath_symm] at key
  exact loop_comp_inv key ((pointIn hM).mapIso (E.aut m a)).hom_inv_id

end FactorizationHomology.Bridge

end
