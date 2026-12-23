import Canon.Bridge.Proofs.InfinityCat.SpectrumModules.TensorUnit
import Canon.Bridge.Proofs.InfinityCat.SpectrumModules.UnaryEdges
import Canon.Lemmas.InfinityCat.UnitalLifts.IdempotentOperation

/-!
# When an object of a presentable infinity-category tensors a presentable one invertibly

For presentable `T`, `X`, `W`, an object `s` of `T` and a universal map of two variables
`P : T × X ⟶ W`, the map from the unit of presentable infinity-categories given by `s`, tensored
with `X`, is invertible exactly when `x ↦ P (s, x)` is an equivalence.  So the map of an idempotent
pair `(T, s)` is an idempotent object.

See more: Lurie, *Higher algebra*, Section 4.8.2.

## Main results

* `InfinityCat.PrLTensor.isIso_nullaryUnitHom_whiskerRight_iff`
* `InfinityCat.PrLTensor.isIdempotentObject_nullaryUnitHom`
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open InfinityCat.Operators

noncomputable section

namespace InfinityCat

namespace PrLTensor

variable (hM : IsSymmetricMonoidal proj.{w, u})
variable {T X W : SSet.{u}} [T.Quasicategory] [X.Quasicategory] [W.Quasicategory]
  (hT : IsPresentable.{w} T) (hX : IsPresentable.{w} X) (hW : IsPresentable.{w} W) (s : T _⦋0⦌)

/-- The map from the unit of the object `s` is that of the edge of the morphism of `s`. -/
theorem exists_iso_nullaryColour :
    ∃ (i : nullaryColour (symmetricMonoidal hM) (objectOperation hT s) ≅ familyColour hM (member hT))
      (e : 𝟙_ (Colours (isOperatorCategory_homotopyIndex (symmetricMonoidal hM))) ⟶
        familyColour hM (member hT)),
      nullaryUnitHom (symmetricMonoidal hM) (objectOperation hT s) ≫ i.hom = e ∧
        unitOp (isOperatorCategory_homotopyIndex (symmetricMonoidal hM))
            (familyClass hM emptyFamily.{w, u}) ≫ e.1 = homClass hM (objectHom (member hT) s) := by
  let C := symmetricMonoidal hM
  let c := (nerve.edgeMk (objectHom (member hT) s)).map
    (CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj)
  have he : nullaryEdge C (objectOperation hT s) = c.edge := by
    change SSet.yonedaEquiv ((homVertexEquiv (Δ[1] : SSet.{u + 1}) PrLTensor.{w, u}).symm
      (homVertexEquiv Δ[1] PrLTensor.{w, u} (SSet.yonedaEquiv.symm (objectEdge hT s)))) = _
    rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    rfl
  obtain ⟨i, hi⟩ := exists_iso_of_edge_eq (C := C) (Edge.mk' (nullaryEdge C (objectOperation hT s)))
    c he (obj_nullarySource C (objectOperation hT s)) (nullaryColour C (objectOperation hT s)).2
    (homotopyIndex_obj_familyClass hM emptyFamily.{w, u})
    (homotopyIndex_obj_familyClass hM (PresentableFamily.single (member hT)))
  refine ⟨i, edgeUnitHom C c (homotopyIndex_obj_familyClass hM emptyFamily.{w, u})
    (homotopyIndex_obj_familyClass hM (PresentableFamily.single (member hT))), hi, ?_⟩
  exact (unitOp_unitHom (a := familyColour hM (member hT)) (isOperatorCategory_homotopyIndex C)
    (homotopyIndex_obj_familyClass hM emptyFamily.{w, u}) (edgeClass C c) (𝟙 _)).trans
      (Category.id_comp _)

/-- The functor of pairing with `s` followed by a map of two variables. -/
theorem operation_insertHom_comp_bilinear (P : T ⊗ X ⟶ W)
    (hP : PreservesColimitsInEachVariable.{w} P) :
    let b : pairFamily (member hT) (member hX) ⟶ PresentableFamily.single (member hW) :=
      familyHom ![member hT, member hX] (fun _ : Fin 1 => member hW) (FinPtd.fold.{u} 2)
        (bilinearOperation hT hX P) (preservesColimitsSeparately_bilinearOperation hT hX hP)
    (piSSetLift (X := fun _ : {i : Fin 1 //
        CatFamily.index (insertHom (member hT) (member hX) s ≫ b).1 i = some (0 : Fin 1)} => X)
      fun _ => 𝟙 X) ≫
        CatFamily.operation (insertHom (member hT) (member hX) s ≫ b).1 (0 : Fin 1) =
      lift (SSet.const s) (𝟙 X) ≫ P := by
  intro b
  refine NatTrans.ext (funext fun c => ConcreteCategory.hom_ext _ _ fun x => ?_)
  refine (CatFamily.operation_comp_app (insertHom (member hT) (member hX) s).1 b.1 (0 : Fin 1) c
    (fun _ => x)).trans ?_
  refine (ConcreteCategory.congr_hom (congr_app (CatFamily.operation_homMk _ _ _) c) _).trans ?_
  change P.app c _ = P.app c _
  refine congrArg (P.app c) (Prod.ext ?_ ?_)
  · exact ConcreteCategory.congr_hom (congr_app (CatFamily.operation_homMk
      (X := PresentableFamily.toCatFamily (PresentableFamily.single (member hX)))
      (Y := PresentableFamily.toCatFamily (pairFamily (member hT) (member hX)))
      (fun _ => some (1 : Fin 2)) (insertOperation (member hT) (member hX) s) (0 : Fin 2)) c) (fun _ => x)
  · exact ConcreteCategory.congr_hom (congr_app (CatFamily.operation_homMk
      (X := PresentableFamily.toCatFamily (PresentableFamily.single (member hX)))
      (Y := PresentableFamily.toCatFamily (pairFamily (member hT) (member hX)))
      (fun _ => some (1 : Fin 2)) (insertOperation (member hT) (member hX) s) (1 : Fin 2)) c) (fun _ => x)

include hW in
/-- The map from the unit given by `s`, tensored with `X`, is invertible exactly when
`x ↦ P (s, x)` is an equivalence, for `P` a universal map of two variables. -/
theorem isIso_nullaryUnitHom_whiskerRight_iff (P : T ⊗ X ⟶ W)
    (hP : PreservesColimitsInEachVariable.{w} P)
    (hu : ∀ (E : SSet.{u}) [Quasicategory E],
      (∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) →
        RestrictsToEquivalence P (cocontinuousMaps.{w} W E)
          (separatelyCocontinuousMaps.{w} T X E)) :
    IsIso (nullaryUnitHom (symmetricMonoidal hM) (objectOperation hT s) ▷
        colourOf (C := symmetricMonoidal hM) (underlyingObject hX)) ↔
      IsEquivalence (lift (SSet.const s) (𝟙 X) ≫ P) := by
  obtain ⟨i, e, hi, he⟩ := exists_iso_nullaryColour hM hT s
  have hv : SimplicialCategory.homEquiv' (T ⊗ X) W P ∈
      (biCocontinuousFunctors.{w} T X W).obj (op ⦋0⦌) := fun v => by
    obtain rfl : v = 𝟙 _ := Subsingleton.elim _ _
    simp only [op_id, CategoryTheory.Functor.map_id, Set.mem_ofPred_eq]
    exact (congrArg PreservesColimitsInEachVariable.{w}
      ((homVertexEquiv (T ⊗ X) W).symm_apply_apply P)).mpr hP
  let b : pairFamily (member hT) (member hX) ⟶ PresentableFamily.single (member hW) :=
    familyHom ![member hT, member hX] (fun _ : Fin 1 => member hW) (FinPtd.fold.{u} 2)
      (bilinearOperation hT hX P) (preservesColimitsSeparately_bilinearOperation hT hX hP)
  let f := insertHom (member hT) (member hX) s ≫ b
  have hcl : IsIso (e ▷ familyColour hM (member hX)) ↔ IsIso (homClass hM f) :=
    isIso_whiskerRight_iff_isIso_homClass hM (T := member hT) (X := member hX) (W := member hW)
      s e he b rfl (isCoCartesianEdge_bilinearEdge hT hX hW P hv hu)
  refine ((isIso_whiskerRight_iff_of_iso i hi _).trans hcl).trans
    ((isInvertibleEdge_iff_isIso_homMk _).symm.trans ?_)
  refine Iff.trans ?_ ((isInvertibleEdge_single_iff f rfl).trans
    (iff_of_eq (congrArg IsEquivalence (operation_insertHom_comp_bilinear hT hX hW s P hP))))
  exact (isInvertibleEdge_iff_edge (Edge.mk'
    ((CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj).app (op ⦋1⦌)
      (ComposableArrows.mk₁ f)))).symm

omit [X.Quasicategory] in
/-- If `x ↦ P (s, x)` is an equivalence for a universal map of two variables `P : T × T ⟶ W`, the
map from the unit given by `s` is an idempotent object. -/
theorem isIdempotentObject_nullaryUnitHom (hW : IsPresentable.{w} W) (P : T ⊗ T ⟶ W)
    (hP : PreservesColimitsInEachVariable.{w} P)
    (hu : ∀ (E : SSet.{u}) [Quasicategory E],
      (∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) →
        RestrictsToEquivalence P (cocontinuousMaps.{w} W E)
          (separatelyCocontinuousMaps.{w} T T E))
    (hPs : IsEquivalence (lift (SSet.const s) (𝟙 T) ≫ P)) :
    IsIdempotentObject (nullaryUnitHom (symmetricMonoidal hM) (objectOperation hT s)) := by
  obtain ⟨i, -, -, -⟩ := exists_iso_nullaryColour hM hT s
  have h := (isIso_nullaryUnitHom_whiskerRight_iff hM hT hT hW s P hP hu).2 hPs
  let e := nullaryUnitHom (symmetricMonoidal hM) (objectOperation hT s)
  let I := nullaryColour (symmetricMonoidal hM) (objectOperation hT s)
  let j : I ≅ colourOf (C := symmetricMonoidal hM) (underlyingObject hT) := i
  have hj : IsIso (e ▷ I) := by
    have : e ▷ I = (_ ◁ j.hom) ≫ e ▷ colourOf (C := symmetricMonoidal hM) (underlyingObject hT) ≫
        (I ◁ j.inv) := by
      rw [← Category.assoc, whisker_exchange, Category.assoc, whiskerLeft_hom_inv,
        Category.comp_id]
    rw [this]
    infer_instance
  refine ⟨hj, ?_⟩
  have : I ◁ e = (β_ I (𝟙_ _)).hom ≫ (e ▷ I) ≫ (β_ I I).inv := by
    rw [← BraidedCategory.braiding_naturality_right_assoc, Iso.hom_inv_id, Category.comp_id]
  rw [this]
  infer_instance

end PrLTensor

end InfinityCat
