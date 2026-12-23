/-
The part on a closed set of 1-morphisms in the reading of a presentation.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.Device.Closure
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.Generators
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.LabelReading
import Canon.FusionFieldTheory.Proofs.Adjoints.TargetTransfer
import Canon.FusionFieldTheory.Proofs.Extension.TargetMap

/-!
# Readings in the part on a closed set of 1-morphisms

In the truncations to two directions the inclusion of the part on a closed set of classes of
1-morphisms is full and faithful on 2-morphisms. An object whose identity is in the set and a
bimodule category whose class is in the set are read from the part.

## Main results

* `FusionFieldTheory.Dualizable.full_faithful_targetMap_part`
* `FusionFieldTheory.Dualizable.exists_targetMap_obj_eq_pt`
* `FusionFieldTheory.Dualizable.exists_targetHom_obj_eq_one`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace (truncation)
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink TensorCat

namespace FusionFieldTheory.Dualizable

variable {A D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {F : Set (EdgeClasses A)} {ι : D ⟶ A}
  (hF : IsClosedEdges F)
  (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K) ∧
    ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔ HasEdgesIn F m K z)
  (hD₂ : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1))
  (hA₂ : IsSymmetricMonoidalComplete (A ⋙ truncation 2 1))

include hι in
/-- The inclusion of the part contains the arrows between its points. -/
theorem containsArrows_part (a : SimplexCategoryᵒᵖ) :
    ContainsArrows ((Bridge.cellsMap 1
      ((Functor.whiskerRight ι (truncation 2 1)).app oneLabel)).app a) := by
  intro e hs ht
  refine ((hι _ _).2 e).2 (hasEdgesIn_of_cover e fun v => ?_)
  let w : ⦋0⦌ ⟶ ⦋1⦌ := v 1
  have hw : ∀ r : Fin 2,
      (((((A ⋙ truncation 2 1).obj oneLabel).cells 1).obj a).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ r).op).app (op ⦋0⦌) e ∈
      Set.range ((((Bridge.cellsMap 1
        ((Functor.whiskerRight ι (truncation 2 1)).app oneLabel)).app a).app
        (op ⦋0⦌)).app (op ⦋0⦌)) := fun r => by
    fin_cases r
    · exact hs
    · exact ht
  exact ⟨_, _, ((hι _ _).2 _).1 (hw (w.toOrderHom 0)), exists_edge_factor _ v fun j => match j with
    | ⟨0, _⟩ => ⟨v 0, Category.comp_id (v 0)⟩
    | ⟨1, _⟩ => ⟨𝟙 _, (Category.id_comp _).trans (SimplexCategory.eq_const_of_zero w).symm⟩
    | ⟨2, _⟩ => ⟨v 2, Category.comp_id (v 2)⟩⟩

include hι in
/-- The inclusion of the part is full and faithful on 2-morphisms in two directions. -/
theorem full_faithful_targetMap_part (a b : LabelBicat hD₂ oneLabel) :
    ((Extension.targetMap hD₂ hA₂ (Functor.whiskerRight ι (truncation 2 1)) oneLabel).mapFunctor
        a b).Full ∧
      ((Extension.targetMap hD₂ hA₂ (Functor.whiskerRight ι (truncation 2 1)) oneLabel).mapFunctor
        a b).Faithful :=
  full_faithful_homFunctor (fun _ _ => (hι _ _).1) (containsArrows_part hι) _ _ _ _ a b

/-- The inclusion commutes with the operators, on points. -/
theorem hom_app_map_apply {K K' : (Fin 3 → SimplexCategory)ᵒᵖ} (f : K ⟶ K')
    (x : ((D.obj (1 : ℕ)).obj K) _⦋0⦌) :
    ((ι.app (1 : ℕ)).app K').app (op ⦋0⦌) (((D.obj (1 : ℕ)).map f).app (op ⦋0⦌) x) =
      ((A.obj (1 : ℕ)).map f).app (op ⦋0⦌) (((ι.app (1 : ℕ)).app K).app (op ⦋0⦌) x) :=
  congrArg (fun t => t.app (op ⦋0⦌) x) ((ι.app (1 : ℕ)).naturality f)

variable {k : Type} [Field k] [PerfectField k] (P : TCPresentation k A)

include hF hι in
/-- An object with identity in the set is read from the part. -/
theorem exists_targetMap_obj_eq_pt {C : FinTensorCat.{0, 0, 1} k}
    (hC : idClass (SSet.π₀.mk (P.obj C)) ∈ F) :
    ∃ y, (Extension.targetMap hD₂ hA₂ (Functor.whiskerRight ι (truncation 2 1)) oneLabel).obj y =
      (labelReading P hA₂).pt C := by
  obtain ⟨d, hd⟩ := ((hι (1 : ℕ) (op (zeroIndex 3))).2 (P.obj C)).2 fun g v =>
    hF.mem_of_segalMorphism v (P.obj C) (fun β => by
      rw [show SegalGamma.segalMorphism 1 β = 𝟙 _ from SegalGamma.hom_ext (by decide +revert)]
      obtain rfl : v = toZero edgeIndex ≫ 𝟙 (zeroIndex 3) := hom_zeroIndex_ext _ _
      refine (congrArg (· ∈ F) (edgeClass_toZero (𝟙 _) (𝟙 _) (P.obj C))).mpr ?_
      rw [A.map_id, op_id, (A.obj (1 : ℕ)).map_id]
      exact hC) g
  refine ⟨⟨mapPoint (truncationCells (D.obj (1 : ℕ))).hom (objMark (D.obj (1 : ℕ)) d)⟩,
    congrArg MarkedBicat.mk ?_⟩
  refine Eq.trans ?_ (congrArg (fun x => mapPoint (truncationCells (A.obj (1 : ℕ))).hom
    (objMark (A.obj (1 : ℕ)) x)) hd)
  exact (hom_app_map_apply _ _).trans (congrArg _ (hom_app_map_apply _ _))

include hι in
/-- A 1-morphism between images whose point is in the part is an image. -/
theorem exists_targetHom_obj_eq {a b : LabelBicat hA₂ oneLabel} (e : a ⟶ b)
    (he : mapPoint (pinnedι (((A ⋙ truncation 2 1).obj oneLabel).cells 1)) e.edge ∈
      Set.range (mapPoint (Bridge.cellsMap 1
        ((Functor.whiskerRight ι (truncation 2 1)).app oneLabel))))
    {x y : LabelBicat hD₂ oneLabel}
    (hx : (Extension.targetMap hD₂ hA₂ (Functor.whiskerRight ι (truncation 2 1)) oneLabel).obj x =
      a)
    (hy : (Extension.targetMap hD₂ hA₂ (Functor.whiskerRight ι (truncation 2 1)) oneLabel).obj y =
      b) :
    ∃ f : x ⟶ y,
      (Extension.targetHom (hC := hD₂) (hC' := hA₂) (Functor.whiskerRight ι (truncation 2 1))
        hx hy).obj f = e := by
  subst hx hy
  exact exists_homFunctor_obj_eq _ _ _ _ (fun _ _ => (hι _ _).1) e he

include hF hι in
/-- A bimodule category with class in the set is read from the part. -/
theorem exists_targetHom_obj_eq_one {C E : FinTensorCat.{0, 0, 1} k} (M : FinBimodCat k C E)
    (hM : labelEdge P M ∈ F) {x y : LabelBicat hD₂ oneLabel}
    (hx : (Extension.targetMap hD₂ hA₂ (Functor.whiskerRight ι (truncation 2 1)) oneLabel).obj x =
      (labelReading P hA₂).pt C)
    (hy : (Extension.targetMap hD₂ hA₂ (Functor.whiskerRight ι (truncation 2 1)) oneLabel).obj y =
      (labelReading P hA₂).pt E) :
    ∃ f : x ⟶ y,
      (Extension.targetHom (hC := hD₂) (hC' := hA₂) (Functor.whiskerRight ι (truncation 2 1))
        hx hy).obj f = (labelReading P hA₂).one M := by
  refine exists_targetHom_obj_eq hι hD₂ hA₂ _ ?_ hx hy
  let w : ((A.obj (1 : ℕ)).obj (op edgeIndex)) _⦋0⦌ :=
    mapPoint (pinnedι ((A.obj (1 : ℕ)).cells 1)) (oneArr P M).edge
  obtain ⟨d, hd⟩ := ((hι (1 : ℕ) (op edgeIndex)).2 w).2 (hasEdgesIn_edge hF w fun β => by
    rw [show SegalGamma.segalMorphism 1 β = 𝟙 _ from SegalGamma.hom_ext (by decide +revert),
      edgeClass, A.map_id, op_id, (A.obj (1 : ℕ)).map_id]
    exact (congrArg (· ∈ F) (π₀_pinnedι_oneArr P M)).mpr hM)
  refine ⟨mapPoint (truncationCells (D.obj (1 : ℕ))).hom d, ?_⟩
  refine Eq.trans ((hom_app_map_apply _ _).trans
    (congrArg (mapPoint (truncationCells (A.obj (1 : ℕ))).hom) hd)) ?_
  exact congrArg (fun φ => ((φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) (oneArr P M).edge)
    (pinnedMap_comp_pinnedι (truncationCells (A.obj (1 : ℕ))).hom).symm

end FusionFieldTheory.Dualizable
