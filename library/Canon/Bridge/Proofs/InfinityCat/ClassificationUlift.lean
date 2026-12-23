/-
Classification maps in a larger universe.
-/
import Canon.Bridge.Proofs.InfinityCat.ClassificationComparison
import Canon.Lemmas.SSet.UliftUniverse
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.UliftMap
import Canon.TangleGeneral.Free.Proofs.Freeness.Ulift.Spaces

/-!
# Classification maps in a larger universe

For a small category `D` and a quasicategory `E`, both in the universe `0`, the map from the
classification diagram to the classifying diagram given by a map out of the nerve of `D` stays a
levelwise weak equivalence after lifting `D` and `E` to a universe `u`: the two diagrams of the
lifts are the lifts of the two diagrams.

## Main definitions and results

* `InfinityCat.nerveAsSmallIso`: the nerve of the lifted category is the lifted nerve.
* `InfinityCat.uliftCoreIhomIso`: the spaces of the classifying diagram commute with lifting.
* `InfinityCat.isWeakEquivalence_classificationMap_asSmall`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

noncomputable section

namespace InfinityCat

variable (D : Type) [SmallCategory D]

/-- The nerve of a category lifted to a larger universe is the lift of its nerve. -/
def nerveAsSmallIso : nerve (AsSmall.{u} D) ≅ SSet.uliftFunctor.{u, 0}.obj (nerve D) :=
  NatIso.ofComponents fun _ ↦ Equiv.toIso
    { toFun x := ULift.up (x ⋙ AsSmall.down)
      invFun x := x.down ⋙ AsSmall.up
      left_inv _ := rfl
      right_inv _ := rfl }

variable {D}

/-- The lift of the standard simplex beside a lifted simplicial set. -/
def simplexTensorUliftIso (n : SimplexCategory) (K : SSet.{0}) :
    SSet.stdSimplex.{u}.obj n ⊗ SSet.uliftFunctor.{u}.obj K ≅
      SSet.uliftFunctor.{u}.obj (SSet.stdSimplex.{0}.obj n ⊗ K) :=
  whiskerRightIso (SSet.Ulift.simplexIso n).symm _ ≪≫ (SSet.Ulift.tensorIso _ _).symm

/-- The comparison of the lifted complex of maps out of a simplex with that of the lift. -/
def uliftIhomHom (n : SimplexCategory) (E : SSet.{0}) :
    SSet.uliftFunctor.{u}.obj ((ihom (SSet.stdSimplex.{0}.obj n)).obj E) ⟶
      (ihom (SSet.stdSimplex.{u}.obj n)).obj (SSet.uliftFunctor.{u}.obj E) :=
  curry ((simplexTensorUliftIso n _).hom ≫
    SSet.uliftFunctor.{u}.map ((ihom.ev (SSet.stdSimplex.{0}.obj n)).app E))

/-- A lifted family of maps out of a simplex, as a map of two variables. -/
theorem uncurry_map_comp_uliftIhomHom {n : SimplexCategory} {K E : SSet.{0}}
    (g : K ⟶ (ihom (SSet.stdSimplex.{0}.obj n)).obj E) :
    uncurry (SSet.uliftFunctor.{u}.map g ≫ uliftIhomHom n E) =
      (simplexTensorUliftIso n K).hom ≫ SSet.uliftFunctor.{u}.map (uncurry g) := by
  rw [uncurry_natural_left, uliftIhomHom, uncurry_curry, MonoidalClosed.uncurry_eq,
    Functor.map_comp]
  rfl

/-- The complex of maps out of a simplex commutes with the lift to a larger universe. -/
instance isIso_uliftIhomHom (n : SimplexCategory) (E : SSet.{0}) :
    IsIso (uliftIhomHom.{u} n E) := by
  refine TangleGeneral.Freeness.isIso_of_bijective_map_comp _ fun K ↦ ⟨fun g g' h ↦ ?_, fun φ ↦ ?_⟩
  · refine uncurry_injective (SSet.Ulift.fullyFaithful.{u}.map_injective
      ((cancel_epi (simplexTensorUliftIso n K).hom).1 ?_))
    rw [← uncurry_map_comp_uliftIhomHom, ← uncurry_map_comp_uliftIhomHom]
    exact congrArg uncurry h
  · refine ⟨curry (SSet.Ulift.fullyFaithful.{u}.preimage
      ((simplexTensorUliftIso n K).inv ≫ uncurry φ)), uncurry_injective ?_⟩
    rw [uncurry_map_comp_uliftIhomHom, uncurry_curry, Functor.FullyFaithful.map_preimage,
      Iso.hom_inv_id_assoc]

/-- An edge is invertible exactly when its lift to a larger universe is. -/
theorem isInvertibleEdge_ulift_iff {X : SSet.{0}} (e : X _⦋1⦌) :
    IsInvertibleEdge (Edge.mk' (X := SSet.uliftFunctor.{u}.obj X) (ULift.up e)) ↔
      IsInvertibleEdge (Edge.mk' e) := by
  constructor
  · rintro ⟨g, l, ⟨σ⟩, ⟨τ⟩⟩
    exact ⟨Edge.mk g.edge.down (congrArg ULift.down g.src_eq :) (congrArg ULift.down g.tgt_eq :),
      Edge.mk l.edge.down (congrArg ULift.down l.src_eq :) (congrArg ULift.down l.tgt_eq :),
      ⟨Edge.CompStruct.mk σ.simplex.down (congrArg ULift.down σ.d₂ :)
        (congrArg ULift.down σ.d₀ :) (congrArg ULift.down σ.d₁ :)⟩,
      ⟨Edge.CompStruct.mk τ.simplex.down (congrArg ULift.down τ.d₂ :)
        (congrArg ULift.down τ.d₀ :) (congrArg ULift.down τ.d₁ :)⟩⟩
  · rintro ⟨g, l, ⟨σ⟩, ⟨τ⟩⟩
    exact ⟨Edge.mk (ULift.up g.edge) (congrArg ULift.up g.src_eq) (congrArg ULift.up g.tgt_eq),
      Edge.mk (ULift.up l.edge) (congrArg ULift.up l.src_eq) (congrArg ULift.up l.tgt_eq),
      ⟨Edge.CompStruct.mk (ULift.up σ.simplex) (congrArg ULift.up σ.d₂) (congrArg ULift.up σ.d₀)
        (congrArg ULift.up σ.d₁)⟩,
      ⟨Edge.CompStruct.mk (ULift.up τ.simplex) (congrArg ULift.up τ.d₂) (congrArg ULift.up τ.d₀)
        (congrArg ULift.up τ.d₁)⟩⟩

/-- The lifted core corresponds to the core of an isomorphic lift. -/
theorem mem_core_iff_of_iso {X : SSet.{0}} {Y : SSet.{u}}
    (e : SSet.uliftFunctor.{u}.obj X ≅ Y) {m : SimplexCategoryᵒᵖ} (x : X.obj m) :
    x ∈ (core X).obj m ↔ e.hom.app m ⟨x⟩ ∈ (core Y).obj m := by
  refine forall_congr' fun r ↦ (isInvertibleEdge_ulift_iff.{u} _).symm.trans ⟨fun h ↦ ?_,
    fun h ↦ ?_⟩
  · exact isInvertibleEdge_of_edge_eq (NatTrans.naturality_apply e.hom r.op ⟨x⟩) (h.map e.hom)
  · refine isInvertibleEdge_of_edge_eq ?_ (h.map e.inv)
    exact (NatTrans.naturality_apply e.inv r.op (e.hom.app m ⟨x⟩)).trans (congrArg
      ((SSet.uliftFunctor.{u}.obj X).map r.op)
      (ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id m) ⟨x⟩))

/-- The spaces of the classifying diagram commute with the lift to a larger universe. -/
def uliftCoreIhomIso (n : SimplexCategory) (E : SSet.{0}) :
    SSet.uliftFunctor.{u}.obj (core ((ihom (SSet.stdSimplex.{0}.obj n)).obj E) : SSet.{0}) ≅
      (core ((ihom (SSet.stdSimplex.{u}.obj n)).obj (SSet.uliftFunctor.{u}.obj E)) : SSet.{u}) :=
  SSet.Ulift.subcomplexIso (asIso (uliftIhomHom n E)) _ _ fun _ x ↦ mem_core_iff_of_iso _ x

variable (W : MorphismProperty D)

instance isMultiplicative_inverseImage_asSmallDown [W.IsMultiplicative] :
    (W.inverseImage (AsSmall.down : AsSmall.{u} D ⥤ D)).IsMultiplicative where
  id_mem X := by
    change W (AsSmall.down.map (𝟙 X))
    rw [CategoryTheory.Functor.map_id]
    exact W.id_mem _
  comp_mem f g hf hg := by
    change W (AsSmall.down.map (f ≫ g))
    rw [CategoryTheory.Functor.map_comp]
    exact W.comp_mem _ _ hf hg

variable [W.IsMultiplicative]

/-- The chains in the lifted category are the lifts of the chains. -/
def chainsAsSmallIso (m : SimplexCategoryᵒᵖ) :
    SSet.uliftFunctor.{u}.obj (W.nerveClassificationDiagram.obj m) ≅
      (W.inverseImage (AsSmall.down : AsSmall.{u} D ⥤ D)).nerveClassificationDiagram.obj m :=
  NatIso.ofComponents fun _ ↦ Equiv.toIso
    { toFun x := x.down ⋙
        { obj := fun c ↦ ⟨c.obj ⋙ AsSmall.up⟩
          map := fun f ↦ ⟨Functor.whiskerRight f.hom AsSmall.up, fun i ↦ f.property i⟩ }
      invFun x := ULift.up (x ⋙
        { obj := fun c ↦ ⟨c.obj ⋙ AsSmall.down⟩
          map := fun f ↦ ⟨Functor.whiskerRight f.hom AsSmall.down, fun i ↦ f.property i⟩ })
      left_inv _ := rfl
      right_inv _ := rfl }

/-- Evaluation of chains commutes with the lift to a larger universe. -/
theorem map_evalChain_comp_nerveAsSmallIso_inv (m : SimplexCategoryᵒᵖ) :
    (simplexTensorUliftIso m.unop _).hom ≫ SSet.uliftFunctor.{u}.map (evalChain W m) ≫
        (nerveAsSmallIso.{u} D).inv =
      SSet.stdSimplex.{u}.obj m.unop ◁ (chainsAsSmallIso.{u} W m).hom ≫
        evalChain (W.inverseImage (AsSmall.down : AsSmall.{u} D ⥤ D)) m := by
  ext l p
  rfl

variable {W} {E : SSet.{0}} [Quasicategory E] {F : nerve D ⟶ E}
  (hF : ∀ ⦃x y : D⦄ (f : x ⟶ y), W f →
    IsInvertibleEdge (Edge.mk' (F.app _ (ComposableArrows.mk₁ f))))

omit [W.IsMultiplicative] [Quasicategory E] in
include hF in
/-- The lifted map inverts the lifted class. -/
theorem isInvertibleEdge_nerveAsSmallIso_map ⦃x y : AsSmall.{u} D⦄ (f : x ⟶ y)
    (hf : W.inverseImage AsSmall.down f) :
    IsInvertibleEdge (Edge.mk' (((nerveAsSmallIso.{u} D).hom ≫
      SSet.uliftFunctor.{u}.map F).app _ (ComposableArrows.mk₁ f))) := by
  refine isInvertibleEdge_of_edge_eq ?_ ((isInvertibleEdge_ulift_iff.{u} _).2 (hF _ hf))
  exact congrArg (fun z ↦ ULift.up (F.app _ z))
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- **Classification maps in a larger universe.**  A map out of the nerve of a small category
whose classification map is a levelwise weak equivalence has this property after lifting to any
universe. -/
theorem isWeakEquivalence_classificationMap_asSmall
    (h : ∀ m, Canon.IsWeakEquivalence ((classificationMap F hF).app m)) (m : SimplexCategoryᵒᵖ) :
    Canon.IsWeakEquivalence ((classificationMap ((nerveAsSmallIso.{u} D).hom ≫
      SSet.uliftFunctor.{u}.map F) (isInvertibleEdge_nerveAsSmallIso_map hF)).app m) := by
  have key : (chainsAsSmallIso.{u} W m).hom ≫ (classificationMap _
        (isInvertibleEdge_nerveAsSmallIso_map.{u} hF)).app m =
      SSet.uliftFunctor.{u}.map ((classificationMap F hF).app m) ≫
        (uliftCoreIhomIso m.unop E).hom := by
    refine (cancel_mono (core _).ι).1 ?_
    show (chainsAsSmallIso.{u} W m).hom ≫ curry (evalChain _ m ≫ _) =
      SSet.uliftFunctor.{u}.map (curry (evalChain W m ≫ F)) ≫ uliftIhomHom m.unop E
    refine uncurry_injective ?_
    rw [uncurry_map_comp_uliftIhomHom, uncurry_natural_left, uncurry_curry, uncurry_curry,
      ← Category.assoc, ← map_evalChain_comp_nerveAsSmallIso_inv, Functor.map_comp]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← (Iso.inv_comp_eq _).2 key.symm]
  exact (Canon.IsWeakEquivalence.of_isIso _).comp
    (((h m).uliftFunctor_map).comp
      (Canon.IsWeakEquivalence.of_isIso (uliftCoreIhomIso.{u} m.unop E).hom))

end InfinityCat

end
