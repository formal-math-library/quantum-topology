import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Bridge.Proofs.DerivedGeometry.ModuleSectionsStable
import Canon.Lemmas.CategoryTheory.FiberedCategory.CocartesianComparison
import Canon.Lemmas.InfinityCat.Stable.AdditiveTransport
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.CylinderFamily
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.DiscreteModuleClasses
import Canon.Lemmas.InfinityCat.RelativeNerveArrowsFibre

/-!
# Pushed ordinary modules as additive functors

Over a homotopy from models of a diagram of rings, ordinary modules over one value push to
modules over the algebra at the end.  This is an additive functor to the homotopy category of
the fibre, as it is a transport of the classes over the model, and it agrees with the pushed
indexed modules in the family over the cylinder.

## Main results

* `DerivedGeometry.additive_mapHo_of_isIso`: isomorphisms give additive functors.
* `DerivedGeometry.exists_pushed_additive`: the functor.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat
open Limits (pullback HasBinaryBiproducts)
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo mapHo_comp)

noncomputable section

namespace DerivedGeometry

/-- An isomorphism gives an additive functor of homotopy categories, for any structures with
biproducts. -/
theorem additive_mapHo_of_isIso {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f]
    [Preadditive ((truncation 2).obj X).HomotopyCategory]
    [HasBinaryBiproducts ((truncation 2).obj X).HomotopyCategory]
    [Preadditive ((truncation 2).obj Y).HomotopyCategory] : (mapHo f).Additive := by
  have hid : ∀ {A B : SSet.{u}} (a : A ⟶ B) (b : B ⟶ A), a ≫ b = 𝟙 A →
      mapHo a ⋙ mapHo b = 𝟭 _ := fun a b h => by
    rw [← mapHo_comp, h]
    exact HomotopyCategory.functor_ext (fun _ => rfl) fun _ _ _ =>
      ((Category.id_comp _).trans (Category.comp_id _)).symm
  have : (mapHo f).IsEquivalence := (CategoryTheory.Equivalence.mk (mapHo f) (mapHo (inv f))
    (eqToIso (hid _ _ (IsIso.hom_inv_id f)).symm)
    (eqToIso (hid _ _ (IsIso.inv_hom_id f)))).isEquivalence_functor
  exact Functor.additive_of_preserves_binary_products _

/-- Additivity does not depend on the structure where there are biproducts. -/
theorem additive_of_additive {C D : Type*} [Category C] [Category D] [Preadditive C]
    (T : C ⥤ D) (P : Preadditive D) (h : @Functor.Additive C D _ _ _ P T) [P₀ : Preadditive D]
    [HasBinaryBiproducts D] : T.Additive := by
  have hid : @Functor.Additive D D _ _ P₀ P (𝟭 D) :=
    @Functor.additive_of_preserves_binary_products D D _ _ P₀ P (𝟭 D) _ _
      (by
        rw [Subsingleton.elim (@Preadditive.preadditiveHasZeroMorphisms D _ P)
          (@Preadditive.preadditiveHasZeroMorphisms D _ P₀)]
        infer_instance)
  exact ⟨fun {_ _ f g} => (@Functor.map_add C D _ _ _ P T h _ _ f g).trans
    (@Functor.map_add D D _ _ P₀ P (𝟭 D) hid _ _ (T.map f) (T.map g)).symm⟩

/-- A fibre at an equal vertex has the same inclusion. -/
theorem eqToHom_fibre_ι {X S : SSet.{u}} (q : X ⟶ S) {s t : S _⦋0⦌} (h : s = t) :
    eqToHom (congrArg (fun v => (InfinityCat.fibre q v : SSet.{u})) h) ≫ (InfinityCat.fibre q t).ι =
      (InfinityCat.fibre q s).ι := by
  subst h
  simp

variable {k : Type u} [Field k] [CharZero k] {J : Type (u + 1)} [SmallCategory J]
  {r : J ⥤ CommAlgCat.{u} k} {F : J ⥤ SemifreeAlgebraMaps k}
  (π : F ⋙ inducedFunctor _ ⟶ r ⋙ degreeZeroAlgebras k)
  {H : nerve J ⊗ Δ[1] ⟶ DGAlgebra k}
  (h₀ : ι₀ ≫ H = CoherentNerve.nerveToCoherent (F ⋙ algebraConstantForms k))

omit [CharZero k] in
include h₀ in
/-- At the start of the cylinder are the models. -/
theorem cylinderBase_zero (j : J) :
    (cylinderBase H).app (op ⦋0⦌) (nerveEquiv.symm ((j, ULift.up 0) : J × ULift.{u + 1} (Fin 2))) =
      algebraVertex (F.obj j) := by
  have e : (cylinderBase H).app (op ⦋0⦌)
      (nerveEquiv.symm ((j, ULift.up 0) : J × ULift.{u + 1} (Fin 2))) =
        (ι₀ ≫ H).app (op ⦋0⦌) (nerveEquiv.symm j) :=
    congrArg (H.app _) (Prod.ext (ComposableArrows.ext₀ rfl)
      (SSet.stdSimplex.ext _ _ fun _ => rfl))
  rw [e, h₀]
  exact (CoherentNerve.nerveToCoherent_objVertex (F ⋙ algebraConstantForms k) j).trans
    (CoherentNerve.eq_vertexOf_obj (algebraVertex (F.obj j))).symm

variable {G : nerve (IndexedModule r) ⊗ Δ[1] ⟶ moduleFamily k}
  (hG : G ≫ moduleFamilyProj k =
    lift (nerveMap (IndexedModule.proj r) ▷ Δ[1] ≫ H) (SSet.const (NFin.pt.{u + 1} 1)))
  (hG₀ : ι₀ ≫ G = DGModulePair.sectionMap (IndexedModule.toPair π))
  (hGc : ∀ x : (nerve (IndexedModule r)) _⦋0⦌, IsCoCartesianEdge (moduleFamilyProj k)
    (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ G)))

include h₀ hG₀ hGc in
/-- **The pushed modules over one value form an additive functor**, agreeing with the pushed
indexed modules. -/
theorem exists_pushed_additive (j : J)
    [Preadditive ((truncation 2).obj (InfinityCat.fibre (moduleOneProj k)
      ((cylinderBase H).app (op ⦋0⦌)
      (nerveEquiv.symm (j, ULift.up 1))) : SSet.{u + 1})).HomotopyCategory]
    [HasBinaryBiproducts ((truncation 2).obj (InfinityCat.fibre (moduleOneProj k)
      ((cylinderBase H).app (op ⦋0⦌) (nerveEquiv.symm (j, ULift.up 1))) :
        SSet.{u + 1})).HomotopyCategory] :
    ∃ (T : ModuleCat.{u} (r.obj j) ⥤ ((truncation 2).obj (InfinityCat.fibre (moduleOneProj k)
      ((cylinderBase H).app (op ⦋0⦌) (nerveEquiv.symm (j, ULift.up 1))) :
        SSet.{u + 1})).HomotopyCategory)
      (ν : T ⋙ cylinderFibre H (j, ULift.up 1) ≅
        IndexedModule.ofModuleAt j ⋙ CategoryTheory.Prod.sectL _ (ULift.up 1) ⋙
          cylinderFunctor hG),
      T.Additive ∧ ∀ M, (indexFunctor (cylinderProj H)).IsHomLift (𝟙 (j, ULift.up 1))
        (ν.hom.app M) := by
  let : Algebra ℚ k := DivisionRing.toRatAlgebra
  let b₀ : J × ULift.{u + 1} (Fin 2) := (j, ULift.up 0)
  let b₁ : J × ULift.{u + 1} (Fin 2) := (j, ULift.up 1)
  let R := F.obj j
  have hb : algebraVertex R = (cylinderBase H).app (op ⦋0⦌) (nerveEquiv.symm b₀) :=
    (cylinderBase_zero h₀ j).symm
  have hst := isStableCategory_moduleCategory (k := k)
  have := quasicategory_dgAlgebra k
  have := quasicategory_cylinderFamily H
  -- the fibre at the start
  let ω : moduleCategory R ⟶
      (InfinityCat.fibre (moduleOneProj k) ((cylinderBase H).app (op ⦋0⦌) (nerveEquiv.symm b₀)) :
        SSet.{u + 1}) :=
    (moduleFibreIso (algebraVertex R)).inv ≫
      eqToHom (congrArg (fun v => (InfinityCat.fibre (moduleOneProj k) v : SSet.{u + 1})) hb)
  have hω : ω ≫ (InfinityCat.fibre (moduleOneProj k) _).ι ≫
      (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1)).ι = moduleCategoryIncl R := by
    simp only [ω, Category.assoc]
    rw [reassoc_of% (eqToHom_fibre_ι (moduleOneProj k) hb), Iso.inv_comp_eq]
    exact (fibreFibreIso_hom_ι _ _ _ _).symm
  have hst₀ := isStableCategory_moduleOne hst
    ((cylinderBase H).app (op ⦋0⦌) (nerveEquiv.symm b₀))
  have hst₁ := isStableCategory_moduleOne hst
    ((cylinderBase H).app (op ⦋0⦌) (nerveEquiv.symm b₁))
  have := quasicategory_moduleCategory R
  let : Preadditive (SSet.hoFunctor.obj (moduleCategory R)) := hoPreadditive (hst R)
  let : Preadditive ((truncation 2).obj (moduleCategory R)).HomotopyCategory :=
    hoPreadditive (hst R)
  have : HasBinaryBiproducts (SSet.hoFunctor.obj (moduleCategory R)) :=
    hasBinaryBiproducts_hoFunctor (hst R)
  have : HasBinaryBiproducts ((truncation 2).obj (moduleCategory R)).HomotopyCategory :=
    ‹HasBinaryBiproducts (SSet.hoFunctor.obj (moduleCategory R))›
  let : Preadditive ((truncation 2).obj (InfinityCat.fibre (moduleOneProj k)
      ((cylinderBase H).app (op ⦋0⦌) (nerveEquiv.symm b₀)) : SSet.{u + 1})).HomotopyCategory :=
    hoPreadditive hst₀
  let T₀ := IndexedModule.resolvedClassFunctor π j ⋙ mapHo ω
  have : (IndexedModule.resolvedClassFunctor π j).Additive :=
    IndexedModule.additive_resolvedClassFunctor π
  have hωa : (mapHo ω).Additive := additive_mapHo_of_isIso ω
  have hT₀ : T₀.Additive := ⟨fun {M N f g} =>
    (congrArg (mapHo ω).map
      ((IndexedModule.resolvedClassFunctor π j).map_add (f := f) (g := g))).trans
        (mapHo ω).map_add⟩
  -- the start agrees with the indexed modules
  have hobj : ∀ M, (fibreTo (moduleOneProj k) (cylinderBase H) b₀).app (op ⦋0⦌)
      (ω.app _ (moduleObject R (IndexedModule.resolvedModule π j M))) =
      (toCylinder hG).app (op ⦋0⦌)
        (nerveEquiv.symm ((IndexedModule.ofModuleAt j).obj M, ULift.up 0)) := fun M => by
    refine app_ext_of_isPullback (IsPullback.of_hasPullback _ _) (Subtype.ext ?_) ?_
    · refine (congrArg Subtype.val (fst_fibreTo_app _ _ _ _)).trans ?_
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app hω (op ⦋0⦌)) _).trans ?_
      refine Eq.trans ?_ (ConcreteCategory.congr_hom
        (NatTrans.congr_app (toCylinder_fst hG) (op ⦋0⦌)) _).symm
      refine Eq.trans ?_ (congrArg (G.app (op ⦋0⦌)) (Prod.ext (ComposableArrows.ext₀ rfl)
        (SSet.stdSimplex.ext _ _ fun _ => rfl)) :
          (ι₀ ≫ G).app (op ⦋0⦌) (nerveEquiv.symm ((IndexedModule.ofModuleAt j).obj M)) = _)
      refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hG₀ (op ⦋0⦌))
        (nerveEquiv.symm ((IndexedModule.ofModuleAt j).obj M))).symm
      exact ((CoherentNerve.nerveToCoherent_objVertex
        (IndexedModule.toPair π ⋙ DGModulePair.model k)
          ((IndexedModule.ofModuleAt j).obj M)).trans (CoherentNerve.eq_vertexOf_obj
          ((moduleCategoryIncl R).app (op ⦋0⦌)
            (moduleObject R (IndexedModule.resolvedModule π j M)))).symm).symm
    · exact (snd_fibreTo_app _ _ _ _).trans ((ConcreteCategory.congr_hom
        (NatTrans.congr_app (toCylinder_proj hG) (op ⦋0⦌))
          (nerveEquiv.symm (((IndexedModule.ofModuleAt j).obj M, ULift.up 0) :
            IndexedModule r × ULift.{u + 1} (Fin 2)))).trans
          (ComposableArrows.ext₀ rfl)).symm
  let ν₀ : T₀ ⋙ cylinderFibre H b₀ ≅
      IndexedModule.ofModuleAt j ⋙ CategoryTheory.Prod.sectL _ (ULift.up 0) ⋙ cylinderFunctor hG :=
    eqToIso (CategoryTheory.Functor.ext (fun M => congrArg HomotopyCategory.mk (hobj M))
      fun M N f => by
        change (mapHo (fibreTo (moduleOneProj k) (cylinderBase H) b₀)).map ((mapHo ω).map
          (hoClass (DGModule.homClass (DGModule.homCycleOfHom (IndexedModule.resolvedHom π f))))) =
            _
        rw [hoClass_homClass]
        refine (congrArg (mapHo (fibreTo (moduleOneProj k) (cylinderBase H) b₀)).map
          (Truncated.mapHomotopyCategory_homMk _ _)).trans ?_
        refine (Truncated.mapHomotopyCategory_homMk _ _).trans ?_
        refine homMk_congr _ ((nerve.edgeMk ((CategoryTheory.Prod.sectL _
          (ULift.up.{u + 1} (0 : Fin 2))).map ((IndexedModule.ofModuleAt j).map f))).map
            (toCylinder hG)) (hobj M) (hobj N).symm ?_
        refine app_ext_of_isPullback (IsPullback.of_hasPullback _ _) (Subtype.ext ?_) ?_
        · refine (congrArg Subtype.val (ConcreteCategory.congr_hom
            (NatTrans.congr_app (fibreTo_fst (moduleOneProj k) (cylinderBase H) b₀)
              (op ⦋1⦌)) _)).trans ?_
          refine (ConcreteCategory.congr_hom (NatTrans.congr_app hω (op ⦋1⦌)) _).trans ?_
          refine Eq.trans ?_ (ConcreteCategory.congr_hom
            (NatTrans.congr_app (toCylinder_fst hG) (op ⦋1⦌)) _).symm
          have he : (ι₀ (X := nerve (IndexedModule r))).app (op ⦋1⦌)
              (ComposableArrows.mk₁ ((IndexedModule.ofModuleAt j).map f)) =
              (nerveCylinderIso (IndexedModule r)).hom.app (op ⦋1⦌) (nerve.edgeMk
                ((CategoryTheory.Prod.sectL (IndexedModule r) (ULift.up.{u + 1} (0 : Fin 2))).map
                  ((IndexedModule.ofModuleAt j).map f))).edge :=
            Prod.ext (ComposableArrows.ext₁ rfl rfl
              ((Category.id_comp _).trans (Category.comp_id _)).symm)
              (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
          refine Eq.trans ?_ (congrArg (G.app (op ⦋1⦌)) he :
            (ι₀ ≫ G).app (op ⦋1⦌) (ComposableArrows.mk₁ ((IndexedModule.ofModuleAt j).map f)) = _)
          refine Eq.trans ?_ ((ConcreteCategory.congr_hom (NatTrans.congr_app hG₀ (op ⦋1⦌))
            (ComposableArrows.mk₁ ((IndexedModule.ofModuleAt j).map f))).trans
              (DGModulePair.sectionMap_app_one _ _)).symm
          refine (SemifreePair.edge_ofHom (R := R) (IndexedModule.resolvedHom π f)).symm.trans ?_
          rw [← IndexedModule.resolvedMap_ofModuleAt π f]
          exact congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌))
            (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
        · refine (ConcreteCategory.congr_hom
            (NatTrans.congr_app (fibreTo_snd (moduleOneProj k) (cylinderBase H) b₀)
              (op ⦋1⦌)) _).trans ?_
          refine (const_app_one_eq_mk₁_id b₀ _).trans ((ConcreteCategory.congr_hom
            (NatTrans.congr_app (toCylinder_proj hG) (op ⦋1⦌)) _).trans ?_).symm
          exact ComposableArrows.ext₁ rfl rfl
            ((Category.id_comp _).trans (Category.comp_id _)).symm)
  -- the transport along the interval
  let l : b₀ ⟶ b₁ := cylinderArrow J j
  obtain ⟨F₂, hF₂, hcol, -⟩ := exists_isAssociatedFunctor_moduleOne_field
    exists_isPresentable_moduleCategory ((nerve.edgeMk l).map (cylinderBase H))
  have := (isCoCartesianFibration_moduleOneProj (k := k)).1
  obtain ⟨τ, hτ, hτn⟩ := exists_transportArrows (q := moduleOneProj k) (j := cylinderBase H) l hF₂
  obtain ⟨_, hp₀⟩ := isPresentable_moduleOne exists_isPresentable_moduleCategory
    ((cylinderBase H).app (op ⦋0⦌) (nerveEquiv.symm b₀))
  have hF₂a : @Functor.Additive _ _ _ _ _ (hoPreadditive hst₁) (mapHo F₂) :=
    additive_mapHo_of_preservesDiscrete.{u} hst₀ hst₁ hp₀.1 fun S hS =>
      hcol (DiscreteDiagram.sset S) fun _ => hS
  let P₀ := (Functor.const (ModuleCat.{u} (r.obj j))).obj b₀
  let P₁ := (Functor.const (ModuleCat.{u} (r.obj j))).obj b₁
  let θ : P₀ ⟶ P₁ := (Functor.const (ModuleCat.{u} (r.obj j))).map l
  obtain ⟨ν, -, hν⟩ := Functor.exists_natIso_of_isStronglyCocartesian
    (indexFunctor (cylinderProj H)) θ ν₀
    (A' := (T₀ ⋙ mapHo F₂) ⋙ cylinderFibre H b₁)
    (B' := IndexedModule.ofModuleAt j ⋙ CategoryTheory.Prod.sectL _ (ULift.up 1) ⋙
      cylinderFunctor hG)
    (fun M => by
      rw [eqToIso.hom, eqToHom_app]
      have := (isFibreModel_cylinderFibre (H := H) b₀).isHomLift (𝟙 (T₀.obj M))
      exact IsHomLift.eqToHom_domain_lift_id _
        (IsHomLift.domain_eq (indexFunctor (cylinderProj H)) (𝟙 b₀)
          ((cylinderFibre H b₀).map (𝟙 (T₀.obj M)))))
    { app := fun M => τ (T₀.obj M), naturality := fun _ _ f => hτn (T₀.map f) }
    (Functor.whiskerLeft (IndexedModule.ofModuleAt j)
      (Functor.whiskerRight (cylinderTrans (IndexedModule r)) (cylinderFunctor hG)))
    (fun M => hτ _)
    (fun M => isStronglyCocartesian_cylinderArrow hG ((IndexedModule.ofModuleAt j).obj M) (hGc _))
    (fun f => (isFibreModel_cylinderFibre (H := H) b₁).isHomLift ((T₀ ⋙ mapHo F₂).map f))
    (fun f => by
      have h := isHomLift_cylinderFunctor_map hG ((CategoryTheory.Prod.sectL _
        (ULift.up.{u + 1} (1 : Fin 2))).map ((IndexedModule.ofModuleAt j).map f))
      exact h)
  refine ⟨T₀ ⋙ mapHo F₂, ν, ?_, hν⟩
  exact additive_of_additive (T₀ ⋙ mapHo F₂) (hoPreadditive hst₁)
    (@Functor.instAdditiveComp _ _ _ _ _ (_) T₀ hT₀ _ _ (hoPreadditive hst₁) (mapHo F₂) hF₂a)

end DerivedGeometry
