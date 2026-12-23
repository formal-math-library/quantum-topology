import Canon.Lemmas.DerivedGeometry.DGModule.ModulePairs
import Canon.Lemmas.DerivedGeometry.DGModule.PairEdges
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingKan
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyFibration
import Canon.Lemmas.DerivedGeometry.DG.TupleConstantForms
import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.InfinityCat.CoCartesianFamiliesFibration
import Canon.Lemmas.InfinityCat.CoCartesianInvertible
import Canon.Lemmas.InfinityCat.LocalizationDescent
import Canon.Lemmas.InfinityCat.NerveAssociated
import Canon.Lemmas.InfinityCat.RelativeNerveTransformation
import Canon.Lemmas.DerivedGeometry.DGModule.Proofs.StrictModelsTransformation
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.SectionClasses
import Canon.Lemmas.IntegralTransform.TotalisationConservative

/-!
# Sections of the family of modules from functors to pairs

A functor of two variables to semifree algebras with modules, whose algebras only depend on the
first variable and which sends maps in that variable to coCartesian edges, gives a map from the
nerve of the second variable to the coCartesian sections over the first.

## Main results

* `DerivedGeometry.DGModulePair.exists_sections`;
* `DerivedGeometry.DGModulePair.isInvertibleEdge_sections`;
* `DerivedGeometry.DGModulePair.nonempty_iso_nerveToHo`: a transformation with invertible
  components gives a natural isomorphism in the homotopy category of sections.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace DerivedGeometry.DGModulePair

variable {k : Type u} [CommRing k] {C E : Type (u + 1)} [Category.{u} C] [Category.{u} E]
  (P : C × E ⥤ DGModulePair k)

/-- The family of modules of a functor of two variables to pairs. -/
abbrev pairFamily : nerve C ⊗ nerve E ⟶ moduleFamily k :=
  (nerveProdIso C E).inv ≫ nerveMap (P ⋙ model k) ≫ CoherentNerve.ofNerve (moduleTuples k).Obj

/-- The algebras of a functor to semifree algebras. -/
abbrev algebrasMap (α : C ⥤ SemifreeAlgebraMaps k) : nerve C ⟶ DGAlgebra k :=
  nerveMap (α ⋙ algebraConstantForms k) ≫ CoherentNerve.ofNerve (semifreeAlgebras k).Obj

/-- The family on a pair of maps. -/
theorem pairFamily_app_one {c c' : C} (g : c ⟶ c') {e e' : E} (m : e ⟶ e') :
    (pairFamily P).app (op ⦋1⦌) (ComposableArrows.mk₁ g, ComposableArrows.mk₁ m) =
      SemifreePair.edge ((resolution k).map (P.map (Prod.mkHom g m))) :=
  congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌))
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- The family lies over the algebras and has one position. -/
theorem pairFamily_proj (α : C ⥤ SemifreeAlgebraMaps k)
    (hP : P ⋙ toAlgebra k = CategoryTheory.Prod.fst C E ⋙ α) :
    pairFamily P ≫ moduleFamilyProj k =
      fst _ _ ≫ lift (𝟙 (nerve C)) (SSet.const (NFin.pt.{u + 1} 1)) ≫
        algebrasMap α ▷ NFin.{u + 1} := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp only [moduleFamilyProj, Category.assoc, lift_fst, lift_whiskerRight, Category.id_comp]
    refine (congrArg (fun f => (nerveProdIso C E).inv ≫ nerveMap P ≫ f)
      (model_toAlgebra (k := k))).trans ?_
    exact congrArg (fun F => (nerveProdIso C E).inv ≫
      nerveMap (F ⋙ algebraConstantForms k) ≫ CoherentNerve.ofNerve (semifreeAlgebras k).Obj) hP
  · simp only [moduleFamilyProj, Category.assoc, lift_snd, lift_whiskerRight, SSet.comp_const]
    ext d x
    refine (CoherentNerve.toNerveApp_ofOrderFunctor (isConstantOnEdges_moduleTuplesToFinPtd k)
      d.unop.len _).trans ?_
    refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j f => heq_of_eq ?_
    exact tupleExtension_indexHom _ _

/-- **A functor of two variables to pairs gives coCartesian sections.** -/
theorem exists_sections [Algebra ℚ k] (α : C ⥤ SemifreeAlgebraMaps k)
    (hP : P ⋙ toAlgebra k = CategoryTheory.Prod.fst C E ⋙ α)
    (hc : ∀ (e : E) {c c' : C} (g : c ⟶ c'), IsCoCartesianEdge (moduleFamilyProj k)
      (SemifreePair.edge ((resolution k).map (P.map (Prod.mkHom g (𝟙 e)))))) :
    ∃ h : nerve E ⟶ (sectionsAt (moduleFamilyProj k) (algebrasMap α ▷ NFin.{u + 1})
        (NFin.pt.{u + 1} 1) : SSet.{u + 1}),
      nerve C ◁ h ≫ sectionsAt.family (moduleFamilyProj k) (algebrasMap α ▷ NFin.{u + 1})
        (NFin.pt.{u + 1} 1) = pairFamily P := by
  refine sectionsAt.exists_lift (pairFamily P) (pairFamily_proj P α hP) fun y e => ?_
  obtain ⟨c, c', g, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain ⟨e, rfl⟩ := nerveEquiv.symm.surjective y
  let g₁ : (nerve C) _⦋1⦌ := ComposableArrows.mk₁ g
  refine Eq.mpr (congrArg (IsCoCartesianEdge (moduleFamilyProj k)) ?_) (hc e g)
  refine Eq.trans ?_ (pairFamily_app_one P g (𝟙 e))
  refine congrArg ((pairFamily P).app (op ⦋1⦌)) (Prod.ext rfl ?_)
  exact const_app_one_eq_mk₁_id e g₁

/-- A map with invertible components goes to an invertible edge of sections. -/
theorem isInvertibleEdge_sections [Algebra ℚ k] {α : C ⥤ SemifreeAlgebraMaps k}
    {h : nerve E ⟶ (sectionsAt (moduleFamilyProj k) (algebrasMap α ▷ NFin.{u + 1})
        (NFin.pt.{u + 1} 1) : SSet.{u + 1})}
    (hh : nerve C ◁ h ≫ sectionsAt.family (moduleFamilyProj k) (algebrasMap α ▷ NFin.{u + 1})
        (NFin.pt.{u + 1} 1) = pairFamily P)
    {e e' : E} (m : e ⟶ e')
    (hm : ∀ c : C, (moduleFamily k).IsInvertibleEdge
      (SemifreePair.edge ((resolution k).map (P.map (Prod.mkHom (𝟙 c) m))))) :
    IsInvertibleEdge ((nerve.edgeMk m).map h) := by
  have hq := innerFibration_moduleFamilyProj k
  have : Quasicategory InfinityCat.NFin.{u + 1} :=
    inferInstanceAs (Quasicategory (nerve InfinityCat.FinPtd.{u + 1}))
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory (DGAlgebra k ⊗ InfinityCat.NFin.{u + 1} : SSet.{u + 1}) :=
    InfinityCat.quasicategory_tensorObj _ _
  let c' := coCartesianSectionsProj (moduleFamilyProj k) (algebrasMap α ▷ NFin.{u + 1})
  have : InnerFibration c' := innerFibration_familiesProj hq
  let ε := (nerve.edgeMk m).map h
  have hproj : c'.app _ ε.edge.1 = NFin.{u + 1}.σ 0 (NFin.pt.{u + 1} 1) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (fibre_ι_comp c' (NFin.pt.{u + 1} 1)) _)
      ε.edge).trans (InfinityCat.const_app_one _ _)
  have hinv : (coCartesianSections (moduleFamilyProj k) (algebrasMap α ▷ NFin.{u + 1}) :
      SSet.{u + 1}).IsInvertibleEdge (ε.map (sectionsAt _ _ _).ι).edge := by
    refine isInvertibleEdge_coCartesianSections_of_forall (ε.map (sectionsAt _ _ _).ι) hproj
      fun z => ?_
    obtain ⟨c, rfl⟩ := nerveEquiv.symm.surjective z
    let c₁ : (nerve C) _⦋1⦌ := ComposableArrows.mk₁ (𝟙 c)
    let m₁ : (nerve E) _⦋1⦌ := ComposableArrows.mk₁ m
    have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app hh (op ⦋1⦌))
      ((c₁, m₁) : (nerve C ⊗ nerve E) _⦋1⦌)
    refine Eq.mpr (congrArg (moduleFamily k).IsInvertibleEdge ?_) (hm c)
    refine Eq.trans ?_ (h₁.trans (pairFamily_app_one P (𝟙 c) m))
    exact congrArg (fun x : (nerve C) _⦋1⦌ => (MonoidalClosed.uncurry
        ((coCartesianSections (moduleFamilyProj k) (algebrasMap α ▷ NFin.{u + 1})).ι ≫
          fst _ _)).app (op ⦋1⦌) (x, (h.app (op ⦋1⦌) m₁).1))
      (const_app_one_eq_mk₁_id c (h.app (op ⦋1⦌) m₁).1)
  obtain ⟨I⟩ := IsCoCartesianEdge.invStruct_fibre ε
    (isCoCartesianEdge_of_isInvertibleEdge ‹InnerFibration c'› (SSet.Edge.mk' ε.edge.1) hinv)
  exact (isInvertibleEdge_iff_edge _).2 ⟨I.ofEq rfl⟩

/-- **A transformation with invertible components gives a natural isomorphism of the sections in
their homotopy category.** -/
theorem nonempty_iso_nerveToHo [Algebra ℚ k] {P' : C × E ⥤ DGModulePair k} (τ : P ⟶ P')
    {α : C ⥤ SemifreeAlgebraMaps k} (hP : P ⋙ toAlgebra k = CategoryTheory.Prod.fst C E ⋙ α)
    (hA : ∀ x, ∃ e : (toAlgebra k).obj (P.obj x) = (toAlgebra k).obj (P'.obj x),
      (toAlgebra k).map (τ.app x) = eqToHom e)
    (hc : ∀ (e : E) {c c' : C} (g : c ⟶ c'), IsCoCartesianEdge (moduleFamilyProj k)
      (SemifreePair.edge ((resolution k).map (P.map (Prod.mkHom g (𝟙 e))))))
    (hc' : ∀ (e : E) {c c' : C} (g : c ⟶ c'), IsCoCartesianEdge (moduleFamilyProj k)
      (SemifreePair.edge ((resolution k).map (P'.map (Prod.mkHom g (𝟙 e))))))
    (hτ : ∀ x, (moduleFamily k).IsInvertibleEdge (SemifreePair.edge ((resolution k).map (τ.app x))))
    {h h' : nerve E ⟶ (sectionsAt (moduleFamilyProj k) (algebrasMap α ▷ NFin.{u + 1})
        (NFin.pt.{u + 1} 1) : SSet.{u + 1})}
    (hh : nerve C ◁ h ≫ sectionsAt.family (moduleFamilyProj k) (algebrasMap α ▷ NFin.{u + 1})
        (NFin.pt.{u + 1} 1) = pairFamily P)
    (hh' : nerve C ◁ h' ≫ sectionsAt.family (moduleFamilyProj k) (algebrasMap α ▷ NFin.{u + 1})
        (NFin.pt.{u + 1} 1) = pairFamily P') :
    Nonempty (nerveToHo ⋙ SSet.Truncated.mapHomotopyCategory ((truncation 2).map h) ≅
      nerveToHo ⋙ SSet.Truncated.mapHomotopyCategory ((truncation 2).map h')) := by
  have hq := innerFibration_moduleFamilyProj k
  have : Quasicategory InfinityCat.NFin.{u + 1} :=
    inferInstanceAs (Quasicategory (nerve InfinityCat.FinPtd.{u + 1}))
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory (DGAlgebra k ⊗ InfinityCat.NFin.{u + 1} : SSet.{u + 1}) :=
    InfinityCat.quasicategory_tensorObj _ _
  let c' := coCartesianSectionsProj (moduleFamilyProj k) (algebrasMap α ▷ NFin.{u + 1})
  have : InnerFibration c' := innerFibration_familiesProj hq
  have := quasicategory_fibre c' (NFin.pt.{u + 1} 1)
  let swap : C × (E × Fin 2) ⥤ Fin 2 × (C × E) :=
    Functor.prod' (CategoryTheory.Prod.snd _ _ ⋙ CategoryTheory.Prod.snd _ _)
      (Functor.prod' (CategoryTheory.Prod.fst _ _)
        (CategoryTheory.Prod.snd _ _ ⋙ CategoryTheory.Prod.fst _ _))
  let H : C × (E × Fin 2) ⥤ DGModulePair k :=
    swap ⋙ Functor.uncurry.obj (ComposableArrows.mk₁ τ)
  have hH : H ⋙ toAlgebra k = CategoryTheory.Prod.fst C (E × Fin 2) ⋙ α :=
    (congrArg (swap ⋙ ·) (CoherentNerve.uncurry_mk₁_comp_eq τ (toAlgebra k) hA)).trans
      (congrArg (fun F => swap ⋙ CategoryTheory.Prod.snd _ _ ⋙ F) hP)
  have hHc : ∀ (e : E × Fin 2) {c c'' : C} (g : c ⟶ c''), IsCoCartesianEdge (moduleFamilyProj k)
      (SemifreePair.edge ((resolution k).map (H.map (Prod.mkHom g (𝟙 e))))) := by
    rintro ⟨e, i⟩ c c'' g
    obtain rfl | rfl : i = 0 ∨ i = 1 := by revert i; decide
    · rw [show H.map (Prod.mkHom g (𝟙 (e, (0 : Fin 2)))) = P.map (Prod.mkHom g (𝟙 e)) from
        Category.id_comp _]
      exact hc e g
    · rw [show H.map (Prod.mkHom g (𝟙 (e, (1 : Fin 2)))) = P'.map (Prod.mkHom g (𝟙 e)) from
        Category.id_comp _]
      exact hc' e g
  obtain ⟨l, hl⟩ := exists_sections H α hH hHc
  have hres : ∀ (i : Fin 2) {Q : C × E ⥤ DGModulePair k}
      {f : nerve E ⟶ (sectionsAt (moduleFamilyProj k) (algebrasMap α ▷ NFin.{u + 1})
          (NFin.pt.{u + 1} 1) : SSet.{u + 1})},
      nerve C ◁ f ≫ sectionsAt.family (moduleFamilyProj k) (algebrasMap α ▷ NFin.{u + 1})
        (NFin.pt.{u + 1} 1) = pairFamily Q →
      (𝟭 C).prod (CategoryTheory.Prod.sectL E i) ⋙ H = Q →
      nerveMap (CategoryTheory.Prod.sectL E i) ≫ l = f := by
    intro i Q f hf hQ
    refine sectionsAt.hom_ext ?_
    rw [hf, MonoidalCategory.whiskerLeft_comp, Category.assoc, hl, ← hQ]
    rfl
  have h₀ : nerveMap (CategoryTheory.Prod.sectL E (0 : Fin 2)) ≫ l = h :=
    hres 0 hh (CategoryTheory.Functor.hext (fun _ => rfl) fun x y m =>
      heq_of_eq (Category.id_comp _))
  have h₁ : nerveMap (CategoryTheory.Prod.sectL E (1 : Fin 2)) ≫ l = h' :=
    hres 1 hh' (CategoryTheory.Functor.hext (fun _ => rfl) fun x y m =>
      heq_of_eq (Category.id_comp _))
  let G : E × Fin 2 ⥤ hoFunctor.obj (sectionsAt (moduleFamilyProj k) (algebrasMap α ▷ NFin.{u + 1})
        (NFin.pt.{u + 1} 1) : SSet.{u + 1}) :=
    nerveToHo ⋙ SSet.Truncated.mapHomotopyCategory ((truncation 2).map l)
  have hG : ∀ i : Fin 2, CategoryTheory.Prod.sectL E i ⋙ G = nerveToHo ⋙
      SSet.Truncated.mapHomotopyCategory
        ((truncation 2).map (nerveMap (CategoryTheory.Prod.sectL E i) ≫ l)) := fun i =>
    (congrArg (· ⋙ SSet.Truncated.mapHomotopyCategory ((truncation 2).map l))
      (nerveToHo_comp_nerveMap (CategoryTheory.Prod.sectL E i)).symm).trans
      (congrArg (nerveToHo ⋙ ·) (congrArg Cat.Hom.toFunctor
        (hoFunctor.map_comp (nerveMap (CategoryTheory.Prod.sectL E i)) l)).symm)
  let θ : CategoryTheory.Prod.sectL E (0 : Fin 2) ⋙ G ⟶ CategoryTheory.Prod.sectL E 1 ⋙ G :=
    Functor.whiskerRight
      (show CategoryTheory.Prod.sectL E (0 : Fin 2) ⟶ CategoryTheory.Prod.sectL E 1 from
        { app := fun e => Prod.mkHom (𝟙 e) (homOfLE (by decide))
          naturality := fun _ _ m => Prod.ext ((Category.comp_id m).trans (Category.id_comp m).symm)
            (Subsingleton.elim _ _) }) G
  have : ∀ e, IsIso (θ.app e) := fun e =>
    (isInvertibleEdge_iff_isIso_homMk ((nerve.edgeMk
        (Prod.mkHom (𝟙 e) (homOfLE (by decide)) :
          ((e, (0 : Fin 2)) : E × Fin 2) ⟶ (e, 1))).map l)).1
      ((isInvertibleEdge_iff_edge _).1 (isInvertibleEdge_sections H hl _ fun c => by
        refine Eq.mpr (congrArg (fun f => (moduleFamily k).IsInvertibleEdge
          (SemifreePair.edge ((resolution k).map f))) ?_) (hτ (c, e))
        exact (congrArg (τ.app (c, e) ≫ ·) (P'.map_id (c, e))).trans (Category.comp_id _)))
  have hθ : IsIso θ := NatIso.isIso_of_isIso_app θ
  exact ⟨(eqToIso ((congrArg (fun f => nerveToHo ⋙
      SSet.Truncated.mapHomotopyCategory ((truncation 2).map f)) h₀).symm.trans (hG 0).symm)) ≪≫
    @asIso _ _ _ _ θ hθ ≪≫ eqToIso ((hG 1).trans (congrArg (fun f => nerveToHo ⋙
      SSet.Truncated.mapHomotopyCategory ((truncation 2).map f)) h₁))⟩

end DerivedGeometry.DGModulePair

end
