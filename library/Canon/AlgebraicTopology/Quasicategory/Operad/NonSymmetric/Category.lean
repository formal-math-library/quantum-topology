import Canon.AlgebraicTopology.Quasicategory.Operad.NonSymmetric.Pattern
import Canon.AlgebraicTopology.Quasicategory.Operad.Preoperad
import Canon.AlgebraicTopology.Quasicategory.KanExtension


universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  SimplicialCategory Simplicial Opposite

noncomputable section

namespace SSet

variable {S T M N V : SSet.{u}}

namespace CategoricalPattern

abbrev Fibrant (P : CategoricalPattern S) : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun X : P.MarkedOver => P.IsFibered X.obj

def infinityCategory (P : CategoricalPattern S) : SSet.{u + 1} := SimplicialNerve P.Fibrant

abbrev Fibrant.toMarked {P : CategoricalPattern S} (X : P.Fibrant) : Marked.{u} :=
  ⟨X.obj.obj.obj, X.obj.obj.marked (), X.obj.obj.degenerate_subset ()⟩

def markedMapping {P : CategoricalPattern S} (X Y : P.Fibrant) : Marked.{u} :=
  letI post := ((Marked.mapFunctor.obj (op X.toMarked)).map
    (⟨Y.obj.obj.hom, fun _ _ => trivial⟩ : Y.toMarked ⟶ Marked.sharp S)).hom
  { toSSet := pullback post (yonedaEquiv.symm (show (Marked.map X.toMarked
      (Marked.sharp S)).toSSet _⦋0⦌ from ⟨fst _ _ ≫ X.obj.obj.hom, fun _ _ => trivial⟩))
    marked := {α | (pullback.fst post _).app _ α ∈ (Marked.map X.toMarked Y.toMarked).marked}
    degenerate_subset := fun _ h => (Marked.map X.toMarked Y.toMarked).degenerate_subset
      (degenerate_app_apply h (pullback.fst _ _)) }

def markedMappingι {P : CategoricalPattern S} (X Y : P.Fibrant) :
    (markedMapping X Y).toSSet ⟶ (Marked.map X.toMarked Y.toMarked).toSSet :=
  pullback.fst _ _

def markedMapComp (A B C : Marked.{u}) :
    Marked.prod (Marked.map A B) (Marked.map B C) ⟶ Marked.map A C where
  hom :=
    { app n := TypeCat.ofHom fun x =>
        (⟨lift (Marked.Hom.hom x.1) (snd _ _) ≫ Marked.Hom.hom x.2, fun e he =>
          Marked.Hom.map_marked x.2 _ ⟨Marked.Hom.map_marked x.1 e he, he.2⟩⟩ :
            Marked.prod A (Marked.flat (SSet.stdSimplex.obj n.unop)) ⟶ C)
      naturality n n' θ := by
        have natural {K L : SSet.{u}} (g : K ⟶ L) (α : A.toSSet ⊗ L ⟶ B.toSSet)
            (β : B.toSSet ⊗ L ⟶ C.toSSet) : A.toSSet ◁ g ≫ lift α (snd _ _) ≫ β =
              lift (A.toSSet ◁ g ≫ α) (snd _ _) ≫ B.toSSet ◁ g ≫ β := by
          rw [← Category.assoc, ← Category.assoc]
          congr 1
        ext x
        exact Marked.Hom.ext (natural (SSet.stdSimplex.map θ.unop) x.1.hom x.2.hom) }
  map_marked e he := fun e' he' =>
    he.2 ((Marked.Hom.hom (X := Marked.prod A (Marked.flat Δ[1])) e.1).app _ e', e'.2)
      (he.1 e' he')

def markedMappingComp {P : CategoricalPattern S} (X Y Z : P.Fibrant) :
    Marked.prod (markedMapping X Y) (markedMapping Y Z) ⟶ markedMapping X Z where
  hom := pullback.lift ((markedMappingι X Y ⊗ₘ markedMappingι Y Z) ≫
      (markedMapComp X.toMarked Y.toMarked Z.toMarked).hom) (stdSimplex.isTerminalObj₀.from _) (by
    ext n x
    apply Marked.Hom.ext
    have hom_comp (A B : P.Fibrant) (a : (markedMapping A B).toSSet.obj n) :
        Marked.Hom.hom ((markedMappingι A B).app n a) ≫ B.obj.obj.hom =
          fst _ _ ≫ A.obj.obj.hom := by
      have h := congrArg (fun φ : (markedMapping A B).toSSet ⟶ _ => Marked.Hom.hom (φ.app n a))
        (pullback.condition (f := ((Marked.mapFunctor.obj (op A.toMarked)).map
          (⟨B.obj.obj.hom, fun _ _ => trivial⟩ : B.toMarked ⟶ Marked.sharp S)).hom)
          (g := yonedaEquiv.symm (show (Marked.map A.toMarked (Marked.sharp S)).toSSet _⦋0⦌ from
            ⟨fst _ _ ≫ A.obj.obj.hom, fun _ _ => trivial⟩)))
      exact h.trans rfl
    have key {K : SSet.{u}} (α : X.obj.obj.obj ⊗ K ⟶ Y.obj.obj.obj)
        (β : Y.obj.obj.obj ⊗ K ⟶ Z.obj.obj.obj) (hα : α ≫ Y.obj.obj.hom = fst _ _ ≫ X.obj.obj.hom)
        (hβ : β ≫ Z.obj.obj.hom = fst _ _ ≫ Y.obj.obj.hom) :
        (lift α (snd _ _) ≫ β) ≫ Z.obj.obj.hom = fst _ _ ≫ X.obj.obj.hom := by
      rw [Category.assoc, hβ, lift_fst_assoc, hα]
    exact (key _ _ (hom_comp X Y x.1) (hom_comp Y Z x.2)).trans rfl)
  map_marked e he := by
    have key (φ : (Marked.prod (markedMapping X Y) (markedMapping Y Z)).toSSet ⟶
        (markedMapping X Z).toSSet) : (φ ≫ markedMappingι X Z).app _ e ∈
          (Marked.map X.toMarked Z.toMarked).marked → φ.app _ e ∈ (markedMapping X Z).marked :=
      id
    refine key _ ?_
    erw [pullback.lift_fst]
    exact (markedMapComp X.toMarked Y.toMarked Z.toMarked).map_marked
      ((markedMappingι X Y).app _ e.1, (markedMappingι Y Z).app _ e.2) he

def markedMappingId {P : CategoricalPattern S} (X : P.Fibrant) :
    (markedMapping X X).toSSet _⦋0⦌ :=
  yonedaEquiv (pullback.lift (yonedaEquiv.symm
    (⟨fst _ _, fun _ he => he.1⟩ : Marked.prod X.toMarked (Marked.flat Δ[0]) ⟶ X.toMarked))
    (stdSimplex.isTerminalObj₀.from _) (yonedaEquiv.injective (by
      rw [yonedaEquiv_comp, yonedaEquiv_comp]; rfl)))

end CategoricalPattern

open CategoricalPattern

def nonSymmetricOperads : SSet.{u + 1} := nonSymmetricOperad.{u}.infinityCategory

def generalizedNonSymmetricOperads : SSet.{u + 1} := generalizedOperad.{u}.infinityCategory

def monoidalInfinityCategories : SSet.{u + 1} := monoidal.{u}.infinityCategory

def doubleInfinityCategories : SSet.{u + 1} := double.{u}.infinityCategory

abbrev LaxMonoidal : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun X : nonSymmetricOperad.{u}.Fibrant =>
    IsCocartesianFibration X.obj.obj.hom

def laxMonoidalInfinityCategories : SSet.{u + 1} := SimplicialNerve LaxMonoidal.{u}

def planarOperadAlgebras (π : M ⟶ deltaOpNerve.{u}) (ρ : N ⟶ deltaOpNerve.{u}) :
    (relativeFunctorSpace π ρ).Subcomplex :=
  edgePreservingFunctors π ρ (IsPlanarInertEdge π) (IsPlanarInertEdge ρ)

namespace MarkedOver

variable (j : T ⟶ S)

def postcomp : MarkedOver T Unit ⥤ MarkedOver S Unit where
  obj X := ⟨X.obj, X.hom ≫ j, X.marked, X.degenerate_subset⟩
  map f := ⟨f.hom, by rw [← Category.assoc, f.w], f.map_mem⟩

def baseChange : MarkedOver S Unit ⥤ MarkedOver T Unit where
  obj Y := ⟨pullback Y.hom j, pullback.snd _ _,
    fun _ => {e | (pullback.fst Y.hom j).app _ e ∈ Y.marked ()},
    fun _ _ h => Y.degenerate_subset () (degenerate_app_apply h _)⟩
  map {Y Z} f := ⟨pullback.lift (pullback.fst _ _ ≫ f.hom) (pullback.snd _ _)
      (by rw [Category.assoc, f.w, pullback.condition]), pullback.lift_snd _ _ _,
    fun _ e h => (congrArg (· ∈ Z.marked ()) (congrArg (fun φ => φ.app (op ⦋1⦌) e)
      (pullback.lift_fst (pullback.fst Y.hom j ≫ f.hom) (pullback.snd _ _)
        (by rw [Category.assoc, f.w, pullback.condition])))).mpr (f.map_mem () _ h)⟩
  map_id _ := Hom.ext (pullback.hom_ext ((pullback.lift_fst _ _ _).trans
    ((Category.comp_id _).trans (Category.id_comp _).symm))
    ((pullback.lift_snd _ _ _).trans (Category.id_comp _).symm))
  map_comp _ _ := Hom.ext (pullback.hom_ext (by
      show pullback.lift _ _ _ ≫ _ = (pullback.lift _ _ _ ≫ pullback.lift _ _ _) ≫ _
      simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]; rfl) (by
      show pullback.lift _ _ _ ≫ _ = (pullback.lift _ _ _ ≫ pullback.lift _ _ _) ≫ _
      simp only [Category.assoc, pullback.lift_snd]))

def postcompAdjunction : postcomp j ⊣ baseChange j :=
  Adjunction.mkOfHomEquiv
    { homEquiv X Y :=
        { toFun f := ⟨pullback.lift f.hom X.hom f.w, pullback.lift_snd _ _ _,
            fun _ e h => (congrArg (· ∈ Y.marked ()) (congrArg (fun φ => φ.app (op ⦋1⦌) e)
              (pullback.lift_fst f.hom X.hom f.w))).mpr (f.map_mem () e h)⟩
          invFun g := ⟨g.hom ≫ pullback.fst _ _, (Category.assoc _ _ _).trans
            ((congrArg (g.hom ≫ ·) pullback.condition).trans
              ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ j) g.w))),
            fun _ e h => g.map_mem () e h⟩
          left_inv _ := Hom.ext (pullback.lift_fst _ _ _)
          right_inv g := Hom.ext (pullback.hom_ext (pullback.lift_fst _ _ _)
            ((pullback.lift_snd _ _ _).trans g.w.symm)) }
      homEquiv_naturality_left_symm _ _ := Hom.ext (Category.assoc _ _ _)
      homEquiv_naturality_right _ _ := Hom.ext (pullback.hom_ext
        ((pullback.lift_fst _ _ _).trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
          (pullback.lift_fst _ _ _)).trans (pullback.lift_fst_assoc _ _ _ _))).symm)
        ((pullback.lift_snd _ _ _).trans (((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
          (pullback.lift_snd _ _ _)).trans (pullback.lift_snd _ _ _))).symm))) }

end MarkedOver

def gammaAdjunction : MarkedOver.postcomp inertDeltaOpInclusion.{u} ⊣
    MarkedOver.baseChange inertDeltaOpInclusion.{u} :=
  MarkedOver.postcompAdjunction _

abbrev IsRestrictionRightKanExtension {A B : SSet.{u}} (ι : A ⟶ B) (Ψ : B ⟶ V) : Prop :=
  IsUniversalCounit ι (ι ≫ Ψ) Ψ (snd _ _ ≫ ι ≫ Ψ)

def elementaryPartι (π : M ⟶ deltaOpNerve.{u}) :
    pullback (pullback.snd π inertDeltaOpInclusion) (uliftFunctor.map (nerveMap
      (ObjectProperty.ι fun X : SimplexCategory.InertOp => X.obj.unop.len ≤ 1))) ⟶
    trivialGeneralizedOperad π := pullback.fst _ _

def oneFibreι (π : M ⟶ deltaOpNerve.{u}) :
    pullback (pullback.snd π inertDeltaOpInclusion) (const (X := Δ[0])
      (ULift.up (ComposableArrows.mk₀ (⟨op ⦋1⦌⟩ : SimplexCategory.InertOp)))) ⟶
    trivialGeneralizedOperad π := pullback.fst _ _

def IsCategoryObject (π : M ⟶ deltaOpNerve.{u}) (F : M ⟶ V) : Prop :=
  IsRestrictionRightKanExtension (elementaryPartι π) (trivialGeneralizedOperadι π ≫ F)

def categoryObjects (π : M ⟶ deltaOpNerve.{u}) (V : SSet.{u}) : ((ihom M).obj V).Subcomplex :=
  fullSubcomplex _ fun x => IsCategoryObject π (homOfVertex x)

def IsOperadicMonoidObject (π : M ⟶ deltaOpNerve.{u}) (F : M ⟶ V) : Prop :=
  IsRestrictionRightKanExtension (oneFibreι π) (trivialGeneralizedOperadι π ≫ F)

def operadicMonoidObjects (π : M ⟶ deltaOpNerve.{u}) (V : SSet.{u}) :
    ((ihom M).obj V).Subcomplex :=
  fullSubcomplex _ fun x => IsOperadicMonoidObject π (homOfVertex x)

abbrev doubleInfinityCategoryOf (C : SSet.{u}) := operatorsOnSpace C

end SSet
