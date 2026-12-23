import Canon.Lemmas.ClassicalLanglands.SixOperations.LiftHomology
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenRestriction

/-!
# Sections acting as endomorphisms on an open

If `S` and `P` act on `E`-modules through commuting maps, a section of `P` over an open `U` is a
natural endomorphism of the restriction to `U` of the `S`-module of an `E`-module. Natural
transformations of exact functors commute with homology.

## Main definitions

* `ClassicalLanglands.sectionEnd`: the endomorphism.

## Main results

* `CategoryTheory.NatTrans.homologyMap_mapHomologicalComplex`
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite

namespace CategoryTheory.NatTrans

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D] {ι : Type*}
  {c : ComplexShape ι} {F G : C ⥤ D} [F.Additive] [G.Additive]
  [F.PreservesHomology] [G.PreservesHomology]

/-- A natural transformation of exact functors commutes with homology. -/
theorem homologyMap_mapHomologicalComplex (τ : F ⟶ G) (K : HomologicalComplex C c) (i : ι) :
    HomologicalComplex.homologyMap ((NatTrans.mapHomologicalComplex τ c).app K) i ≫
        ((K.sc i).mapHomologyIso G).hom =
      ((K.sc i).mapHomologyIso F).hom ≫ τ.app (K.homology i) := by
  have e := congrArg (((K.sc i).mapHomologyIso F).hom ≫ ·) (NatTrans.app_homology τ (K.sc i))
  simp only [Iso.hom_inv_id_assoc] at e
  exact e.symm

end CategoryTheory.NatTrans

namespace HomologicalComplex

variable {C D D' : Type*} [Category C] [Category D] [Category D'] [Abelian C] [Abelian D]
  [Abelian D'] {F : C ⥤ D} {G : D ⥤ D'} [F.Additive] [G.Additive] [F.PreservesHomology]
  [G.PreservesHomology] [(F ⋙ G).PreservesHomology] {ι : Type*} {c : ComplexShape ι}

/-- An endomorphism of a composite of exact functors followed by a map out of the first one,
in homology. -/
theorem homologyMap_natTrans_comp (τ : F ⋙ G ⟶ F ⋙ G) (K : HomologicalComplex C c)
    {L : HomologicalComplex D c} (a b : (F.mapHomologicalComplex c).obj K ⟶ L)
    (h : ∀ q, τ.app (K.X q) ≫ G.map (a.f q) = G.map (b.f q)) (i : ι) :
    τ.app (K.homology i) ≫ G.map (((K.sc i).mapHomologyIso F).inv ≫ homologyMap a i) =
      G.map (((K.sc i).mapHomologyIso F).inv ≫ homologyMap b i) := by
  let ε := (K.sc i).mapHomologyIso (F ⋙ G)
  let εG := fun M : HomologicalComplex D c => (M.sc i).mapHomologyIso G
  have hcomp : ε.hom = (εG ((F.mapHomologicalComplex c).obj K)).hom ≫
      G.map ((K.sc i).mapHomologyIso F).hom :=
    ShortComplex.mapHomologyIso_comp (K.sc i) F G
  have hnat : ∀ z : (F.mapHomologicalComplex c).obj K ⟶ L,
      ε.hom ≫ G.map (((K.sc i).mapHomologyIso F).inv ≫ homologyMap z i) =
        homologyMap ((G.mapHomologicalComplex c).map z) i ≫ (εG L).hom := fun z => by
    refine (congrArg (· ≫ _) hcomp).trans ((Category.assoc _ _ _).trans ?_)
    refine (congrArg (_ ≫ ·) ((G.map_comp _ _).symm.trans
      (congrArg G.map (Iso.hom_inv_id_assoc _ _)))).trans ?_
    exact (ShortComplex.mapHomologyIso_hom_naturality
      ((shortComplexFunctor D c i).map z) G).symm
  have e := NatTrans.homologyMap_mapHomologicalComplex (F := F ⋙ G) (G := F ⋙ G) τ K i
  refine (cancel_epi ε.hom).1 (Eq.trans ?_ (hnat b).symm)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e.symm).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hnat a)).trans
      ((Category.assoc _ _ _).symm.trans ?_))))
  refine congrArg (· ≫ (εG L).hom) ((homologyMap_comp _ _ i).symm.trans ?_)
  exact congrArg (homologyMap · i) (HomologicalComplex.hom_ext _ _ fun q => h q)

end HomologicalComplex

namespace ClassicalLanglands

variable {X : TopCat.{u}} {S P E : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}

/-- The image of an open of `U` lies in `U`. -/
theorem openImage_obj_le (U : Opens X) (W : Opens ((Opens.toTopCat X).obj U)) :
    (openImage U).obj W ≤ U := fun x hx => by
  obtain ⟨y, -, rfl⟩ := hx
  exact y.2

variable {φ : S ⟶ E} {π : P ⟶ E}
  (hcomm : ∀ (W : Opens X) (s : S.obj.obj (op W)) (p : P.obj.obj (op W)),
    φ.hom.app (op W) s * π.hom.app (op W) p = π.hom.app (op W) p * φ.hom.app (op W) s)
  {U : Opens X} (p : P.obj.obj (op U))

/-- A section of `P` over `U`, as a natural endomorphism of the modules restricted to `U`. -/
def sectionEnd : SheafOfModules.restrictScalars.{u} φ ⋙ restrictModules U S ⟶
    SheafOfModules.restrictScalars.{u} φ ⋙ restrictModules U S where
  app M := homOfApp (M := (restrictModules U S).obj ((SheafOfModules.restrictScalars φ).obj M))
    (N := (restrictModules U S).obj ((SheafOfModules.restrictScalars φ).obj M))
    (fun W => DistribSMul.toAddMonoidHom (M.val.obj (op ((openImage U).obj W)))
      (π.hom.app (op ((openImage U).obj W))
        (P.obj.map (homOfLE (openImage_obj_le U W)).op p)))
    (fun {W V} i (x : M.val.obj (op ((openImage U).obj W))) => by
      refine Eq.trans ?_ (M.val.map_smul ((openImage U).map (homOfLE i)).op _ x).symm
      refine congrArg (fun r : E.obj.obj (op ((openImage U).obj V)) =>
        r • (show M.val.obj (op ((openImage U).obj V)) from
          M.val.map ((openImage U).map (homOfLE i)).op x)) ?_
      refine Eq.trans ?_ (NatTrans.naturality_apply π.hom ((openImage U).map (homOfLE i)).op _)
      exact congrArg _ (ConcreteCategory.congr_hom
        ((congrArg P.obj.map (Subsingleton.elim _ _)).trans
          (P.obj.map_comp (homOfLE (openImage_obj_le U W)).op
            ((openImage U).map (homOfLE i)).op)) p))
    fun W s (x : M.val.obj (op ((openImage U).obj W))) => by
      let s' : S.obj.obj (op ((openImage U).obj W)) := s
      let p' : P.obj.obj (op ((openImage U).obj W)) :=
        P.obj.map (homOfLE (openImage_obj_le U W)).op p
      exact ((mul_smul _ _ x).symm.trans
        ((congrArg (· • x) (hcomm _ s' p').symm).trans (mul_smul _ _ x)))
  naturality M N g := SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun W =>
    ModuleCat.hom_ext <| LinearMap.ext fun (x : M.val.obj (op ((openImage U).obj W.unop))) =>
      ((g.val.app (op ((openImage U).obj W.unop))).hom.map_smul _ x).symm

theorem sectionEnd_app_apply (M : SheafOfModules.{u} E) (W : Opens ((Opens.toTopCat X).obj U))
    (x : M.val.obj (op ((openImage U).obj W))) :
    (((sectionEnd hcomm p).app M).val.app (op W) x : M.val.obj (op ((openImage U).obj W))) =
      π.hom.app (op ((openImage U).obj W))
        (P.obj.map (homOfLE (openImage_obj_le U W)).op p) • x :=
  rfl

end ClassicalLanglands

end
