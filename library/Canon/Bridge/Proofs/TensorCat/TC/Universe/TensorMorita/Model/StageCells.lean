import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.StagesVertices
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.MoritaCells
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.Replacement
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.StageSpaces

/-!
# The cells through the stages

Cells of the replaced strings are carried to the space of the diagram by the maps of morphisms of
the two stages. For the cells of cell data these are the cells of the space of the diagram.
-/

universe w

open CategoryTheory Simplicial Opposite

namespace Canon

open MultiSimplicialSpace

attribute [local instance] BimoduleCategory.regular

/-- Assignments of cells with the same underlying vertices are equal. -/
theorem TensorMoritaCells.ext_vertices {k : Type w} [Field k] {Y : GammaSpace.{w} 3}
    {A B : TensorMoritaCells k Y} (h₀ : ∀ C, A.obj C = B.obj C)
    (h₁ : ∀ {C D : FiniteTensorCat.{w, w, w + 1} k}
      (M : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier),
      (A.bimodule M).1 = (B.bimodule M).1)
    (h₂ : ∀ {C D : FiniteTensorCat.{w, w, w + 1} k}
      {M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
      (F : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier),
      (A.functor F).1.1 = (B.functor F).1.1)
    (h₃ : ∀ {C D : FiniteTensorCat.{w, w, w + 1} k}
      {M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
      {F G : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier} (t : F ⟶ G),
      (A.transformation t).1.1.1 = (B.transformation t).1.1.1) : A = B := by
  obtain ⟨o, b, f, t⟩ := A
  obtain ⟨o', b', f', t'⟩ := B
  obtain rfl : o = o' := funext h₀
  obtain rfl : @b = @b' := funext fun C ↦ funext fun D ↦ funext fun M ↦ Subtype.ext (h₁ M)
  obtain rfl : @f = @f' := funext fun C ↦ funext fun D ↦ funext fun M ↦ funext fun N ↦
    funext fun F ↦ Subtype.ext (Subtype.ext (h₂ F))
  obtain rfl : @t = @t' := funext fun C ↦ funext fun D ↦ funext fun M ↦ funext fun N ↦
    funext fun F ↦ funext fun G ↦ funext fun s ↦ Subtype.ext (Subtype.ext (Subtype.ext (h₃ s)))
  rfl

namespace TensorMoritaDiagram

variable {P : TensorMoritaDiagram.{w}}

/-- The image of an anchored vertex over one point in the space of the diagram. -/
theorem exists_anchoredMap_app {k : MultiSimplex 3}
    (x : (GammaSpace.constantPart P.stringSpace.vertexSets {0, 1}).obj (SegalGamma.mk 1, op k)) :
    ∃ (w₁ : ((classify 1 (P.replacedStrings.level 1)).obj (op k)) _⦋0⦌)
      (w₂ : ((classify 0 (P.replacedColumns.level 1)).obj (op k)) _⦋0⦌),
      w₁.1 = ihomVertex (selfSimplex 1 (X := P.replacedStrings.level 1)
        (((InjectiveReplacement.unit P.stringSpace).app (SegalGamma.mk 1, op k)).app
          (op ⦋0⦌) x.1)) ∧
      w₂.1 = ihomVertex (selfSimplex 0 ((P.toReplacedColumns.app (op k)).app (op ⦋0⦌) w₁)) ∧
      (P.anchoredMap.app (SegalGamma.mk 1, op k)).app (op ⦋0⦌) x =
        (P.toMoritaSpace.app (op k)).app (op ⦋0⦌) w₂ := by
  let p : SegalGamma × (MultiSimplex 3)ᵒᵖ := (SegalGamma.mk 1, op k)
  let f₁ := P.stringSpace.anchoredInclusion ≫ InjectiveReplacement.unit P.stringSpace
  let L₁ := GammaSpace.discreteLift (i := 1) f₁
    (GammaSpace.hasConstantObjects_constantPart _ _ (by simp))
  let L₀ := GammaSpace.discreteLift (i := 0) (L₁ ≫ InjectiveReplacement.unit P.columnStage)
    (GammaSpace.hasConstantObjects_constantPart _ _ (by simp))
  refine ⟨(L₁.app p).app (op ⦋0⦌) x, (L₀.app p).app (op ⦋0⦌) x, ?_, ?_, rfl⟩
  · refine (congrArg Subtype.val (ofVertices_app_zero (X := (GammaSpace.classify 1
      P.replacedStrings).obj p) _ x)).trans ?_
    exact congrArg (fun z ↦ ihomVertex (selfSimplex 1 (X := P.replacedStrings.level 1)
      (((InjectiveReplacement.unit P.stringSpace).app p).app (op ⦋0⦌) z)))
        (ofVertices_app_zero (X := P.stringSpace.obj p) Subtype.val x)
  · exact congrArg Subtype.val
      (ofVertices_app_zero (X := (GammaSpace.classify 0 P.replacedColumns).obj p) _ x)

end TensorMoritaDiagram

section

variable {k : Type w} [Field k] {P : TensorMoritaDiagram.{w}}
  [∀ l, SSet.Quasicategory ((directionVertices 1 (P.replacedStrings.level 1)).obj l)]
  [∀ l, SSet.Quasicategory ((directionVertices 0 (P.replacedColumns.level 1)).obj l)]
  [∀ (x y : (P.replacedStrings.level 1).Object) l,
    SSet.Quasicategory ((directionVertices 0 (Hom x y)).obj l)]
  (hX : IsInjectivelyFibrant (P.replacedStrings.level 1))
  (hB : IsInjectivelyFibrant (P.replacedColumns.level 1))

/-- Cells of the replaced strings carried through the two stages. -/
noncomputable def TensorMoritaDiagram.stageCells (A : TensorMoritaCells k P.replacedStrings) :
    TensorMoritaCells k P.moritaSpace :=
  ⟨fun C ↦ stagesObject P.toReplacedColumns P.toMoritaSpace (classifyObject 1 (A.obj C)),
    fun M ↦ Object.map (stagesClassifiedHom P.toReplacedColumns P.toMoritaSpace hB _ _)
      (classifyObject 0 (A.bimodule M)),
    fun {C D M N} F ↦ Object.map (stagesHomHom P.toReplacedColumns P.toMoritaSpace hB _ _ hX
      (A.bimodule M) (A.bimodule N)) (A.functor F),
    fun {C D M N F G} t ↦ Object.map (mapHom (stagesHomHom P.toReplacedColumns P.toMoritaSpace hB
      _ _ hX (A.bimodule M) (A.bimodule N)) _ _) (A.transformation t)⟩

/-- A vertex between two morphisms carried through the stages. -/
theorem stagesHomHom_app_zero {x y : (P.replacedStrings.level 1).Object}
    {M N : (Hom x y).Object} {l : MultiSimplex 1} (e : ((Hom M N).obj (op l)) _⦋0⦌)
    (w₁ : ((classify 1 (P.replacedStrings.level 1)).obj
      (op ((MultiSimplex.cons 2).obj (⦋1⦌, (MultiSimplex.cons 1).obj (⦋1⦌, l))))) _⦋0⦌)
    (h₁ : w₁.1 = ihomVertex (selfSimplex 1
      (k := (MultiSimplex.cons 2).obj (⦋1⦌, (MultiSimplex.cons 1).obj (⦋1⦌, l))) e.1.1))
    (w₂ : ((classify 0 (P.replacedColumns.level 1)).obj
      (op ((MultiSimplex.cons 2).obj (⦋1⦌, (MultiSimplex.cons 1).obj (⦋1⦌, l))))) _⦋0⦌)
    (h₂ : w₂.1 = ihomVertex (selfSimplex 0 ((P.toReplacedColumns.app _).app (op ⦋0⦌) w₁))) :
    (((stagesHomHom P.toReplacedColumns P.toMoritaSpace hB x y hX M N).app (op l)).app
        (op ⦋0⦌) e).1.1 =
      (P.toMoritaSpace.app _).app (op ⦋0⦌) w₂ :=
  stagesClassifiedHom_app_zero P.toReplacedColumns P.toMoritaSpace hB _ e.1
    ((homToClassify_app_zero M N (isInjectivelyFibrant_hom x y hX) (op l) e).trans
      (congrArg ihomVertex (yonedaEquiv_symm_sliceVerticesIso (Hom x y) (op l) e.1))) w₁ h₁ w₂ h₂

/-- The cells of cell data are those of the replaced strings carried through the stages. -/
theorem TensorMoritaCellData.moritaCells_eq (d : TensorMoritaCellData k P) :
    d.moritaCells = P.stageCells hX hB (d.cells.map (InjectiveReplacement.unit P.stringSpace)) := by
  refine TensorMoritaCells.ext_vertices (fun C ↦ ?_) (fun {C D} M ↦ ?_) (fun {C D M N} F ↦ ?_)
    (fun {C D M N F G} t ↦ ?_)
  · obtain ⟨w₁, w₂, e₁, e₂, e⟩ := TensorMoritaDiagram.exists_anchoredMap_app (P := P)
      (k := MultiSimplex.zero 3) (GammaSpace.anchorObj (d.objCell C))
    refine e.trans (congrArg ((P.toMoritaSpace.app _).app (op ⦋0⦌)) (Subtype.ext (e₂.trans ?_)))
    refine congrArg ihomVertex ((selfSimplex_object 0 _).trans ?_)
    refine congrArg (fun z : (P.replacedColumns.level 1).Object ↦
      SSet.const (objectVertex 0 z _)) (congrArg ((P.toReplacedColumns.app _).app (op ⦋0⦌))
        (Subtype.ext (e₁.trans ?_)))
    exact congrArg ihomVertex (selfSimplex_object 1 _)
  · obtain ⟨w₁, w₂, e₁, e₂, e⟩ := TensorMoritaDiagram.exists_anchoredMap_app (P := P)
      (GammaSpace.anchorMorphism (d.bimoduleCell M)).1
    refine e.trans (stagesClassifiedHom_app_zero P.toReplacedColumns P.toMoritaSpace hB _
      ((d.cells.map (InjectiveReplacement.unit P.stringSpace)).bimodule M) ?_ w₁ e₁ w₂ e₂).symm
    exact congrArg ihomVertex (selfSimplex_object 0 _).symm
  · obtain ⟨w₁, w₂, e₁, e₂, e⟩ := TensorMoritaDiagram.exists_anchoredMap_app (P := P)
      (GammaSpace.anchorHom₂ (d.functorCell F)).1.1
    exact e.trans (stagesHomHom_app_zero hX hB
      ((d.cells.map (InjectiveReplacement.unit P.stringSpace)).functor F) w₁ e₁ w₂ e₂).symm
  · obtain ⟨w₁, w₂, e₁, e₂, e⟩ := TensorMoritaDiagram.exists_anchoredMap_app (P := P)
      (GammaSpace.anchorHom₃ (d.transformationCell t)).1.1.1
    exact e.trans (stagesHomHom_app_zero hX hB
      ((d.cells.map (InjectiveReplacement.unit P.stringSpace)).transformation t).1 w₁ e₁ w₂ e₂).symm

end

end Canon
