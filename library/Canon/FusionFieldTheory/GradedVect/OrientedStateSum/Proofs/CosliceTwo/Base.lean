import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.ConstantRows
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Levels
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Object
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.RealisationBase
import Canon.FusionFieldTheory.Proofs.Extension.ModelArrows

/-!
# The base of an undercategory taken in two stages

The base of the two-level lax coslice of a functor `C` to bisimplicial spaces takes the rows of
`C` in the total spaces of their extensions by a constant second direction, and the columns so
obtained in those of their extensions by a constant first direction. The cells of `C` map into
it by the two units, a levelwise injective weak equivalence.

## Main definitions

* `FusionFieldTheory.CosliceTwo.doubleBase C`: the base.
* `FusionFieldTheory.CosliceTwo.doubleUnit C`: the cells in the base.

## Main results

* `FusionFieldTheory.CosliceTwo.isWeakEquivalence_doubleUnit`
* `FusionFieldTheory.CosliceTwo.exists_doubleUnit_retraction`: the base maps back to the model,
  extending the unit.
-/

open CategoryTheory Simplicial Opposite HigherCat
open CobordismLow.Local (Index Diagram IsTarget model)
open FusionFieldTheory.Codiagonal hiding obj map shapeObj

noncomputable section

namespace FusionFieldTheory.CosliceTwo

/-- Extension by a constant first direction, as a functor. -/
abbrev rowsFunctor : (SegalGamma ⥤ NUpleSimplicialSpace.{0} 1) ⥤
    (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) :=
  (Functor.whiskeringRight _ _ _).obj ((Functor.whiskeringLeft _ _ _).obj lastEntry.op)

/-- A unit read on the diagrams of the total simplicial spaces. -/
abbrev unitDiagram {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (η : B ⟶ Codiagonal.obj C) :
    Functor.uncurry.obj B ⟶ Codiagonal.diagram C :=
  Functor.uncurry.map η ≫ (Functor.currying.counitIso.app (Codiagonal.diagram C)).hom

/-- The squares of an extension by columns are natural. -/
theorem squaresIso_naturality_columns {B B' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}
    (α : B ⟶ B') :
    α ≫ (squaresIso B').hom = (squaresIso B).hom ≫ squaresMap (constantColumnsFunctor.map α) :=
  NatTrans.ext (funext fun r ↦ NatTrans.ext (funext fun _ ↦
    ((α.app r).naturality _).symm))

/-- The squares of an extension by rows are natural. -/
theorem squaresIso_naturality_rows {B B' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}
    (α : B ⟶ B') :
    α ≫ (squaresRowsIso B').hom = (squaresRowsIso B).hom ≫ squaresMap (rowsFunctor.map α) :=
  NatTrans.ext (funext fun r ↦ NatTrans.ext (funext fun _ ↦
    ((α.app r).naturality _).symm))

/-- A natural square of units gives one of their diagrams. -/
theorem unitDiagram_naturality {B B' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}
    {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {α : B ⟶ B'} {β : C ⟶ C'}
    {η : B ⟶ Codiagonal.obj C} {η' : B' ⟶ Codiagonal.obj C'}
    (h : α ≫ η' = η ≫ Codiagonal.map β) :
    Functor.uncurry.map α ≫ unitDiagram η' = unitDiagram η ≫ diagramFunctor.map β := by
  have e : Functor.uncurry.map α ≫ Functor.uncurry.map η' =
      Functor.uncurry.map η ≫ Functor.uncurry.map (Codiagonal.map β) :=
    (Functor.uncurry.map_comp _ _).symm.trans
      ((congrArg Functor.uncurry.map h).trans (Functor.uncurry.map_comp _ _))
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans ((Category.assoc _ _ _).trans
    ((congrArg (Functor.uncurry.map η ≫ ·)
      (Functor.currying.counitIso.hom.naturality (Codiagonal.diagramMap β))).trans
        (Category.assoc _ _ _).symm)))

/-- A map followed by a unit read on the diagrams, at one level. -/
theorem uncurry_comp_unitDiagram_app {B B' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (α : B ⟶ B') (η : B' ⟶ Codiagonal.obj C)
    (x : SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ) :
    (Functor.uncurry.map α).app x ≫ (unitDiagram η).app x =
      (α.app x.1).app x.2 ≫ (η.app x.1).app x.2 :=
  rfl

/-- The unit of the extension by columns, as a map to the total simplicial spaces. -/
def baseUnitTrans :
    𝟭 (SegalGamma ⥤ NUpleSimplicialSpace.{0} 1) ⟶ constantColumnsFunctor ⋙ totalFunctor where
  app := baseUnit
  naturality B B' α := by
    change α ≫ baseUnit B' = baseUnit B ≫ Codiagonal.map (constantColumnsFunctor.map α)
    rw [baseUnit, baseUnit]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ofSquares (constantColumns B'))
      (squaresIso_naturality_columns α)).trans ((Category.assoc _ _ _).trans
        ((congrArg ((squaresIso B).hom ≫ ·) (ofSquares_map _).symm).trans
          (Category.assoc _ _ _).symm)))

/-- The unit of the extension by columns, read on the diagrams of the total spaces. -/
def columnsUnitTrans : Functor.uncurry ⟶ constantColumnsFunctor ⋙ diagramFunctor where
  app B := unitDiagram (baseUnit B)
  naturality _ _ α := unitDiagram_naturality (baseUnitTrans.naturality α)

/-- The unit of the extension by rows, as a map of functors. -/
def rowsUnitTrans : Functor.uncurry ⟶ rowsFunctor ⋙ diagramFunctor where
  app B := unitDiagram (rowsUnit B)
  naturality B B' α := unitDiagram_naturality <| by
    rw [rowsUnit, rowsUnit]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ofSquares (constantRows B'))
      (squaresIso_naturality_rows α)).trans ((Category.assoc _ _ _).trans
        ((congrArg ((squaresRowsIso B).hom ≫ ·) (ofSquares_map _).symm).trans
          (Category.assoc _ _ _).symm)))

/-- A label with a simplex, at a row. -/
def rowEntries : (Fin 1 → SimplexCategory)ᵒᵖ × (SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ) ⥤
    Index 2 :=
  Functor.prod' (CategoryTheory.Prod.snd _ _ ⋙ CategoryTheory.Prod.fst _ _)
    (Functor.prod' (CategoryTheory.Prod.snd _ _ ⋙ CategoryTheory.Prod.snd _ _)
      (CategoryTheory.Prod.fst _ _) ⋙ (prodOpEquiv _).inverse ⋙
      (Functor.pi' fun i : Fin 2 ↦ match i with
        | 0 => CategoryTheory.Prod.fst _ _ ⋙ Pi.eval (fun _ : Fin 1 ↦ SimplexCategory) 0
        | 1 => CategoryTheory.Prod.snd _ _ ⋙ Pi.eval (fun _ : Fin 1 ↦ SimplexCategory) 0).op)

/-- An index in the family and a label with a simplex, read as a row and a label with a
simplex of the row. -/
def swapEntries : SimplexCategoryᵒᵖ × (SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ) ⥤
    (Fin 1 → SimplexCategory)ᵒᵖ × (SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ) :=
  Functor.prod' (CategoryTheory.Prod.snd _ _ ⋙ CategoryTheory.Prod.snd _ _)
    (Functor.prod' (CategoryTheory.Prod.snd _ _ ⋙ CategoryTheory.Prod.fst _ _)
      (CategoryTheory.Prod.fst _ _ ⋙ lineFunctor.op))

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)

/-- The rows of `C`, at each height. -/
def rowsAt : (Fin 1 → SimplexCategory)ᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 1) :=
  Functor.curry.obj (rowEntries ⋙ Functor.uncurry.obj C) ⋙ Functor.curry

/-- The first stage: the columns of the total spaces of the rows. -/
def baseColumns : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 1) :=
  Functor.curry.obj
    (swapEntries ⋙ Functor.uncurry.obj (rowsAt C ⋙ constantColumnsFunctor ⋙ diagramFunctor)) ⋙
      Functor.curry

/-- The columns of `C`, at each place. -/
def columnsAt : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 1) :=
  Functor.curry.obj (swapEntries ⋙ Functor.uncurry.obj (rowsAt C ⋙ Functor.uncurry)) ⋙
    Functor.curry

/-- The first stage of the unit: each row in its total space. -/
def columnsStage : columnsAt C ⟶ baseColumns C :=
  Functor.whiskerRight (Functor.curry.map (Functor.whiskerLeft swapEntries
    (Functor.uncurry.map (Functor.whiskerLeft (rowsAt C) columnsUnitTrans)))) _

/-- The base as a family. -/
abbrev baseFamily : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) :=
  baseColumns C ⋙ rowsFunctor

/-- **The base of the undercategory taken in two stages.** -/
def doubleBase : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2 :=
  familyObj (baseFamily C)

/-- The levels of a family of simplicial spaces, its index first. -/
abbrev levelsDiagram (T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 1)) :
    Index 2 ⥤ SSet.{0} :=
  entries ⋙ Functor.uncurry.obj (T ⋙ Functor.uncurry)

/-- The entries of an index. -/
def entriesPlace (d : Index 2) :
    ((entries ⋙ swapEntries ⋙ rowEntries).obj d).2.unop ≅ d.2.unop :=
  Pi.isoMk fun i ↦ match i with
    | 0 => Iso.refl _
    | 1 => Iso.refl _

/-- An index, entry by entry. -/
def entriesIso : 𝟭 (Index 2) ≅ entries ⋙ swapEntries ⋙ rowEntries :=
  NatIso.ofComponents (fun d ↦ Iso.prod (Iso.refl d.1) (entriesPlace d).op)
    fun {d d'} u ↦ by
      refine Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm) ?_
      refine Quiver.Hom.unop_inj (funext fun i ↦ ?_)
      fin_cases i
      · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)
      · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)

/-- Currying twice and back changes nothing. -/
def doubleCurryIso {J K : Type} [Category.{0} J] [Category.{0} K] 
    (Y : J × (SegalGamma × K) ⥤ SSet.{0}) :
    Functor.uncurry.obj ((Functor.curry.obj Y ⋙ Functor.curry) ⋙ Functor.uncurry) ≅ Y :=
  Functor.uncurry.mapIso (Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ Functor.currying.counitIso ≪≫ Functor.rightUnitor _) ≪≫
      Functor.currying.counitIso.app Y

/-- A bisimplicial space is the levels of its columns. -/
def columnsIso : C ≅ Functor.curry.obj (levelsDiagram (columnsAt C)) :=
  Functor.currying.unitIso.app C ≪≫ Functor.curry.mapIso
    (Functor.isoWhiskerRight entriesIso (Functor.uncurry.obj C) ≪≫
      Functor.isoWhiskerLeft (entries ⋙ swapEntries)
        (doubleCurryIso (rowEntries ⋙ Functor.uncurry.obj C)).symm ≪≫
      Functor.isoWhiskerLeft entries
        (doubleCurryIso (swapEntries ⋙ Functor.uncurry.obj (rowsAt C ⋙ Functor.uncurry))).symm)

/-- **The cells in the base.** -/
def doubleUnit : C ⟶ doubleBase C :=
  (columnsIso C).hom ≫ Functor.curry.map (Functor.whiskerLeft entries (Functor.uncurry.map
    (Functor.whiskerRight (columnsStage C) Functor.uncurry ≫
      Functor.whiskerLeft (baseColumns C) rowsUnitTrans)))

/-- A functor to simplicial spaces with one direction is symmetric monoidal as soon as its lines
are Segal spaces and its Segal maps are weak equivalences. -/
theorem isSymmetricMonoidal_of_lines {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}
    (hs : ∀ r, IsNUpleSegal (B.obj r))
    (hm : ∀ (m : ℕ) (k : (Fin 1 → SimplexCategory)ᵒᵖ), IsWeakEquivalence
      (Limits.Pi.lift fun β : Fin m ↦ (B.map (SegalGamma.segalMorphism m β)).app k)) :
    IsSymmetricMonoidal B := by
  refine ⟨fun r ↦ ⟨hs r, fun i k l ↦ ?_⟩, hm⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  have : IsIso ((freezeFunctor (0 : Fin 1) k).map (toZero l)) := (isIso_pi_iff _).2 fun j ↦ by
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact inferInstanceAs (IsIso (𝟙 (⦋0⦌ : SimplexCategory)))
  exact @isWeakEquivalence_of_isIso _ _ _
    (Functor.map_isIso (B.obj r) ((freezeFunctor (0 : Fin 1) k).map (toZero l)).op)

variable {C}

/-- The indices of the row at a height. -/
abbrev rowAtPlace (s : SimplexCategory) :
    (Fin 1 → SimplexCategory) ⥤ (Fin 2 → SimplexCategory) :=
  Functor.pi' ![Pi.eval (fun _ : Fin 1 ↦ SimplexCategory) 0, (Functor.const _).obj s]

/-- The indices of the column at a place. -/
abbrev columnAtPlace (n : SimplexCategory) :
    (Fin 1 → SimplexCategory) ⥤ (Fin 2 → SimplexCategory) :=
  Functor.pi' ![(Functor.const _).obj n, Pi.eval (fun _ : Fin 1 ↦ SimplexCategory) 0]

/-- The row at a height, at one label. -/
def rowsAtIso (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)
    (s : (Fin 1 → SimplexCategory)ᵒᵖ) (r : SegalGamma) :
    ((rowsAt C).obj s).obj r ≅ (rowAtPlace (s.unop 0)).op ⋙ C.obj r :=
  NatIso.ofComponents (fun a ↦ (C.obj r).mapIso (Iso.op (Pi.isoMk fun i ↦ match i with
    | 0 => Iso.refl _
    | 1 => Iso.refl _))) fun {a b} u ↦ by
      change ((C.map (𝟙 r)).app _ ≫ (C.obj r).map _) ≫ (C.obj r).map _ =
        (C.obj r).map _ ≫ (C.obj r).map _
      rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp, ← Functor.map_comp,
        ← Functor.map_comp]
      refine congrArg (C.obj r).map (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
      fin_cases i
      · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)
      · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)

/-- The column at a place, at one label. -/
def columnsAtIso (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (n : SimplexCategoryᵒᵖ)
    (r : SegalGamma) :
    ((columnsAt C).obj n).obj r ≅ (columnAtPlace n.unop).op ⋙ C.obj r :=
  NatIso.ofComponents (fun a ↦ (C.obj r).mapIso (Iso.op (Pi.isoMk fun i ↦ match i with
    | 0 => Iso.refl _
    | 1 => Iso.refl _))) fun {a b} u ↦ by
      change (((C.map (𝟙 r)).app _ ≫ (C.obj r).map _) ≫
          ((C.map (𝟙 r)).app _ ≫ (C.obj r).map _) ≫ (C.map (𝟙 r)).app _ ≫ (C.obj r).map _) ≫
            (C.obj r).map _ = (C.obj r).map _ ≫ (C.obj r).map _
      simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
        ← Functor.map_comp]
      refine congrArg (C.obj r).map (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
      fin_cases i
      · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)
      · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)

/-- The rows of a target form symmetric monoidal Segal spaces. -/
theorem isSymmetricMonoidal_rowsAt (hC : IsTarget C) (s : (Fin 1 → SimplexCategory)ᵒᵖ) :
    IsSymmetricMonoidal ((rowsAt C).obj s) :=
  isSymmetricMonoidal_of_lines (fun r i k ↦ by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have e : sliceFunctor (0 : Fin 1) k ⋙ rowAtPlace (s.unop 0) =
        sliceFunctor (0 : Fin 2) ((rowAtPlace (s.unop 0)).obj k) :=
      Functor.pi_ext _ _ fun j ↦ by fin_cases j <;> rfl
    refine IsSegalSpace.of_iso (Functor.isoWhiskerLeft (sliceFunctor 0 k).op
      (rowsAtIso C s r)).symm ?_
    change IsSegalSpace ((sliceFunctor (0 : Fin 1) k ⋙ rowAtPlace (s.unop 0)).op ⋙ C.obj r)
    rw [e]
    exact hC.segal r 0 _) fun m k ↦ by
    have e : ∀ β : Fin m, (((rowsAt C).obj s).map (SegalGamma.segalMorphism m β)).app k =
        (C.map (SegalGamma.segalMorphism m β)).app
          (rowEntries.obj (s, ((m : SegalGamma), k))).2 := fun β ↦ by
      change (C.map (SegalGamma.segalMorphism m β)).app _ ≫
        (C.obj ((1 : ℕ) : SegalGamma)).map (rowEntries.map (X := (s, ((m : SegalGamma), k)))
          (Y := (s, (((1 : ℕ) : SegalGamma), k)))
          (𝟙 s, (SegalGamma.segalMorphism m β, 𝟙 k))).2 = _
      have hi : (rowEntries.map (X := (s, ((m : SegalGamma), k)))
          (Y := (s, (((1 : ℕ) : SegalGamma), k)))
          (𝟙 s, (SegalGamma.segalMorphism m β, 𝟙 k))).2 = 𝟙 _ :=
        Quiver.Hom.unop_inj (funext fun i ↦ by fin_cases i <;> rfl)
      exact (congrArg (fun v ↦ (C.map (SegalGamma.segalMorphism m β)).app _ ≫
        (C.obj ((1 : ℕ) : SegalGamma)).map v) hi).trans
          ((congrArg (_ ≫ ·) ((C.obj ((1 : ℕ) : SegalGamma)).map_id _)).trans (Category.comp_id _))
    rw [funext e]
    exact hC.special m _

/-- The columns of a target form symmetric monoidal Segal spaces. -/
theorem isSymmetricMonoidal_columnsAt (hC : IsTarget C) (n : SimplexCategoryᵒᵖ) :
    IsSymmetricMonoidal ((columnsAt C).obj n) :=
  isSymmetricMonoidal_of_lines (fun r i k ↦ by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have e : sliceFunctor (0 : Fin 1) k ⋙ columnAtPlace n.unop =
        sliceFunctor (1 : Fin 2) ((columnAtPlace n.unop).obj k) :=
      Functor.pi_ext _ _ fun j ↦ by fin_cases j <;> rfl
    refine IsSegalSpace.of_iso (Functor.isoWhiskerLeft (sliceFunctor 0 k).op
      (columnsAtIso C n r)).symm ?_
    change IsSegalSpace ((sliceFunctor (0 : Fin 1) k ⋙ columnAtPlace n.unop).op ⋙ C.obj r)
    rw [e]
    exact hC.segal r 1 _) fun m k ↦ by
    have e : ∀ β : Fin m, (((columnsAt C).obj n).map (SegalGamma.segalMorphism m β)).app k =
        (C.map (SegalGamma.segalMorphism m β)).app
          ((swapEntries ⋙ rowEntries).obj (n, ((m : SegalGamma), k))).2 := fun β ↦ by
      let G := Functor.uncurry.obj C
      change G.map _ ≫ G.map _ ≫ G.map _ = _
      rw [← G.map_comp, ← G.map_comp]
      let d : Index 2 := (swapEntries ⋙ rowEntries).obj (n, ((m : SegalGamma), k))
      let d' : Index 2 := (swapEntries ⋙ rowEntries).obj (n, (((1 : ℕ) : SegalGamma), k))
      let v : d ⟶ d' := (SegalGamma.segalMorphism m β, 𝟙 d.2)
      refine (congrArg G.map (show _ = v from Prod.ext ?_ ?_)).trans
        ((congrArg ((C.map (SegalGamma.segalMorphism m β)).app d.2 ≫ ·)
          ((C.obj ((1 : ℕ) : SegalGamma)).map_id _)).trans (Category.comp_id _))
      · exact (Category.id_comp _).trans (Category.comp_id _)
      · refine Quiver.Hom.unop_inj (funext fun i ↦ ?_)
        fin_cases i
        · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)
        · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)
    rw [funext e]
    exact hC.special m _

/-- Restriction of squares to triangles at the first row is injective. -/
theorem mono_baseUnit_app (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1) (r : ℕ)
    (n : SimplexCategory) :
    Mono (((baseUnit B).app (r : SegalGamma)).app (op (lineFunctor.obj n))) := by
  let g : ⦋0⦌ ⟶ n := SimplexCategory.const ⦋0⦌ n 0
  have hb : IsBelow (𝟙 n) g := fun _ _ ↦ Nat.zero_le _
  suffices h : Mono (((baseUnit B).app (r : SegalGamma)).app (op (lineFunctor.obj n)) ≫
      restrict (constantColumns B) r (𝟙 n) g hb) from
    mono_of_mono _ (restrict (constantColumns B) r (𝟙 n) g hb)
  have e := congrArg
    (((squaresIso B).hom.app (r : SegalGamma)).app (op (lineFunctor.obj n)) ≫ ·)
    (ofSquares_restrict (constantColumns B) r (𝟙 n) g hb)
  have : IsIso ((initFunctor 1).map (planeHom (𝟙 n) g)) := (isIso_pi_iff _).2 fun j ↦ by
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact inferInstanceAs (IsIso (𝟙 n))
  have hi : Mono (((constantColumns B).obj (r : SegalGamma)).map (planeHom (𝟙 n) g).op) :=
    @IsIso.mono_of_iso _ _ _ _ _
      (Functor.map_isIso (B.obj (r : SegalGamma)) ((initFunctor 1).map (planeHom (𝟙 n) g)).op)
  refine ((Category.assoc _ _ _).trans e).symm ▸ ?_
  exact mono_comp' inferInstance (mono_comp' hi
    (mono_toLevels_app (constantColumns B) r (op (pairIndex n ⦋0⦌))))

variable (C)

/-- A composite at one level. -/
theorem app_comp_app {J K : Type} [Category.{0} J] [Category.{0} K] {X Y W : J ⥤ K ⥤ SSet.{0}}
    (a : X ⟶ Y) (b : Y ⟶ W) (j : J) (l : K) :
    ((a ≫ b).app j).app l = (a.app j).app l ≫ (b.app j).app l :=
  rfl

/-- The two stages of a unit at one level, over variable families. -/
theorem levelsUnit_app {T T' : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 1)}
    (σ : T ⟶ T') (r : ℕ) (k : (Fin 2 → SimplexCategory)ᵒᵖ) :
    ((Functor.curry.map (Functor.whiskerLeft entries (Functor.uncurry.map
        (Functor.whiskerRight σ Functor.uncurry ≫ Functor.whiskerLeft T' rowsUnitTrans)))).app
          (r : SegalGamma)).app k =
      ((σ.app (op (k.unop 0))).app (r : SegalGamma)).app (op (lineFunctor.obj (k.unop 1))) ≫
        ((rowsUnit (T'.obj (op (k.unop 0)))).app (r : SegalGamma)).app
          (op (lineFunctor.obj (k.unop 1))) :=
  rfl

/-- The unit at one level: an entrywise identification, then the two stages. -/
theorem doubleUnit_app (r : ℕ) (k : (Fin 2 → SimplexCategory)ᵒᵖ) :
    ((doubleUnit C).app (r : SegalGamma)).app k =
      ((columnsIso C).hom.app (r : SegalGamma)).app k ≫
        (((columnsStage C).app (op (k.unop 0))).app (r : SegalGamma)).app
            (op (lineFunctor.obj (k.unop 1))) ≫
          ((rowsUnit ((baseColumns C).obj (op (k.unop 0)))).app (r : SegalGamma)).app
            (op (lineFunctor.obj (k.unop 1))) :=
  Eq.trans (app_comp_app (columnsIso C).hom _ (r : SegalGamma) k)
    (congrArg (_ ≫ ·) (levelsUnit_app (columnsStage C) r k))

/-- The first stage is the unit of the row. -/
theorem columnsStage_app (n : SimplexCategoryᵒᵖ) (r : SegalGamma)
    (s : (Fin 1 → SimplexCategory)ᵒᵖ) :
    (((columnsStage C).app n).app r).app s =
      ((baseUnit ((rowsAt C).obj s)).app r).app (op (lineFunctor.obj n.unop)) :=
  rfl

/-- The unit is injective on every level. -/
theorem mono_doubleUnit_app (r : ℕ) (k : (Fin 2 → SimplexCategory)ᵒᵖ) :
    Mono (((doubleUnit C).app (r : SegalGamma)).app k) := by
  rw [doubleUnit_app, columnsStage_app]
  exact mono_comp' inferInstance (mono_comp'
    (mono_baseUnit_app ((rowsAt C).obj (op (lineFunctor.obj (k.unop 1)))) r (k.unop 0))
    (mono_rowsUnit_app ((baseColumns C).obj (op (k.unop 0))) r (k.unop 1)))

variable {C}

/-- A levelwise weak equivalence of functors with Kan levels is one of total simplicial spaces. -/
theorem isWeakEquivalence_diagramMap {A B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (α : A ⟶ B)
    (hα : ∀ d, IsWeakEquivalence ((Functor.uncurry.map α).app d))
    (hA : ∀ d, SSet.KanComplex ((Functor.uncurry.obj A).obj d))
    (hB : ∀ d, SSet.KanComplex ((Functor.uncurry.obj B).obj d))
    (x : SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((Codiagonal.diagramMap α).app x) := by
  refine (Bridge.isWeakEquivalence_iff _).1 (Canon.mapSpace.isWeakEquivalence_postcomp_of_levelwise
    ?_ (Canon.InjectiveReplacement.isInjectivelyFibrant hA)
    (Canon.InjectiveReplacement.isInjectivelyFibrant hB) _)
  intro d
  have hu := fun (Y : Index 2 ⥤ SSet.{0}) ↦ (Bridge.isWeakEquivalence_iff _).1
    (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit Y d)
  have e : (Canon.InjectiveReplacement.unit (Functor.uncurry.obj A)).app d ≫ (modelMap α).app d =
      (Functor.uncurry.map α).app d ≫
        (Canon.InjectiveReplacement.unit (Functor.uncurry.obj B)).app d :=
    NatTrans.congr_app (Canon.InjectiveReplacement.unit_map (Functor.uncurry.map α)) d
  exact (Bridge.isWeakEquivalence_iff _).2 ((hu _).of_comp_left (e ▸ (hα d).comp (hu _)))

/-- The levels of the first stage are Kan complexes. -/
theorem kanComplex_baseColumns (hC : IsTarget C) (n : SimplexCategoryᵒᵖ) (r : SegalGamma)
    (s : (Fin 1 → SimplexCategory)ᵒᵖ) : SSet.KanComplex ((((baseColumns C).obj n).obj r).obj s) :=
  kanComplex_obj (isTarget_constantColumns (isSymmetricMonoidal_rowsAt hC s))
    (r, op (lineFunctor.obj n.unop))

/-- The unit is a weak equivalence on every level. -/
theorem isWeakEquivalence_doubleUnit (hC : IsTarget C) (r : ℕ)
    (k : (Fin 2 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (((doubleUnit C).app (r : SegalGamma)).app k) := by
  let n : SimplexCategoryᵒᵖ := op (k.unop 0)
  let x : SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ :=
    ((r : SegalGamma), op (lineFunctor.obj (k.unop 1)))
  let α := (columnsStage C).app n
  have hcols := isSymmetricMonoidal_columnsAt hC n
  have hα : ∀ d : Index 2,
      IsWeakEquivalence ((Functor.uncurry.map (rowsFunctor.map α)).app d) := fun d ↦
    isWeakEquivalence_baseUnit (isSymmetricMonoidal_rowsAt hC _) d.1 _
  have h := (isWeakEquivalence_rowsUnit hcols x.1 x.2).comp
    (isWeakEquivalence_diagramMap (rowsFunctor.map α) hα
      (fun d ↦ (isTarget_constantRows hcols).kan d)
      (fun d ↦ kanComplex_baseColumns hC n d.1 _) x)
  have e : ((Functor.uncurry.map α).app x ≫
      (unitDiagram (rowsUnit ((baseColumns C).obj n))).app x) =
      (unitDiagram (rowsUnit ((columnsAt C).obj n))).app x ≫
        (Codiagonal.diagramMap (rowsFunctor.map α)).app x :=
    NatTrans.congr_app (rowsUnitTrans.naturality α) x
  rw [doubleUnit_app]
  exact (isWeakEquivalence_of_isIso _).comp ((congrArg IsWeakEquivalence
    ((uncurry_comp_unitDiagram_app α (rowsUnit ((baseColumns C).obj n)) x).symm.trans e)).mpr h)

/-- **The base maps back to the model**, extending the unit of the model. -/
theorem exists_doubleUnit_retraction (hC : IsTarget C) :
    ∃ g : doubleBase C ⟶ Functor.curry.obj (model C),
      doubleUnit C ≫ g = FusionFieldTheory.Extension.modelUnit C := by
  let i := Functor.uncurry.map (doubleUnit C)
  have : ∀ d, Mono (i.app d) := fun d ↦ mono_doubleUnit_app C d.1 d.2
  obtain ⟨v, hv⟩ := CobordismLow.Local.isInjectivelyFibrant_model hC i
    (NatTrans.mono_of_mono_app _)
    (fun d ↦ (Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_doubleUnit hC d.1 d.2))
    (Canon.InjectiveReplacement.unit (Functor.uncurry.obj C))
  refine ⟨Functor.currying.unitIso.hom.app (doubleBase C) ≫ Functor.curry.map v, ?_⟩
  rw [FusionFieldTheory.Extension.modelUnit, ← hv, Functor.map_comp]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Functor.curry.map v)
    (Functor.currying.unitIso.hom.naturality (doubleUnit C))).trans (Category.assoc _ _ _))

end FusionFieldTheory.CosliceTwo
