import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.ColumnAdjunction
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Postcomp

/-!
# Exponentials by simplicial sets in the second index

At an index the exponential of a diagram by a simplicial set in the second index is the space of
maps from that simplicial set into the power, by the second entry, of the column at the first
entry. The identification is natural in all three.

## Main definitions

* `HigherFusion.columnPower`: the power of a column at an index.
* `HigherFusion.expLevelIso`: the identification.

## Main results

* `HigherFusion.expLevelIso_pre`, `HigherFusion.expLevelIso_map`,
  `HigherFusion.expLevelIso_naturality`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

attribute [local instance] Functor.functorCategoryMonoidalClosed

namespace HigherFusion

open Canon Canon.SimplicialSpace HigherFusion.Condensation

/-- An index of the column at the first entry, over an index. -/
def cellHom (k : MultiSimplex 2) {b : SimplexCategory} (β : b ⟶ k 1) :
    (columnIndex (k 0)).obj b ⟶ k := fun j ↦
  match j with
  | 0 => 𝟙 (k 0)
  | 1 => β

theorem cellHom_naturality {k : MultiSimplex 2} {b b' : SimplexCategory} (θ : b' ⟶ b)
    (β : b ⟶ k 1) : (columnIndex (k 0)).map θ ≫ cellHom k β = cellHom k (θ ≫ β) := by
  funext j
  match j with
  | 0 => exact Category.id_comp (𝟙 (k 0))
  | 1 => rfl

theorem columnIndexMap_cellHom {k' k : MultiSimplex 2} (g : k' ⟶ k) {b : SimplexCategory}
    (β : b ⟶ k' 1) :
    (columnIndexMap (g 0)).app b ≫ cellHom k (β ≫ g 1) = cellHom k' β ≫ g := by
  funext j
  match j with
  | 0 => exact (Category.comp_id (g 0)).trans (Category.id_comp (g 0)).symm
  | 1 => exact Category.id_comp (β ≫ g 1)

/-- The part of a map of indices in the first entry. -/
def firstPart {k' k : MultiSimplex 2} (u : k' ⟶ k) :
    k' ⟶ (columnIndex (k 0)).obj (k' 1) := fun j ↦
  match j with
  | 0 => u 0
  | 1 => 𝟙 (k' 1)

theorem firstPart_cellHom {k' k : MultiSimplex 2} (u : k' ⟶ k) :
    firstPart u ≫ cellHom k (u 1) = u := by
  funext j
  match j with
  | 0 => exact Category.comp_id (u 0)
  | 1 => exact Category.id_comp (u 1)

theorem firstPart_cellHom_self (k : MultiSimplex 2) {b : SimplexCategory} (β : b ⟶ k 1) :
    firstPart (cellHom k β) = 𝟙 _ := by
  funext j
  match j with
  | 0 => rfl
  | 1 => rfl

theorem comp_firstPart {k'' k' k : MultiSimplex 2} (v : k'' ⟶ k') (u : k' ⟶ k) :
    v ≫ firstPart u = firstPart (v ≫ u) ≫ (columnIndex (k 0)).map (v 1) := by
  funext j
  match j with
  | 0 => exact (Category.comp_id (v 0 ≫ u 0)).symm
  | 1 => exact (Category.comp_id (v 1)).trans (Category.id_comp (v 1)).symm

variable (X : MultiSimplicialSpace.{0} 2) (K : SSet.{0}) (k : MultiSimplex 2)

/-- The power of the column at the first entry by the second entry. -/
noncomputable abbrev columnPower : SimplicialSpace.{0} :=
  (innerColumn X (k 0)).power (Δ[(k 1).len] : SSet.{0})

/-- The maps out of the product with a simplicial set and a representable diagram are maps of the
column. -/
noncomputable def columnMaps :
    mapSpace (innerCylinder K ⊗ mapSpace.uliftCorep.{0} (op k)) X ≅
      mapSpace (discreteSpace ((SSet.stdSimplex.obj (k 1) : SSet.{0}) ⊗ K)) (innerColumn X (k 0)) :=
  NatIso.ofComponents (fun l ↦ Equiv.toIso
    { toFun := fun f ↦
        { app := fun b ↦
            { app := fun m ↦ ↾fun x ↦ (f.app (op ((columnIndex (k 0)).obj b.unop))).app m
                ((x.1.2, ⟨(cellHom k (SSet.stdSimplex.objEquiv x.1.1)).op⟩), x.2)
              naturality := fun m m' φ ↦ by
                ext x
                exact NatTrans.naturality_apply (f.app (op ((columnIndex (k 0)).obj b.unop))) φ
                  (((x.1.2, ULift.up (cellHom k (SSet.stdSimplex.objEquiv x.1.1)).op), x.2) :
                    (K.obj b × ULift.{0} (op k ⟶ op ((columnIndex (k 0)).obj b.unop))) ×
                      (SSet.stdSimplex.obj l.unop : SSet.{0}).obj m) }
          naturality := fun b b' θ ↦ by
            refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
            refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
              (f.naturality ((columnIndex (k 0)).map θ.unop).op) m) _)
            refine congrArg ((f.app _).app m) (Prod.ext (Prod.ext rfl (ULift.ext _ _ ?_)) rfl)
            exact congrArg Quiver.Hom.op (cellHom_naturality θ.unop _).symm }
      invFun := fun f ↦
        { app := fun k' ↦
            { app := fun m ↦ ↾fun x ↦ (X.map (firstPart x.1.2.down.unop).op).app m
                ((f.app (op (k'.unop 1))).app m
                  (((SSet.stdSimplex.objEquiv.symm (x.1.2.down.unop 1), x.1.1), x.2) :
                    ((SSet.stdSimplex.obj (k 1) : SSet.{0}).obj (op (k'.unop 1)) ×
                      K.obj (op (k'.unop 1))) × (SSet.stdSimplex.obj l.unop : SSet.{0}).obj m))
              naturality := fun m m' φ ↦ by
                ext x
                refine Eq.trans ?_ (NatTrans.naturality_apply (X.map (firstPart x.1.2.down.unop).op)
                  φ _)
                exact congrArg ((X.map (firstPart x.1.2.down.unop).op).app m')
                  (NatTrans.naturality_apply (f.app (op (k'.unop 1))) φ
                    (((SSet.stdSimplex.objEquiv.symm (x.1.2.down.unop 1), x.1.1), x.2) :
                    ((SSet.stdSimplex.obj (k 1) : SSet.{0}).obj (op (k'.unop 1)) ×
                      K.obj (op (k'.unop 1))) × (SSet.stdSimplex.obj l.unop : SSet.{0}).obj m)) }
          naturality := fun k' k'' v ↦ by
            refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
            have h := ConcreteCategory.congr_hom (NatTrans.congr_app
              (f.naturality (v.unop 1).op) m)
                (((SSet.stdSimplex.objEquiv.symm (x.1.2.down.unop 1), x.1.1), x.2) :
                    ((SSet.stdSimplex.obj (k 1) : SSet.{0}).obj (op (k'.unop 1)) ×
                      K.obj (op (k'.unop 1))) × (SSet.stdSimplex.obj l.unop : SSet.{0}).obj m)
            refine Eq.trans (congrArg ((X.map (firstPart _).op).app m) h) ?_
            refine (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp
              ((columnIndex (k 0)).map (v.unop 1)).op (firstPart _).op) m) _).symm.trans ?_
            refine (congrArg (fun e ↦ (X.map (Quiver.Hom.op e)).app m _)
              (comp_firstPart v.unop x.1.2.down.unop).symm).trans ?_
            exact ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp
              (firstPart x.1.2.down.unop).op v) m) _ }
      left_inv := fun f ↦ NatTrans.ext (funext fun k' ↦ SSet.hom_ext fun m ↦
        ConcreteCategory.hom_ext _ _ fun x ↦ by
          refine (ConcreteCategory.congr_hom (NatTrans.congr_app
            (f.naturality (firstPart x.1.2.down.unop).op) m) _).symm.trans ?_
          refine congrArg ((f.app k').app m) (Prod.ext (Prod.ext ?_ (ULift.ext _ _ ?_)) rfl)
          · exact ConcreteCategory.congr_hom (K.map_id (op (k'.unop 1))) x.1.1
          · exact congrArg Quiver.Hom.op (firstPart_cellHom x.1.2.down.unop))
      right_inv := fun f ↦ NatTrans.ext (funext fun b ↦ SSet.hom_ext fun m ↦
        ConcreteCategory.hom_ext _ _ fun x ↦ by
          refine (congrArg (fun e ↦ (X.map (Quiver.Hom.op e)).app m _)
            (firstPart_cellHom_self k (SSet.stdSimplex.objEquiv x.1.1))).trans ?_
          exact ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_id _) m) _) })
    fun _ ↦ rfl

/-- **The exponential at an index** is maps into the power of the column. -/
noncomputable def expLevelIso :
    (diagramExp (innerCylinder K) X).obj (op k) ≅
      mapSpace (discreteSpace K) (columnPower X k) :=
  (mapSpace.evalUliftCorep (op k) _).symm ≪≫ mapSpace.diagramExpIso _ _ X ≪≫ columnMaps X K k ≪≫
    (powerIso _ K (innerColumn X (k 0))).symm

variable {X K k}

/-- Composition of maps into a power. -/
theorem powerIso_map {Y Y' : SimplicialSpace.{0}} (f : Y ⟶ Y') (P K : SSet.{0}) :
    mapSpace.postcomp (discreteSpace K) ((ihom (discreteSpace P)).map f) ≫
        (powerIso P K Y').hom =
      (powerIso P K Y).hom ≫ mapSpace.postcomp (discreteSpace (P ⊗ K)) f := by
  rw [powerIso, powerIso, Iso.trans_hom, Iso.trans_hom, reassoc_of% diagramExpIso_map,
    Category.assoc]
  rfl

/-- Restriction of maps into powers along maps of exponents. -/
theorem powerIso_pre {P' P : SSet.{0}} (c : P' ⟶ P) (K : SSet.{0}) (Y : SimplicialSpace.{0}) :
    mapSpace.postcomp (discreteSpace K) ((MonoidalClosed.pre (discreteSpaceMap c)).app Y) ≫
        (powerIso P' K Y).hom =
      (powerIso P K Y).hom ≫ mapSpace.precomp (discreteSpaceMap (c ▷ K)) Y := by
  rw [powerIso, powerIso, Iso.trans_hom, Iso.trans_hom,
    reassoc_of% mapSpace.diagramExpIso_postcomp, Category.assoc, mapSpace.isoOfIso_hom,
    mapSpace.isoOfIso_hom, ← mapSpace.precomp_comp, ← mapSpace.precomp_comp]
  exact congrArg (fun φ ↦ _ ≫ mapSpace.precomp φ Y) (NatTrans.ext (funext fun _ ↦ rfl))

/-- The identification is natural in the simplicial set. -/
@[reassoc]
theorem expLevelIso_pre {K' : SSet.{0}} (c : K' ⟶ K) :
    ((MonoidalClosed.pre (innerCylinderMap c)).app X).app (op k) ≫ (expLevelIso X K' k).hom =
      (expLevelIso X K k).hom ≫ mapSpace.precomp (discreteSpaceMap c) (columnPower X k) := by
  have h₁ : ((MonoidalClosed.pre (innerCylinderMap c)).app X).app (op k) ≫
      (mapSpace.evalUliftCorep (op k) _).inv = (mapSpace.evalUliftCorep (op k) _).inv ≫
        mapSpace.postcomp _ ((MonoidalClosed.pre (innerCylinderMap c)).app X) := by
    rw [Iso.comp_inv_eq, Category.assoc, mapSpace.postcomp_evalUliftCorep, Iso.inv_hom_id_assoc]
  have h₂ : mapSpace.precomp (innerCylinderMap c ▷ mapSpace.uliftCorep.{0} (op k)) X ≫
      (columnMaps X K' k).hom =
        (columnMaps X K k).hom ≫ mapSpace.precomp (discreteSpaceMap
          ((SSet.stdSimplex.obj (k 1) : SSet.{0}) ◁ c)) (innerColumn X (k 0)) :=
    SSet.hom_ext fun _ ↦ rfl
  simp only [expLevelIso, Iso.trans_hom, Iso.symm_hom]
  rw [reassoc_of% h₁, reassoc_of% mapSpace.diagramExpIso_postcomp, reassoc_of% h₂,
    Category.assoc, Category.assoc, Category.assoc]
  refine congrArg (fun t ↦ _ ≫ _ ≫ _ ≫ t) ?_
  rw [Iso.comp_inv_eq, Category.assoc, powerIso_precomp, Iso.inv_hom_id_assoc]

/-- The identification is natural in the diagram. -/
@[reassoc]
theorem expLevelIso_map {Y : MultiSimplicialSpace.{0} 2} (f : X ⟶ Y) :
    ((ihom (innerCylinder K)).map f).app (op k) ≫ (expLevelIso Y K k).hom =
      (expLevelIso X K k).hom ≫ mapSpace.postcomp (discreteSpace K)
        ((ihom _).map (Functor.whiskerLeft (columnIndex (k 0)).op f)) := by
  have h₁ : ((ihom (innerCylinder K)).map f).app (op k) ≫
      (mapSpace.evalUliftCorep (op k) _).inv = (mapSpace.evalUliftCorep (op k) _).inv ≫
        mapSpace.postcomp _ ((ihom (innerCylinder K)).map f) := by
    rw [Iso.comp_inv_eq, Category.assoc, mapSpace.postcomp_evalUliftCorep, Iso.inv_hom_id_assoc]
  have h₂ : mapSpace.postcomp (innerCylinder K ⊗ mapSpace.uliftCorep.{0} (op k)) f ≫
      (columnMaps Y K k).hom = (columnMaps X K k).hom ≫
        mapSpace.postcomp _ (Functor.whiskerLeft (columnIndex (k 0)).op f) :=
    SSet.hom_ext fun _ ↦ rfl
  simp only [expLevelIso, Iso.trans_hom, Iso.symm_hom]
  rw [reassoc_of% h₁, reassoc_of% diagramExpIso_map, reassoc_of% h₂, Category.assoc,
    Category.assoc, Category.assoc]
  refine congrArg (fun t ↦ _ ≫ _ ≫ _ ≫ t) ?_
  rw [Iso.comp_inv_eq, Category.assoc, powerIso_map, Iso.inv_hom_id_assoc]

/-- The identification is natural in the index. -/
@[reassoc]
theorem expLevelIso_naturality {k' : MultiSimplex 2} (g : k' ⟶ k) :
    (diagramExp (innerCylinder K) X).map g.op ≫ (expLevelIso X K k').hom =
      (expLevelIso X K k).hom ≫ mapSpace.postcomp (discreteSpace K)
        ((ihom _).map (innerColumnMap X (g 0)) ≫
          (MonoidalClosed.pre (discreteSpaceMap (SSet.stdSimplex.map (g 1)))).app _) := by
  have h₁ : (diagramExp (innerCylinder K) X).map g.op ≫
      (mapSpace.evalUliftCorep (op k') _).inv = (mapSpace.evalUliftCorep (op k) _).inv ≫
        mapSpace.precomp (mapSpace.uliftCorepMap g.op) _ := by
    rw [Iso.comp_inv_eq, Category.assoc, mapSpace.precomp_uliftCorepMap, Iso.inv_hom_id_assoc]
  have h₂ : mapSpace.precomp (innerCylinder K ◁ mapSpace.uliftCorepMap.{0} g.op) X ≫
      (columnMaps X K k').hom = (columnMaps X K k).hom ≫
        mapSpace.postcomp _ (innerColumnMap X (g 0)) ≫ mapSpace.precomp (discreteSpaceMap
          ((SSet.stdSimplex.map (g 1) : (SSet.stdSimplex.obj (k' 1) : SSet.{0}) ⟶ _) ▷ K))
            (innerColumn X (k' 0)) := by
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun f ↦ NatTrans.ext (funext fun b ↦
      SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
      (f.naturality ((columnIndexMap (g 0)).app b.unop).op) m) _)
    refine congrArg ((f.app _).app m) (Prod.ext (Prod.ext ?_ (ULift.ext _ _ ?_)) rfl)
    · exact (ConcreteCategory.congr_hom (K.map_id b) _).symm
    · exact congrArg Quiver.Hom.op (columnIndexMap_cellHom g _).symm
  simp only [expLevelIso, Iso.trans_hom, Iso.symm_hom]
  rw [reassoc_of% h₁, reassoc_of% mapSpace.diagramExpIso_precomp, reassoc_of% h₂,
    Category.assoc, Category.assoc, Category.assoc]
  refine congrArg (fun t ↦ _ ≫ _ ≫ _ ≫ t) ?_
  rw [mapSpace.postcomp_comp, Iso.eq_inv_comp, ← Category.assoc, ← Category.assoc,
    Iso.comp_inv_eq, Category.assoc, Category.assoc, powerIso_pre, reassoc_of% powerIso_map]

end HigherFusion
