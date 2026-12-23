import Canon.CobordismProgram.Noncompact.Proofs.Oriented.CoreflectiveReindex
import Canon.HigherFusion.Ribbon.Proofs.CalculusExtension
import Canon.HigherFusion.Ribbon.Proofs.ContractibleShape
import Canon.HigherFusion.Ribbon.Proofs.ShapeFamilies
import Canon.Lemmas.HigherFusion.Ribbon.CoherentElements

/-!
# Numbers of intervals lose nothing on boxes

Coherent transformations between diagrams indexed by numbers of intervals are those of their
restrictions to boxes.  Out of a corepresented diagram both are the value at the index: the maps to
`k` may be replaced by the shape elements, whose category of elements retracts on the cells of
shape `k`, and these contract on the standard one by cones.

## Main definitions

* `HigherFusion.ShapeCell k`: the separated families of `k` intervals, as cells with operators on
  the parameters.

## Main results

* `HigherFusion.isWeakEquivalence_reindex_toIndex`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat

noncomputable section

namespace HigherFusion

/-- Separated families of `k` intervals in the three directions over a simplex. -/
def ShapeCell (k : Fin 3 → SimplexCategory) : Type :=
  Σ n : ℕ, {I : ∀ i, IntSimplex (k i).len n // ∀ i, IsSeparatedFamily (I i)}

variable {k : Fin 3 → SimplexCategory}

/-- The arrows are the operators on parameters along which the families restrict. -/
noncomputable instance ShapeCell.category : SmallCategory (ShapeCell k) where
  Hom K K' := {α : Fin (K.1 + 1) →o Fin (K'.1 + 1) // ∀ i, K.2.1 i = (K'.2.1 i).spatial α}
  id K := ⟨OrderHom.id, fun i => (IntSimplex.spatial_id (K.2.1 i)).symm⟩
  comp {K K' K''} a b := ⟨b.1.comp a.1, fun i => by
    rw [OrderHom.comp_coe, IntSimplex.spatial_comp, ← b.2 i]
    exact a.2 i⟩

/-- The cell of a shape. -/
noncomputable def ShapeCell.toBox : ShapeCell k ⥤ BoxCell where
  obj K := (⟨K.1, fun i => (k i).len, ⟨K.2.1, fun i j j' h s => K.2.2 i j j' h s⟩⟩ : Cell)
  map {K K'} a := ⟨(a.1, fun _ => OrderHom.id), fun i j s => by
    change (K'.2.1 i).a j (ExtSimplex.map a.1 s) ≤ (K.2.1 i).a j s ∧
      (K.2.1 i).b j s ≤ (K'.2.1 i).b j (ExtSimplex.map a.1 s)
    rw [a.2 i]
    exact ⟨le_rfl, le_rfl⟩⟩

variable (k)

/-- The shape elements of the cells of shape `k`. -/
noncomputable def shapeInclusion : (ShapeCell k)ᵒᵖ ⥤ (shapeElements k).Elements where
  obj K := ⟨op (ShapeCell.toBox.obj K.unop), (⟨(𝟙 _, K.unop.2.1), fun i =>
    ⟨K.unop.2.2 i, intervalsWithin_refl _⟩⟩ : ShapeElement k (ShapeCell.toBox.obj K.unop))⟩
  map a := ⟨(ShapeCell.toBox.map a.unop).op,
    ShapeElement.ext (Category.comp_id _) (funext fun i => (a.unop.2 i).symm)⟩

/-- The cell of the families of a shape element. -/
noncomputable def shapeRetraction : (shapeElements k).Elements ⥤ (ShapeCell k)ᵒᵖ where
  obj e := op ⟨e.1.unop.cell.dim, e.2.1.2, fun i => (e.2.2 i).1⟩
  map {_e e'} a := Quiver.Hom.op ⟨a.1.unop.1.1, fun i =>
    (congrArg (fun x : ShapeElement k e'.1.unop => x.1.2 i) a.2).symm⟩

/-- The shapes are coreflective among the shape elements. -/
noncomputable def shapeAdjunction : shapeInclusion k ⊣ shapeRetraction k :=
  Adjunction.mkOfUnitCounit
    { unit := { app := fun K => 𝟙 K }
      counit :=
        { app := fun e => ⟨Quiver.Hom.op ⟨(OrderHom.id, fun i => (e.2.1.1.unop i).toOrderHom),
            fun i j s => by
              change (e.2.1.2 i).a _ (ExtSimplex.map id s) ≤ _ ∧
                _ ≤ (e.2.1.2 i).b _ (ExtSimplex.map id s)
              rw [ExtSimplex.map_id]
              exact (e.2.2 i).2 j s⟩,
            ShapeElement.ext (Category.id_comp _) (funext fun i => IntSimplex.spatial_id _)⟩
          naturality := fun e e' a => CategoryOfElements.ext _ _ _ (Quiver.Hom.unop_inj
            (Subtype.ext (Prod.ext rfl (funext fun i => OrderHom.ext _ _ (funext fun j => (congrArg
              (fun x : ShapeElement k e'.1.unop => (x.1.1.unop i).toOrderHom j) a.2).symm))))) } }

/-- The standard shape. -/
noncomputable def standardShape : ShapeCell k :=
  ⟨0, fun _ => HigherTangle.standardIntervals _ 0, fun _ => isSeparatedFamily_standardIntervals⟩

/-- The cones on shapes, functorially. -/
noncomputable def shapeCone : ShapeCell k ⥤ ShapeCell k where
  obj K := ⟨K.1 + 1, fun i => coneFamily (K.2.1 i),
    fun i => isSeparatedFamily_coneFamily (K.2.2 i)⟩
  map {_ _} a := ⟨consHom a.1, fun i =>
    (congrArg coneFamily (a.2 i)).trans (coneFamily_spatial_consHom a.1 _).symm⟩
  map_id K := Subtype.ext (OrderHom.ext _ _ (funext fun j => by
    induction j using Fin.cases with
    | zero => rfl
    | succ j => rfl))
  map_comp {K K' K''} a b := Subtype.ext (OrderHom.ext _ _ (funext fun j => by
    induction j using Fin.cases with
    | zero => rfl
    | succ j => rfl))

/-- The cone contains its base. -/
noncomputable def shapeConeBase : (shapeCone k).op ⟶ 𝟭 (ShapeCell k)ᵒᵖ where
  app K := Quiver.Hom.op (Y := (shapeCone k).obj K.unop) ⟨⟨Fin.succ, fun _ _ h =>
    Fin.succ_le_succ_iff.2 h⟩, fun _ => (coneFamily_spatial_succ _).symm⟩
  naturality _ _ _ := Quiver.Hom.unop_inj (Subtype.ext rfl)

/-- The cone contains the standard shape. -/
noncomputable def shapeConeApex :
    (shapeCone k).op ⟶ (Functor.const (ShapeCell k)ᵒᵖ).obj (op (standardShape k)) where
  app K := Quiver.Hom.op (X := standardShape k) (Y := (shapeCone k).obj K.unop)
    ⟨⟨fun _ => 0, fun _ _ _ => le_rfl⟩,
      fun _ => (coneFamily_spatial_zero _ _ fun _ => rfl).symm⟩
  naturality _ _ _ := Quiver.Hom.unop_inj (Subtype.ext rfl)

/-- The standard cell with `k` intervals. -/
noncomputable def shapeBox : BoxCell :=
  ShapeCell.toBox.obj (standardShape k)

variable {k}

/-- Coherent transformations out of the maps to `k` into a space indexed by numbers of intervals
are its value at `k`. -/
theorem isWeakEquivalence_evalAt_indexMaps {Y : NUpleSimplicialSpace.{0} 3}
    (hY : ∀ l, SSet.KanComplex (Y.obj l)) :
    HigherCat.IsWeakEquivalence (coherentNat.evalAt (F := indexMaps k ⋙ discrete)
      (G := BoxCell.toIndex.op ⋙ Y) (op (shapeBox k)) (𝟙 (op k))) := by
  let G := CategoryOfElements.π (shapeElements k) ⋙ BoxCell.toIndex.op ⋙ Y
  have hunit : IsIso (shapeAdjunction k).unit := by
    have : ∀ K, IsIso ((shapeAdjunction k).unit.app K) := fun K => by
      change IsIso (𝟙 K)
      infer_instance
    exact NatIso.isIso_of_isIso_app _
  have h₁ : HigherCat.IsWeakEquivalence (coherentNat.reindex (shapeInclusion k)
      (𝟙_ ((shapeElements k).Elements ⥤ SSet.{0})) G) :=
    CobordismProgram.isWeakEquivalence_reindex_coreflective (shapeAdjunction k) _ G
      (Bridge.isWeakEquivalence_precomp
        (fun _ => isWeakEquivalence_id (𝟙_ SSet.{0})) fun _ => hY _) fun _ => hY _
  have h₂ := isWeakEquivalence_evalAt_of_contraction (shapeConeBase k) (shapeConeApex k)
    (shapeInclusion k ⋙ G) (fun _ => hY _) fun _ => by
      change HigherCat.IsWeakEquivalence (Y.map (𝟙 (op k)))
      rw [Y.map_id]
      exact HigherCat.isWeakEquivalence_id _
  have h₃ := h₁.comp h₂
  erw [coherentNat.reindex_evalAt (shapeInclusion k)] at h₃
  have : IsIso (elementsRestrict (shapeElements k) (G := BoxCell.toIndex.op ⋙ Y)) :=
    isIso_elementsRestrict (shapeElements k)
  have h₄ := (isWeakEquivalence_of_isIso
    (elementsRestrict (shapeElements k) (BoxCell.toIndex.op ⋙ Y))).comp h₃
  erw [elementsRestrict_evalAt] at h₄
  have h₅ := (isWeakEquivalence_precomp_shapeForget (k := k) hY).comp h₄
  erw [coherentNat.precomp_evalAt] at h₅
  exact h₅

/-- **Numbers of intervals lose nothing on boxes**: restriction to boxes is a weak equivalence of
coherent transformations between diagrams indexed by numbers of intervals. -/
theorem isWeakEquivalence_reindex_toIndex {Y : NUpleSimplicialSpace.{0} 3}
    (hY : ∀ l, SSet.KanComplex (Y.obj l)) (F : NUpleSimplicialSpace.{0} 3) :
    HigherCat.IsWeakEquivalence (coherentNat.reindex BoxCell.toIndex.op F Y) := by
  refine isWeakEquivalence_reindex_of_corep BoxCell.toIndex.op hY (fun e => ?_) F
  refine (isWeakEquivalence_evalAt_indexMaps (k := e.unop) hY).of_comp_right ?_
  erw [coherentNat.reindex_evalAt BoxCell.toIndex.op]
  exact (corepUniversalElement e).isWeakEquivalence_evalAt Y

end HigherFusion

end
