import Canon.CobordismLow.DimensionOne.Proofs.Circles.SlabOpen
import Canon.CobordismLow.DimensionOne.Proofs.Circles.Insert
import Canon.CobordismLow.Structured.Proofs.One.Circles.Setting
import Canon.CobordismLow.Structured.Proofs.Stage.Insertion

/-!
# Cuts inserted in families with fields

A valid cut set of a family with fields of any kind is inserted in its grid, with the same field,
naturally in maps of labels and intervals and in forgetting cuts: an insertion system of the
valid cut sets in those on slab open families.

## Main definitions

* `CobordismLow.DimensionOne.FieldCuts.validPart`: the families on which a cut set is valid.
* `CobordismLow.DimensionOne.FieldCuts.insertField`: a family with fields with cuts inserted.
* `CobordismLow.DimensionOne.FieldCuts.insertion`: the insertion system.
-/

open CategoryTheory Simplicial Opposite HigherCat Canon.Bordism

namespace CobordismLow.DimensionOne.FieldCuts

section Insert

open Canon

variable {D : FieldType 1} {m m' : ℕ} {k k' : Fin 1 → ℕ} {a : SimplexCategory} {S S' : CutSet}

/-- A family with fields with a valid cut set inserted. -/
noncomputable def insertField (σ : StructuredFamily (fieldStructure D) m k a)
    (h : IsValid S σ.1) : StructuredFamily (fieldStructure D) m
      (fun _ ↦ insertCount (σ.1.intervals 0) S.cuts) a :=
  ⟨insertBordism σ.1 h, σ.2⟩

/-- A family with inserted cuts gives back the family when they are deleted. -/
theorem insertField_reindex_delete (σ : StructuredFamily (fieldStructure D) m k a)
    (h : IsValid S σ.1) :
    (insertField σ h).reindex some (deleteMap σ.1 h) (𝟙 a) = σ := by
  have hI : (insertBordism σ.1 h).intervals.reindex (deleteMap σ.1 h) (𝟙 a) = σ.1.intervals := by
    funext i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    refine IntervalFamily.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
    · change (insertedFamily h.isApart).lo (insertDelete h.isApart j) ∘
        TopologicalSimplex.map (𝟙 a) = _
      simp [(insertedFamily_insertDelete h.isApart j).1]
    · change (insertedFamily h.isApart).hi (insertDelete h.isApart j) ∘
        TopologicalSimplex.map (𝟙 a) = _
      simp [(insertedFamily_insertDelete h.isApart j).2]
  refine StructuredFamily.eq_of_value_eq
    (BordismFamily.ext hI (funext fun β ↦ Set.ext fun p ↦ ?_)) fun p _ _ ↦
    congrArg (TangentField.value σ.2) (Subtype.ext (Prod.ext rfl (by
      simp [IsOpenPullback.toBase])))
  refine (BordismFamily.mem_reindex_part (insertBordism σ.1 h) (deleteMap σ.1 h) (𝟙 a)).trans ?_
  rw [hI]
  refine ⟨fun hp ↦ ?_, fun hp ↦ ⟨(σ.1.isBordismFamily β).mem_box p hp, ?_⟩⟩
  · simpa [insertBordism] using hp.2
  · simpa [insertBordism] using hp

/-- Inserting cuts is natural in maps of labels and intervals and in forgetting cuts. -/
theorem insertField_reindex (σ : StructuredFamily (fieldStructure D) m k a)
    (h : IsValid S σ.1) (φ : Fin m → Option (Fin m'))
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (h' : IsValid S' (σ.reindex φ g (𝟙 a)).1)
    (hS : S'.cuts ⊆ S.cuts) :
    (insertField σ h).reindex φ (insertedMap h h' (isPullback_reindex σ.1 φ g) hS) (𝟙 a) =
      insertField (σ.reindex φ g (𝟙 a)) h' := by
  have hI : (insertBordism σ.1 h).intervals.reindex
      (insertedMap h h' (isPullback_reindex σ.1 φ g) hS) (𝟙 a) =
      (insertBordism (σ.reindex φ g (𝟙 a)).1 h').intervals := by
    funext i
    refine IntervalFamily.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
    · change (insertedFamily h.isApart).lo (insertMap h.isApart h'.isApart _ hS j) ∘
        TopologicalSimplex.map (𝟙 a) = (insertedFamily h'.isApart).lo j
      simp [(isPullback_insertMap h.isApart h'.isApart (isPullback_reindex σ.1 φ g) hS j).1]
    · change (insertedFamily h.isApart).hi (insertMap h.isApart h'.isApart _ hS j) ∘
        TopologicalSimplex.map (𝟙 a) = (insertedFamily h'.isApart).hi j
      simp [(isPullback_insertMap h.isApart h'.isApart (isPullback_reindex σ.1 φ g) hS j).2]
  have hbox := (congrArg IntervalGrid.box hI).trans (box_insertGrid _ h')
  refine StructuredFamily.eq_of_value_eq
    (BordismFamily.ext hI (funext fun β ↦ Set.ext fun p ↦ ?_)) fun p _ _ ↦
    congrArg (TangentField.value σ.2) (Subtype.ext rfl)
  exact and_congr_left' (Iff.of_eq (congrArg (timeParam p ∈ ·) hbox))

end Insert

variable {D : FieldType 1}

variable (D) in
/-- The simplices of the bordisms with fields on which a cut set is valid. -/
noncomputable def validPart (d : Index) (S : CutSet) : ((fieldBord D).obj d).Subcomplex where
  obj _ := {σ | IsValid S σ.1}
  map _ _ h := h.reindex _ _ _

/-- The maps of the bordisms with fields keep a cut set valid. -/
theorem map_mem_validPart {d d' : Index} (u : d ⟶ d') {S : CutSet} {L : SimplexCategoryᵒᵖ}
    {σ : ((fieldBord D).obj d).obj L} (h : σ ∈ (validPart D d S).obj L) :
    ((fieldBord D).map u).app L σ ∈ (validPart D d' S).obj L :=
  (h.reindex _ _ _).reindex _ _ _

/-- The maps of the bordisms with fields reindex labels and intervals. -/
theorem fieldBord_map_apply {d d' : Index} (u : d ⟶ d') {L : SimplexCategoryᵒᵖ}
    (σ : ((fieldBord D).obj d).obj L) :
    ((fieldBord D).map u).app L σ = StructuredFamily.reindex σ (Bridge.toCanonGamma.map u.1).toFun
      (fun i ↦ (u.2.unop i).toOrderHom) (𝟙 _) := by
  refine (StructuredFamily.reindex_reindex σ _ _ _ _ _ _).trans ?_
  simp only [Category.comp_id]
  congr 1
  all_goals funext i
  · cases (Bridge.toCanonGamma.map u.1).toFun i <;> rfl
  · exact OrderHom.ext _ _ rfl

variable (D) in
/-- Valid cut sets as a stable marking of the bordisms with fields. -/
def validMarking : Local.StableMarking (fieldBord D) CutSet where
  Holds σ S := IsValid S σ.1
  pull f _ _ h := (validPart D _ _).map f h
  map u _ _ _ h := map_mem_validPart u h

variable (D) in
/-- Valid cut sets on slab open families as a marking. -/
def slabMarking : Local.Marking (fieldBord D) CutSet where
  Holds σ S := IsValid S σ.1 ∧ IsSlabOpen σ.1
  pull f _ _ h := ⟨(validPart D _ _).map f h.1, h.2.reindex_param _⟩

variable {d d' d'' : Index} {L : SimplexCategoryᵒᵖ} {S S' S'' : CutSet}
  {σ : ((fieldBord D).obj d).obj L} {σ' : ((fieldBord D).obj d').obj L} {σ'' : ((fieldBord D).obj
      d'').obj L}

/-- The index of a family with its cuts inserted. -/
noncomputable abbrev insertIdx (σ : ((fieldBord D).obj d).obj L) (S : CutSet) : Index :=
  (d.1, op fun _ ↦ SimplexCategory.mk (insertCount (σ.1.intervals 0) S.cuts))

/-- A family with its cuts inserted, in the bordisms with fields. -/
noncomputable def insertFam (σ : ((fieldBord D).obj d).obj L) (h : IsValid S σ.1) :
    ((fieldBord D).obj (insertIdx σ S)).obj L :=
  insertField σ h

/-- The map of indices deleting the inserted cuts. -/
noncomputable def deleteHom (σ : ((fieldBord D).obj d).obj L) (h : IsValid S σ.1) :
    insertIdx σ S ⟶ d :=
  (𝟙 d.1, Quiver.Hom.op fun i ↦ SimplexCategory.Hom.mk (deleteMap σ.1 h i))

/-- Deleting the cuts gives back the family. -/
theorem map_deleteHom (σ : ((fieldBord D).obj d).obj L) (h : IsValid S σ.1) :
    ((fieldBord D).map (deleteHom σ h)).app L (insertFam σ h) = σ := by
  refine (fieldBord_map_apply _ _).trans ?_
  refine Eq.trans ?_ (insertField_reindex_delete σ h)
  have e : (Bridge.toCanonGamma.map (deleteHom σ h).1).toFun = some :=
    congrArg Canon.SegalGamma.Hom.toFun (Bridge.toCanonGamma.map_id d.1)
  rw [e]
  rfl

/-- The intervals of an image are pulled back. -/
theorem isPullback_map (u : d ⟶ d') (e : ((fieldBord D).map u).app L σ = σ') :
    IsPullback (σ.1.intervals 0) (σ'.1.intervals 0) (u.2.unop 0).toOrderHom := by
  rw [fieldBord_map_apply] at e
  subst e
  exact isPullback_reindex σ.1 _ _

/-- The map of indices between families with cuts inserted. -/
noncomputable def insertHom (u : d ⟶ d') (e : ((fieldBord D).map u).app L σ = σ')
    (h : IsValid S σ.1) (h' : IsValid S' σ'.1) (hS : S ≤ S') :
    insertIdx σ S ⟶ insertIdx σ' S' :=
  (u.1, Quiver.Hom.op fun i ↦
    SimplexCategory.Hom.mk (insertedMap (g := fun i ↦ (u.2.unop i).toOrderHom) h h'
      (isPullback_map u e) hS i))

/-- The maps between families with cuts inserted carry one to the other. -/
theorem map_insertHom (u : d ⟶ d') (e : ((fieldBord D).map u).app L σ = σ') (h : IsValid S σ.1)
    (h' : IsValid S' σ'.1) (hS : S ≤ S') :
    ((fieldBord D).map (insertHom u e h h' hS)).app L (insertFam σ h) = insertFam σ' h' := by
  refine (fieldBord_map_apply _ _).trans ?_
  have e' := (fieldBord_map_apply u σ).symm.trans e
  subst e'
  exact insertField_reindex σ h _ _ h' hS

/-- Deleting commutes with the maps between families with cuts inserted. -/
theorem insertHom_deleteHom (u : d ⟶ d') (e : ((fieldBord D).map u).app L σ = σ')
    (h : IsValid S σ.1) (h' : IsValid S' σ'.1) (hS : S ≤ S') :
    insertHom u e h h' hS ≫ deleteHom σ' h' = deleteHom σ h ≫ u := by
  refine Prod.ext (show u.1 ≫ 𝟙 d'.1 = 𝟙 d.1 ≫ u.1 by simp) ?_
  refine Quiver.Hom.unop_inj (funext fun i ↦ SimplexCategory.Hom.ext _ _ ?_)
  obtain rfl : i = 0 := Subsingleton.elim i 0
  exact insertMap_comp_insertDelete h.isApart h'.isApart (isPullback_map u e) hS

/-- The identity gives the identity between families with cuts inserted. -/
theorem insertHom_id (e : ((fieldBord D).map (𝟙 d)).app L σ = σ) (h : IsValid S σ.1) :
    insertHom (𝟙 d) e h h le_rfl = 𝟙 _ := by
  refine Prod.ext (show (𝟙 d.1) = 𝟙 d.1 from rfl)
    (Quiver.Hom.unop_inj (funext fun i ↦ SimplexCategory.Hom.ext _ _ ?_))
  exact insertMap_id h.isApart (isPullback_map (𝟙 d) e)

/-- Maps between families with cuts inserted compose. -/
theorem insertHom_comp (u : d ⟶ d') (e : ((fieldBord D).map u).app L σ = σ') (v : d' ⟶ d'')
    (e' : ((fieldBord D).map v).app L σ' = σ'') (w : d ⟶ d'') (hw : u ≫ v = w)
    (e'' : ((fieldBord D).map w).app L σ = σ'') (h : IsValid S σ.1) (h' : IsValid S' σ'.1)
    (h'' : IsValid S'' σ''.1) (hS : S ≤ S') (hS' : S' ≤ S'') :
    insertHom u e h h' hS ≫ insertHom v e' h' h'' hS' =
      insertHom w e'' h h'' (hS.trans hS') := by
  subst hw
  refine Prod.ext (show u.1 ≫ v.1 = u.1 ≫ v.1 from rfl)
    (Quiver.Hom.unop_inj (funext fun i ↦ SimplexCategory.Hom.ext _ _ ?_))
  exact insertMap_comp h.isApart h'.isApart (isPullback_map u e) hS h''.isApart
    (isPullback_map v e') hS' (isPullback_map (u ≫ v) e'')

variable (D) in
/-- Inserting the cuts makes a family with a valid cut set slab open. -/
noncomputable def insertion : Local.InsertionSystem (slabMarking D) (validMarking D) where
  holds h := h.1
  idx {_ _ σ S} _ := insertIdx σ S
  fam h := insertFam _ h
  source h := ⟨isValid_insertBordism _ h, isSlabOpen_insertBordism _ h⟩
  delete h := deleteHom _ h
  map_delete h := map_deleteHom _ h
  hom u e h h' hS := insertHom u e h h' hS
  map_hom u e h h' hS := map_insertHom u e h h' hS
  hom_delete u e h h' hS := insertHom_deleteHom u e h h' hS
  hom_id e h := insertHom_id e h
  hom_comp u e v e' e'' h h' h'' hS hS' := insertHom_comp u e v e' _ rfl e'' h h' h'' hS hS'

end CobordismLow.DimensionOne.FieldCuts
