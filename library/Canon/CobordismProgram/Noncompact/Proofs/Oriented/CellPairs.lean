import Canon.CobordismProgram.Noncompact.Proofs.Oriented.CellBoundary
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.CoherentCurry
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.DiscEvaluation

/-!
# Families of 2-morphisms with unital sides as pairs

With parameters, the families on the shape of a 2-morphism with unital sides are the pairs of a
family on its boundary and a family on the square with the same restriction to the sides, the
families on the square are the values of the maps out of a 2-cell, and the boundary is the pair of
rows when the values at the unit are contractible.

## Main definitions

* `CobordismProgram.Oriented.paramNat`, `paramRestrict`, `paramShape`: parts with parameters.
* `CobordismProgram.Oriented.cellsPart`, `paramRows`: families on parts of the shape.

## Main results

* `CobordismProgram.Oriented.isPullback_cellsPart`: the pairs.
* `CobordismProgram.Oriented.isWeakEquivalence_paramShape_top`, `_sides`, `_paramRows`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat
open CobordismLow.Local (Index)
open CartesianMonoidalCategory (lift)
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace CobordismProgram.Oriented

variable {D : Type} [SmallCategory D] {P : D ⥤ Type} {K : SSet.{0}}

variable (K) in
/-- A part of a diagram of sets with parameters. -/
abbrev paramSets (A : Subfunctor P) : D ⥤ SSet.{0} :=
  (A.toFunctor ⋙ discrete) ⋙ tensorRight K

variable (K) in
/-- The transformations out of a part with parameters. -/
abbrev paramNat (H : D ⥤ SSet.{0}) (A : Subfunctor P) : SSet.{0} :=
  coherentNat (paramSets K A) H

variable (K) in
/-- Restriction to a smaller part with parameters. -/
abbrev paramRestrict (H : D ⥤ SSet.{0}) {A B : Subfunctor P} (h : A ≤ B) :
    paramNat K H B ⟶ paramNat K H A :=
  coherentNat.precomp
    (Functor.whiskerRight (Functor.whiskerRight (Subfunctor.homOfLe h) discrete) (tensorRight K)) H

variable {H : D ⥤ SSet.{0}}

/-- Restriction commutes with currying. -/
theorem paramRestrict_curry {A B : Subfunctor P} (h : A ≤ B) :
    paramRestrict K H h ≫ (coherentCurry (A.toFunctor ⋙ discrete) H K).hom =
      (coherentCurry (B.toFunctor ⋙ discrete) H K).hom ≫ setsRestrict (H ⋙ ihom K) h :=
  precomp_coherentCurry _ H K

/-- Restriction to a smaller part with parameters is a fibration. -/
theorem fibration_paramRestrict {A B : Subfunctor P} (h : A ≤ B)
    (hH : ∀ d, SSet.KanComplex (H.obj d)) :
    HomotopicalAlgebra.Fibration (paramRestrict K H h) := by
  have := fibration_setsRestrict h (kanComplex_ihom_levels hH K)
  rw [← cancel_mono (coherentCurry (A.toFunctor ⋙ discrete) H K).hom |>.1
    (show ((coherentCurry (B.toFunctor ⋙ discrete) H K).hom ≫ setsRestrict (H ⋙ ihom K) h ≫
        (coherentCurry (A.toFunctor ⋙ discrete) H K).inv) ≫ _ = paramRestrict K H h ≫ _ by
      rw [paramRestrict_curry, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id])]
  infer_instance

/-- A restriction which is a weak equivalence stays one with parameters. -/
theorem isWeakEquivalence_paramRestrict {A B : Subfunctor P} (h : A ≤ B)
    (hw : IsWeakEquivalence (setsRestrict (H ⋙ ihom K) h)) :
    IsWeakEquivalence (paramRestrict K H h) := by
  refine (isWeakEquivalence_of_isIso
    (coherentCurry (A.toFunctor ⋙ discrete) H K).hom).of_comp_right ?_
  rw [paramRestrict_curry]
  exact (isWeakEquivalence_of_isIso _).comp hw

/-- Transformations out of a union with parameters are pairs. -/
theorem isPullback_paramRestrict (A B : Subfunctor P) :
    IsPullback (paramRestrict K H (le_sup_left : A ≤ A ⊔ B))
      (paramRestrict K H (le_sup_right : B ≤ A ⊔ B))
      (paramRestrict K H (inf_le_left : A ⊓ B ≤ A))
      (paramRestrict K H (inf_le_right : A ⊓ B ≤ B)) :=
  (isPullback_setsRestrict (H ⋙ ihom K) A B).of_iso (coherentCurry _ H K).symm
    (coherentCurry _ H K).symm (coherentCurry _ H K).symm (coherentCurry _ H K).symm
    (by simp [Iso.comp_inv_eq, paramRestrict_curry])
    (by simp [Iso.comp_inv_eq, paramRestrict_curry])
    (by simp [Iso.comp_inv_eq, paramRestrict_curry])
    (by simp [Iso.comp_inv_eq, paramRestrict_curry])

variable {G : Index 2 ⥤ SSet.{0}}

variable (K) in
/-- The faces of a part of the shape among the maps out of a 2-cell, with parameters. -/
abbrev shapeMap (A : Subfunctor cellMaps) :
    paramSets K (onShape A) ⟶ unitalCellIndex ⋙ paramSets K A :=
  Functor.whiskerRight (Functor.whiskerRight (shapeToCell A) discrete) (tensorRight K)

variable (K G) in
/-- Restriction to the shape, with parameters. -/
def paramShape (A : Subfunctor cellMaps) :
    paramNat K G A ⟶ paramNat K (unitalCellIndex ⋙ G) (onShape A) :=
  coherentNat.reindex unitalCellIndex _ _ ≫ coherentNat.precomp (shapeMap K A) _

/-- Restriction to the shape commutes with currying. -/
theorem paramShape_curry (A : Subfunctor cellMaps) :
    paramShape K G A ≫
        (coherentCurry ((onShape A).toFunctor ⋙ discrete) (unitalCellIndex ⋙ G) K).hom =
      (coherentCurry (A.toFunctor ⋙ discrete) G K).hom ≫ shapeRestrict (G ⋙ ihom K) A :=
  (Category.assoc _ _ _).trans ((congrArg (coherentNat.reindex _ _ _ ≫ ·)
    (precomp_coherentCurry _ _ K)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (reindex_coherentCurry unitalCellIndex _ G K)).trans
        (Category.assoc _ _ _))))

/-- Restriction to the shape is natural in the parts. -/
theorem paramRestrict_paramShape {A B : Subfunctor cellMaps} (h : A ≤ B)
    (h' : onShape A ≤ onShape B) :
    paramRestrict K G h ≫ paramShape K G A =
      paramShape K G B ≫ paramRestrict K (unitalCellIndex ⋙ G) h' :=
  rfl

/-- Restriction to the shape is a weak equivalence with parameters when it is one without. -/
theorem isWeakEquivalence_paramShape (A : Subfunctor cellMaps)
    (hw : IsWeakEquivalence (shapeRestrict (G ⋙ ihom K) A)) :
    IsWeakEquivalence (paramShape K G A) := by
  refine (isWeakEquivalence_of_isIso
    (coherentCurry ((onShape A).toFunctor ⋙ discrete) (unitalCellIndex ⋙ G) K).hom).of_comp_right ?_
  rw [paramShape_curry]
  exact (isWeakEquivalence_of_isIso _).comp hw

/-- **The square.** -/
theorem isWeakEquivalence_paramShape_top :
    IsWeakEquivalence (paramShape K G (⊤ : Subfunctor cellMaps)) := by
  have e : (⊤ : Subfunctor cellMaps) = faceMaps none none :=
    Subfunctor.ext (funext fun _ ↦ Set.ext fun _ ↦ iff_of_true trivial ⟨nofun, nofun⟩)
  rw [e]
  exact isWeakEquivalence_paramShape _ (isWeakEquivalence_shapeRestrict_faceMaps none none)

/-- **The sides.** -/
theorem isWeakEquivalence_paramShape_sides (hG : ∀ d, SSet.KanComplex (G.obj d)) :
    IsWeakEquivalence (paramShape K G sideMaps) :=
  isWeakEquivalence_paramShape _
    (isWeakEquivalence_shapeRestrict_sides (kanComplex_ihom_levels hG K))

/-- The parameters of a part of the shape. -/
def constPoint {J : Type} [SmallCategory J]
    (A : Subfunctor ((Functor.const J).obj PUnit)) : paramSets K A ⟶ (Functor.const J).obj K where
  app _ := CartesianMonoidalCategory.snd _ _
  naturality _ _ _ := CartesianMonoidalCategory.whiskerRight_snd _ _

variable (K G) in
/-- Families on the shape restricted to a part. -/
def cellsPart (A : Subfunctor shapePoint) :
    cellsOn K G ⟶ paramNat K (unitalCellIndex ⋙ G) A :=
  coherentNat.precomp (constPoint A) _

/-- Restriction of families to parts is natural. -/
theorem cellsPart_paramRestrict {A B : Subfunctor shapePoint} (h : A ≤ B) :
    cellsPart K G B ≫ paramRestrict K (unitalCellIndex ⋙ G) h = cellsPart K G A :=
  rfl

/-- Families on the whole are families on parts containing everything. -/
theorem isIso_cellsPart {A : Subfunctor shapePoint} (hA : ∀ w x, x ∈ A.obj w) :
    IsIso (cellsPart K G A) := by
  let i : (Functor.const Shape).obj K ⟶ paramSets K A :=
    { app := fun w ↦ lift (SSet.const (Y := discrete.obj (A.toFunctor.obj w)) ⟨(), hA w ()⟩) (𝟙 K)
      naturality := fun _ _ _ ↦ CartesianMonoidalCategory.hom_ext _ _ rfl rfl }
  refine ⟨coherentNat.precomp i _, ?_, ?_⟩
  · rw [cellsPart, ← coherentNat.precomp_comp, show i ≫ constPoint A = 𝟙 _ from
      NatTrans.ext (funext fun _ ↦ CartesianMonoidalCategory.lift_snd _ _), coherentNat.precomp_id]
  · rw [cellsPart, ← coherentNat.precomp_comp, show constPoint A ≫ i = 𝟙 _ from
      NatTrans.ext (funext fun w ↦ CartesianMonoidalCategory.hom_ext _ _
        (NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext rfl)) rfl),
      coherentNat.precomp_id]

/-- The boundary and the square meet in the sides. -/
theorem boundaryPlaces_inf_onShape :
    boundaryPlaces ⊓ onShape ⊤ = onShape sideMaps := by
  refine Subfunctor.ext (funext fun w ↦ Set.ext fun x ↦ ?_)
  obtain ⟨b, ⟨g, a⟩, hw⟩ := w
  constructor
  · rintro ⟨h, hg, -⟩
    obtain rfl : g = 1 := hg
    refine ⟨rfl, ?_⟩
    have hmem : ∀ (b₀ a₀ : Ends), (∀ v, b₀ = some v → b = some v) →
        (∀ v, a₀ = some v → a = some v) →
          topHom (place b a) ∈ (faceMaps b₀ a₀).obj (unitalCellIndex.obj (place b a)) :=
      fun b₀ a₀ hb ha ↦ ⟨fun v hv ↦ (topHom_mem_faceMaps b a).1 v (hb v hv),
        fun v hv ↦ (topHom_mem_faceMaps b a).2 v (ha v hv)⟩
    rcases h with (h | h) | (h | h)
    · exact Or.inl (Or.inl (hmem _ _ (fun _ e ↦ h.trans e) nofun))
    · exact Or.inl (Or.inr (hmem _ _ (fun _ e ↦ h.trans e) nofun))
    · exact Or.inr (Or.inl (hmem _ _ nofun (fun _ e ↦ h.trans e)))
    · exact Or.inr (Or.inr (hmem _ _ nofun (fun _ e ↦ h.trans e)))
  · rintro ⟨hg, h⟩
    refine ⟨?_, hg, trivial⟩
    obtain rfl : g = 1 := hg
    have key : ∀ b₀ a₀, topHom (place b a) ∈ (faceMaps b₀ a₀).obj _ →
        Nonempty (place b₀ a₀ ⟶ place b a) :=
      fun b₀ a₀ h ↦ nonempty_hom_place b₀ a₀ _ ⟨rfl, h⟩
    rcases h with (h | h) | (h | h) <;> obtain ⟨f⟩ := key _ _ h
    · exact Or.inl (Or.inl (vertex_eq_of_hom f.1 rfl))
    · exact Or.inl (Or.inr (vertex_eq_of_hom f.1 rfl))
    · exact Or.inr (Or.inl (vertex_eq_of_hom f.2.hom.2 rfl))
    · exact Or.inr (Or.inr (vertex_eq_of_hom f.2.hom.2 rfl))

/-- Every place is on the boundary or in the square. -/
theorem mem_boundaryPlaces_sup_onShape (w : Shape) (x : shapePoint.obj w) :
    x ∈ (boundaryPlaces ⊔ onShape ⊤).obj w := by
  obtain ⟨b, ⟨g, a⟩, hw⟩ := w
  rcases hw with h | hw
  · exact Or.inr ⟨h, trivial⟩
  · rcases a with _ | v
    · exact absurd rfl hw
    · fin_cases v
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inl (Or.inr (Or.inr rfl))

/-- The sides are on the boundary. -/
theorem onShape_sideMaps_le : onShape sideMaps ≤ boundaryPlaces :=
  boundaryPlaces_inf_onShape.ge.trans inf_le_left

/-- The sides are in the square. -/
theorem onShape_sideMaps_le_top : onShape sideMaps ≤ onShape ⊤ :=
  boundaryPlaces_inf_onShape.ge.trans inf_le_right

/-- **Families on the shape are pairs** of families on the boundary and on the square. -/
theorem isPullback_cellsPart :
    IsPullback (cellsPart K G boundaryPlaces) (cellsPart K G (onShape ⊤))
      (paramRestrict K (unitalCellIndex ⋙ G) onShape_sideMaps_le)
      (paramRestrict K (unitalCellIndex ⋙ G) onShape_sideMaps_le_top) := by
  have key : ∀ (I : Subfunctor shapePoint) (e : I = boundaryPlaces ⊓ onShape ⊤)
      (h : I ≤ boundaryPlaces) (h' : I ≤ onShape ⊤),
      IsPullback (cellsPart K G boundaryPlaces) (cellsPart K G (onShape ⊤))
        (paramRestrict K (unitalCellIndex ⋙ G) h) (paramRestrict K (unitalCellIndex ⋙ G) h') := by
    rintro _ rfl h h'
    have := isIso_cellsPart (K := K) (G := G) mem_boundaryPlaces_sup_onShape
    exact (isPullback_paramRestrict boundaryPlaces (onShape ⊤)).of_iso
      (asIso (cellsPart K G _)).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp [cellsPart_paramRestrict]) (by simp [cellsPart_paramRestrict]) (by simp) (by simp)
  exact key _ boundaryPlaces_inf_onShape.symm _ _

variable (K G) in
/-- The parameters over a row. -/
def rowPoint (j : Fin 2) {A : Subfunctor shapePoint} (h : rowPlaces j ≤ A) :
    (Functor.const UnitalArrowShape).obj K ⟶
      Prod.sectR (C := Ends) (some j) UnitalArrowShape ⋙ paramSets K A where
  app w := lift (SSet.const (Y := discrete.obj (A.toFunctor.obj (some j, w)))
    ⟨(), h (some j, w) rfl⟩) (𝟙 K)
  naturality _ _ _ := CartesianMonoidalCategory.hom_ext _ _ rfl rfl

variable (K G) in
/-- The face at a height of families on a part containing that row. -/
def rowFace (j : Fin 2) {A : Subfunctor shapePoint} (h : rowPlaces j ≤ A) :
    paramNat K (unitalCellIndex ⋙ G) A ⟶ arrowsOn K G :=
  coherentNat.reindex (Prod.sectR (C := Ends) (some j) UnitalArrowShape) _ _ ≫
    coherentNat.precomp (rowPoint K j h) _ ≫
      coherentNat.postcomp _ (Functor.whiskerRight (heightFace j) G)

/-- The face of a restricted family. -/
theorem cellsPart_rowFace (j : Fin 2) {A : Subfunctor shapePoint} (h : rowPlaces j ≤ A) :
    cellsPart K G A ≫ rowFace K G j h = faceOn K G j := by
  let S := Prod.sectR (C := Ends) (some j) UnitalArrowShape
  calc cellsPart K G A ≫ rowFace K G j h
      = coherentNat.reindex S _ _ ≫
          (coherentNat.precomp (Functor.whiskerLeft S (constPoint A)) _ ≫
            coherentNat.precomp (rowPoint K j h) _) ≫
          coherentNat.postcomp _ (Functor.whiskerRight (heightFace j) G) := rfl
    _ = faceOn K G j := by
      rw [← coherentNat.precomp_comp, show rowPoint K j h ≫ Functor.whiskerLeft S (constPoint A) =
        𝟙 _ from NatTrans.ext (funext fun _ ↦ CartesianMonoidalCategory.lift_snd _ _)]
      erw [coherentNat.precomp_id, Category.id_comp]
      rfl

variable (K G) in
/-- The faces at the two heights of families on the boundary. -/
def paramRows : paramNat K (unitalCellIndex ⋙ G) boundaryPlaces ⟶ arrowsOn K G ⊗ arrowsOn K G :=
  lift (rowFace K G 0 (le_sup_left.trans le_sup_left))
    (rowFace K G 1 (le_sup_right.trans le_sup_left))

/-- Families on the boundary restrict to the faces. -/
theorem cellsPart_paramRows :
    cellsPart K G boundaryPlaces ≫ paramRows K G = lift (faceOn K G 0) (faceOn K G 1) := by
  rw [paramRows, CartesianMonoidalCategory.comp_lift, cellsPart_rowFace, cellsPart_rowFace]

variable (K G) in
/-- Families with parameters on the shape of a 1-morphism, uncurried. -/
def arrowsUncurry (j : Fin 2) :
    setsNat ((Prod.sectR (C := Ends) (some j) UnitalArrowShape ⋙ unitalCellIndex ⋙ G) ⋙ ihom K)
        (⊤ : Subfunctor arrowPoint) ⟶ arrowsOn K G :=
  (coherentCurry ((⊤ : Subfunctor arrowPoint).toFunctor ⋙ discrete) _ K).inv ≫
    coherentNat.precomp
      ({ app := fun _ ↦ lift (SSet.const ⟨(), trivial⟩) (𝟙 K)
         naturality := fun _ _ _ ↦ CartesianMonoidalCategory.hom_ext _ _ rfl rfl } :
        (Functor.const UnitalArrowShape).obj K ⟶ paramSets K (⊤ : Subfunctor arrowPoint)) _ ≫
      coherentNat.postcomp _ (Functor.whiskerRight (heightFace j) G)

/-- Uncurrying is invertible. -/
theorem isIso_arrowsUncurry (j : Fin 2) : IsIso (arrowsUncurry K G j) := by
  have h₁ : ∀ {J : Type} [SmallCategory J] {F F' H : J ⥤ SSet.{0}} (α : F ⟶ F') [IsIso α],
      IsIso (coherentNat.precomp α H) := fun α _ ↦
    ⟨coherentNat.precomp (inv α) _, by rw [← coherentNat.precomp_comp, IsIso.inv_hom_id,
      coherentNat.precomp_id], by rw [← coherentNat.precomp_comp, IsIso.hom_inv_id,
      coherentNat.precomp_id]⟩
  have h₂ : IsIso (coherentNat.postcomp ((Functor.const UnitalArrowShape).obj K)
      (Functor.whiskerRight (heightFace j) G)) := by
    obtain ⟨e, he⟩ := exists_heightFace_eq j
    rw [he]
    exact ⟨coherentNat.postcomp _ (Functor.whiskerRight (eqToHom e.symm) G), by
      rw [← coherentNat.postcomp_comp, ← Functor.whiskerRight_comp, eqToHom_trans, eqToHom_refl,
        Functor.whiskerRight_id', coherentNat.postcomp_id], by
      rw [← coherentNat.postcomp_comp, ← Functor.whiskerRight_comp, eqToHom_trans, eqToHom_refl,
        Functor.whiskerRight_id', coherentNat.postcomp_id]⟩
  let α : (Functor.const UnitalArrowShape).obj K ⟶ paramSets K (⊤ : Subfunctor arrowPoint) :=
    { app := fun _ ↦ lift (SSet.const ⟨(), trivial⟩) (𝟙 K)
      naturality := fun _ _ _ ↦ CartesianMonoidalCategory.hom_ext _ _ rfl rfl }
  have : IsIso α := ⟨constPoint _, NatTrans.ext (funext fun _ ↦
    CartesianMonoidalCategory.lift_snd _ _), NatTrans.ext (funext fun _ ↦
      CartesianMonoidalCategory.hom_ext _ _
        (NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext rfl)) rfl)⟩
  have := h₁ (H := Prod.sectR (C := Ends) (some j) UnitalArrowShape ⋙ unitalCellIndex ⋙ G) α
  show IsIso (_ ≫ coherentNat.precomp α _ ≫ _)
  infer_instance

/-- The face at a height, read without parameters. -/
theorem rowFace_eq (j : Fin 2) {A : Subfunctor shapePoint} (h : rowPlaces j ≤ A) :
    rowFace K G j h = (coherentCurry (A.toFunctor ⋙ discrete) (unitalCellIndex ⋙ G) K).hom ≫
      rowRestrict ((unitalCellIndex ⋙ G) ⋙ ihom K) j h ≫ arrowsUncurry K G j := by
  let S := Prod.sectR (C := Ends) (some j) UnitalArrowShape
  let α : (⊤ : Subfunctor arrowPoint).toFunctor ⟶ S ⋙ A.toFunctor :=
    { app := fun w ↦ ↾fun _ ↦ ⟨(), h (some j, w) rfl⟩
      naturality := fun _ _ _ ↦ rfl }
  have key : (coherentNat.reindex S (paramSets K A) (unitalCellIndex ⋙ G) ≫
      coherentNat.precomp (Functor.whiskerRight (Functor.whiskerRight α discrete) (tensorRight K))
        _) ≫ (coherentCurry ((⊤ : Subfunctor arrowPoint).toFunctor ⋙ discrete) _ K).hom =
      (coherentCurry (A.toFunctor ⋙ discrete) (unitalCellIndex ⋙ G) K).hom ≫
        rowRestrict ((unitalCellIndex ⋙ G) ⋙ ihom K) j h :=
    (Category.assoc _ _ _).trans ((congrArg (coherentNat.reindex _ _ _ ≫ ·)
      (precomp_coherentCurry _ _ K)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (reindex_coherentCurry S _ _ K)).trans (Category.assoc _ _ _))))
  rw [← Category.assoc, ← key, arrowsUncurry, Category.assoc, Iso.hom_inv_id_assoc]
  rfl

/-- The faces at the two heights, read without parameters. -/
theorem paramRows_eq :
    paramRows K G = (coherentCurry (boundaryPlaces.toFunctor ⋙ discrete)
      (unitalCellIndex ⋙ G) K).hom ≫
        rowPairs ((unitalCellIndex ⋙ G) ⋙ ihom K) (le_sup_left : rowsPlaces ≤ boundaryPlaces) ≫
          (arrowsUncurry K G 0 ⊗ₘ arrowsUncurry K G 1) := by
  rw [paramRows, rowFace_eq, rowFace_eq, rowPairs, CartesianMonoidalCategory.lift_map,
    CartesianMonoidalCategory.comp_lift]

/-- The faces of families on the boundary are a fibration. -/
theorem fibration_paramRows (hG : ∀ d, SSet.KanComplex (G.obj d)) :
    HomotopicalAlgebra.Fibration (paramRows K G) := by
  have := isIso_arrowsUncurry (K := K) (G := G) 0
  have := isIso_arrowsUncurry (K := K) (G := G) 1
  have := fibration_rowPairs (H := (unitalCellIndex ⋙ G) ⋙ ihom K)
    (kanComplex_ihom_levels (G := unitalCellIndex ⋙ G) (fun _ ↦ hG _) K)
    (le_sup_left : rowsPlaces ≤ boundaryPlaces)
  rw [paramRows_eq]
  infer_instance

/-- **Restriction to the two faces is a fibration.** -/
theorem fibration_lift_faceOn (hG : ∀ d, SSet.KanComplex (G.obj d)) :
    HomotopicalAlgebra.Fibration (lift (faceOn K G 0) (faceOn K G 1)) := by
  have := fibration_paramRows (K := K) hG
  have := isIso_cellsPart (K := K) (G := G) mem_boundaryPlaces_sup_onShape
  have := fibration_paramRestrict (K := K) (H := unitalCellIndex ⋙ G)
    (le_sup_left : boundaryPlaces ≤ boundaryPlaces ⊔ onShape ⊤) fun _ ↦ hG _
  rw [← cellsPart_paramRows, ← cellsPart_paramRestrict
    (le_sup_left : boundaryPlaces ≤ boundaryPlaces ⊔ onShape ⊤)]
  infer_instance

/-- Maps out of parameters into a contractible Kan complex form a contractible space. -/
theorem isWeakEquivalence_from_ihom {X : SSet.{0}} (hX : SSet.KanComplex X)
    (h : IsWeakEquivalence (SemiCartesianMonoidalCategory.toUnit X)) :
    IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from ((ihom K).obj X)) := by
  rw [show SSet.stdSimplex.isTerminalObj₀.from ((ihom K).obj X) =
    SemiCartesianMonoidalCategory.toUnit _ ≫ SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{0}) from
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _]
  have : IsIso (SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{0})) :=
    ⟨SemiCartesianMonoidalCategory.toUnit _, CartesianMonoidalCategory.toUnit_unique _ _,
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  exact (isWeakEquivalence_toUnit_ihom h K).comp (isWeakEquivalence_of_isIso _)

/-- **The boundary is the two faces** when the values at the unit are contractible. -/
theorem isWeakEquivalence_paramRows (hG : ∀ d, SSet.KanComplex (G.obj d))
    (hc : ∀ k, IsWeakEquivalence
      (SemiCartesianMonoidalCategory.toUnit (G.obj (((0 : ℕ), k) : Index 2)))) :
    IsWeakEquivalence (paramRows K G) := by
  let H := (unitalCellIndex ⋙ G) ⋙ ihom K
  have := isIso_arrowsUncurry (K := K) (G := G) 0
  have := isIso_arrowsUncurry (K := K) (G := G) 1
  rw [paramRows_eq]
  refine (isWeakEquivalence_of_isIso _).comp
    ((isWeakEquivalence_boundaryPlaces_rows (H := H)
      (kanComplex_ihom_levels (G := unitalCellIndex ⋙ G) (fun _ ↦ hG _) K) fun b v ↦ ?_).comp
        (isWeakEquivalence_of_isIso _))
  exact isWeakEquivalence_from_ihom (hG _)
    (hc (unitalCellIndex.obj (b, ⟨(0, some v), Or.inr nofun⟩)).2)

end CobordismProgram.Oriented
