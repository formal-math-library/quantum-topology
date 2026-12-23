import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.UnderCartesian
import Canon.Lemmas.HigherCat.HoPullbackComplete

/-!
# The undercategory at the unit is complete

Along the rows the décalage of a symmetric monoidal complete two-fold Segal space is weakly
equivalent to the arrows out of the unit of a complete Segal space, and along the columns it is a
homotopy fibre product of complete Segal spaces.  So both lines are complete, and the total
simplicial space of the décalage is a symmetric monoidal complete Segal space.

## Main results

* `FusionFieldTheory.Codiagonal.isSymmetricMonoidalComplete_rowCells`
* `FusionFieldTheory.Codiagonal.isCompleteSegalSpace_decalage_row`
* `FusionFieldTheory.Codiagonal.isCompleteSegalSpace_decalage_column`
* `FusionFieldTheory.Codiagonal.isSymmetricMonoidalComplete_under`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
open CobordismLow.Local (Index IsTarget)

noncomputable section

namespace FusionFieldTheory.Codiagonal

/-- A map of homotopy fibre products which forgets a free first factor and is a weak equivalence
on the rest is a weak equivalence. -/
theorem isWeakEquivalence_hoPullback_map_pair {X A A' Z Y X' Y' Z' : SSet.{0}}
    [SSet.KanComplex X] [SSet.KanComplex A] [SSet.KanComplex A'] [SSet.KanComplex Z]
    [SSet.KanComplex Y] [SSet.KanComplex X'] [SSet.KanComplex Y'] [SSet.KanComplex Z']
    {l : X ⟶ A ⊗ Z} {f : X ⟶ A} {v : X ⟶ Z} (hl : l = lift f v) {g : A' ⊗ Y ⟶ A ⊗ Z}
    {α : A' ⟶ A} {u : Y ⟶ Z} (hu : g = α ⊗ₘ u) (hα : IsWeakEquivalence α) {f' : X' ⟶ Z'}
    {g' : Y' ⟶ Z'} {a : X ⟶ X'} {β : Y ⟶ Y'} {γ : Z ⟶ Z'} (ha : IsWeakEquivalence a)
    (hβ : IsWeakEquivalence β) (hγ : IsWeakEquivalence γ) (hvγ : v ≫ γ = a ≫ f')
    (huγ : u ≫ γ = β ≫ g') (hf : l ≫ snd A Z ≫ γ = a ≫ f')
    (hg : g ≫ snd A Z ≫ γ = (snd A' Y ≫ β) ≫ g') :
    IsWeakEquivalence (hoPullback.map a (snd A' Y ≫ β) (snd A Z ≫ γ) hf hg) := by
  subst hl hu
  have := kanComplex_tensor A' Y
  have := kanComplex_tensor A Y
  have := kanComplex_tensor A Z
  have h₁ : IsWeakEquivalence (hoPullback.map (f := lift f v) (g := α ⊗ₘ u) (f' := lift f v)
      (g' := 𝟙 A ⊗ₘ u) (𝟙 X) (α ⊗ₘ 𝟙 Y) (𝟙 _) (by simp)
      (by rw [tensorHom_comp_tensorHom, Category.comp_id, Category.comp_id, Category.id_comp])) :=
    isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id X)
      (isWeakEquivalence_tensorHom_of_kanComplex hα (isWeakEquivalence_id Y))
      (isWeakEquivalence_id _) _ _
  have h₂ := isWeakEquivalence_hoPullback_map_snd_snd f v u
  have h₃ := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence ha hβ hγ hvγ huγ
  have e := h₁.comp (h₂.comp h₃)
  rw [hoPullback.map_comp, hoPullback.map_comp] at e
  refine (congrArg IsWeakEquivalence (hoPullback.map_congr _ _ ?_ ?_ ?_)).mp e <;> simp

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- The first rows of a symmetric monoidal complete two-fold Segal space form a symmetric
monoidal complete Segal space. -/
theorem isSymmetricMonoidalComplete_rowCells (hC : IsSymmetricMonoidalComplete C) :
    IsSymmetricMonoidalComplete (rowCells C) := by
  have h : ∀ r, IsCompleteNFoldSegal ((rowCells C).obj r) := fun r ↦
    (NUpleSimplicialSpace.isCompleteNFoldSegal_ofSimplicial_iff
      (horIndex.op ⋙ C.obj r)).2 (by
        have h0 := (hC.2 r).2.2 0 (zeroIndex 2)
        rw [show zeroAfter (0 : Fin 2) (zeroIndex 2) = zeroIndex 2 by
          funext i; fin_cases i <;> rfl] at h0
        exact IsCompleteSegalSpace.of_iso
          (Functor.isoWhiskerRight (NatIso.op horIndexIso) (C.obj r)) h0)
  exact ⟨⟨fun r ↦ (h r).1, fun m k ↦ hC.1.2 m (rowPlace.op.obj k)⟩, h⟩

/-- The map of lines of cells of a map of lines of indices. -/
def cellsLineHom (r : ℕ) {L L' : SimplexCategory ⥤ (Fin 2 → SimplexCategory)}
    {K : (Fin 2 → SimplexCategory) ⥤ (Fin 2 → SimplexCategory)} (τ : L' ⟶ L ⋙ K) :
    lineAt r L ⋙ cellsAt C K ⟶ L'.op ⋙ C.obj (r : SegalGamma) where
  app a := (C.obj (r : SegalGamma)).map (τ.app a.unop).op
  naturality a b u := by
    change ((C.map (𝟙 _)).app _ ≫ _) ≫ _ = _
    rw [CategoryTheory.Functor.map_id, NatTrans.id_app]
    refine (congrArg (· ≫ _) (Category.id_comp _)).trans ?_
    exact ((C.obj (r : SegalGamma)).map_comp _ _).symm.trans
      ((congrArg (C.obj (r : SegalGamma)).map
        (Quiver.Hom.unop_inj (τ.naturality u.unop).symm)).trans
        ((C.obj (r : SegalGamma)).map_comp _ _))

/-- The maps of cells of a map of moved indices at one label. -/
theorem cellsMap_app (r : ℕ)
    {K K' : (Fin 2 → SimplexCategory) ⥤ (Fin 2 → SimplexCategory)} (τ : K ⟶ K')
    (x : Fin 2 → SimplexCategory) :
    (cellsMap C τ).app (Index.mk r x) = (C.obj (r : SegalGamma)).map (τ.app x).op := by
  change (C.map (𝟙 _)).app _ ≫ _ = _
  rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
  rfl

/-- The décalage of a symmetric monoidal complete two-fold Segal space is complete along the
rows: there it is the arrows out of the unit. -/
theorem isCompleteSegalSpace_decalage_row (hC : IsSymmetricMonoidalComplete C) (r : ℕ) :
    IsCompleteSegalSpace (((decalage C).obj (r : SegalGamma)).slice 0 (zeroIndex 2)) := by
  have hT := CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC
  let L := sliceFunctor (0 : Fin 2) (zeroIndex 2)
  let X : SimplicialObject SSet.{0} := (C.obj (r : SegalGamma)).slice 0 (zeroIndex 2)
  have hX : IsCompleteSegalSpace X := by
    have h0 := (hC.2 (r : SegalGamma)).2.2 0 (zeroIndex 2)
    rwa [show zeroAfter (0 : Fin 2) (zeroIndex 2) = zeroIndex 2 by
      funext i; fin_cases i <;> rfl] at h0
  let E := (C.obj (0 : ℕ)).obj (op pointIndex)
  have : SSet.KanComplex E := hT.kan ((0 : ℕ), op pointIndex)
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := kanComplex_stdSimplex_zero
  have hE := isWeakEquivalence_unitCells hT
  obtain ⟨c, -⟩ := hE.bijective_mapπ₀.2 (SSet.π₀.mk (SSet.stdSimplex.obj₀Equiv.symm 0))
  obtain ⟨e, rfl⟩ := SSet.π₀.mk_surjective c
  have he : IsWeakEquivalence (SSet.const e : (Δ[0] : SSet.{0}) ⟶ E) :=
    hE.of_comp_right ((congrArg IsWeakEquivalence
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)).mp (isWeakEquivalence_id _))
  let u : E ⟶ X _⦋0⦌ := (unitColumn C).app ((lineAt r L).obj (op ⦋0⦌)) ≫
    (C.obj (r : SegalGamma)).map ((colRowIso (zeroIndex 2)).inv.app ⦋0⦌).op
  let T : SimplicialObject SSet.{0} :=
    hoPullbackFunctor (decalage.vertex X) (constSpaceMap u)
  have hu : ∀ a : SimplexCategoryᵒᵖ, (unitColumn C).app ((lineAt r L).obj a) ≫
      (C.obj (r : SegalGamma)).map ((colRowIso (zeroIndex 2)).inv.app a.unop).op = u := fun a ↦ by
    change ((C.map (SegalGamma.unitHom (r : SegalGamma))).app (op pointIndex) ≫ _) ≫ _ =
      ((C.map (SegalGamma.unitHom (r : SegalGamma))).app (op pointIndex) ≫ _) ≫ _
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine congrArg (_ ≫ ·) (((C.obj (r : SegalGamma)).map_comp _ _).symm.trans
      (Eq.trans (congrArg (C.obj (r : SegalGamma)).map ?_)
        ((C.obj (r : SegalGamma)).map_comp _ _)))
    refine Quiver.Hom.unop_inj (funext fun i ↦ ?_)
    fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦
      Subsingleton.elim (α := Fin 1) _ _))
  have hvert : ∀ a : SimplexCategoryᵒᵖ, (cellsMap C shiftHead).app ((lineAt r L).obj a) ≫
      (C.obj (r : SegalGamma)).map ((colRowIso (zeroIndex 2)).inv.app a.unop).op =
      (cellsLineHom r (shiftRowIso (zeroIndex 2)).inv).app a ≫ (decalage.vertex X).app a :=
    fun a ↦ by
    refine (congrArg (· ≫ _) (cellsMap_app r shiftHead (L.obj a.unop))).trans ?_
    refine ((C.obj (r : SegalGamma)).map_comp _ _).symm.trans
      (Eq.trans (congrArg (C.obj (r : SegalGamma)).map ?_)
        ((C.obj (r : SegalGamma)).map_comp _ _))
    refine Quiver.Hom.unop_inj (funext fun i ↦ ?_)
    fin_cases i
    · ext x : 3; rfl
    · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦
        Subsingleton.elim (α := Fin 1) _ _))
  let φ : (((decalage C).obj (r : SegalGamma)).slice 0 (zeroIndex 2)) ⟶ T :=
    hoPullbackFunctor.map
      (f := Functor.whiskerLeft (lineAt r L) (decalageLeg C))
      (g := Functor.whiskerLeft (lineAt r L) (unitLeg C))
      (cellsLineHom r (shiftRowIso (zeroIndex 2)).inv)
      { app := fun a ↦ snd ((cellsAt C rowLevels).obj ((lineAt r L).obj a)) E ≫ 𝟙 E
        naturality := fun a b v ↦ (congrArg (_ ≫ ·) (Category.comp_id _)).trans
          ((tensorHom_snd _ _).trans (congrArg (· ≫ 𝟙 E) (Category.comp_id _).symm)) }
      { app := fun a ↦ snd ((cellsAt C (𝟭 _)).obj ((lineAt r L).obj a))
            ((cellsAt C colLevels).obj ((lineAt r L).obj a)) ≫
          (C.obj (r : SegalGamma)).map ((colRowIso (zeroIndex 2)).inv.app a.unop).op
        naturality := fun a b v ↦ by
          refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (tensorHom_snd _ _))).trans ?_
          refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
            ((cellsLineHom r (colRowIso (zeroIndex 2)).inv).naturality v)).trans ?_)
          refine (Category.assoc _ _ _).symm.trans ?_
          exact congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _) }
      (NatTrans.ext (funext fun a ↦ (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (lift_snd _ _)).trans (hvert a))))
      (NatTrans.ext (funext fun a ↦ (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (tensorHom_snd _ _)).trans
          (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (hu a))).trans
            (congrArg (· ≫ u) (Category.comp_id _).symm)))))
  have hK := fun K (a : SimplexCategoryᵒᵖ) ↦ kanComplex_cellsAt hT K ((lineAt r L).obj a)
  have hKX : ∀ k, SSet.KanComplex (X.obj k) := fun k ↦ hX.1.1 k.unop.len
  have hφ : ∀ k, IsWeakEquivalence (φ.app k) := by
    intro k
    have := hK shiftLevels k; have := hK (𝟭 _) k; have := hK colLevels k; have := hK rowLevels k
    have := hKX (op ⦋0⦌); have := hKX (shiftUp.op.obj k)
    have : SSet.KanComplex ((HigherCat.decalage X).obj k) := hKX (shiftUp.op.obj k)
    have : SSet.KanComplex ((constSimplicialSpace (X _⦋0⦌)).obj k) := hKX (op ⦋0⦌)
    have : SSet.KanComplex ((constSimplicialSpace E).obj k) := ‹SSet.KanComplex E›
    have : SSet.KanComplex (((Functor.const (Index 2)).obj E).obj ((lineAt r L).obj k)) :=
      ‹SSet.KanComplex E›
    have : SSet.KanComplex ((C.obj (r : SegalGamma)).obj
        (op ((shiftUp ⋙ sliceFunctor 0 (zeroIndex 2)).obj k.unop))) :=
      hKX (shiftUp.op.obj k)
    have : SSet.KanComplex ((C.obj (r : SegalGamma)).obj
        (op (((Functor.const SimplexCategory).obj
          ((sliceFunctor 0 (zeroIndex 2)).obj ⦋0⦌)).obj k.unop))) := hKX (op ⦋0⦌)
    have hiso : ∀ {a b : Fin 2 → SimplexCategory} (f : a ⟶ b) [IsIso f],
        IsWeakEquivalence ((C.obj (r : SegalGamma)).map f.op) := fun f _ ↦
      @isWeakEquivalence_of_isIso _ _ _ (Functor.map_isIso (C.obj (r : SegalGamma)) f.op)
    have hα : IsIso (rowCollapse.app (L.obj k.unop)) := by
      refine (isIso_pi_iff _).2 fun j ↦ ?_
      fin_cases j
      · exact inferInstanceAs (IsIso (𝟙 _))
      · refine ⟨𝟙 _, ?_, ?_⟩ <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
          (funext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _))
    exact isWeakEquivalence_hoPullback_map_pair
      (f := (cellsMap C shiftTail).app ((lineAt r L).obj k))
      (v := (cellsMap C shiftHead).app ((lineAt r L).obj k))
      (α := (cellsMap C rowCollapse).app ((lineAt r L).obj k))
      (u := (unitColumn C).app ((lineAt r L).obj k)) (β := 𝟙 E) rfl rfl
      ((congrArg IsWeakEquivalence (cellsMap_app r rowCollapse (L.obj k.unop))).mpr
        (hiso (rowCollapse.app (L.obj k.unop))))
      (hiso ((shiftRowIso (zeroIndex 2)).inv.app k.unop)) (isWeakEquivalence_id E)
      (hiso ((colRowIso (zeroIndex 2)).inv.app k.unop)) (hvert k)
      ((hu k).trans (Category.id_comp _).symm)
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (lift_snd _ _)).trans (hvert k)))
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (tensorHom_snd _ _)).trans
        (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (hu k))).trans
          (congrArg (· ≫ u) (Category.comp_id _).symm))))
  let ψ : underSlice X ((u.app (op ⦋0⦌)) e) ⟶ T :=
    hoPullbackFunctor.map (𝟙 _) (constSpaceMap (SSet.const e)) (𝟙 _)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      (NatTrans.ext (funext fun _ ↦ (Category.comp_id _).trans (SSet.const_comp e u).symm))
  have hψ : ∀ k, IsWeakEquivalence (ψ.app k) := by
    intro k
    have : SSet.KanComplex ((HigherCat.decalage X).obj k) := hKX (shiftUp.op.obj k)
    have : SSet.KanComplex ((constSimplicialSpace (X _⦋0⦌)).obj k) := hKX (op ⦋0⦌)
    have : SSet.KanComplex ((constSimplicialSpace E).obj k) := ‹SSet.KanComplex E›
    have : SSet.KanComplex ((constSimplicialSpace (Δ[0] : SSet.{0})).obj k) :=
      kanComplex_stdSimplex_zero
    exact isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id _) he
      (isWeakEquivalence_id _) ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (SSet.const_comp e u).symm)
  have hU := isCompleteSegalSpace_underSlice hX (u.app (op ⦋0⦌) e)
  have hTK : ∀ n : ℕ, SSet.KanComplex (T _⦋n⦌) := by
    intro n
    have : SSet.KanComplex ((HigherCat.decalage X).obj (op ⦋n⦌)) := hKX (shiftUp.op.obj (op ⦋n⦌))
    have : SSet.KanComplex ((constSimplicialSpace (X _⦋0⦌)).obj (op ⦋n⦌)) := hKX (op ⦋0⦌)
    have : SSet.KanComplex ((constSimplicialSpace E).obj (op ⦋n⦌)) := ‹SSet.KanComplex E›
    exact kanComplex_hoPullback _ _
  exact (isCompleteSegalSpace_iff_of_isWeakEquivalence φ (fun n ↦ hφ (op ⦋n⦌))
    ((isNUpleSegal_decalage hT r 0 (zeroIndex 2)).1) hTK).2
    ((isCompleteSegalSpace_iff_of_isWeakEquivalence ψ (fun n ↦ hψ (op ⦋n⦌)) hU.1.1 hTK).1 hU)

/-- The décalage of a symmetric monoidal complete two-fold Segal space is complete along the
columns. -/
theorem isCompleteSegalSpace_decalage_column (hC : IsSymmetricMonoidalComplete C) (r : ℕ) :
    IsCompleteSegalSpace (((decalage C).obj (r : SegalGamma)).slice 1 (zeroIndex 2)) := by
  have hT := CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC
  have hX : ∀ k : Fin 2 → SimplexCategory,
      IsCompleteSegalSpace ((C.obj (r : SegalGamma)).slice 1 k) := fun k ↦ by
    have h := (hC.2 (r : SegalGamma)).2.2 1 k
    rwa [show zeroAfter (1 : Fin 2) k = k by funext i; fin_cases i <;> rfl] at h
  have hconst : ∀ q, IsCompleteSegalSpace (((Functor.const SimplexCategory).obj q).op ⋙
      C.obj (r : SegalGamma)) := fun q ↦
    ((isCompleteSegalSpace_const_iff _).2 (hT.kan ((r : SegalGamma), op q))).of_iso
      (constLineIso (C.obj (r : SegalGamma)) q)
  let L := sliceFunctor (1 : Fin 2) (zeroIndex 2)
  exact isCompleteSegalSpace_hoPullbackFunctor (Functor.whiskerLeft (lineAt r L) (decalageLeg C))
    (Functor.whiskerLeft (lineAt r L) (unitLeg C))
    ((hX _).of_iso (cellsLineIso r L (shiftColIso _)))
    (isCompleteSegalSpace_tensor ((hX _).of_iso (cellsLineIso r L (Functor.rightUnitor _)))
      ((hX _).of_iso (cellsLineIso r L (colColIso _))))
    (isCompleteSegalSpace_tensor ((hconst _).of_iso (cellsLineIso r L (rowColIso _)))
      ((isCompleteSegalSpace_const_iff _).2 (hT.kan ((0 : ℕ), op pointIndex))))

/-- The undercategory at the unit of a symmetric monoidal complete two-fold Segal space is a
symmetric monoidal complete Segal space. -/
theorem isSymmetricMonoidalComplete_under (hC : IsSymmetricMonoidalComplete C) :
    IsSymmetricMonoidalComplete (obj (decalage C)) :=
  have hT := CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC
  isSymmetricMonoidalComplete_obj (isTarget_decalage hT) (isCartesian_decalage hT)
    (isCompleteSegalSpace_decalage_row hC) (isCompleteSegalSpace_decalage_column hC)

end FusionFieldTheory.Codiagonal
