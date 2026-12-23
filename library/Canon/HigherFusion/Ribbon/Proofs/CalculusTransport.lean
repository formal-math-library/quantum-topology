import Canon.HigherFusion.Ribbon.Proofs.CalculusCells
import Canon.HigherFusion.Ribbon.Proofs.CellMoves
import Canon.Lemmas.HigherFusion.Ribbon.ContainingIntervals

/-!
# The calculus at all cells from the standard ones

Every cell has a framed picture to the standard cell over the point with the same numbers of
intervals with which the framed pictures into it are those into the standard cell together with
an operator on the parameters: the lift of the constant operator, after a move of the coordinates.
So forgetting the parameters is inverted by coherent transformations into a space indexed by
numbers of intervals, and so are the inclusions of restricted cells.  Through the cone on a cell
the calculus at the standard cell gives it at every cell.

## Main results

* `HigherFusion.exists_isParameterProjection`
* `HigherFusion.hasCalculusAt_iff_standard`, `HigherFusion.hasCalculusAt_of_standard`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat

noncomputable section

namespace HigherFusion

/-- The framed pictures into the source are those into the target with an operator on the
parameters.  Any picture goes with any operator: all parameters are forgotten, and the target is
a cell over the point (`IsParameterProjection.len_eq_zero`). -/
def IsParameterProjection {J K : FramedPictureCell} (v : J ⟶ K) : Prop :=
  ∀ (L : FramedPictureCell) (f : L ⟶ K) (r : framedParam.obj L ⟶ framedParam.obj J),
    ∃! g : L ⟶ J, g ≫ v = f ∧ framedParam.map g = r

/-- The target of a projection of the parameters is a cell over the point. -/
theorem IsParameterProjection.len_eq_zero {J K : FramedPictureCell} {v : J ⟶ K}
    (hv : IsParameterProjection v) : (framedParam.obj K).len = 0 := by
  obtain ⟨g, ⟨hg, hr⟩, -⟩ := hv K (𝟙 K) (SimplexCategory.const _ _ 0)
  have h := congrArg framedParam.map hg
  rw [Functor.map_comp, hr, CategoryTheory.Functor.map_id] at h
  have h' := fun i => congrArg (fun f => f.toOrderHom i) h
  exact (congrArg Fin.val ((h' 0).symm.trans (h' (Fin.last _)))).symm

/-- The inclusion of a restricted cell, as a framed picture. -/
abbrev restrictFramed (J : Cell) {m : ℕ} (α : Fin (m + 1) →o Fin (J.dim + 1)) :
    FramedPictureCell.mk (J.restrictParam α) ⟶ FramedPictureCell.mk J :=
  BoxCell.toFramed.map (restrictOperator J α)

/-- A framed picture whose parameters factor through an operator factors uniquely through the
inclusion of the restricted cell. -/
theorem existsUnique_factor_restrictFramed (J : Cell) {m : ℕ}
    (α : Fin (m + 1) →o Fin (J.dim + 1)) {L : FramedPictureCell}
    (f : L ⟶ FramedPictureCell.mk J)
    (r : framedParam.obj L ⟶ framedParam.obj (FramedPictureCell.mk (J.restrictParam α)))
    (hr : r ≫ framedParam.map (restrictFramed J α) = framedParam.map f) :
    ∃! g : L ⟶ FramedPictureCell.mk (J.restrictParam α),
      g ≫ restrictFramed J α = f ∧ framedParam.map g = r := by
  obtain ⟨g, ⟨hg, hgr⟩, huniq⟩ := exists_unique_factor_restrictPicture f.1 r.toOrderHom
    (congrArg SimplexCategory.Hom.toOrderHom hr).symm
  have hrot : g.rot = 1 :=
    ((comp_restrictPicture (J := J) (α := α) g).2.2.1.symm.trans
      (congrArg Picture.rot hg)).trans f.2
  refine ⟨⟨g, hrot⟩, ⟨Subtype.ext hg, SimplexCategory.Hom.ext _ _ hgr⟩, ?_⟩
  rintro g' ⟨hg', hr'⟩
  exact Subtype.ext (huniq g'.1
    ⟨congrArg Subtype.val hg', congrArg SimplexCategory.Hom.toOrderHom hr'⟩)

/-- A projection of the parameters restricts to restricted cells. -/
theorem IsParameterProjection.restrict {J : Cell} {K : FramedPictureCell}
    {v : FramedPictureCell.mk J ⟶ K} (hv : IsParameterProjection v) {m : ℕ}
    (α : Fin (m + 1) →o Fin (J.dim + 1)) :
    IsParameterProjection (restrictFramed J α ≫ v) := fun L f r => by
  obtain ⟨g₀, ⟨hg₀, hr₀⟩, hu₀⟩ := hv L f (r ≫ framedParam.map (restrictFramed J α))
  obtain ⟨g, ⟨hg, hgr⟩, hu⟩ := existsUnique_factor_restrictFramed J α g₀ r hr₀.symm
  refine ⟨g, ⟨(Category.assoc _ _ _).symm.trans ((congrArg (· ≫ v) hg).trans hg₀), hgr⟩, ?_⟩
  rintro g' ⟨hg', hr'⟩
  refine hu g' ⟨hu₀ _ ⟨(Category.assoc _ _ _).trans hg', ?_⟩, hr'⟩
  rw [Functor.map_comp, hr']

/-- A projection of the parameters preceded by an isomorphism that keeps them is one. -/
theorem IsParameterProjection.isoComp {J' J K : FramedPictureCell} {v : J ⟶ K}
    (hv : IsParameterProjection v) (u : J' ≅ J) :
    IsParameterProjection (u.hom ≫ v) := fun L f r => by
  obtain ⟨g, ⟨hg, hr⟩, hu⟩ := hv L f (r ≫ framedParam.map u.hom)
  refine ⟨g ≫ u.inv, ⟨?_, ?_⟩, ?_⟩
  · rw [Category.assoc, Iso.inv_hom_id_assoc, hg]
  · rw [Functor.map_comp, hr, Category.assoc, ← Functor.map_comp, u.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.comp_id]
  · rintro g' ⟨hg', hr'⟩
    rw [Iso.eq_comp_inv]
    exact hu _ ⟨(Category.assoc _ _ _).trans hg', by rw [Functor.map_comp, hr']⟩

/-- A constant grid over the parameters projects to the standard cell. -/
theorem isParameterProjection_restrictFramed_standard (len : Fin 3 → ℕ) (l : ℕ)
    (α : Fin (l + 1) →o Fin ((Cell.standard len).dim + 1)) :
    IsParameterProjection (restrictFramed (Cell.standard len) α) := fun _ f r =>
  existsUnique_factor_restrictFramed (Cell.standard len) α f r
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ =>
      (Fin.fin_one_eq_zero _).trans (Fin.fin_one_eq_zero _).symm)))

/-- **Every cell projects to the standard cell** with its numbers of intervals. -/
theorem exists_isParameterProjection (J : Cell) :
    ∃ v : FramedPictureCell.mk J ⟶ FramedPictureCell.mk (Cell.standard J.len),
      IsParameterProjection v := by
  let α : Fin (J.dim + 1) →o Fin ((Cell.standard J.len).dim + 1) := OrderHom.const _ 0
  obtain ⟨u, -⟩ := exists_framedIso_intervalsCell (I := J.I)
    (I' := ((Cell.standard J.len).restrictParam α).I)
    (fun i j j' h s => J.separated i h s)
    (fun i j j' h s => ((Cell.standard J.len).restrictParam α).separated i h s)
  exact ⟨u.hom ≫ restrictFramed (Cell.standard J.len) α,
    (isParameterProjection_restrictFramed_standard J.len J.dim α).isoComp u⟩

variable {Y : NUpleSimplicialSpace.{0} 3}

/-- Projections of the parameters are inverted on boxes. -/
theorem IsParameterProjection.isWeakEquivalence_precomp
    (hY : ∀ k, SSet.KanComplex (Y.obj k)) {J K : FramedPictureCell} {v : J ⟶ K}
    (hv : IsParameterProjection v) :
    HigherCat.IsWeakEquivalence
      (coherentNat.precomp (picturesMap v) (BoxCell.toIndex.op ⋙ Y)) := by
  let r : BoxCell.toFramed.op ⋙ corepresented.{0} (op J) ⟶
      operators boxParam (framedParam.obj J) :=
    { app := fun _ => ↾fun x => framedParam.map x.down.unop
      naturality := fun _ _ g => TypeCat.homEquiv.injective (funext fun x =>
        framedParam.map_comp (BoxCell.toFramed.map g.unop) x.down.unop) }
  refine isWeakEquivalence_precomp_of_parameterProjection
    (G := BoxCell.toIndex.op ⋙ Y) (fun _ => hY _) (hasInvariantLifts_boxParam Y) _
    (Functor.whiskerLeft BoxCell.toFramed.op (corepresented.map.{0} v.op)) r fun L => ?_
  let L' : FramedPictureCell := BoxCell.toFramed.obj L.unop
  constructor
  · rintro ⟨x⟩ ⟨y⟩ hxy
    have h₁ : x.unop ≫ v = y.unop ≫ v :=
      congrArg (fun z => z.1.down.unop) hxy
    have h₂ : framedParam.map x.unop = framedParam.map y.unop := congrArg Prod.snd hxy
    exact ULift.ext _ _ (Quiver.Hom.unop_inj
      ((hv L' _ _).unique ⟨rfl, rfl⟩ ⟨h₁.symm, h₂.symm⟩))
  · rintro ⟨⟨f⟩, q⟩
    obtain ⟨g, ⟨hg, hgq⟩, -⟩ := hv L' f.unop q
    exact ⟨ULift.up g.op, Prod.ext (ULift.ext _ _ (Quiver.Hom.unop_inj hg)) hgq⟩

/-- The inclusion of a restricted cell is inverted on boxes. -/
theorem isWeakEquivalence_precomp_restrictFramed (hY : ∀ k, SSet.KanComplex (Y.obj k)) (J : Cell)
    {m : ℕ} (α : Fin (m + 1) →o Fin (J.dim + 1)) :
    HigherCat.IsWeakEquivalence
      (coherentNat.precomp (picturesMap (restrictFramed J α)) (BoxCell.toIndex.op ⋙ Y)) := by
  obtain ⟨v, hv⟩ := exists_isParameterProjection J
  have h := (hv.restrict α).isWeakEquivalence_precomp hY
  have e : picturesMap (restrictFramed J α ≫ v) =
      picturesMap (restrictFramed J α) ≫ picturesMap v := by
    ext L n x
    exact ULift.ext _ _ (Quiver.Hom.unop_inj (Category.assoc x.down.unop _ v).symm)
  rw [e, coherentNat.precomp_comp] at h
  exact (hv.isWeakEquivalence_precomp hY).of_comp_left h

/-- The calculus at a restricted cell is that at the cell. -/
theorem hasCalculusAt_restrictParam_iff (hY : ∀ k, SSet.KanComplex (Y.obj k)) (J : Cell)
    {m : ℕ} (α : Fin (m + 1) →o Fin (J.dim + 1)) :
    HasCalculusAt Y (J.restrictParam α) ↔ HasCalculusAt Y J := by
  refine hasCalculusAt_iff_of_operator (restrictOperator J α) ?_
    (isWeakEquivalence_precomp_restrictFramed hY J α)
  change HigherCat.IsWeakEquivalence
    (Y.map (𝟙 (op fun i => (⦋J.len i⦌ : SimplexCategory))))
  rw [Y.map_id]
  exact HigherCat.isWeakEquivalence_id _

/-- Cells with the same numbers of intervals and equal families are equal. -/
theorem intervalsCell_congr {l : ℕ} {k : Fin 3 → ℕ} {I I' : ∀ i, IntSimplex (k i) l} (e : I = I')
    (hI : ∀ i, IsSeparatedFamily (I i)) (hI' : ∀ i, IsSeparatedFamily (I' i)) :
    intervalsCell I hI = intervalsCell I' hI' := by
  subst e
  rfl

/-- **The calculus at a cell is that at the standard cell** with its numbers of intervals. -/
theorem hasCalculusAt_iff_standard (hY : ∀ k, SSet.KanComplex (Y.obj k)) (J : Cell) :
    HasCalculusAt Y J ↔ HasCalculusAt Y (Cell.standard J.len) := by
  let C : Cell := intervalsCell (fun i => coneFamily (J.I i))
    fun i => isSeparatedFamily_coneFamily fun j j' h s => J.separated i h s
  have hbase : C.restrictParam ⟨Fin.succ, fun _ _ h => Fin.succ_le_succ_iff.2 h⟩ = J :=
    intervalsCell_congr (funext fun i => coneFamily_spatial_succ (J.I i))
      (fun i => (isSeparatedFamily_coneFamily fun j j' h s => J.separated i h s).spatial _)
      fun i j j' h s => J.separated i h s
  have hapex : C.restrictParam (OrderHom.const (Fin 1) 0) = Cell.standard J.len :=
    intervalsCell_congr (funext fun i => coneFamily_spatial_zero (J.I i) _ fun _ => rfl)
      (fun i => (isSeparatedFamily_coneFamily fun j j' h s => J.separated i h s).spatial _)
      fun _ => isSeparatedFamily_standardIntervals
  have h₁ := hasCalculusAt_restrictParam_iff hY C
    ⟨Fin.succ, fun _ _ h => Fin.succ_le_succ_iff.2 h⟩
  have h₂ := hasCalculusAt_restrictParam_iff hY C (OrderHom.const (Fin 1) 0)
  rw [hbase] at h₁
  rw [hapex] at h₂
  exact h₁.trans h₂.symm

/-- **The calculus at all cells from the standard ones.** -/
theorem hasCalculusAt_of_standard (hY : ∀ k, SSet.KanComplex (Y.obj k))
    (h : ∀ len : Fin 3 → ℕ, HasCalculusAt Y (Cell.standard len)) (J : BoxCell) :
    HasCalculusAt Y J :=
  (hasCalculusAt_iff_standard hY J.cell).2 (h _)

end HigherFusion

end
