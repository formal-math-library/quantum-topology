import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.ConstantPins
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.TensorFunctor
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.Scalars

/-!
# Scalars of a triangle between two bendings

An edge moving along a path is conjugated by the invertible 1-morphisms of the paths of its ends,
and these are images of 1-morphisms over other labels when the paths are.  A triangle whose short
sides bend the endomorphisms of the first point of a pair at its middle by equivalences has
scalars.

## Main results

* `CobordismLow.DimensionTwo.DualPart.exists_conj_valueArr_of_edge`: an edge moved along a path.
* `CobordismLow.DimensionTwo.DualPart.exists_conj_edgeArr_of_source`,
  `exists_conj_edgeArr_of_target`: the moved edge with an end over two labels.
* `CobordismLow.DimensionTwo.DualPart.hasScalars_of_isEquivalence`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge SSet.modelCategoryQuillen
open scoped Bicategory

noncomputable section

namespace CobordismLow.DimensionTwo.DualPart

section Move

variable {Y Y' : SimplicialObject (SimplicialObject SSet.{0})}
  {hrows : ∀ a, IsSegalSpace (Y.obj a)}
  {hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)}

/-- An image of a pinned edge over a degenerate one is one. -/
theorem IsPinPath.map (φ : Y ⟶ Y') {y y' : levelPoint (pinned Y) 0} {T : levelPoint (pinned Y) 1}
    (h : IsPinPath y y' T) :
    IsPinPath (mapPoint (pinnedMap φ) y) (mapPoint (pinnedMap φ) y')
      (mapPoint (pinnedMap φ) T) := by
  obtain ⟨h, h₁, h₀⟩ := h
  have e : ∀ {n : ℕ} (x : levelPoint (pinned Y) n),
      mapPoint (pinnedι Y') (mapPoint (pinnedMap φ) x) = mapPoint φ (mapPoint (pinnedι Y) x) :=
    fun {n} x => congrArg (fun k => ((k.app (op ⦋n⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) x)
      (pinnedMap_comp_pinnedι φ)
  refine ⟨?_, (levelMap_mapPoint _ _ T).trans (congrArg _ h₁),
    (levelMap_mapPoint _ _ T).trans (congrArg _ h₀)⟩
  rw [e, e, h]
  exact (levelMap_mapPoint φ _ _).symm

variable (hrows hcols) in
/-- A path of points lifts to a path of pins from the constant pin, with inverse pinned edges
between its last pin and the constant pin of the last point. -/
theorem exists_pin_lift (γ : ((Y _⦋0⦌) _⦋0⦌) _⦋1⦌) {x x' : levelPoint Y 0}
    (hx : ((Y _⦋0⦌) _⦋0⦌).δ 1 γ = x) (hx' : ((Y _⦋0⦌) _⦋0⦌).δ 0 γ = x') :
    ∃ (g : ((pinned Y _⦋0⦌) _⦋0⦌) _⦋1⦌) (p : valueObj hrows hcols x ⟶ valueObj hrows hcols x')
      (p' : valueObj hrows hcols x' ⟶ valueObj hrows hcols x),
      (((pinnedι Y).app (op ⦋0⦌)).app (op ⦋0⦌)).app (op ⦋1⦌) g = γ ∧
        ((pinned Y _⦋0⦌) _⦋0⦌).δ 1 g = pinPoint x ∧ IsInvertible p ∧ IsInvertible p' ∧
        IsPinPath (((pinned Y _⦋0⦌) _⦋0⦌).δ 0 g) (pinPoint x') p.edge ∧
        IsPinPath (pinPoint x') (((pinned Y _⦋0⦌) _⦋0⦌).δ 0 g) p'.edge := by
  have := (hrows (op ⦋0⦌)).kanComplex_obj (op ⦋0⦌)
  have : HomotopicalAlgebra.Fibration (((pinnedι Y).app (op ⦋0⦌)).app (op ⦋0⦌)) :=
    fibration_pinnedι_app hrows _ _
  obtain ⟨g, hg₁, hg⟩ := Canon.exists_lift_edge (((pinnedι Y).app (op ⦋0⦌)).app (op ⦋0⦌))
    (pinPoint x) 1 γ (hx.trans (mapPoint_pinnedι_pinPoint x).symm)
  have hm : markOf (pinnedMark Y) (((pinned Y _⦋0⦌) _⦋0⦌).δ 0 g) = x :=
    (IsMarked.mark_eq_of_π₀_eq _ (SSet.π₀.sound (SSet.Edge.mk g hg₁ rfl))).symm.trans
      (markOf_pinPoint x)
  have hy : mapPoint (pinnedι Y) (((pinned Y _⦋0⦌) _⦋0⦌).δ 0 g) =
      mapPoint (pinnedι Y) (pinPoint x') :=
    (SSet.δ_naturality_apply _ 0 g).trans ((congrArg _ hg).trans
      (hx'.trans (mapPoint_pinnedι_pinPoint x').symm))
  obtain ⟨p, p', hi, hj, hp, hp'⟩ := exists_equivalence_of_pins (hrows := hrows) (hcols := hcols)
    (a := valueObj hrows hcols x) (a' := valueObj hrows hcols x') hy hm (markOf_pinPoint x')
  exact ⟨g, p, p', hg, hg₁, ⟨p', hi, hj⟩, ⟨p, hj.map Iso.symm, hi.map Iso.symm⟩, hp, hp'⟩

/-- **An edge moved along a path** is conjugated by the pinned edges of the paths of its ends. -/
theorem exists_conj_valueArr_of_edge (Γ : ((Y _⦋1⦌) _⦋0⦌) _⦋1⦌) {e e' : levelPoint Y 1}
    (he : ((Y _⦋1⦌) _⦋0⦌).δ 1 Γ = e) (he' : ((Y _⦋1⦌) _⦋0⦌).δ 0 Γ = e')
    {x y x' y' : levelPoint Y 0} (hx : startOf e = x) (hy : endOf e = y) (hx' : startOf e' = x')
    (hy' : endOf e' = y') {g₀ g₁ : ((pinned Y _⦋0⦌) _⦋0⦌) _⦋1⦌}
    (h₀ : (((pinnedι Y).app (op ⦋0⦌)).app (op ⦋0⦌)).app (op ⦋1⦌) g₀ =
      (((Y.map (SimplexCategory.δ (1 : Fin 2)).op).app (op ⦋0⦌))).app (op ⦋1⦌) Γ)
    (h₁ : (((pinnedι Y).app (op ⦋0⦌)).app (op ⦋0⦌)).app (op ⦋1⦌) g₁ =
      (((Y.map (SimplexCategory.δ (0 : Fin 2)).op).app (op ⦋0⦌))).app (op ⦋1⦌) Γ)
    (hg₀ : ((pinned Y _⦋0⦌) _⦋0⦌).δ 1 g₀ = pinPoint x)
    (hg₁ : ((pinned Y _⦋0⦌) _⦋0⦌).δ 1 g₁ = pinPoint y)
    {p : valueObj hrows hcols x ⟶ valueObj hrows hcols x'}
    {q : valueObj hrows hcols y' ⟶ valueObj hrows hcols y}
    (hp : IsPinPath (((pinned Y _⦋0⦌) _⦋0⦌).δ 0 g₀) (pinPoint x') p.edge)
    (hq : IsPinPath (pinPoint y') (((pinned Y _⦋0⦌) _⦋0⦌).δ 0 g₁) q.edge) :
    Nonempty (valueArr hrows hcols e hx hy ≅ p ≫ valueArr hrows hcols e' hx' hy' ≫ q) := by
  let h := isMarked_pinned hrows hcols
  have c₀ : SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2) = SimplexCategory.δ (1 : Fin 2) := by decide
  have c₁ : SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2) = SimplexCategory.δ (0 : Fin 2) := by decide
  obtain ⟨φ, hφ, hv⟩ := exists_pinned_lift (Y := Y) (a := op ⦋1⦌) (b := op ⦋0⦌)
    (SSet.yonedaEquiv.symm Γ)
    (fun v => SSet.yonedaEquiv.symm (![g₀, g₁] v)) fun v => SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      fin_cases v
      · refine h₀.trans ?_
        show _ = ((Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌)).app _ Γ
        rw [c₀]
      · refine h₁.trans ?_
        show _ = ((Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌)).app _ Γ
        rw [c₁])
  let P := SSet.yonedaEquiv φ
  have hP : (((pinnedι Y).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋1⦌) P = Γ :=
    (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv hφ).trans (Equiv.apply_symm_apply _ _))
  have hend : ∀ (i : Fin 2) (v : Fin 2),
      levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (((pinned Y _⦋1⦌) _⦋0⦌).δ i P) =
        ((pinned Y _⦋0⦌) _⦋0⦌).δ i (![g₀, g₁] v) := fun i v =>
    (SSet.δ_naturality_apply (vertexApp (pinned Y) (op ⦋1⦌) (op ⦋0⦌) v) i P).trans
      (congrArg _ ((SSet.yonedaEquiv_comp _ _).symm.trans
        ((congrArg SSet.yonedaEquiv (hv v)).trans (Equiv.apply_symm_apply _ _))))
  have himg : ∀ i : Fin 2, mapPoint (pinnedι Y) (((pinned Y _⦋1⦌) _⦋0⦌).δ i P) =
      ((Y _⦋1⦌) _⦋0⦌).δ i Γ := fun i =>
    (SSet.δ_naturality_apply _ i P).trans (congrArg _ hP)
  let L := ((pinned Y _⦋1⦌) _⦋0⦌).δ 0 P
  have hsrc : ((pinned Y _⦋1⦌) _⦋0⦌).δ 1 P = pinAt e := by
    refine pinned_point_ext (((himg 1).trans he).trans (mapPoint_pinnedι_pinAt e).symm) fun v => ?_
    rw [levelMap_const_pinAt]
    refine (hend 1 v).trans ?_
    fin_cases v
    · exact hg₀.trans (congrArg pinPoint
        (hx.symm.trans (congrArg (levelMap · e) c₀.symm)))
    · exact hg₁.trans (congrArg pinPoint
        (hy.symm.trans (congrArg (levelMap · e) c₁.symm)))
  have hπ : SSet.π₀.mk (valueArr hrows hcols e hx hy).edge = SSet.π₀.mk L :=
    SSet.π₀.sound (SSet.Edge.mk P hsrc rfl)
  let f : valueObj hrows hcols x ⟶ valueObj hrows hcols y :=
    ⟨L, (IsMarked.mark_eq_of_π₀_eq _ (IsMarked.π₀_levelMap_eq _ hπ)).symm.trans
        (valueArr hrows hcols e hx hy).start_eq,
      (IsMarked.mark_eq_of_π₀_eq _ (IsMarked.π₀_levelMap_eq _ hπ)).symm.trans
        (valueArr hrows hcols e hx hy).end_eq⟩
  obtain ⟨i⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := h.isPinned.segal 1)
    (p := (valueArr hrows hcols e hx hy).point) (q := f.point) hπ
  obtain ⟨j⟩ := exists_conj_iso (hrows := hrows) (hcols := hcols) (L := L) (M := pinAt e')
    (((himg 0).trans he').trans (mapPoint_pinnedι_pinAt e').symm) (by decide : (0 : Fin 2) ≤ 1)
    (p := p) (q' := q) (f := f) (f₀ := valueArr hrows hcols e' hx' hy')
    (by
      rw [hend 0 0, levelMap_const_pinAt, c₀, show levelMap _ e' = x' from hx']
      exact hp)
    (by
      rw [hend 0 1, levelMap_const_pinAt, c₁, show levelMap _ e' = y' from hy']
      exact hq)
    (eqToHom (congrArg HoPoint.mk (edgeOf_self L)))
    (eqToHom (congrArg HoPoint.mk (edgeOf_self (pinAt e'))))
  exact ⟨isoOfCell i ≪≫ j⟩

end Move

section Labels

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hC : IsSymmetricMonoidalComplete C}
  {l k : SegalGamma} (φ : l ⟶ k) (γ : ((((C.obj l).cells 1) _⦋0⦌) _⦋0⦌) _⦋1⦌)
  {w w' : LabelBicat hC l} (hw : ((((C.obj l).cells 1) _⦋0⦌) _⦋0⦌).δ 1 γ = w.mark)
  (hw' : ((((C.obj l).cells 1) _⦋0⦌) _⦋0⦌).δ 0 γ = w'.mark)
  (Γ : ((((C.obj k).cells 1) _⦋1⦌) _⦋0⦌) _⦋1⦌) {e e' : levelPoint ((C.obj k).cells 1) 1}
  (he : ((((C.obj k).cells 1) _⦋1⦌) _⦋0⦌).δ 1 Γ = e)
  (he' : ((((C.obj k).cells 1) _⦋1⦌) _⦋0⦌).δ 0 Γ = e')

include hw hw' in
/-- A path over other labels lifts to pins whose images are pinned edges of the image path. -/
theorem exists_image_lift :
    ∃ (g : (((pinned ((C.obj k).cells 1)) _⦋0⦌) _⦋0⦌) _⦋1⦌) (p : w ⟶ w') (p' : w' ⟶ w),
      (((pinnedι ((C.obj k).cells 1)).app (op ⦋0⦌)).app (op ⦋0⦌)).app (op ⦋1⦌) g =
          (((cellsMap 1 (C.map φ)).app (op ⦋0⦌)).app (op ⦋0⦌)).app (op ⦋1⦌) γ ∧
        (((pinned ((C.obj k).cells 1)) _⦋0⦌) _⦋0⦌).δ 1 g =
          pinPoint ((labelMap hC φ).obj w).mark ∧
        IsInvertible p ∧ IsInvertible p' ∧
        IsPinPath ((((pinned ((C.obj k).cells 1)) _⦋0⦌) _⦋0⦌).δ 0 g)
          (pinPoint ((labelMap hC φ).obj w').mark) ((labelHom hC φ rfl rfl).obj p).edge ∧
        IsPinPath (pinPoint ((labelMap hC φ).obj w').mark)
          ((((pinned ((C.obj k).cells 1)) _⦋0⦌) _⦋0⦌).δ 0 g)
          ((labelHom hC φ rfl rfl).obj p').edge := by
  obtain ⟨g, p, p', hg, hg₁, hp, hp', h, h'⟩ := exists_pin_lift
    (isSegalSpace_cells_row hC l) (isSegalSpace_cells_column hC l) γ hw hw'
  let M := pinnedMap (cellsMap 1 (C.map φ))
  refine ⟨((M.app (op ⦋0⦌)).app (op ⦋0⦌)).app (op ⦋1⦌) g, p, p', ?_,
    (SSet.δ_naturality_apply _ 1 g).symm.trans ((congrArg (mapPoint M) hg₁).trans
      (mapPoint_pinnedMap_pinPoint _ _)), hp, hp', ?_, ?_⟩
  · refine Eq.trans ?_ (congrArg _ hg)
    exact congrArg
      (fun t : pinned ((C.obj l).cells 1) ⟶ (C.obj k).cells 1 =>
        ((t.app (op ⦋0⦌)).app (op ⦋0⦌)).app (op ⦋1⦌) g)
      (pinnedMap_comp_pinnedι (cellsMap 1 (C.map φ)))
  · rw [← SSet.δ_naturality_apply, edge_labelHom]
    exact mapPoint_pinnedMap_pinPoint (cellsMap 1 (C.map φ)) w'.mark ▸ h.map _
  · rw [← SSet.δ_naturality_apply, edge_labelHom]
    exact mapPoint_pinnedMap_pinPoint (cellsMap 1 (C.map φ)) w'.mark ▸ h'.map _

include hw hw' he he' in
/-- **An edge moved with its first end over other labels.** -/
theorem exists_conj_edgeArr_of_source
    (hΓ : ((((C.obj k).cells 1).map (SimplexCategory.δ (1 : Fin 2)).op).app (op ⦋0⦌)).app
        (op ⦋1⦌) Γ = (((cellsMap 1 (C.map φ)).app (op ⦋0⦌)).app (op ⦋0⦌)).app (op ⦋1⦌) γ)
    {o o' : LabelBicat hC k} (hs : startOf e = ((labelMap hC φ).obj w).mark)
    (ht : endOf e = o.mark) (hs' : startOf e' = ((labelMap hC φ).obj w').mark)
    (ht' : endOf e' = o'.mark) :
    ∃ (p : w ⟶ w') (j : o' ⟶ o), IsInvertible p ∧ IsInvertible j ∧
      Nonempty (valueArr (isSegalSpace_cells_row hC k) (isSegalSpace_cells_column hC k) e hs ht ≅
        (labelHom hC φ rfl rfl).obj p ≫
          valueArr (isSegalSpace_cells_row hC k) (isSegalSpace_cells_column hC k) e' hs' ht' ≫
            j) := by
  obtain ⟨g, p, -, hg, hg₁, hp, -, h, -⟩ := exists_image_lift φ γ hw hw'
  obtain ⟨g', -, j, hg', hg₁', -, hj, -, h'⟩ := exists_pin_lift
    (isSegalSpace_cells_row hC k) (isSegalSpace_cells_column hC k)
    (((((C.obj k).cells 1).map (SimplexCategory.δ (0 : Fin 2)).op).app (op ⦋0⦌)).app (op ⦋1⦌) Γ)
    (x := o.mark) (x' := o'.mark)
    ((SSet.δ_naturality_apply _ 1 Γ).symm.trans ((congrArg (levelMap _) he).trans ht))
    ((SSet.δ_naturality_apply _ 0 Γ).symm.trans ((congrArg (levelMap _) he').trans ht'))
  exact ⟨p, j, hp, hj, exists_conj_valueArr_of_edge Γ he he' hs ht hs' ht' (hg.trans hΓ.symm) hg'
    hg₁ hg₁' h h'⟩

include hw hw' he he' in
/-- **An edge moved with its second end over other labels.** -/
theorem exists_conj_edgeArr_of_target
    (hΓ : ((((C.obj k).cells 1).map (SimplexCategory.δ (0 : Fin 2)).op).app (op ⦋0⦌)).app
        (op ⦋1⦌) Γ = (((cellsMap 1 (C.map φ)).app (op ⦋0⦌)).app (op ⦋0⦌)).app (op ⦋1⦌) γ)
    {o o' : LabelBicat hC k} (hs : startOf e = o.mark)
    (ht : endOf e = ((labelMap hC φ).obj w).mark) (hs' : startOf e' = o'.mark)
    (ht' : endOf e' = ((labelMap hC φ).obj w').mark) :
    ∃ (j : o ⟶ o') (p : w' ⟶ w), IsInvertible j ∧ IsInvertible p ∧
      Nonempty (valueArr (isSegalSpace_cells_row hC k) (isSegalSpace_cells_column hC k) e hs ht ≅
        j ≫ valueArr (isSegalSpace_cells_row hC k) (isSegalSpace_cells_column hC k) e' hs' ht' ≫
          (labelHom hC φ rfl rfl).obj p) := by
  obtain ⟨g, -, p, hg, hg₁, -, hp, -, h⟩ := exists_image_lift φ γ hw hw'
  obtain ⟨g', j, -, hg', hg₁', hj, -, h', -⟩ := exists_pin_lift
    (isSegalSpace_cells_row hC k) (isSegalSpace_cells_column hC k)
    (((((C.obj k).cells 1).map (SimplexCategory.δ (1 : Fin 2)).op).app (op ⦋0⦌)).app (op ⦋1⦌) Γ)
    (x := o.mark) (x' := o'.mark)
    ((SSet.δ_naturality_apply _ 1 Γ).symm.trans ((congrArg (levelMap _) he).trans hs))
    ((SSet.δ_naturality_apply _ 0 Γ).symm.trans ((congrArg (levelMap _) he').trans hs'))
  exact ⟨j, p, hj, hp, exists_conj_valueArr_of_edge Γ he he' hs ht hs' ht' hg' (hg.trans hΓ.symm)
    hg₁' hg₁ h' h⟩

end Labels

section Triangle

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hC : IsSymmetricMonoidalComplete C}

/-- **Bendings at the middle give scalars.** A triangle whose first side bends the endomorphisms
of the first point of a pair at its middle by an equivalence, and whose second side bends them out
by one, has scalars. -/
theorem hasScalars_of_isEquivalence (T : levelPoint ((C.obj oneLabel).cells 1) 2)
    (w : LabelBicat hC twoLabel) {a c : LabelBicat hC oneLabel}
    {p q : levelPoint ((C.obj oneLabel).cells 1) 1} (hp : edgeOf _ T 0 1 = p)
    (hq : edgeOf _ T 1 2 = q) (hs : startOf p = a.mark)
    (ht : endOf p = ((labelMap hC gammaFold).obj w).mark)
    (hs' : startOf q = ((labelMap hC gammaFold).obj w).mark) (ht' : endOf q = c.mark)
    [hbend : (Bicategory.bend (x := Pseudofunctor.EndBicat.pt _) (tensorWith hC w)
      (valueArr (isSegalSpace_cells_row hC oneLabel) (isSegalSpace_cells_column hC oneLabel) p
        hs ht)).IsEquivalence]
    [hbendOut : (Bicategory.bendOut (x := Pseudofunctor.EndBicat.pt _) (tensorWith hC w)
      (valueArr (isSegalSpace_cells_row hC oneLabel) (isSegalSpace_cells_column hC oneLabel) q
        hs' ht')).IsEquivalence] :
    HasScalars (isSegalSpace_cells_row hC oneLabel) (isSegalSpace_cells_column hC oneLabel) T := by
  let hr := isSegalSpace_cells_row hC oneLabel
  let hc' := isSegalSpace_cells_column hC oneLabel
  let h := isMarked_pinned hr hc'
  let hW := h.isPinned
  let F := filler (valueArr hr hc' p hs ht) (valueArr hr hc' q hs' ht')
  have e₂ : levelMap (SimplexCategory.δ (2 : Fin 3)) (pinAt T) = (valueArr hr hc' p hs ht).edge :=
    (levelMap_pinAt _ T).trans (congrArg pinAt (Eq.trans
      (congrArg (levelMap · T) (by decide : SimplexCategory.δ (2 : Fin 3) =
        SimplexCategory.mkOfLe 0 (0 ⊔ 1) le_sup_left)) hp))
  have e₀ : levelMap (SimplexCategory.δ (0 : Fin 3)) (pinAt T) = (valueArr hr hc' q hs' ht').edge :=
    (levelMap_pinAt _ T).trans (congrArg pinAt (Eq.trans
      (congrArg (levelMap · T) (by decide : SimplexCategory.δ (0 : Fin 3) =
        SimplexCategory.mkOfLe 1 (1 ⊔ 2) le_sup_left)) hq))
  have f₂ : levelMap (SimplexCategory.δ (2 : Fin 3)) F = edgeOf _ F 0 1 :=
    congrArg (levelMap · F) (by decide)
  have f₀ : levelMap (SimplexCategory.δ (0 : Fin 3)) F = edgeOf _ F 1 2 :=
    congrArg (levelMap · F) (by decide)
  let i := fillerFirst (valueArr hr hc' p hs ht) (valueArr hr hc' q hs' ht')
  let j := fillerSecond (valueArr hr hc' p hs ht) (valueArr hr hc' q hs' ht')
  obtain ⟨u, ⟨hu₂, hu₀⟩, -⟩ := hW.existsUnique_two e₂ e₀ f₂ f₀ i.inv j.inv
  obtain ⟨v, ⟨hv₂, hv₀⟩, -⟩ := hW.existsUnique_two f₂ f₀ e₂ e₀ i.hom j.hom
  have : IsIso u := ⟨v,
    (hW.existsUnique_two e₂ e₀ e₂ e₀ (𝟙 _) (𝟙 _)).unique
      ⟨by rw [hW.face_comp _ _ f₂, hu₂, hv₂]; exact i.inv_hom_id,
        by rw [hW.face_comp _ _ f₀, hu₀, hv₀]; exact j.inv_hom_id⟩
      ⟨hW.face_id _ _, hW.face_id _ _⟩,
    (hW.existsUnique_two f₂ f₀ f₂ f₀ (𝟙 _) (𝟙 _)).unique
      ⟨by rw [hW.face_comp _ _ e₂, hu₂, hv₂]; exact i.hom_inv_id,
        by rw [hW.face_comp _ _ e₀, hu₀, hv₀]; exact j.hom_inv_id⟩
      ⟨hW.face_id _ _, hW.face_id _ _⟩⟩
  have hπ := π₀_eq_of_isIso_arrow (isCompleteSegalSpace_cells_row hC oneLabel (op ⦋2⦌))
    ((HoPoint.arrow u).map ((pinnedι ((C.obj oneLabel).cells 1)).app (op ⦋2⦌)))
    (((HoPoint.isIso_iff u).1 inferInstance).map _)
  exact hasScalars_of_bend _ _ (tensorWith hC w) (x := Pseudofunctor.EndBicat.pt _)
    (valueArr hr hc' p hs ht) (valueArr hr hc' q hs' ht')
    ((congrArg SSet.π₀.mk (mapPoint_pinnedι_pinAt T).symm).trans hπ)

end Triangle

end CobordismLow.DimensionTwo.DualPart
