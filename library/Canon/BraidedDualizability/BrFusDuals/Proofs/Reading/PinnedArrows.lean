/-
Homotopy categories of spaces of arrows in the homotopy bicategory of pinned cells.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.PinnedHom

/-!
# Arrows as 1-morphisms of the homotopy bicategory

The objects of a space of arrows give 1-morphisms between the marks of their ends and the arrows
between them give 2-morphisms, functorially.

* `BraidedDualizability.Reading.isHomotopyPullback_pinHom`: the spaces of arrows are levelwise
  the homotopy fibre of the pinned edges over the marks.
* `BraidedDualizability.Reading.markedHom`, an equivalence by `full_markedHom`,
  `faithful_markedHom` and `essSurj_markedHom`.
-/

noncomputable section

universe v

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Algebras

namespace BraidedDualizability.Reading

variable {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 2)} (hX : IsCompleteNFoldSegal X) (x y : X.Obj)

/-- An object as an object of the homotopy bicategory of 1- and 2-cells. -/
abbrev markedObj : levelHomotopyBicat hX.1.1 :=
  ⟨levelObject x⟩

/-- Arrows and arrows between them, on the points of the pinned edges. -/
def pinnedPoints : hoCat (X.homSpace x y) ⥤
    HoPoint ((isMarked_levelCells hX.1.1).isPinned.segal 1) :=
  toPoints (isCompleteNFoldSegal_homSpace hX x y) ⋙ HoPoint.map (pinHom X x y)

/-- Arrows as 1-morphisms and arrows between them as 2-morphisms. -/
def markedHom : hoCat (X.homSpace x y) ⥤ (markedObj hX x ⟶ markedObj hX y) where
  obj p :=
    { edge := ((pinnedPoints hX x y).obj p).point
      start_eq := (marksOf_levelMap (SimplexCategory.δ (1 : Fin 2)) _ (0 : Fin 1)).trans
        (congrFun (marksOf_pinHom X x y ((toPoints _).obj p).point) 0)
      end_eq := (marksOf_levelMap (SimplexCategory.δ (0 : Fin 2)) _ (0 : Fin 1)).trans
        (congrFun (marksOf_pinHom X x y ((toPoints _).obj p).point) 1) }
  map φ := (pinnedPoints hX x y).map φ
  map_id p := (pinnedPoints hX x y).map_id p
  map_comp φ ψ := (pinnedPoints hX x y).map_comp φ ψ

/-- The marks of two objects, as a family over the point. -/
def endsMarks : terminalSpace ⟶ marksRow (X.cells 1) (op ⦋1⦌) where
  app _ := SSet.const (fun v : Fin 2 => ![levelObject x, levelObject y] v)
  naturality _ _ _ := vertexPower.hom_ext fun _ => rfl

include hX in
/-- The spaces of arrows between two objects are levelwise the homotopy fibre of the pinned edges
over the marks of the objects. -/
theorem isHomotopyPullback_pinHom (b : SimplexCategoryᵒᵖ) :
    IsHomotopyPullback ((pinHom X x y).app b) ((toTerminalSpace _).app b)
      (((marksLeg (X.cells 1)).app (op ⦋1⦌)).app b) ((endsMarks x y).app b) := by
  have hr : ∀ a, IsSegalSpace ((X.cells 1).obj a) := fun a =>
    hX.1.1.isSegalSpace_cells_row (by omega) a
  have := (hr (op ⦋1⦌)).kanComplex_obj b
  have := (hr (op ⦋0⦌)).kanComplex_obj b
  have := discrete_kanComplex.{v} (levelPoint (X.cells 1) 0)
  have : SSet.KanComplex (Δ[0] : SSet.{v}) := kanComplex_stdSimplex_zero
  have : SSet.KanComplex (((vertexRows ((X.cells 1) _⦋0⦌)).obj (op ⦋1⦌)).obj b) :=
    kanComplex_vertexPower (op ⦋1⦌) (((X.cells 1) _⦋0⦌).obj b)
  have : SSet.KanComplex ((marksRow (X.cells 1) (op ⦋1⦌)).obj b) :=
    kanComplex_vertexPower (op ⦋1⦌) (discrete.obj (levelPoint (X.cells 1) 0))
  let f : ((X.cells 1).obj (op ⦋1⦌)).obj b ⟶ ((vertexRows ((X.cells 1) _⦋0⦌)).obj (op ⦋1⦌)).obj b :=
    ((vertexLeg (X.cells 1)).app (op ⦋1⦌)).app b
  let g : (marksRow (X.cells 1) (op ⦋1⦌)).obj b ⟶
      ((vertexRows ((X.cells 1) _⦋0⦌)).obj (op ⦋1⦌)).obj b :=
    ((markLeg (X.cells 1)).app (op ⦋1⦌)).app b
  let d : (Δ[0] : SSet.{v}) ⟶ (marksRow (X.cells 1) (op ⦋1⦌)).obj b := (endsMarks x y).app b
  have h₁ := congrArg (fun t => t.app b) (ends_comp_endsBack X)
  have h₂ : (Functor.whiskerLeft (onePlace n).op (lift (X.objPoint x) (X.objPoint y))).app b ≫
      (endsBack X).app b = 𝟙 _ ≫ d ≫ g :=
    (congrArg (fun t => t.app b) (objPoints_comp_endsBack X x y)).trans (Category.id_comp _).symm
  have hP : (cellsLevel X (op ⦋0⦌)).app b ≫ placeMap X (op ⦋0⦌) b = 𝟙 _ :=
    congrArg (fun t => (t.app (op ⦋0⦌)).app b) (cellsPlace X).inv_hom_id
  have hE : (endsBack X).app b ≫ endsMap X b = 𝟙 _ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_fst _ _)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
          (vertexPower.lift_π (a := op ⦋1⦌) _ (0 : Fin 2))).trans ((Category.assoc _ _ _).trans
            ((congrArg (_ ≫ ·) hP).trans (Category.comp_id _))))))).trans (Category.id_comp _).symm
    · exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_snd _ _)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
          (vertexPower.lift_π (a := op ⦋1⦌) _ (1 : Fin 2))).trans ((Category.assoc _ _ _).trans
            ((congrArg (_ ≫ ·) hP).trans (Category.comp_id _))))))).trans (Category.id_comp _).symm
  obtain ⟨E, e₁, e₂⟩ := isIso_endsMap X b
  have eE : (endsBack X).app b = E := (Category.comp_id _).symm.trans
    ((congrArg ((endsBack X).app b ≫ ·) e₁.symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ E) hE).trans (Category.id_comp _))))
  have : IsIso ((endsBack X).app b) := ⟨endsMap X b, hE, eE ▸ e₁⟩
  have : IsIso ((cellsLevel X (op ⦋1⦌)).app b) :=
    (((cellsPlace X).app (op ⦋1⦌)).app b).isIso_inv
  have hω : IsWeakEquivalence (hoPullback.map (f' := f) (g' := d ≫ g)
      ((cellsLevel X (op ⦋1⦌)).app b) (𝟙 _) ((endsBack X).app b) h₁ h₂) :=
    @isWeakEquivalence_of_isIso _ _ _ (hoPullback.isIso_map _ _ _ _ _)
  have hsq := isHomotopyPullback_hoPullback_map_snd f g d
  refine (isHomotopyPullback_iff_of_isWeakEquivalence hω (isWeakEquivalence_id _)
    (isWeakEquivalence_id _) (isWeakEquivalence_id _) ?_ ?_ ?_ ?_ ?_ hsq.w).2 hsq
  · refine (Category.comp_id _).trans (Eq.trans ?_
      (hoPullback.map_comp _ _ _ h₁ h₂ (f'' := f) (g'' := g) _ _ _
        ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _)).symm)
    exact hoPullback.map_congr h₁ (congrArg (fun t => t.app b) (objPoints_comp_endsBack X x y))
      (Category.comp_id _).symm (Category.id_comp _).symm (Category.comp_id _).symm
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (hoPullback.map_snd _ _ _ h₁
      (congrArg (fun t => t.app b) (objPoints_comp_endsBack X x y))).trans
        (congrArg (· ≫ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))

include hX in
/-- Classes of arrows of a space of arrows are those of the pinned edges. -/
theorem bijective_mapπ₀_pinHom (p q : ((X.homSpace x y).zeroSlice _⦋0⦌) _⦋0⦌) :
    Function.Bijective (SSet.mapπ₀ (mapSpace.map (pinHom X x y) p q)) := by
  have hr : ∀ a, IsSegalSpace ((X.cells 1).obj a) := fun a =>
    hX.1.1.isSegalSpace_cells_row (by omega) a
  have : SSet.KanComplex (Δ[0] : SSet.{v}) := kanComplex_stdSimplex_zero
  have hb := bijective_mapπ₀_pair (marksRowMap (X.cells 1) (op ⦋1⦌))
    (isCompleteSegalSpace_zeroSlice (isCompleteNFoldSegal_homSpace hX x y)).1
    (isSegalSpace_pinned_row hr _) (isSegalSpace_const _) (isSegalSpace_marksRow _ _)
    (isWeakEquivalence_marksRowMap _ _) (isHomotopyPullback_pinHom hX x y) p q
  have ht : ∀ c c' : SSet.π₀ (mapSpace terminalSpace.{v}
      (((toTerminalSpace _).app (op ⦋0⦌)).app (op ⦋0⦌) p)
      (((toTerminalSpace _).app (op ⦋0⦌)).app (op ⦋0⦌) q)), c = c' := fun c c' =>
    eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj
      (subsingleton_terminalSpace_arrow.elim (⟨_, _, c⟩ : HoArrow terminalSpace.{v})
        ⟨_, _, c'⟩)).2)).2
  refine ⟨fun c c' h => hb.1 (Prod.ext h (ht _ _)), fun c => ?_⟩
  obtain ⟨d⟩ : Nonempty (SSet.π₀ (mapSpace terminalSpace.{v}
      (((toTerminalSpace _).app (op ⦋0⦌)).app (op ⦋0⦌) p)
      (((toTerminalSpace _).app (op ⦋0⦌)).app (op ⦋0⦌) q))) :=
    ⟨SSet.π₀.mk (mapSpace.idPoint terminalSpace.{v} _)⟩
  obtain ⟨e, he⟩ := hb.2 (c, d)
  exact ⟨e, congrArg Prod.fst he⟩

/-- Arrows between arrows are all reached. -/
theorem full_markedHom : (markedHom hX x y).Full := by
  have := isEquivalence_toPoints (isCompleteNFoldSegal_homSpace hX x y)
  refine ⟨fun {p q} φ => ?_⟩
  obtain ⟨c, hc⟩ := (bijective_mapπ₀_pinHom hX x y ((toPoints _).obj p).point
    ((toPoints _).obj q).point).2 φ
  obtain ⟨ψ, hψ⟩ := (toPoints (isCompleteNFoldSegal_homSpace hX x y)).map_surjective c
  exact ⟨ψ, (congrArg (SSet.mapπ₀ _) hψ).trans hc⟩

/-- Arrows between arrows are told apart. -/
theorem faithful_markedHom : (markedHom hX x y).Faithful := by
  have := isEquivalence_toPoints (isCompleteNFoldSegal_homSpace hX x y)
  refine ⟨fun {p q} φ ψ h => (toPoints (isCompleteNFoldSegal_homSpace hX x y)).map_injective ?_⟩
  exact (bijective_mapπ₀_pinHom hX x y ((toPoints _).obj p).point ((toPoints _).obj q).point).1 h

/-- Every 1-morphism between the marks of two objects is that of an arrow, up to isomorphism. -/
theorem essSurj_markedHom : (markedHom hX x y).EssSurj := by
  refine ⟨fun f => ?_⟩
  have hr : ∀ a, IsSegalSpace ((X.cells 1).obj a) := fun a =>
    hX.1.1.isSegalSpace_cells_row (by omega) a
  have : SSet.KanComplex (Δ[0] : SSet.{v}) := kanComplex_stdSimplex_zero
  have em : marksOf (W := X.cells 1) (a := 1) f.edge =
      fun v : Fin 2 => ![levelObject x, levelObject y] v := by
    funext v
    fin_cases v
    · exact ((marksOf_levelMap (SimplexCategory.δ (1 : Fin 2)) f.edge (0 : Fin 1)).symm).trans
        f.start_eq
    · exact ((marksOf_levelMap (SimplexCategory.δ (0 : Fin 2)) f.edge (0 : Fin 1)).symm).trans
        f.end_eq
  obtain ⟨s, hs, -⟩ := exists_point_of_cover
    (fun b => (isSegalSpace_pinned_row hr _).kanComplex_obj b)
    (fun _ => kanComplex_stdSimplex_zero) (fun b => (isSegalSpace_marksRow _ _).kanComplex_obj b)
    (isHomotopyPullback_pinHom hX x y) f.edge (SSet.stdSimplex.objEquiv.symm (𝟙 _))
    (congrArg SSet.π₀.mk em)
  obtain ⟨g, rfl⟩ := objZero_surjective (X.homSpace x y) s
  exact ⟨hoCat.mk g, ⟨isoOfCell (HoPoint.nonempty_iso_of_π₀_eq hs).some⟩⟩

end BraidedDualizability.Reading

end
