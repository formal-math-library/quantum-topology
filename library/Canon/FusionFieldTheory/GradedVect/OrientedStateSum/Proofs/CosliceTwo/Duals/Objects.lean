import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.DualizableLift
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.RealisationBase

/-!
# Objects under the unit are dualizable

In a symmetric monoidal complete 2-fold Segal space with duals, every object of the undercategory
at the unit is, up to a path, realised by an edge out of the unit, and so it is the first
component of a pairing with folded snakes.

## Main results

* `FusionFieldTheory.PinnedDecalage.exists_toCone_eq`: the cone consists of edges out of its point.
* `FusionFieldTheory.CosliceTwo.isDualizable_under`: objects under the unit are dualizable.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.Bridge CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace FusionFieldTheory.PinnedDecalage

open MarkedDecalage

variable {Y : SimplicialObject (SimplicialObject SSet.{0})} {u : levelPoint Y 0}

/-- The cell of the image of an edge out of the point in the cone. -/
theorem toCone_point_fst (f : levelPoint (pinned Y) 1) (hf : markAt (pinnedMark Y) f 0 = u) :
    (SSet.const (mapPoint (toCone u) (point (a := 0) f hf)) : Δ[0] ⟶ _) ≫
        ((hoPullbackRows.fst (coneSource Y) (coneTarget Y u)).app (op ⦋0⦌)).app (op ⦋0⦌) =
      SSet.const f ≫ ((pinnedι Y).app (op ⦋1⦌)).app (op ⦋0⦌) := by
  have h := congrArg (fun t => (SSet.const (point (a := 0) f hf) : Δ[0] ⟶ _) ≫
      (t.app (op ⦋0⦌)).app (op ⦋0⦌))
    (rowsMk_fst (conePaths_ev_zero u) (conePaths_ev_one (Y := Y) u))
  refine ((congrArg (· ≫ _) (SSet.const_comp _ _).symm).trans
    ((Category.assoc _ _ _).trans h)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  exact congrArg (· ≫ ((pinnedι Y).app (op ⦋1⦌)).app (op ⦋0⦌))
    ((SSet.const_comp _ _).trans (congrArg SSet.const (forget_point (a := 0) f hf)))

/-- The path to the point of the image of an edge out of it in the cone is its first pin. -/
theorem toCone_point_path (f : levelPoint (pinned Y) 1) (hf : markAt (pinnedMark Y) f 0 = u) :
    (SSet.const (mapPoint (toCone u) (point (a := 0) f hf)) : Δ[0] ⟶ _) ≫
        ((rowsPath (coneSource Y) (coneTarget Y u)).app (op ⦋0⦌)).app (op ⦋0⦌) ≫
          (ihom Δ[1]).map (snd _ ((Y _⦋0⦌).obj (op ⦋0⦌))) =
      SSet.const f ≫ pinsApp (op ⦋1⦌) (op ⦋0⦌) ≫
        (ihom Δ[1]).map (vertexPower.π (op ⦋1⦌) _ (0 : Fin 2)) := by
  have h := congrArg (fun t => (SSet.const (point (a := 0) f hf) : Δ[0] ⟶ _) ≫
      (t.app (op ⦋0⦌)).app (op ⦋0⦌) ≫ (ihom Δ[1]).map (snd _ ((Y _⦋0⦌).obj (op ⦋0⦌))))
    (rowsMk_path (conePaths_ev_zero u) (conePaths_ev_one (Y := Y) u))
  refine (congrArg (· ≫ _) (SSet.const_comp _ _).symm).trans ((Category.assoc _ _ _).trans ?_)
  refine ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans h).trans ?_
  refine (congrArg (_ ≫ ·) (pairPath_snd _ _)).trans ?_
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    ((SSet.const_comp _ _).trans (congrArg SSet.const (forget_point (a := 0) f hf))))

/-- A point of the cone lies in the component of the image of an edge out of the point. -/
theorem exists_toCone_eq (hrows : ∀ a, IsSegalSpace (Y.obj a))
    (c : levelPoint (cone Y u) 0) :
    ∃ (f : levelPoint (pinned Y) 1) (hf : markAt (pinnedMark Y) f 0 = u),
      SSet.π₀.mk (mapPoint (toCone u) (point (a := 0) f hf)) = SSet.π₀.mk c := by
  let b : SimplexCategoryᵒᵖ := op ⦋0⦌
  let cc : Δ[0] ⟶ ((cone Y u).obj b).obj b := SSet.const c
  let F : Δ[0] ⟶ (Y.obj (op ⦋1⦌)).obj b :=
    cc ≫ ((hoPullbackRows.fst (coneSource Y) (coneTarget Y u)).app b).app b
  let B := (Y _⦋0⦌).obj b
  let γ : Δ[0] ⟶ pathSpace B :=
    cc ≫ ((rowsPath (coneSource Y) (coneTarget Y u)).app b).app b ≫ (ihom Δ[1]).map (snd _ B)
  have hγ₀ : γ ≫ pathSpace.ev B 0 = F ≫ vertexApp Y (op ⦋1⦌) b 0 := by
    have h := congrArg (fun t => cc ≫ (t.app b).app b ≫ snd _ B)
      (rowsPath_ev_zero (coneSource Y) (coneTarget Y u))
    simp only [γ, Category.assoc]
    exact h.trans (congrArg (F ≫ ·)
      (lift_snd (((outerFace Y).app b).app b) (((firstVertex Y).app b).app b)))
  have hγ₁ : γ ≫ pathSpace.ev B 1 = ((vertexPoint Y u).app b) := by
    have h := congrArg (fun t => cc ≫ (t.app b).app b ≫ snd _ B)
      (rowsPath_ev_one (coneSource Y) (coneTarget Y u))
    simp only [γ, Category.assoc]
    refine h.trans ((congrArg (fun t => cc ≫
      ((hoPullbackRows.snd (coneSource Y) (coneTarget Y u)).app b).app b ≫ t)
      (tensorHom_snd (((lowerMap Y).app b).app b) ((vertexPoint Y u).app b))).trans ?_)
    refine Eq.trans ?_ (Category.id_comp _)
    exact (Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (vertexPoint Y u).app b) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)))
  let D := (discreteSpace (levelPoint Y 0)).obj b
  have hP₀ : (F ≫ vertexApp Y (op ⦋1⦌) b 0) ≫ ((vertexLeg Y).app (op ⦋0⦌)).app b =
      (vertexPower.lift (op ⦋0⦌) (fun _ => γ) ≫ vertexPower.toPathSpace (op ⦋0⦌) B) ≫
        pathSpace.ev _ 0 := by
    refine vertexPower.hom_ext fun v => ?_
    obtain rfl : v = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    refine Eq.trans ?_ ((congrArg (_ ≫ ·) (pathSpace.map_ev _ 0)).trans
      (Category.assoc _ _ _).symm)
    rw [← Category.assoc, Category.assoc _ (vertexPower.toPathSpace (op ⦋0⦌) B),
      vertexPower.toPathSpace_map_π, vertexPower.lift_π, hγ₀, Category.assoc]
    refine (congrArg ((F ≫ vertexApp Y (op ⦋1⦌) b 0) ≫ ·) ?_).trans (Category.comp_id _)
    change (Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op).app b = 𝟙 _
    rw [SimplexCategory.const_eq_id, op_id, Y.map_id]
    rfl
  have hP₁ : vertexPower.lift (op ⦋0⦌) (fun _ => (SSet.const u : Δ[0] ⟶ D)) ≫
      ((markLeg Y).app (op ⦋0⦌)).app b =
      (vertexPower.lift (op ⦋0⦌) (fun _ => γ) ≫ vertexPower.toPathSpace (op ⦋0⦌) B) ≫
        pathSpace.ev _ 1 := by
    refine vertexPower.hom_ext fun v => ?_
    obtain rfl : v = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    refine Eq.trans ?_ ((congrArg (_ ≫ ·) (pathSpace.map_ev _ 1)).trans
      (Category.assoc _ _ _).symm)
    rw [← Category.assoc, Category.assoc _ (vertexPower.toPathSpace (op ⦋0⦌) B),
      vertexPower.toPathSpace_map_π, vertexPower.lift_π, hγ₁, Category.assoc]
    change _ ≫ (vertexPower.obj (op ⦋0⦌)).map ((pointsMap (Y _⦋0⦌)).app b) ≫ _ = _
    rw [vertexPower.map_π, ← Category.assoc, vertexPower.lift_π]
    rfl
  let P : Δ[0] ⟶ ((pinned Y) _⦋0⦌).obj b :=
    hoPullback.mk (F ≫ vertexApp Y (op ⦋1⦌) b 0)
      (vertexPower.lift (op ⦋0⦌) fun _ => (SSet.const u : Δ[0] ⟶ D))
      (vertexPower.lift (op ⦋0⦌) (fun _ => γ) ≫ vertexPower.toPathSpace (op ⦋0⦌) B)
      hP₀ hP₁
  let d₀ : levelPoint Y 0 := SSet.yonedaEquiv (F ≫ vertexApp Y (op ⦋1⦌) b 1)
  obtain ⟨φ, hφ, hv⟩ := exists_pinned_lift (Y := Y) (a := op ⦋1⦌) (b := b) F
    (Fin.cons P fun _ => SSet.const (pinPoint d₀))
    (Fin.cases (hoPullback.mk_fst _ _ _ hP₀ hP₁) fun i => by
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      rw [Fin.cons_succ]
      exact (SSet.const_comp _ _).trans ((congrArg SSet.const
        (mapPoint_pinnedι_pinPoint d₀)).trans (eq_const_yonedaEquiv _).symm))
  obtain ⟨f, rfl⟩ : ∃ f, φ = SSet.const f := ⟨_, eq_const_yonedaEquiv _⟩
  have hv₀ : (SSet.const f : Δ[0] ⟶ _) ≫ vertexApp (pinned Y) (op ⦋1⦌) b 0 = P :=
    (hv 0).trans (Fin.cons_zero _ _)
  have hf : markAt (pinnedMark Y) f 0 = u := by
    refine eq_of_const_eq (K := D) ?_
    refine ((SSet.const_comp (X := Δ[0]) _ ((pinnedMark Y).app b)).symm.trans
      (congrArg (· ≫ (pinnedMark Y).app b) ((SSet.const_comp f _).symm.trans hv₀))).trans ?_
    exact (congrArg (· ≫ vertexPower.π (op ⦋0⦌) D (0 : Fin 1))
      (hoPullback.mk_snd _ _ _ hP₀ hP₁)).trans (vertexPower.lift_π _ _)
  refine ⟨f, hf, ?_⟩
  have := fun a b => (hrows a).kanComplex_obj b
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := kanComplex_stdSimplex_zero
  have : SSet.KanComplex (((lowerRows Y).obj b).obj b) := (hrows b).kanComplex_obj b
  have : SSet.KanComplex (((shifted Y).obj b).obj b) := (hrows (op ⦋1⦌)).kanComplex_obj b
  have : SSet.KanComplex
      ((((Functor.const SimplexCategoryᵒᵖ).obj (Y _⦋0⦌)).obj b).obj b) :=
    (hrows b).kanComplex_obj b
  have : SSet.KanComplex
      ((((Functor.const SimplexCategoryᵒᵖ).obj terminalSpace.{0}).obj b).obj b) :=
    kanComplex_stdSimplex_zero
  have : SSet.KanComplex (terminalSpace.{0}.obj b) := kanComplex_stdSimplex_zero
  have hl : IsWeakEquivalence (((lowerMap Y).app b).app b) := by
    change IsWeakEquivalence ((Y.obj b).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op)
    rw [SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id]
    exact isWeakEquivalence_id _
  have hw := Codiagonal.isWeakEquivalence_hoPullback_map_pair
    (l := ((coneSource Y).app b).app b) (f := ((outerFace Y).app b).app b)
    (v := ((firstVertex Y).app b).app b) rfl (g := ((coneTarget Y u).app b).app b)
    (α := ((lowerMap Y).app b).app b) (u := (vertexPoint Y u).app b) rfl hl
    (f' := ((firstVertex Y).app b).app b) (g' := (vertexPoint Y u).app b) (γ := 𝟙 B)
    (isWeakEquivalence_id _) (isWeakEquivalence_id (Δ[0] : SSet.{0})) (isWeakEquivalence_id _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((congrArg (_ ≫ ·) (Category.comp_id _)).trans ((lift_snd _ _).trans
      (Category.id_comp _).symm))
    ((congrArg (_ ≫ ·) (Category.comp_id _)).trans ((tensorHom_snd _ _).trans
      (congrArg (· ≫ _) (Category.comp_id _).symm)))
  refine hw.bijective_mapπ₀.1 ?_
  refine (SSet.mapπ₀_mk _ _).trans (Eq.trans ?_ (SSet.mapπ₀_mk _ _).symm)
  refine congrArg SSet.π₀.mk (eq_of_const_eq ?_)
  refine (SSet.const_comp _ _).symm.trans (Eq.trans ?_ (SSet.const_comp _ _))
  refine hoPullback.hom_ext ?_ ?_ ?_
  · refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      ((hoPullback.map_fst _ _ _ _ _).trans (Category.comp_id _)))).trans (Eq.trans ?_
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
          ((hoPullback.map_fst _ _ _ _ _).trans (Category.comp_id _)))).symm)
    exact (toCone_point_fst f hf).trans hφ
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      ((hoPullback.map_path _ _ _ _ _).trans (congrArg (fun t => hoPullback.path _ _ ≫
        (ihom Δ[1]).map t) (Category.comp_id _))))).trans (Eq.trans ?_
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
          ((hoPullback.map_path _ _ _ _ _).trans (congrArg (fun t => hoPullback.path _ _ ≫
            (ihom Δ[1]).map t) (Category.comp_id _))))).symm)
    refine (toCone_point_path f hf).trans ?_
    refine (congrArg (_ ≫ ·) (vertexApp_pinsApp (Y := Y) (a := op ⦋1⦌) (b := b) 0).symm).trans ?_
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hv₀)).trans ?_
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (hoPullback.mk_path _ _ _ hP₀ hP₁))).trans ?_
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (vertexPower.toPathSpace_map_π B _)).trans (vertexPower.lift_π _ _))

end FusionFieldTheory.PinnedDecalage

namespace FusionFieldTheory.Codiagonal

open MarkedDecalage PinnedDecalage
open Dualizable (zeroFunctor)
open CobordismLow.Local (part)

/-- A map of indices of cells with invertible entries is invertible. -/
theorem isIso_entriesHom {k k' : Fin 2 → SimplexCategory} (f : k 0 ⟶ k' 0) (g : k 1 ⟶ k' 1)
    [IsIso f] [IsIso g] : IsIso (entriesHom f g) :=
  (isIso_pi_iff _).2 (Fin.cases ‹IsIso f› (Fin.cases ‹IsIso g› fun j => j.elim0))

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- Levels along a map of indices of cells with invertible entries. -/
theorem isWeakEquivalence_map_entriesHom (X : NUpleSimplicialSpace.{0} 2)
    {k k' : Fin 2 → SimplexCategory} (f : k 0 ⟶ k' 0) (g : k 1 ⟶ k' 1) (hf : IsIso f)
    (hg : IsIso g) : IsWeakEquivalence (X.map (entriesHom f g).op) :=
  have := isIso_entriesHom f g
  isWeakEquivalence_of_isIso _

/-- A map of homotopy fibre products over products which is componentwise a weak equivalence is
a weak equivalence. -/
theorem isWeakEquivalence_hoPullback_map_tensor {X X' A A' B B' Z W W' : SSet.{0}}
    [SSet.KanComplex X] [SSet.KanComplex X'] [SSet.KanComplex A] [SSet.KanComplex A']
    [SSet.KanComplex B] [SSet.KanComplex B'] [SSet.KanComplex Z] [SSet.KanComplex W]
    [SSet.KanComplex W'] {f : X ⟶ Z ⊗ W} {g : A ⊗ B ⟶ Z ⊗ W} {f' : X' ⟶ Z ⊗ W'}
    {g' : A' ⊗ B' ⟶ Z ⊗ W'} {a : X ⟶ X'} {α : A ⟶ A'} {β : B ⟶ B'} {δ : W ⟶ W'}
    (ha : IsWeakEquivalence a) (hα : IsWeakEquivalence α) (hβ : IsWeakEquivalence β)
    (hδ : IsWeakEquivalence δ) (hf : f ≫ (𝟙 Z ⊗ₘ δ) = a ≫ f')
    (hg : g ≫ (𝟙 Z ⊗ₘ δ) = (α ⊗ₘ β) ≫ g') :
    IsWeakEquivalence (hoPullback.map a (α ⊗ₘ β) (𝟙 Z ⊗ₘ δ) hf hg) :=
  have := kanComplex_tensor A B
  have := kanComplex_tensor A' B'
  have := kanComplex_tensor Z W
  have := kanComplex_tensor Z W'
  isWeakEquivalence_hoPullback_map_of_isWeakEquivalence ha
    (isWeakEquivalence_tensorHom_of_kanComplex hα hβ)
    (isWeakEquivalence_tensorHom_of_kanComplex (isWeakEquivalence_id _) hδ) hf hg

variable (e : ((C.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌)

/-- At a point the cells of the cone are those of the décalage. -/
theorem isWeakEquivalence_coneCellsApp_zero (hC : IsSymmetricMonoidalComplete C)
    (he : IsWeakEquivalence (SSet.const e : (Δ[0] : SSet.{0}) ⟶ _)) (r : ℕ) :
    IsWeakEquivalence (coneCellsApp e (r : SegalGamma) ⦋0⦌ ⦋0⦌) := by
  have hT := CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC
  let d : CobordismLow.Local.Index 2 := ((r : SegalGamma), op (cellPlace ⦋0⦌ ⦋0⦌))
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := kanComplex_stdSimplex_zero
  have : SSet.KanComplex ((C.obj (0 : ℕ)).obj (op pointIndex)) := hT.kan ((0 : ℕ), op pointIndex)
  have := kanComplex_cellsAt hT shiftLevels d
  have := kanComplex_cellsAt hT colLevels d
  have := kanComplex_cellsAt hT rowLevels d
  have : SSet.KanComplex ((C.obj (r : SegalGamma)).obj (op (cellPlace ⦋0⦌ ⦋0⦌))) :=
    hT.kan ((r : SegalGamma), op (cellPlace ⦋0⦌ ⦋0⦌))
  have : SSet.KanComplex
      ((C.obj (r : SegalGamma)).obj (op (cellPlace ⦋(⦋0⦌ : SimplexCategory).len + 1⦌ ⦋0⦌))) :=
    hT.kan ((r : SegalGamma), op (cellPlace ⦋(⦋0⦌ : SimplexCategory).len + 1⦌ ⦋0⦌))
  have hi : ∀ n : SimplexCategory, IsIso (𝟙 n) := fun n => inferInstance
  have hs : IsWeakEquivalence (shiftCell C (r : SegalGamma) ⦋0⦌ ⦋0⦌) :=
    isWeakEquivalence_map_entriesHom _ _ _ (hi _) (hi _)
  have hr : IsWeakEquivalence (rowCell C (r : SegalGamma) ⦋0⦌ ⦋0⦌) :=
    isWeakEquivalence_map_entriesHom _ _ _ (hi _) (hi _)
  have hc : IsWeakEquivalence (colCell C (r : SegalGamma) ⦋0⦌ ⦋0⦌) :=
    isWeakEquivalence_map_entriesHom _ _ _ (hi _) (hi _)
  exact isWeakEquivalence_hoPullback_map_tensor
    (Z := (C.obj (r : SegalGamma)).obj (op (cellPlace ⦋0⦌ ⦋0⦌))) hs hr he hc
    (coneSource_cells (C := C) (r : SegalGamma) ⦋0⦌ ⦋0⦌) (coneTarget_cells e _ ⦋0⦌ ⦋0⦌)

/-- Restriction of the square on a point to the triangle is a weak equivalence. -/
theorem isWeakEquivalence_ofSquares_zero (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (r : ℕ) :
    IsWeakEquivalence (((ofSquares D).app (r : SegalGamma)).app (op (lineFunctor.obj ⦋0⦌))) := by
  have : IsIso (part (triangle r ⦋0⦌)).ι := by
    rw [CobordismLow.Local.part_eq_full (s := triangle r ⦋0⦌) fun _ _ _ _ =>
      (congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)).le]
    exact CobordismLow.Local.Sub.isIso_ι_full _
  have hι : IsIso (Canon.mapSpace.precomp (part (triangle r ⦋0⦌)).ι (CobordismLow.Local.model D)) :=
    ⟨Canon.mapSpace.precomp (inv (part (triangle r ⦋0⦌)).ι) _, by
      rw [← Canon.mapSpace.precomp_comp, IsIso.inv_hom_id, Canon.mapSpace.precomp_id], by
      rw [← Canon.mapSpace.precomp_comp, IsIso.hom_inv_id, Canon.mapSpace.precomp_id]⟩
  exact ((Bridge.isWeakEquivalence_iff _).1
    (CobordismLow.Local.isWeakEquivalence_levelMap D _)).comp
      (@isWeakEquivalence_of_isIso _ _ _ hι)

/-- The objects of the squares of a point of the undercategory come from edges out of the unit. -/
theorem exists_diagonalTotal_eq (hC : IsSymmetricMonoidalComplete C)
    (he : IsWeakEquivalence (SSet.const e : (Δ[0] : SSet.{0}) ⟶ _)) (r : ℕ)
    (v : (((obj (decalage C)).obj (r : SegalGamma)).obj (op (lineFunctor.obj ⦋0⦌))) _⦋0⦌) :
    ∃ (f : levelPoint (pinned ((C.obj (r : SegalGamma)).cells 1)) 1)
      (hf : markAt (pinnedMark _) f 0 = unitPoint C e (r : SegalGamma)),
      SSet.π₀.mk (((diagonalTotal C e (r : SegalGamma)).app (op ⦋0⦌)).app (op ⦋0⦌)
        (edgePoint (isMarked_label hC (r : SegalGamma)) f hf).point) = SSet.π₀.mk v := by
  have hi : ∀ n : SimplexCategory, IsIso (𝟙 n) := fun n => inferInstance
  have hw := (isWeakEquivalence_coneCellsApp_zero e hC he r).comp
    ((isWeakEquivalence_map_entriesHom ((decalage C).obj (r : SegalGamma))
      (k := plane ⦋0⦌) (k' := cellPlace ⦋0⦌ ⦋0⦌) (𝟙 _) (𝟙 _) (hi _) (hi _)).comp
      (isWeakEquivalence_ofSquares_zero (decalage C) r))
  obtain ⟨c', hc⟩ := hw.bijective_mapπ₀.2 (SSet.π₀.mk v)
  obtain ⟨c, rfl⟩ := SSet.π₀.mk_surjective c'
  obtain ⟨f, hf, hfc⟩ := exists_toCone_eq (u := unitPoint C e (r : SegalGamma))
    (fun a => (isCompleteSegalSpace_cells_row hC _ a).1) c
  refine ⟨f, hf, ?_⟩
  refine Eq.trans ?_ hc
  refine Eq.trans ?_ (congrArg (SSet.mapπ₀ _) hfc)
  refine Eq.trans (congrArg SSet.π₀.mk ?_) (SSet.mapπ₀_mk _ _).symm
  exact diagonalSpaceMap_comp_vertex (toCone (unitPoint C e (r : SegalGamma)) ≫ coneCells e _)
    (diagonalSquares (decalage C) _) _ _

/-- The objects of a realised edge out of the unit. -/
theorem objZero_realiseUnder (hC : IsSymmetricMonoidalComplete C) (r : SegalGamma)
    (X : BicatCoslice (unitLabel e hC r)) :
    ((obj (decalage C)).obj r).objZero ((realiseUnder e hC r).obj X).as =
      ((lineZero _).app (op ⦋0⦌)).app (op ⦋0⦌) (((diagonalTotal C e r).app (op ⦋0⦌)).app (op ⦋0⦌)
        (edgePoint (isMarked_label hC r) X.hom.edge
          (markAt_start (isMarked_label hC r) (o := ⟨unitPoint C e r⟩) rfl X.hom)).point) :=
  (congrArg HoPoint.point (obj_symm (zeroFunctor (isCompleteNFoldSegal_under hC r))
    (bijective_zeroFunctor_obj (isCompleteNFoldSegal_under hC r)) _)).trans
    (congrArg (((lineZero ((obj (decalage C)).obj r)).app (op ⦋0⦌)).app (op ⦋0⦌))
      (verticalMap_comp_vertex (diagonalTotal C e r) _))

/-- Objects whose points on the line lie in one component are isomorphic. -/
theorem nonempty_iso_of_π₀_lineZero {Z : NUpleSimplicialSpace.{0} 1}
    [SSet.KanComplex (Z.obj (op (zeroIndex 1)))] {x y : Z.Obj}
    {v : (Z.obj (op (lineFunctor.obj ⦋0⦌))) _⦋0⦌}
    (hv : SSet.π₀.mk v = SSet.π₀.mk ((Z.map (toZero (lineFunctor.obj ⦋0⦌)).op).app (op ⦋0⦌) x))
    (hy : Z.objZero y = ((lineZero Z).app (op ⦋0⦌)).app (op ⦋0⦌) v) :
    Nonempty (hoCat.mk x ≅ hoCat.mk y) := by
  obtain ⟨E⟩ := nonempty_edge_of_π₀_mk_eq (Z.obj (op (zeroIndex 1)))
    (π₀_mk_objZero_injective (x := x) (y := y)
      (((congrArg SSet.π₀.mk (lineZero_toZero x)).trans ((SSet.mapπ₀_mk _ _).symm.trans
        ((congrArg (SSet.mapπ₀ _) hv.symm).trans (SSet.mapπ₀_mk _ _)))).trans
          (congrArg SSet.π₀.mk hy).symm))
  exact hoCat.nonempty_iso_of_edge E

/-- **Every object of the undercategory is realised by an edge out of the unit.** -/
theorem exists_realiseUnder_iso (hC : IsSymmetricMonoidalComplete C)
    (he : IsWeakEquivalence (SSet.const e : (Δ[0] : SSet.{0}) ⟶ _)) (r : ℕ)
    (x : ((obj (decalage C)).obj (r : SegalGamma)).Obj) :
    ∃ X : BicatCoslice (unitLabel e hC (r : SegalGamma)),
      Nonempty (hoCat.mk x ≅ (realiseUnder e hC (r : SegalGamma)).obj X) := by
  obtain ⟨f, hf, hfx⟩ := exists_diagonalTotal_eq e hC he r
    ((((obj (decalage C)).obj (r : SegalGamma)).map (toZero (lineFunctor.obj ⦋0⦌)).op).app
      (op ⦋0⦌) x)
  let X : BicatCoslice (unitLabel e hC (r : SegalGamma)) :=
    ⟨⟨markOf (pinnedMark _) (endOf f)⟩,
      ⟨f, (congrArg (fun θ => markOf (pinnedMark _) (levelMap θ f))
        (by decide : SimplexCategory.δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).trans hf,
        rfl⟩⟩
  have : SSet.KanComplex (((obj (decalage C)).obj (r : SegalGamma)).obj (op (zeroIndex 1))) :=
    kanComplex_obj (isTarget_decalage
      (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC))
      ((r : SegalGamma), op (zeroIndex 1))
  exact ⟨X, nonempty_iso_of_π₀_lineZero hfx (objZero_realiseUnder e hC _ X)⟩

end FusionFieldTheory.Codiagonal

namespace FusionFieldTheory.CosliceTwo

open Codiagonal (pointIndex realiseUnder)

/-- **Objects under the unit are dualizable.** -/
theorem isDualizable_under {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (hC : IsSymmetricMonoidalComplete C) (hd : HasDuals C)
    (x : ((Codiagonal.obj (Codiagonal.decalage C)).obj (1 : ℕ)).Obj) :
    CobordismLow.IsDualizable (Codiagonal.isSymmetricMonoidalComplete_under hC).1 x := by
  have hE := Codiagonal.isWeakEquivalence_unitCells
    (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC)
  obtain ⟨c, -⟩ := hE.bijective_mapπ₀.2 (SSet.π₀.mk (SSet.stdSimplex.obj₀Equiv.symm 0))
  obtain ⟨e, rfl⟩ := SSet.π₀.mk_surjective c
  have he : IsWeakEquivalence (SSet.const e : (Δ[0] : SSet.{0}) ⟶
      (C.obj (0 : ℕ)).obj (op pointIndex)) :=
    hE.of_comp_right ((congrArg IsWeakEquivalence
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)).mp (isWeakEquivalence_id _))
  obtain ⟨X, ⟨i⟩⟩ := Codiagonal.exists_realiseUnder_iso e hC he 1 x
  obtain ⟨P, ε, ⟨k⟩, hP, hP'⟩ := CircleValue.exists_foldedSnake_under hC hd X.hom
  exact Codiagonal.isDualizable_realiseUnder e hC hP hP'
    (i ≪≫ (realiseUnder e hC oneLabel).mapIso k)

end FusionFieldTheory.CosliceTwo
