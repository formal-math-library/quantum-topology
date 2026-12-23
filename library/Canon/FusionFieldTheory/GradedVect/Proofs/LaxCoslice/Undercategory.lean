import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.Base
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.DiscreteBase
import Canon.Lemmas.HigherCat.HoPullbackPi
import Canon.Lemmas.HigherCat.PiWeakEquivalence
import Canon.FusionFieldTheory.Proofs.LaxCoslice.UnderSliceComplete
import Canon.FusionFieldTheory.Proofs.LaxCoslice.PairLegs
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.UnderSlice
import Canon.Lemmas.HigherCat.HoPullbackSegal

/-!
# The décalage at the unit

For a functor `C` from Segal's category to bisimplicial spaces, a simplex of bidegree `(a, q)` of
the décalage at the unit is a cell `(1 + a, q)` of `C` whose first column starts at the unit and
whose other columns are degenerate in the second direction.

## Main definitions

* `FusionFieldTheory.Codiagonal.decalage C`: the décalage at the unit.
* `FusionFieldTheory.Codiagonal.decalageProj C`: its projection to the first rows.
* `FusionFieldTheory.Codiagonal.proj C`: the map of total simplicial spaces it induces.

## Main results

* `FusionFieldTheory.Codiagonal.isTarget_decalage`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
open CobordismLow.Local (Index IsTarget vertexIndex)

noncomputable section

namespace FusionFieldTheory.Codiagonal

/-- The functor of indices of a functor of multi-indices. -/
abbrev onLevels (K : (Fin 2 → SimplexCategory) ⥤ (Fin 2 → SimplexCategory)) : Index 2 ⥤ Index 2 :=
  Functor.prod (𝟭 SegalGamma) K.op

/-- A first vertex adjoined in the first direction. -/
def shiftLevels : (Fin 2 → SimplexCategory) ⥤ (Fin 2 → SimplexCategory) :=
  Functor.pi' fun
    | 0 => Pi.eval (fun _ : Fin 2 ↦ SimplexCategory) 0 ⋙ shiftUp
    | 1 => Pi.eval (fun _ : Fin 2 ↦ SimplexCategory) 1

/-- The first column. -/
def colLevels : (Fin 2 → SimplexCategory) ⥤ (Fin 2 → SimplexCategory) :=
  Functor.pi' fun
    | 0 => (Functor.const _).obj ⦋0⦌
    | 1 => Pi.eval (fun _ : Fin 2 ↦ SimplexCategory) 1

/-- The row indices of one-entry indices. -/
abbrev rowPlace : (Fin 1 → SimplexCategory) ⥤ (Fin 2 → SimplexCategory) :=
  Pi.eval (fun _ : Fin 1 ↦ SimplexCategory) 0 ⋙ horIndex

/-- The first row. -/
abbrev rowLevels : (Fin 2 → SimplexCategory) ⥤ (Fin 2 → SimplexCategory) :=
  initFunctor 1 ⋙ rowPlace

/-- Forgetting the new first vertex. -/
def shiftTail : 𝟭 (Fin 2 → SimplexCategory) ⟶ shiftLevels where
  app q := fun
    | 0 => SimplexCategory.δ (n := (q 0).len) 0
    | 1 => 𝟙 (q 1)
  naturality q q' u := by
    funext i; fin_cases i
    · ext x : 3; rfl
    · exact (Category.comp_id (u 1)).trans (Category.id_comp (u 1)).symm

/-- The new first vertex. -/
def shiftHead : colLevels ⟶ shiftLevels where
  app q := fun
    | 0 => SimplexCategory.const ⦋0⦌ (shiftUp.obj (q 0)) 0
    | 1 => 𝟙 (q 1)
  naturality q q' u := by
    funext i; fin_cases i
    · ext x : 3; rfl
    · exact (Category.comp_id (u 1)).trans (Category.id_comp (u 1)).symm

/-- The projection of the rectangle onto its first row. -/
def rowCollapse : 𝟭 (Fin 2 → SimplexCategory) ⟶ rowLevels where
  app q := fun
    | 0 => 𝟙 (q 0)
    | 1 => SimplexCategory.const (q 1) ⦋0⦌ 0
  naturality q q' u := by
    funext i; fin_cases i
    · exact (Category.comp_id (u 0)).trans (Category.id_comp (u 0)).symm
    · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦
        Subsingleton.elim (α := Fin 1) _ _))

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)

/-- The cells of `C` at moved indices. -/
abbrev cellsAt (K : (Fin 2 → SimplexCategory) ⥤ (Fin 2 → SimplexCategory)) : Index 2 ⥤ SSet.{0} :=
  onLevels K ⋙ Functor.uncurry.obj C

/-- The map of cells of a map of moved indices. -/
abbrev cellsMap {K K' : (Fin 2 → SimplexCategory) ⥤ (Fin 2 → SimplexCategory)} (τ : K ⟶ K') :
    cellsAt C K' ⟶ cellsAt C K :=
  Functor.whiskerRight (NatTrans.prod (𝟙 (𝟭 SegalGamma)) (NatTrans.op τ)) _

/-- The unit object in the first columns. -/
def unitColumn :
    (Functor.const (Index 2)).obj ((C.obj (0 : ℕ)).obj (op pointIndex)) ⟶ cellsAt C colLevels where
  app d := (Functor.uncurry.obj C).map (X := ((0 : ℕ), op pointIndex))
    (Y := (onLevels colLevels).obj d) (SegalGamma.unitHom d.1,
      Quiver.Hom.op fun i ↦ SimplexCategory.const (colLevels.obj d.2.unop i) (pointIndex i)
        (Fin.last _))
  naturality d d' u := by
    refine (Category.id_comp _).trans (Eq.trans ?_ ((Functor.uncurry.obj C).map_comp
      (X := ((0 : ℕ), op pointIndex)) (Y := (onLevels colLevels).obj d)
      (Z := (onLevels colLevels).obj d') _ ((onLevels colLevels).map u)))
    refine congrArg (Functor.uncurry.obj C).map (Prod.ext (SegalGamma.hom_zero_ext _ _) ?_)
    refine Quiver.Hom.unop_inj (funext fun i ↦ ?_)
    fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦
      Subsingleton.elim (α := Fin 1) _ _))

/-- The new first vertex and the rectangle without it. -/
def decalageLeg : cellsAt C shiftLevels ⟶ cellsAt C (𝟭 _) ⊗ cellsAt C colLevels where
  app d := lift ((cellsMap C shiftTail).app d) ((cellsMap C shiftHead).app d)
  naturality d d' u := by
    change _ = _ ≫ ((cellsAt C (𝟭 _)).map u ⊗ₘ (cellsAt C colLevels).map u)
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, tensorHom_fst, lift_fst_assoc]
      exact (cellsMap C shiftTail).naturality u
    · simp only [Category.assoc, tensorHom_snd, lift_snd_assoc]
      exact (cellsMap C shiftHead).naturality u

/-- The rectangles degenerate in the second direction, and the first columns at the unit. -/
def unitLeg : cellsAt C rowLevels ⊗ (Functor.const (Index 2)).obj
      ((C.obj (0 : ℕ)).obj (op pointIndex)) ⟶ cellsAt C (𝟭 _) ⊗ cellsAt C colLevels where
  app d := (cellsMap C rowCollapse).app d ⊗ₘ (unitColumn C).app d
  naturality d d' u := by
    change ((cellsAt C rowLevels).map u ⊗ₘ 𝟙 _) ≫ _ =
      _ ≫ ((cellsAt C (𝟭 _)).map u ⊗ₘ (cellsAt C colLevels).map u)
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    exact congrArg₂ (fun a b ↦ a ⊗ₘ b) ((cellsMap C rowCollapse).naturality u)
      ((unitColumn C).naturality u)

/-- The décalage at the unit, degenerate in the second direction off the first column. -/
def decalage : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2 :=
  Functor.curry.obj (hoPullbackFunctor (decalageLeg C) (unitLeg C))

/-- The simplicial spaces of the first rows. -/
def rowCells : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1 :=
  C ⋙ (Functor.whiskeringLeft _ _ _).obj rowPlace.op

/-- The projection of the diagram of the décalage to the first rows. -/
def decalageProjDiagram :
    hoPullbackFunctor (decalageLeg C) (unitLeg C) ⟶
      Functor.uncurry.obj (constantColumns (rowCells C)) :=
  hoPullbackFunctor.snd (decalageLeg C) (unitLeg C) ≫ fst _ _

/-- The projection of the décalage to the first rows. -/
def decalageProj : decalage C ⟶ constantColumns (rowCells C) :=
  Functor.curry.map (decalageProjDiagram C) ≫
    (NatIso.ofComponents (fun r ↦ NatIso.ofComponents (fun q ↦ Iso.refl _) fun u ↦ by
        change (((constantColumns (rowCells C)).map (𝟙 r)).app _ ≫ _) ≫ 𝟙 _ = 𝟙 _ ≫ _
        rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp, Category.comp_id]
        ) fun f ↦ by
      refine NatTrans.ext (funext fun q ↦ ?_)
      change (((constantColumns (rowCells C)).map f).app q ≫ _) ≫ 𝟙 _ = 𝟙 _ ≫ _
      rw [Category.comp_id, Category.id_comp]
      exact (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _) :
        Functor.curry.obj (Functor.uncurry.obj (constantColumns (rowCells C))) ≅
          constantColumns (rowCells C)).hom

/-- The projection of the undercategory to the base. -/
def proj : obj (decalage C) ⟶ obj (constantColumns (rowCells C)) :=
  map (decalageProj C)

section Target

variable {C} (hC : IsTarget C)

include hC in
/-- The moved cells of a target are Kan complexes. -/
theorem kanComplex_cellsAt (K : (Fin 2 → SimplexCategory) ⥤ (Fin 2 → SimplexCategory))
    (d : Index 2) : SSet.KanComplex ((cellsAt C K).obj d) :=
  hC.kan _

include hC in
/-- The levels of the décalage of a target are Kan complexes. -/
theorem kanComplex_decalageDiagram (d : Index 2) :
    SSet.KanComplex ((hoPullbackFunctor (decalageLeg C) (unitLeg C)).obj d) := by
  have h := fun K ↦ kanComplex_cellsAt hC K d
  have := h shiftLevels; have := h (𝟭 _); have := h colLevels; have := h rowLevels
  have : SSet.KanComplex ((C.obj (0 : ℕ)).obj (op pointIndex)) := hC.kan ((0 : ℕ), op pointIndex)
  have : SSet.KanComplex ((cellsAt C (𝟭 _) ⊗ cellsAt C colLevels).obj d) :=
    kanComplex_tensor ((cellsAt C (𝟭 _)).obj d) ((cellsAt C colLevels).obj d)
  have : SSet.KanComplex ((cellsAt C rowLevels ⊗ (Functor.const (Index 2)).obj
      ((C.obj (0 : ℕ)).obj (op pointIndex))).obj d) :=
    kanComplex_tensor ((cellsAt C rowLevels).obj d) ((C.obj (0 : ℕ)).obj (op pointIndex))
  exact kanComplex_hoPullback ((decalageLeg C).app d) ((unitLeg C).app d)

/-- The line of indices along a line of multi-indices at one label. -/
abbrev lineAt (r : ℕ) (L : SimplexCategory ⥤ (Fin 2 → SimplexCategory)) :
    SimplexCategoryᵒᵖ ⥤ Index 2 :=
  L.op ⋙ Prod.sectR (C := SegalGamma) (r : SegalGamma) (Fin 2 → SimplexCategory)ᵒᵖ

variable {r : ℕ}

/-- The cells at moved indices along a line are the cells along the moved line. -/
def cellsLineIso (r : ℕ) (L : SimplexCategory ⥤ (Fin 2 → SimplexCategory))
    {K : (Fin 2 → SimplexCategory) ⥤ (Fin 2 → SimplexCategory)}
    {L' : SimplexCategory ⥤ (Fin 2 → SimplexCategory)} (e : L ⋙ K ≅ L') :
    L'.op ⋙ C.obj (r : SegalGamma) ≅ lineAt r L ⋙ cellsAt C K :=
  Functor.isoWhiskerRight (NatIso.op e) _ ≪≫ NatIso.ofComponents (fun _ ↦ Iso.refl _) fun u ↦ by
    change _ ≫ 𝟙 _ = 𝟙 _ ≫ ((C.map (𝟙 _)).app _ ≫ _)
    rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
    exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- A line which stays at one index. -/
def constLineIso (X : NUpleSimplicialSpace.{0} 2) (q : Fin 2 → SimplexCategory) :
    (Functor.const SimplexCategoryᵒᵖ).obj (X.obj (op q)) ≅
      ((Functor.const SimplexCategory).obj q).op ⋙ X :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ by
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ X.map (𝟙 _)
    rw [CategoryTheory.Functor.map_id]

include hC in
/-- A line of the décalage is a Segal space when the lines of cells which it is made of are. -/
theorem isSegalSpace_decalage_line (L : SimplexCategory ⥤ (Fin 2 → SimplexCategory))
    (hs : IsSegalSpace (lineAt r L ⋙ cellsAt C shiftLevels))
    (hi : IsSegalSpace (lineAt r L ⋙ cellsAt C (𝟭 _)))
    (hc : IsSegalSpace (lineAt r L ⋙ cellsAt C colLevels))
    (hr : IsSegalSpace (lineAt r L ⋙ cellsAt C rowLevels)) :
    IsSegalSpace (L.op ⋙ (decalage C).obj (r : SegalGamma)) :=
  have : SSet.KanComplex ((C.obj (0 : ℕ)).obj (op pointIndex)) := hC.kan ((0 : ℕ), op pointIndex)
  isSegalSpace_hoPullbackFunctor (Functor.whiskerLeft (lineAt r L) (decalageLeg C))
    (Functor.whiskerLeft (lineAt r L) (unitLeg C)) hs (HigherCat.Bridge.isSegalSpace_tensor hi hc)
    (HigherCat.Bridge.isSegalSpace_tensor hr (isSegalSpace_const _))

/-- The rows of the shifted cells are the shifted rows. -/
def shiftRowIso (k : Fin 2 → SimplexCategory) :
    sliceFunctor 0 k ⋙ shiftLevels ≅ shiftUp ⋙ sliceFunctor 0 k :=
  NatIso.ofComponents (fun _ ↦ Pi.isoMk fun
    | 0 => Iso.refl _
    | 1 => Iso.refl _) fun _ ↦ by funext i; fin_cases i <;> rfl

/-- The first column along a row stays at one index. -/
def colRowIso (k : Fin 2 → SimplexCategory) :
    sliceFunctor 0 k ⋙ colLevels ≅
      (Functor.const SimplexCategory).obj ((sliceFunctor 0 k).obj ⦋0⦌) :=
  NatIso.ofComponents (fun _ ↦ Pi.isoMk fun
    | 0 => Iso.refl _
    | 1 => Iso.refl _) fun _ ↦ by funext i; fin_cases i <;> rfl

/-- The first row along a row. -/
def rowRowIso (k : Fin 2 → SimplexCategory) :
    sliceFunctor 0 k ⋙ rowLevels ≅ sliceFunctor 0 (zeroIndex 2) :=
  NatIso.ofComponents (fun _ ↦ Pi.isoMk fun
    | 0 => Iso.refl _
    | 1 => Iso.refl _) fun _ ↦ by funext i; fin_cases i <;> rfl

/-- The columns of the shifted cells are shifted columns. -/
def shiftColIso (k : Fin 2 → SimplexCategory) :
    sliceFunctor 1 k ⋙ shiftLevels ≅ sliceFunctor 1 (shiftLevels.obj k) :=
  NatIso.ofComponents (fun _ ↦ Pi.isoMk fun
    | 0 => Iso.refl _
    | 1 => Iso.refl _) fun _ ↦ by
    funext i; fin_cases i
    · change shiftUp.map (𝟙 (k 0)) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
      rw [CategoryTheory.Functor.map_id]
    · rfl

/-- The first column along a column. -/
def colColIso (k : Fin 2 → SimplexCategory) :
    sliceFunctor 1 k ⋙ colLevels ≅ sliceFunctor 1 (zeroIndex 2) :=
  NatIso.ofComponents (fun _ ↦ Pi.isoMk fun
    | 0 => Iso.refl _
    | 1 => Iso.refl _) fun _ ↦ by funext i; fin_cases i <;> rfl

/-- The first row along a column stays at one index. -/
def rowColIso (k : Fin 2 → SimplexCategory) :
    sliceFunctor 1 k ⋙ rowLevels ≅ (Functor.const SimplexCategory).obj (rowLevels.obj k) :=
  NatIso.ofComponents (fun _ ↦ Pi.isoMk fun
    | 0 => Iso.refl _
    | 1 => Iso.refl _) fun _ ↦ by funext i; fin_cases i <;> rfl

include hC in
/-- The décalage is Segal in both directions. -/
theorem isNUpleSegal_decalage (r : ℕ) : IsNUpleSegal ((decalage C).obj (r : SegalGamma)) := by
  intro i k
  have hX := hC.segal r
  have hconst : ∀ q, IsSegalSpace (((Functor.const SimplexCategory).obj q).op ⋙
      C.obj (r : SegalGamma)) := fun q ↦
    have : SSet.KanComplex ((C.obj (r : SegalGamma)).obj (op q)) := hC.kan ((r : SegalGamma), op q)
    (isSegalSpace_const _).of_iso (constLineIso (C.obj (r : SegalGamma)) q)
  refine isSegalSpace_decalage_line hC (sliceFunctor i k) ?_
    ((hX i k).of_iso (cellsLineIso r _ (Functor.rightUnitor _))) ?_ ?_
  all_goals fin_cases i
  · exact (isSegalSpace_decalage (hX 0 k)).of_iso (cellsLineIso r _ (shiftRowIso k))
  · exact (hX 1 _).of_iso (cellsLineIso r _ (shiftColIso k))
  · exact (hconst _).of_iso (cellsLineIso r _ (colRowIso k))
  · exact (hX 1 _).of_iso (cellsLineIso r _ (colColIso k))
  · exact (hX 0 _).of_iso (cellsLineIso r _ (rowRowIso k))
  · exact (hconst _).of_iso (cellsLineIso r _ (rowColIso k))

include hC in
/-- The cells of the zero label at a point form a contractible space. -/
theorem isWeakEquivalence_unitCells :
    IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from
      ((C.obj (0 : ℕ)).obj (op pointIndex))) := by
  have h := hC.special 0 (op pointIndex)
  have : IsIso (SSet.stdSimplex.isTerminalObj₀.from
      (∏ᶜ fun _ : Fin 0 ↦ (C.obj (1 : ℕ)).obj (op pointIndex))) :=
    ⟨Limits.Pi.lift fun β ↦ β.elim0, Limits.Pi.hom_ext _ _ fun β ↦ β.elim0,
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  exact (congrArg IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)).mp
    (h.comp (isWeakEquivalence_of_isIso (SSet.stdSimplex.isTerminalObj₀.from _)))

include hC in
/-- The Segal maps of the cells at moved indices are weak equivalences. -/
theorem special_cellsAt (K : (Fin 2 → SimplexCategory) ⥤ (Fin 2 → SimplexCategory)) (m : ℕ)
    (k : (Fin 2 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (Limits.Pi.lift fun β : Fin m ↦ (cellsAt C K).map
      (X := ((m : SegalGamma), k)) (Y := (((1 : ℕ) : SegalGamma), k))
      (SegalGamma.segalMorphism m β, 𝟙 k)) := by
  have e : (fun β : Fin m ↦ (cellsAt C K).map
      (X := ((m : SegalGamma), k)) (Y := (((1 : ℕ) : SegalGamma), k))
      (SegalGamma.segalMorphism m β, 𝟙 k)) =
      fun β ↦ (C.map (SegalGamma.segalMorphism m β)).app (K.op.obj k) := by
    funext β
    change (C.map _).app _ ≫ (C.obj _).map (K.op.map (𝟙 k)) = _
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  rw [e]
  exact hC.special m (K.op.obj k)

include hC in
/-- The Segal maps of the décalage are weak equivalences. -/
theorem special_decalage (m : ℕ) (k : (Fin 2 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (Limits.Pi.lift fun β : Fin m ↦
      ((decalage C).map (SegalGamma.segalMorphism m β)).app k) := by
  let d : Index 2 := ((m : SegalGamma), k)
  let d' : Index 2 := (((1 : ℕ) : SegalGamma), k)
  let E := (C.obj (0 : ℕ)).obj (op pointIndex)
  have h := fun K (x : Index 2) ↦ kanComplex_cellsAt hC K x
  have := h shiftLevels d; have := h (𝟭 _) d; have := h colLevels d; have := h rowLevels d
  have := h shiftLevels d'; have := h (𝟭 _) d'; have := h colLevels d'; have := h rowLevels d'
  have : SSet.KanComplex E := hC.kan ((0 : ℕ), op pointIndex)
  have : ∀ x : Index 2, SSet.KanComplex
      (((Functor.const (Index 2)).obj ((C.obj (0 : ℕ)).obj (op pointIndex))).obj x) :=
    fun _ ↦ this
  have := kanComplex_tensor ((cellsAt C rowLevels).obj d) E
  have := kanComplex_tensor ((cellsAt C (𝟭 _)).obj d) ((cellsAt C colLevels).obj d)
  have := kanComplex_tensor ((cellsAt C rowLevels).obj d') E
  have := kanComplex_tensor ((cellsAt C (𝟭 _)).obj d') ((cellsAt C colLevels).obj d')
  have hE : IsWeakEquivalence (Limits.Pi.lift fun _ : Fin m ↦ 𝟙 E) := by
    have : SSet.KanComplex (Δ[0] : SSet.{0}) := kanComplex_stdSimplex_zero
    have : IsIso (SSet.stdSimplex.isTerminalObj₀.from (∏ᶜ fun _ : Fin m ↦ (Δ[0] : SSet.{0}))) :=
      ⟨Limits.Pi.lift fun _ ↦ 𝟙 _,
        Limits.Pi.hom_ext _ _ fun _ ↦ SSet.stdSimplex.isTerminalObj₀.hom_ext _ _,
        SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    refine IsWeakEquivalence.of_comp_right
      ((isWeakEquivalence_pi_map fun _ : Fin m ↦ isWeakEquivalence_unitCells hC).comp
        (isWeakEquivalence_of_isIso (SSet.stdSimplex.isTerminalObj₀.from _))) ?_
    exact (congrArg IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)).mp
      (isWeakEquivalence_unitCells hC)
  exact isWeakEquivalence_pi_lift_hoPullback_map
    (X₁ := (cellsAt C shiftLevels).obj d)
    (X₂ := (cellsAt C rowLevels).obj d ⊗ E)
    (X₀ := (cellsAt C (𝟭 _)).obj d ⊗ (cellsAt C colLevels).obj d)
    (Y₁ := fun _ : Fin m ↦ (cellsAt C shiftLevels).obj d')
    (Y₂ := fun _ : Fin m ↦ (cellsAt C rowLevels).obj d' ⊗ E)
    (Y₀ := fun _ : Fin m ↦ (cellsAt C (𝟭 _)).obj d' ⊗ (cellsAt C colLevels).obj d')
    _ _ _ (fun _ ↦ ((decalageLeg C).naturality _).symm) (fun _ ↦ ((unitLeg C).naturality _).symm)
    (special_cellsAt hC shiftLevels m k)
    (isWeakEquivalence_pi_lift_tensorHom _ _ (special_cellsAt hC rowLevels m k) hE)
    (isWeakEquivalence_pi_lift_tensorHom _ _ (special_cellsAt hC (𝟭 _) m k)
      (special_cellsAt hC colLevels m k))

include hC in
/-- The décalage of a target is a target. -/
theorem isTarget_decalage : IsTarget (decalage C) where
  kan := kanComplex_decalageDiagram hC
  special := special_decalage hC
  segal := isNUpleSegal_decalage hC

end Target

end FusionFieldTheory.Codiagonal
