import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.DecalageFunctor
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.GridLines
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.LevelsObjects
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.UnderCartesian
import Canon.Lemmas.HigherCat.UnderlyingSegalTwoComplete

/-!
# The levels of the two-level lax coslice as targets

At fixed chain length the levels of the two-level lax coslice are iterated homotopy fibre
products of cells of powers by grids, so they are complete along the lines of the grids and
special in the labels, hence targets; along the chain length they are Segal, and chains of length
zero are essentially constant.

## Main results

* `FusionFieldTheory.CosliceTwo.isTarget_levels`, `isCompleteSegalSpace_levels`
* `FusionFieldTheory.CosliceTwo.isSegalSpace_cells_levels`, `isEssentiallyConstant_levels_zero`
-/

open CategoryTheory Limits Simplicial Opposite HigherCat HomotopicalAlgebra MonoidalCategory
open scoped SSet.modelCategoryQuillen
open CobordismLow.Local (Index IsTarget)
open FusionFieldTheory.Codiagonal hiding obj map shapeObj

noncomputable section

namespace FusionFieldTheory.CosliceTwo

section Special

/-- A power by the vertices of a simplex keeps the weak equivalence of a map into a product. -/
theorem isWeakEquivalence_pi_lift_vertexPower_map (a : SimplexCategoryᵒᵖ) {ι : Type} [Finite ι]
    {A : SSet.{0}} {B : ι → SSet.{0}} [SSet.KanComplex A] [∀ b, SSet.KanComplex (B b)]
    (g : ∀ b, A ⟶ B b) (hg : IsWeakEquivalence (Pi.lift g)) :
    IsWeakEquivalence (Pi.lift fun b ↦ (vertexPower.obj a).map (g b)) := by
  have := kanComplex_pi B
  have : IsIso (Pi.lift fun b ↦ (vertexPower.obj a).map (Pi.π B b)) :=
    ⟨vertexPower.lift a fun v ↦ Pi.lift fun b ↦
      Pi.π (fun b ↦ (vertexPower.obj a).obj (B b)) b ≫ vertexPower.π a (B b) v,
      vertexPower.hom_ext fun v ↦ Limits.Pi.hom_ext _ _ fun b ↦ by
        simp only [Category.assoc, Category.id_comp, vertexPower.lift_π, Pi.lift_π,
          Pi.lift_π_assoc]
        rfl,
      Limits.Pi.hom_ext _ _ fun b ↦ vertexPower.hom_ext fun v ↦ by
        simp only [Category.assoc, Category.id_comp, Pi.lift_π]
        rw [vertexPower.map_π, ← Category.assoc, vertexPower.lift_π, Pi.lift_π]⟩
  refine (congrArg IsWeakEquivalence ?_).mp
    ((hg.vertexPower_map a).comp (isWeakEquivalence_of_isIso
      (Pi.lift fun b ↦ (vertexPower.obj a).map (Pi.π B b))))
  refine Limits.Pi.hom_ext _ _ fun b ↦ ?_
  rw [Category.assoc, Pi.lift_π, Pi.lift_π, ← Functor.map_comp, Pi.lift_π]

/-- Pinning the objects keeps the Segal maps in the labels weak equivalences. -/
theorem isWeakEquivalence_segalMap_restrictObjects
    (X : SegalGamma ⥤ SimplicialObject (NUpleSimplicialSpace.{0} 2))
    (hK : ∀ (r : ℕ) a k, SSet.KanComplex (((X.obj (r : SegalGamma)).obj a).obj k))
    (h : ∀ (m : ℕ) a k, IsWeakEquivalence
      (Pi.lift fun β : Fin m ↦ ((X.map (SegalGamma.segalMorphism m β)).app a).app k))
    (m : ℕ) (a : SimplexCategoryᵒᵖ) (k : (Fin 2 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (Pi.lift fun β : Fin m ↦
      (((restrictObjects 2).map (X.map (SegalGamma.segalMorphism m β))).app a).app k) := by
  let σ : Fin m → (X.obj (m : SegalGamma) ⟶ X.obj ((1 : ℕ) : SegalGamma)) :=
    fun β ↦ X.map (SegalGamma.segalMorphism m β)
  have := hK m a k; have := hK m (op ⦋0⦌) k; have := hK m (op ⦋0⦌) (op (zeroIndex 2))
  have := hK 1 a k
  have := hK 1 (op ⦋0⦌) k
  have := hK 1 (op ⦋0⦌) (op (zeroIndex 2))
  have := kanComplex_vertexPower a (((X.obj (m : SegalGamma)).obj (op ⦋0⦌)).obj k)
  have := kanComplex_vertexPower a
    (((X.obj (m : SegalGamma)).obj (op ⦋0⦌)).obj (op (zeroIndex 2)))
  have := kanComplex_vertexPower a
    (((X.obj ((1 : ℕ) : SegalGamma)).obj (op ⦋0⦌)).obj k)
  have := kanComplex_vertexPower a
    (((X.obj ((1 : ℕ) : SegalGamma)).obj (op ⦋0⦌)).obj (op (zeroIndex 2)))
  have hv := fun β ↦ NatTrans.congr_app (NatTrans.congr_app ((vertexMaps 2).naturality (σ β)) a) k
  have hz := fun β ↦ congrArg (vertexPower.obj a).map
    (NatTrans.congr_app ((zeroDegeneracies 2).naturality ((σ β).app (op ⦋0⦌))) k)
  refine (congrArg IsWeakEquivalence ?_).mp (isWeakEquivalence_pi_lift_hoPullback_map
    (X₁ := ((X.obj (m : SegalGamma)).obj a).obj k)
    (X₂ := (vertexPower.obj a).obj
      (((X.obj (m : SegalGamma)).obj (op ⦋0⦌)).obj (op (zeroIndex 2))))
    (X₀ := (vertexPower.obj a).obj (((X.obj (m : SegalGamma)).obj (op ⦋0⦌)).obj k))
    (Y₁ := fun _ : Fin m ↦ ((X.obj ((1 : ℕ) : SegalGamma)).obj a).obj k)
    (Y₂ := fun _ : Fin m ↦ (vertexPower.obj a).obj
      (((X.obj ((1 : ℕ) : SegalGamma)).obj (op ⦋0⦌)).obj (op (zeroIndex 2))))
    (Y₀ := fun _ : Fin m ↦ (vertexPower.obj a).obj
      (((X.obj ((1 : ℕ) : SegalGamma)).obj (op ⦋0⦌)).obj k))
    (fun β ↦ ((σ β).app a).app k)
    (fun β ↦ (vertexPower.obj a).map (((σ β).app (op ⦋0⦌)).app (op (zeroIndex 2))))
    (fun β ↦ (vertexPower.obj a).map (((σ β).app (op ⦋0⦌)).app k))
    (fun β ↦ (hv β).symm)
    (fun β ↦ ((vertexPower.obj a).map_comp _ _).symm.trans
      ((hz β).symm.trans ((vertexPower.obj a).map_comp _ _)))
    (h m a k) (isWeakEquivalence_pi_lift_vertexPower_map a _ (h m _ _))
    (isWeakEquivalence_pi_lift_vertexPower_map a _ (h m _ _)))
  refine congrArg Pi.lift (funext fun β ↦ ?_)
  refine hoPullback.map_congr _ _ ?_ ?_ ?_ <;> simp [σ] <;> rfl

end Special

section Family

variable {T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)}
  (hT : ∀ n, IsTarget (T.obj n))

include hT in
/-- The replacements of a family with complete cells have complete cells. -/
theorem isCompleteSegalSpace_modelCells {d : Index 2} (h : IsCompleteSegalSpace (cells T d)) :
    IsCompleteSegalSpace (modelCells T d) :=
  (isCompleteSegalSpace_iff_of_isWeakEquivalence (unitCells T d)
    (fun _ ↦ isWeakEquivalence_unitCells d _) (fun _ ↦ (hT _).kan d)
    fun _ ↦ kanComplex_modelCells hT d _).1 h

include hT in
/-- The simplices of each length of the total spaces of a family of cartesian targets with
complete cells are complete Segal spaces. -/
theorem isCompleteSegalSpace_totalCells (hcart : ∀ n, IsCartesian (T.obj n)) (r : ℕ)
    (h : ∀ d, IsCompleteSegalSpace (cells T d)) (m : ℕ) :
    IsCompleteSegalSpace (totalCells T r ⦋m⦌) := by
  have h₀ := isCompleteSegalSpace_totalCells_zero hT r (h _)
  have h₁ : IsCompleteSegalSpace (totalCells T r ⦋1⦌) := by
    let f : modelCells T (Index.mk r (pairIndex ⦋1⦌ ⦋0⦌)) ⟶
        modelCells T (Index.mk r (pairIndex ⦋0⦌ ⦋0⦌)) :=
      (T ⋙ modelFunctor).flip.map (CobordismLow.Local.vertexIndex r
        (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋0⦌)))
    let g : modelCells T (Index.mk r (pairIndex ⦋0⦌ ⦋1⦌)) ⟶
        modelCells T (Index.mk r (pairIndex ⦋0⦌ ⦋0⦌)) :=
      (T ⋙ modelFunctor).flip.map (CobordismLow.Local.vertexIndex r
        (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)))
    let a := restrictMap T r (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (isBelow_const_zero _ _)
    let b := restrictMap T r (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋1⦌) (isBelow_const_last _ _)
    have w : a ≫ f = b ≫ g :=
      NatTrans.ext (funext fun j ↦ (isPullback_edge (T.obj j) r).w)
    have hM := fun d ↦ isCompleteSegalSpace_modelCells hT (h d)
    have hS := isCompleteSegalSpace_hoPullbackFunctor f g (hM _) (hM _) (hM _)
    refine (isCompleteSegalSpace_iff_of_isWeakEquivalence (hoPullbackFunctor.lift w) (fun n ↦ ?_)
      (fun _ ↦ kanComplex_totalCells hT r _ _) hS.1.1).2 hS
    have := kanComplex_level (r := r) (hT (op ⦋n⦌)) (op (pairIndex ⦋1⦌ ⦋0⦌))
    have := kanComplex_level (r := r) (hT (op ⦋n⦌)) (op (pairIndex ⦋0⦌ ⦋1⦌))
    have := kanComplex_level (r := r) (hT (op ⦋n⦌)) (op (pairIndex ⦋0⦌ ⦋0⦌))
    have := fibration_levMap_vertex (r := r) (hT (op ⦋n⦌)) 1
    exact isWeakEquivalence_hoPullback_lift_of_fibration_fst (isPullback_edge (T.obj (op ⦋n⦌)) r)
  induction m with
  | zero => exact h₀
  | succ m ih =>
    let cl := (T ⋙ diagramFunctor).flip.map
      (lineMap r (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)))
    let cr := (T ⋙ diagramFunctor).flip.map (lineMap r (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))
    let gl := (T ⋙ diagramFunctor).flip.map
      (lineMap r (SimplexCategory.subinterval (n := m + 1) 0 m (by omega)))
    let gr := (T ⋙ diagramFunctor).flip.map
      (lineMap r (SimplexCategory.subinterval (n := m + 1) m 1 le_rfl))
    have sq := fun j ↦ (isSegalSpace_total (r := r) (hT j) (hcart j)).2 m 1
    have w : gl ≫ cl = gr ≫ cr := NatTrans.ext (funext fun j ↦ (sq j).w)
    have hS := isCompleteSegalSpace_hoPullbackFunctor cl cr ih h₀ h₁
    refine (isCompleteSegalSpace_iff_of_isWeakEquivalence (hoPullbackFunctor.lift w) (fun n ↦ ?_)
      (fun _ ↦ kanComplex_totalCells hT r _ _) hS.1.1).2 hS
    have := (isSegalSpace_total (r := r) (hT (op ⦋n⦌)) (hcart _)).1 m
    have := (isSegalSpace_total (r := r) (hT (op ⦋n⦌)) (hcart _)).1 1
    have := (isSegalSpace_total (r := r) (hT (op ⦋n⦌)) (hcart _)).1 0
    exact (sq (op ⦋n⦌)).isWeakEquivalence_lift

end Family

section Decalage

variable {T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)}

/-- The décalages of a family with complete cells have complete cells. -/
theorem isCompleteSegalSpace_cells_decalage (h : ∀ d, IsCompleteSegalSpace (cells T d))
    (d : Index 2) : IsCompleteSegalSpace (cells (T ⋙ decalageFunctor) d) := by
  let A := fun K ↦ cells T ((onLevels K).obj d)
  let E := cells T ((0 : ℕ), op pointIndex)
  let f : A shiftLevels ⟶ A (𝟭 _) ⊗ A colLevels :=
    { app := fun t ↦ (decalageLeg (T.obj t)).app d
      naturality := fun _ _ u ↦ (NatTrans.congr_app (decalageLeg_cellsOf (T.map u)) d).symm }
  let g : A rowLevels ⊗ E ⟶ A (𝟭 _) ⊗ A colLevels :=
    { app := fun t ↦ (unitLeg (T.obj t)).app d
      naturality := fun _ _ u ↦ (NatTrans.congr_app (unitLeg_cellsOf (T.map u)) d).symm }
  exact (isCompleteSegalSpace_hoPullbackFunctor f g (h _)
    (isCompleteSegalSpace_tensor (h _) (h _)) (isCompleteSegalSpace_tensor (h _) (h _))).of_iso
      (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
        (Category.comp_id _).trans (Category.id_comp _).symm)

/-- The first rows of a family with complete cells, constant in the second direction, have
complete cells. -/
theorem isCompleteSegalSpace_cells_base (h : ∀ d, IsCompleteSegalSpace (cells T d))
    (d : Index 2) : IsCompleteSegalSpace
      (cells (T ⋙ rowCellsFunctor ⋙ constantColumnsFunctor) d) :=
  (h (d.1, op (rowLevels.obj d.2.unop))).of_iso
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
      (Category.comp_id _).trans (Category.id_comp _).symm)

end Decalage

section Lines

/-- A diagram over grids read at the strict grids is complete along lines when it is complete along
the strict line: along the other direction it is constant. -/
theorem isCompleteSegalSpace_colLevels_line
    (F : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 1))
    (m : SegalGamma) (l : (Fin 1 → SimplexCategory)ᵒᵖ)
    (hK : ∀ q, SSet.KanComplex (((F.obj q).obj m).obj l))
    (h₁ : IsCompleteSegalSpace ((sliceFunctor 1 (zeroIndex 2)).op ⋙ F ⋙
      (evaluation _ _).obj m ⋙ (evaluation _ _).obj l))
    (i : Fin 2) (k : Fin 2 → SimplexCategory) :
    IsCompleteSegalSpace ((sliceFunctor i k).op ⋙ (colLevels.op ⋙ F) ⋙
      (evaluation _ _).obj m ⋙ (evaluation _ _).obj l) := by
  let G := F ⋙ (evaluation _ _).obj m ⋙ (evaluation _ _).obj l
  fin_cases i
  · let e : (Functor.const SimplexCategoryᵒᵖ).obj (G.obj (op ((sliceFunctor 0 k).obj ⦋0⦌))) ≅
        ((Functor.const SimplexCategory).obj ((sliceFunctor 0 k).obj ⦋0⦌)).op ⋙ G :=
      NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ by
        change 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ G.map (𝟙 _)
        rw [CategoryTheory.Functor.map_id]
    exact ((isCompleteSegalSpace_const_iff _).2 (hK _)).of_iso
      (e ≪≫ Functor.isoWhiskerRight (NatIso.op (colRowIso k)) G)
  · exact h₁.of_iso (Functor.isoWhiskerRight (NatIso.op (colColIso k)) G)

/-- The values of a diagram over grids along a line of grids, read among the cells of all
lengths. -/
def byLengthLineIso
    (F : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 1))
    (L : SimplexCategory ⥤ (Fin 2 → SimplexCategory)) (m : SegalGamma) (a : SimplexCategoryᵒᵖ) :
    L.op ⋙ F ⋙ (evaluation _ _).obj m ⋙ (evaluation _ _).obj (lineFunctor.op.obj a) ≅
      L.op ⋙ Prod.sectR (m, a) _ ⋙ (byLength ⋙ asCells).obj F :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun u ↦ by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    change _ = (((((byLength.obj F).map (𝟙 m)).app a).app _ ≫
      (((byLength.obj F).obj m).map (𝟙 a)).app _)) ≫ _
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    rfl

/-- A pullback of diagrams over grids is complete along a line when the three diagrams are. -/
theorem isCompleteSegalSpace_slice_pinned
    {F G H : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 1)}
    (f : F ⟶ H) (g : G ⟶ H) (m : SegalGamma) (a : SimplexCategoryᵒᵖ) (i : Fin 2)
    (k : Fin 2 → SimplexCategory)
    (hF : IsCompleteSegalSpace ((sliceFunctor i k).op ⋙ F ⋙ (evaluation _ _).obj m ⋙
      (evaluation _ _).obj (lineFunctor.op.obj a)))
    (hH : IsCompleteSegalSpace ((sliceFunctor i k).op ⋙ H ⋙ (evaluation _ _).obj m ⋙
      (evaluation _ _).obj (lineFunctor.op.obj a)))
    (hG : IsCompleteSegalSpace ((sliceFunctor i k).op ⋙ G ⋙ (evaluation _ _).obj m ⋙
      (evaluation _ _).obj (lineFunctor.op.obj a))) :
    IsCompleteSegalSpace ((sliceFunctor i k).op ⋙ (((Functor.curry.obj (Functor.curry.obj
      (hoPullbackFunctor ((byLength ⋙ asCells).map f) ((byLength ⋙ asCells).map g)))).obj m).obj
        a)) :=
  (isCompleteSegalSpace_comp_hoPullbackFunctor ((sliceFunctor i k).op ⋙ Prod.sectR (m, a) _)
    ((byLength ⋙ asCells).map f) ((byLength ⋙ asCells).map g)
    (hF.of_iso (byLengthLineIso _ _ _ _)) (hH.of_iso (byLengthLineIso _ _ _ _))
    (hG.of_iso (byLengthLineIso _ _ _ _))).of_iso
      (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
        (Category.comp_id _).trans (Category.id_comp _).symm)

/-- A pullback of diagrams over grids is Segal along the length when the three diagrams are. -/
theorem isSegalSpace_pinned
    {F G H : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 1)}
    (f : F ⟶ H) (g : G ⟶ H) (m : SegalGamma) (q : (Fin 2 → SimplexCategory)ᵒᵖ)
    (hF : IsSegalSpace (lineFunctor.op ⋙ (F.obj q).obj m))
    (hH : IsSegalSpace (lineFunctor.op ⋙ (H.obj q).obj m))
    (hG : IsSegalSpace (lineFunctor.op ⋙ (G.obj q).obj m)) :
    IsSegalSpace ((Functor.curry.obj (Functor.curry.obj (hoPullbackFunctor
      ((byLength ⋙ asCells).map f) ((byLength ⋙ asCells).map g)))).obj m ⋙
        (evaluation _ _).obj q) :=
  (isSegalSpace_comp_hoPullbackFunctor (chains m q) ((byLength ⋙ asCells).map f)
    ((byLength ⋙ asCells).map g) (hF.of_iso (chainsIso F m q)) (hH.of_iso (chainsIso H m q))
    (hG.of_iso (chainsIso G m q))).of_iso
      (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
        (Category.comp_id _).trans (Category.id_comp _).symm)

/-- A pullback of diagrams over grids has weak equivalences as Segal maps in the labels when the
three diagrams have. -/
theorem isWeakEquivalence_segalMap_pinned
    {F G H : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 1)}
    (f : F ⟶ H) (g : G ⟶ H) (m : ℕ) (a : SimplexCategoryᵒᵖ)
    (q : (Fin 2 → SimplexCategory)ᵒᵖ)
    (hK : ∀ r : ℕ, SSet.KanComplex (((F.obj q).obj (r : SegalGamma)).obj (lineFunctor.op.obj a)) ∧
      SSet.KanComplex (((G.obj q).obj (r : SegalGamma)).obj (lineFunctor.op.obj a)) ∧
      SSet.KanComplex (((H.obj q).obj (r : SegalGamma)).obj (lineFunctor.op.obj a)))
    (hF : IsWeakEquivalence (Pi.lift fun β : Fin m ↦
      ((F.obj q).map (SegalGamma.segalMorphism m β)).app (lineFunctor.op.obj a)))
    (hG : IsWeakEquivalence (Pi.lift fun β : Fin m ↦
      ((G.obj q).map (SegalGamma.segalMorphism m β)).app (lineFunctor.op.obj a)))
    (hH : IsWeakEquivalence (Pi.lift fun β : Fin m ↦
      ((H.obj q).map (SegalGamma.segalMorphism m β)).app (lineFunctor.op.obj a))) :
    IsWeakEquivalence (Pi.lift fun β : Fin m ↦ ((((Functor.curry.obj (Functor.curry.obj
      (hoPullbackFunctor ((byLength ⋙ asCells).map f) ((byLength ⋙ asCells).map g)))).map
        (SegalGamma.segalMorphism m β)).app a).app q)) := by
  obtain ⟨_, _, _⟩ := hK m
  obtain ⟨_, _, _⟩ := hK 1
  refine (congrArg IsWeakEquivalence ?_).mp (isWeakEquivalence_pi_lift_hoPullback_map
    (X₁ := ((F.obj q).obj (m : SegalGamma)).obj (lineFunctor.op.obj a))
    (X₂ := ((G.obj q).obj (m : SegalGamma)).obj (lineFunctor.op.obj a))
    (X₀ := ((H.obj q).obj (m : SegalGamma)).obj (lineFunctor.op.obj a))
    (Y₁ := fun _ : Fin m ↦ ((F.obj q).obj ((1 : ℕ) : SegalGamma)).obj (lineFunctor.op.obj a))
    (Y₂ := fun _ : Fin m ↦ ((G.obj q).obj ((1 : ℕ) : SegalGamma)).obj (lineFunctor.op.obj a))
    (Y₀ := fun _ : Fin m ↦ ((H.obj q).obj ((1 : ℕ) : SegalGamma)).obj (lineFunctor.op.obj a))
    _ _ _
    (fun β ↦ (NatTrans.congr_app ((f.app q).naturality (SegalGamma.segalMorphism m β))
      (lineFunctor.op.obj a)).symm)
    (fun β ↦ (NatTrans.congr_app ((g.app q).naturality (SegalGamma.segalMorphism m β))
      (lineFunctor.op.obj a)).symm)
    hF hG hH)
  refine congrArg Pi.lift (funext fun β ↦ ?_)
  refine hoPullback.map_congr _ _ ?_ ?_ ?_ <;> simp [byLength, asCells]

/-- Pinning the objects keeps the Segal condition along the length. -/
theorem isSegalSpace_cells_flip
    (T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2))
    (X : SegalGamma ⥤ SimplicialObject (NUpleSimplicialSpace.{0} 2))
    (hX : T = (X ⋙ restrictObjects 2).flip) (d : Index 2)
    (hK : ∀ a k, SSet.KanComplex (((X.obj d.1).obj a).obj k))
    (h : IsSegalSpace (X.obj d.1 ⋙ (evaluation _ _).obj d.2)) : IsSegalSpace (cells T d) := by
  subst hX
  obtain ⟨r, ⟨q⟩⟩ := d
  exact (isSegalSpace_restrictObjects_comp_evaluation (X.obj (r : SegalGamma)) q (hK _ _) h).of_iso
    (cellsFlipIso (X ⋙ restrictObjects 2) r q)

variable {Z : Canon.GammaSpace.{0} 3} (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
  (hZ' : Canon.IsInjectivelyFibrant Z)


include hZ hZ' in
/-- The cells of the powers by grids are complete along lines of grids. -/
theorem isCompleteSegalSpace_cells_gridLine (i : Fin 2) (k : Fin 2 → SimplexCategory)
    (d : Index 2) : IsCompleteSegalSpace (cells ((sliceFunctor i k).op ⋙ gridPower Z) d) :=
  (isCompleteSegalSpace_gridLine (Z := Z) d.1 d.2.unop hZ hZ' i k).of_iso
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
      (Category.comp_id _).trans (Category.id_comp _).symm)

include hZ hZ' in
/-- The undercategories along a line of grids are complete at each length. -/
theorem isCompleteSegalSpace_gridUnder (i : Fin 2) (k : Fin 2 → SimplexCategory) (m : ℕ)
    (a : ℕ) : IsCompleteSegalSpace ((sliceFunctor i k).op ⋙ gridUnder Z ⋙
      (evaluation _ _).obj (m : SegalGamma) ⋙
        (evaluation _ _).obj (lineFunctor.op.obj (op ⦋a⦌))) :=
  have hT := fun q ↦ isTarget_gridPower hZ hZ' q
  (isCompleteSegalSpace_totalCells (T := (sliceFunctor i k).op ⋙ gridPower Z ⋙ decalageFunctor)
    (fun _ ↦ isTarget_decalage (hT _)) (fun _ ↦ isCartesian_decalage (hT _)) m
    (fun d ↦ isCompleteSegalSpace_cells_decalage
      (isCompleteSegalSpace_cells_gridLine hZ hZ' i k) d) a).of_iso
      (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
        (Category.comp_id _).trans (Category.id_comp _).symm)

include hZ hZ' in
/-- The bases along a line of grids are complete at each length. -/
theorem isCompleteSegalSpace_gridBase (i : Fin 2) (k : Fin 2 → SimplexCategory) (m : ℕ)
    (a : ℕ) : IsCompleteSegalSpace ((sliceFunctor i k).op ⋙ gridBase Z ⋙
      (evaluation _ _).obj (m : SegalGamma) ⋙
        (evaluation _ _).obj (lineFunctor.op.obj (op ⦋a⦌))) :=
  have hB := fun q ↦ isSymmetricMonoidal_rowCells (isTarget_gridPower hZ hZ' q)
  (isCompleteSegalSpace_totalCells
    (T := (sliceFunctor i k).op ⋙ gridPower Z ⋙ rowCellsFunctor ⋙ constantColumnsFunctor)
    (fun _ ↦ isTarget_constantColumns (hB _)) (fun _ ↦ isCartesian_constantColumns (hB _)) m
    (fun d ↦ isCompleteSegalSpace_cells_base
      (isCompleteSegalSpace_cells_gridLine hZ hZ' i k) d) a).of_iso
      (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
        (Category.comp_id _).trans (Category.id_comp _).symm)

include hZ hZ' in
/-- The bases over the strict grids along a line of grids are complete at each length. -/
theorem isCompleteSegalSpace_strictBase (i : Fin 2) (k : Fin 2 → SimplexCategory) (m : ℕ)
    (a : ℕ) : IsCompleteSegalSpace ((sliceFunctor i k).op ⋙ (colLevels.op ⋙ gridBase Z) ⋙
      (evaluation _ _).obj (m : SegalGamma) ⋙
        (evaluation _ _).obj (lineFunctor.op.obj (op ⦋a⦌))) :=
  isCompleteSegalSpace_colLevels_line (gridBase Z) (m : SegalGamma) (lineFunctor.op.obj (op ⦋a⦌))
    (fun q ↦ Codiagonal.kanComplex_obj
      (isTarget_constantColumns (isSymmetricMonoidal_rowCells (isTarget_gridPower hZ hZ' q))) _)
    (isCompleteSegalSpace_gridBase hZ hZ' 1 (zeroIndex 2) m a) i k

include hZ hZ' in
/-- The cells with the base pinned are complete along lines of grids. -/
theorem isCompleteSegalSpace_slice_basePinned (m : ℕ) (a : SimplexCategoryᵒᵖ) (i : Fin 2)
    (k : Fin 2 → SimplexCategory) :
    IsCompleteSegalSpace ((((basePinned Z).obj (m : SegalGamma)).obj a).slice i k) := by
  obtain ⟨a, rfl⟩ : ∃ b : ℕ, a = op ⦋b⦌ := ⟨a.unop.len, rfl⟩
  exact isCompleteSegalSpace_slice_pinned (gridProj Z) (strictBase Z) m (op ⦋a⦌) i k
    (isCompleteSegalSpace_gridUnder hZ hZ' i k m a) (isCompleteSegalSpace_gridBase hZ hZ' i k m a)
    (isCompleteSegalSpace_strictBase hZ hZ' i k m a)

include hZ hZ' in
/-- Along the length the cells with the base pinned are Segal spaces. -/
theorem isSegalSpace_basePinned (m : ℕ) (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    IsSegalSpace ((basePinned Z).obj (m : SegalGamma) ⋙ (evaluation _ _).obj q) :=
  have hC := fun q ↦ isTarget_gridPower hZ hZ' q
  have hB := fun q ↦ isSymmetricMonoidal_rowCells (hC q)
  isSegalSpace_pinned (gridProj Z) (strictBase Z) m q
    (isSegalSpace_total (r := m) (isTarget_decalage (hC q)) (isCartesian_decalage (hC q)))
    (isSegalSpace_total (r := m) (isTarget_constantColumns (hB q))
      (isCartesian_constantColumns (hB q)))
    (isSegalSpace_total (r := m) (isTarget_constantColumns (hB (colLevels.op.obj q)))
      (isCartesian_constantColumns (hB (colLevels.op.obj q))))

include hZ hZ' in
/-- The levels are complete along every line of grids. -/
theorem isCompleteSegalSpace_slice_levels (n : SimplexCategoryᵒᵖ) (m : ℕ) (i : Fin 2)
    (k : Fin 2 → SimplexCategory) :
    IsCompleteSegalSpace ((((levels Z).obj n).obj (m : SegalGamma)).slice i k) :=
  (isCompleteSegalSpace_slice_restrictObjects_obj ((basePinned Z).obj (m : SegalGamma)) n i k
    (kanComplex_basePinned hZ hZ' (m : SegalGamma) _ _)
    (isCompleteSegalSpace_slice_basePinned hZ hZ' m n i k)
    (isCompleteSegalSpace_slice_basePinned hZ hZ' m _ i k))

include hZ hZ' in
/-- Along the length of the chains the levels are Segal spaces. -/
theorem isSegalSpace_cells_levels (d : Index 2) : IsSegalSpace (cells (levels Z) d) :=
  isSegalSpace_cells_flip (levels Z) (basePinned Z) rfl d (kanComplex_basePinned hZ hZ' d.1)
    (isSegalSpace_basePinned hZ hZ' d.1 d.2)

include hZ hZ' in
/-- The Segal maps in the labels of the cells with the base pinned are weak equivalences. -/
theorem isWeakEquivalence_segalMap_basePinned (m : ℕ) (a : SimplexCategoryᵒᵖ)
    (q : (Fin 2 → SimplexCategory)ᵒᵖ) : IsWeakEquivalence (Pi.lift fun β : Fin m ↦
      (((basePinned Z).map (SegalGamma.segalMorphism m β)).app a).app q) :=
  have hD := isTarget_decalage (isTarget_gridPower hZ hZ' q)
  have hB := fun q ↦
    isTarget_constantColumns (isSymmetricMonoidal_rowCells (isTarget_gridPower hZ hZ' q))
  isWeakEquivalence_segalMap_pinned (gridProj Z) (strictBase Z) m a q
    (fun r ↦ ⟨Codiagonal.kanComplex_obj hD ((r : SegalGamma), lineFunctor.op.obj a),
      Codiagonal.kanComplex_obj (hB (colLevels.op.obj q)) ((r : SegalGamma), lineFunctor.op.obj a),
      Codiagonal.kanComplex_obj (hB q) ((r : SegalGamma), lineFunctor.op.obj a)⟩)
    (Codiagonal.isWeakEquivalence_segalMap_obj hD m _)
    (Codiagonal.isWeakEquivalence_segalMap_obj (hB (colLevels.op.obj q)) m _)
    (Codiagonal.isWeakEquivalence_segalMap_obj (hB q) m _)

include hZ hZ' in
/-- **The levels are targets.** -/
theorem isTarget_levels (n : SimplexCategoryᵒᵖ) : IsTarget ((levels Z).obj n) where
  kan d := kanComplex_restrictObjects_obj_obj ((basePinned Z).obj d.1)
    (kanComplex_basePinned hZ hZ' d.1) n d.2
  special m k := isWeakEquivalence_segalMap_restrictObjects (basePinned Z)
    (fun r ↦ kanComplex_basePinned hZ hZ' r)
    (fun m ↦ isWeakEquivalence_segalMap_basePinned hZ hZ' m) m n k
  segal m i k := (isCompleteSegalSpace_slice_levels hZ hZ' n m i k).1

include hZ hZ' in
/-- The lines of the levels are complete Segal spaces. -/
theorem isCompleteSegalSpace_levels (n : SimplexCategoryᵒᵖ) (r : ℕ) (i : Fin 2) :
    IsCompleteSegalSpace ((((levels Z).obj n).obj (r : SegalGamma)).slice i (zeroIndex 2)) :=
  isCompleteSegalSpace_slice_levels hZ hZ' n r i (zeroIndex 2)

/-- The chains of length zero of the levels are essentially constant. -/
theorem isEssentiallyConstant_levels_zero (r : ℕ) :
    IsEssentiallyConstant (((levels Z).obj (op ⦋0⦌)).obj (r : SegalGamma)) :=
  isEssentiallyConstant_restrictObjects_obj_zero ((basePinned Z).obj (r : SegalGamma))

end Lines

end FusionFieldTheory.CosliceTwo
