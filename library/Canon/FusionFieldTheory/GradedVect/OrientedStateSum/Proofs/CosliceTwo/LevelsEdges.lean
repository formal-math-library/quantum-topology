import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.DecalageFunctor
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.GridSquareLevels
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.LevelsObjects
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.UnderCartesian

/-!
# The edges of the levels with the base pinned

An edge of an undercategory is a horizontal edge of the décalage followed by a vertical one, and
a horizontal edge is its first vertex with its edge of the base. With the base pinned to the
strict grids the same holds over the grids: an edge is a pinned horizontal edge followed by a
vertical edge, and the pinned horizontal edges move with the first vertex along the grids.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.isHomotopyPullback_pinnedEdge`: an edge is a pinned horizontal
  edge followed by a vertical edge.
* `FusionFieldTheory.CosliceTwo.isHomotopyPullback_pinnedSource`: pinned horizontal edges move
  with their first vertex.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen
open CobordismLow.Local (Index IsTarget model vertexIndex)
open FusionFieldTheory.Codiagonal (pairIndex pairHom colLevels colCollapse lineIndex restrict
  IsBelow rowCellsFunctor constantColumnsFunctor decalageFunctor)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

/-- The first rows, constant along the second direction. -/
abbrev rowsConstant :
    (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) :=
  rowCellsFunctor ⋙ constantColumnsFunctor

/-- The projection of the décalage to the first rows, naturally in the target. -/
def decalageProjNat : decalageFunctor ⟶ rowsConstant where
  app := Codiagonal.decalageProj
  naturality _ _ F := Codiagonal.decalageMap_decalageProj F

/-- The maps of the first rows, constant along the second direction. -/
theorem rowsConstant_map_app {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (F : C ⟶ C')
    (r : SegalGamma) (k : Fin 2 → SimplexCategory) :
    ((rowsConstant.map F).app r).app (op k) =
      (F.app r).app (op (Codiagonal.rowLevels.obj k)) :=
  rfl

/-- A level of the replacement, functorially in the target. -/
abbrev levelEval (m : ℕ) (a b : SimplexCategory) :
    (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) ⥤ SSet.{0} :=
  modelFunctor ⋙ (evaluation _ _).obj (Index.mk m (pairIndex a b))

/-- A map of levels, naturally in the target. -/
abbrev levelEvalMap (m : ℕ) {a b a' b' : SimplexCategory} (f : a ⟶ a') (g : b ⟶ b') :
    levelEval m a' b' ⟶ levelEval m a b :=
  Functor.whiskerLeft modelFunctor ((evaluation _ _).map (vertexIndex m (pairHom f g)))

/-- Restriction of the total simplicial spaces to a rectangle, naturally in the target. -/
def restrictNat (m : ℕ) {n a b : SimplexCategory} (f : a ⟶ n) (g : b ⟶ n) (h : IsBelow f g) :
    diagramFunctor ⋙ (evaluation _ _).obj (lineIndex m n) ⟶ levelEval m a b where
  app C := restrict C m f g h
  naturality _ _ _ := by
    ext l φ
    rfl

/-- A map which is a weak equivalence at one index is one at that index of the replacements. -/
theorem isWeakEquivalence_levelEval_map {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (F : C ⟶ C') (m : ℕ) (a b : SimplexCategory)
    (h : IsWeakEquivalence ((F.app (m : SegalGamma)).app (op (pairIndex a b)))) :
    IsWeakEquivalence ((levelEval m a b).map F) := by
  refine IsWeakEquivalence.of_comp_left (Codiagonal.isWeakEquivalence_toLevels C m
    (op (pairIndex a b))) ?_
  have e := NatTrans.congr_app (Canon.InjectiveReplacement.unit_map (Functor.uncurry.map F))
    (Index.mk m (pairIndex a b))
  refine (congrArg IsWeakEquivalence ?_).mpr
    (h.comp (Codiagonal.isWeakEquivalence_toLevels C' m (op (pairIndex a b))))
  exact e

/-- A square of one map at two indices which is a homotopy pullback is one at those indices of
the replacements. -/
theorem isHomotopyPullback_levelEval_map {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (F : C ⟶ C') (m : ℕ) {a b a' b' : SimplexCategory} (f : a ⟶ a') (g : b ⟶ b')
    (h : IsHomotopyPullback ((C.obj (m : SegalGamma)).map (pairHom f g).op)
      ((F.app (m : SegalGamma)).app (op (pairIndex a' b')))
      ((F.app (m : SegalGamma)).app (op (pairIndex a b)))
      ((C'.obj (m : SegalGamma)).map (pairHom f g).op)) :
    IsHomotopyPullback ((levelEvalMap m f g).app C) ((levelEval m a' b').map F)
      ((levelEval m a b).map F) ((levelEvalMap m f g).app C') := by
  have hn := fun d ↦ NatTrans.congr_app
    (Canon.InjectiveReplacement.unit_map (Functor.uncurry.map F)) d
  refine (isHomotopyPullback_iff_of_isWeakEquivalence
    (Codiagonal.isWeakEquivalence_toLevels C m _) (Codiagonal.isWeakEquivalence_toLevels C m _)
    (Codiagonal.isWeakEquivalence_toLevels C' m _) (Codiagonal.isWeakEquivalence_toLevels C' m _)
    ((Codiagonal.toLevels C m).naturality (pairHom f g).op) (hn _).symm (hn _).symm
    ((Codiagonal.toLevels C' m).naturality (pairHom f g).op) h.w ?_).1 h
  exact ((modelFunctor.map F).naturality (vertexIndex m (pairHom f g)))

variable (Z : Canon.GammaSpace.{0} 3) (m : ℕ)

/-- The simplices of one length of the total simplicial spaces, functorially in the target. -/
abbrev totalEval (n : SimplexCategory) :
    (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) ⥤ SSet.{0} :=
  diagramFunctor ⋙ (evaluation _ _).obj (lineIndex m n)

/-- An invariant of the targets made from the powers by grids, over the grids. -/
abbrev gridValue
    (F : (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2))
    (E : (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) ⥤ SSet.{0}) : NUpleSimplicialSpace.{0} 2 :=
  gridPower Z ⋙ F ⋙ E

/-- A map of invariants over the grids. -/
abbrev gridValueMap
    (F : (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2))
    {E E' : (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) ⥤ SSet.{0}} (τ : E ⟶ E') :
    gridValue Z F E ⟶ gridValue Z F E' :=
  Functor.whiskerLeft (gridPower Z ⋙ F) τ

section Pinned

variable (E : (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) ⥤ SSet.{0})

/-- The projection of an invariant of the décalages to the base. -/
abbrev projValue : gridValue Z decalageFunctor E ⟶ gridValue Z rowsConstant E :=
  Functor.whiskerLeft (gridPower Z) (Functor.whiskerRight decalageProjNat E)

/-- An invariant of the base over the strict grids, into that over all grids. -/
abbrev strictValue : colLevels.op ⋙ gridValue Z rowsConstant E ⟶ gridValue Z rowsConstant E :=
  Functor.whiskerRight (NatTrans.op colCollapse) _

/-- An invariant of the décalages with the base pinned to the strict grids. -/
abbrev pinnedValue : NUpleSimplicialSpace.{0} 2 :=
  hoPullbackFunctor (projValue Z E) (strictValue Z E)

end Pinned

variable {E E' : (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) ⥤ SSet.{0}}

/-- Maps of invariants commute with the projections to the base. -/
theorem projValue_naturality (τ : E ⟶ E') :
    projValue Z E ≫ gridValueMap Z rowsConstant τ =
      gridValueMap Z decalageFunctor τ ≫ projValue Z E' :=
  NatTrans.ext (funext fun _ ↦ τ.naturality _)

/-- Maps of invariants commute with the strict grids. -/
theorem strictValue_naturality (τ : E ⟶ E') :
    strictValue Z E ≫ gridValueMap Z rowsConstant τ =
      Functor.whiskerLeft colLevels.op (gridValueMap Z rowsConstant τ) ≫ strictValue Z E' :=
  NatTrans.ext (funext fun _ ↦ τ.naturality _)

/-- A map of pinned invariants. -/
abbrev pinnedMap (τ : E ⟶ E') : pinnedValue Z E ⟶ pinnedValue Z E' :=
  hoPullbackFunctor.map (gridValueMap Z decalageFunctor τ)
    (Functor.whiskerLeft colLevels.op (gridValueMap Z rowsConstant τ))
    (gridValueMap Z rowsConstant τ) (projValue_naturality Z τ) (strictValue_naturality Z τ)

/-- The point of a vertex of a pinned horizontal edge in the décalage. -/
abbrev pinnedVertex (j : Fin 2) : pinnedValue Z (levelEval m ⦋1⦌ ⦋0⦌) ⟶
    gridValue Z decalageFunctor (levelEval m ⦋0⦌ ⦋0⦌) :=
  hoPullbackFunctor.fst _ _ ≫ gridValueMap Z decalageFunctor
    (levelEvalMap m (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) (𝟙 ⦋0⦌))

/-- An end of a vertical edge in the décalage. -/
abbrev verticalVertex (j : Fin 2) : gridValue Z decalageFunctor (levelEval m ⦋0⦌ ⦋1⦌) ⟶
    gridValue Z decalageFunctor (levelEval m ⦋0⦌ ⦋0⦌) :=
  gridValueMap Z decalageFunctor (levelEvalMap m (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j))

/-- The horizontal edge of a pinned edge. -/
abbrev pinnedHor : pinnedValue Z (totalEval m ⦋1⦌) ⟶ pinnedValue Z (levelEval m ⦋1⦌ ⦋0⦌) :=
  pinnedMap Z (restrictNat m (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
    (Codiagonal.isBelow_const_zero _ _))

/-- The vertical edge of a pinned edge, in the décalage. -/
abbrev pinnedVer : pinnedValue Z (totalEval m ⦋1⦌) ⟶
    gridValue Z decalageFunctor (levelEval m ⦋0⦌ ⦋1⦌) :=
  hoPullbackFunctor.fst _ _ ≫ gridValueMap Z decalageFunctor (restrictNat m
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋1⦌) (Codiagonal.isBelow_const_last _ _))

/-- A diagram of simplicial spaces over grids at one label and length, along the grids. -/
theorem asCells_byLength_map
    (G : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 1))
    (n : SimplexCategory) {q q' : (Fin 2 → SimplexCategory)ᵒᵖ} (u : q ⟶ q') :
    ((byLength ⋙ asCells).obj G).map
        ((Prod.sectR (((m : SegalGamma), op n) : SegalGamma × SimplexCategoryᵒᵖ) _).map u) =
      ((G.map u).app (m : SegalGamma)).app (Codiagonal.lineFunctor.op.obj (op n)) := by
  simp [byLength, asCells, Prod.sectR]

/-- The simplices of one length of the base pinned levels. -/
def basePinnedIso (n : SimplexCategory) :
    ((basePinned Z).obj (m : SegalGamma)).obj (op n) ≅ pinnedValue Z (totalEval m n) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {q q'} u ↦ by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    let v := (Prod.sectR (((m : SegalGamma), op n) : SegalGamma × SimplexCategoryᵒᵖ) _).map u
    exact hoPullback.map_congr (((byLength ⋙ asCells).map (gridProj Z)).naturality v).symm
      (((byLength ⋙ asCells).map (strictBase Z)).naturality v).symm
      (asCells_byLength_map m (gridUnder Z) n u)
      (asCells_byLength_map m (colLevels.op ⋙ gridBase Z) n u)
      (asCells_byLength_map m (gridBase Z) n u)

/-- A pinned map followed by the projection to the décalage. -/
theorem pinnedMap_fst (τ : E ⟶ E') (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    (pinnedMap Z τ).app q ≫ hoPullback.fst ((projValue Z E').app q) ((strictValue Z E').app q) =
      hoPullback.fst ((projValue Z E).app q) ((strictValue Z E).app q) ≫
        (gridValueMap Z decalageFunctor τ).app q :=
  hoPullback.map_fst _ _ _ (NatTrans.congr_app (projValue_naturality Z τ) q)
    (NatTrans.congr_app (strictValue_naturality Z τ) q)

variable {Z} {m} (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
  (hZ' : Canon.IsInjectivelyFibrant Z)

omit hZ hZ' in
/-- In a target an edge of the total simplicial space is a horizontal edge followed by a vertical
edge, up to homotopy. -/
theorem isHomotopyPullback_edge {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (hC : IsTarget C) :
    IsHomotopyPullback (Codiagonal.horEdge C m) (Codiagonal.verEdge C m)
      (Codiagonal.levMap C m (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋0⦌))
      (Codiagonal.levMap C m (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) := by
  have := Codiagonal.kanComplex_level (r := m) hC (op (pairIndex ⦋1⦌ ⦋0⦌))
  have := Codiagonal.kanComplex_level (r := m) hC (op (pairIndex ⦋0⦌ ⦋1⦌))
  have := Codiagonal.kanComplex_level (r := m) hC (op (pairIndex ⦋0⦌ ⦋0⦌))
  have := Codiagonal.fibration_levMap_vertex (r := m) hC 1
  exact isHomotopyPullback_of_isPullback_of_fibration_left (Codiagonal.isPullback_edge C m)

include hZ hZ'

/-- The bases over grids are targets. -/
theorem isTarget_rowsConstant (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    IsTarget (rowsConstant.obj ((gridPower Z).obj q)) :=
  Codiagonal.isTarget_constantColumns (isSymmetricMonoidal_rowCells (isTarget_gridPower hZ hZ' q))

/-- The décalages over grids are targets. -/
theorem isTarget_gridDecalage (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    IsTarget (decalageFunctor.obj ((gridPower Z).obj q)) :=
  Codiagonal.isTarget_decalage (isTarget_gridPower hZ hZ' q)

/-- Pinned invariants with fibrant values are Kan complexes. -/
theorem kanComplex_pinnedValue (hE : ∀ C, IsTarget C → SSet.KanComplex (E.obj C))
    (q : (Fin 2 → SimplexCategory)ᵒᵖ) : SSet.KanComplex ((pinnedValue Z E).obj q) :=
  have : SSet.KanComplex ((gridValue Z decalageFunctor E).obj q) :=
    hE _ (isTarget_gridDecalage hZ hZ' q)
  have : SSet.KanComplex ((gridValue Z rowsConstant E).obj q) :=
    hE _ (isTarget_rowsConstant hZ hZ' q)
  have : SSet.KanComplex ((colLevels.op ⋙ gridValue Z rowsConstant E).obj q) :=
    hE _ (isTarget_rowsConstant hZ hZ' _)
  kanComplex_hoPullback _ _

/-- Squares of invariants which are homotopy pullbacks on targets give pinned ones. -/
theorem isHomotopyPullback_pinned {W X Y V : (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) ⥤ SSet.{0}}
    {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ V} {g : Y ⟶ V}
    (hW : ∀ C, IsTarget C → SSet.KanComplex (W.obj C))
    (hX : ∀ C, IsTarget C → SSet.KanComplex (X.obj C))
    (hY : ∀ C, IsTarget C → SSet.KanComplex (Y.obj C))
    (hV : ∀ C, IsTarget C → SSet.KanComplex (V.obj C))
    (h : ∀ C, IsTarget C → IsHomotopyPullback (a.app C) (b.app C) (f.app C) (g.app C))
    (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    IsHomotopyPullback ((pinnedMap Z a).app q) ((pinnedMap Z b).app q) ((pinnedMap Z f).app q)
      ((pinnedMap Z g).app q) := by
  have hD := isTarget_gridDecalage hZ hZ' q
  have hA := isTarget_rowsConstant hZ hZ' q
  have hS := isTarget_rowsConstant hZ hZ' (colLevels.op.obj q)
  have kv : ∀ {E}, (∀ C, IsTarget C → SSet.KanComplex (E.obj C)) →
      SSet.KanComplex ((gridValue Z decalageFunctor E).obj q) ∧
        SSet.KanComplex ((gridValue Z rowsConstant E).obj q) ∧
          SSet.KanComplex ((colLevels.op ⋙ gridValue Z rowsConstant E).obj q) :=
    fun hE ↦ ⟨hE _ hD, hE _ hA, hE _ hS⟩
  obtain ⟨_, _, _⟩ := kv hW
  obtain ⟨_, _, _⟩ := kv hX
  obtain ⟨_, _, _⟩ := kv hY
  obtain ⟨_, _, _⟩ := kv hV
  have := hX _ hD; have := hX _ hA; have := hX _ hS
  have := hY _ hD; have := hY _ hA; have := hY _ hS
  have := hV _ hD; have := hV _ hA; have := hV _ hS
  have := kanComplex_pinnedValue hZ hZ' hX q
  have := kanComplex_pinnedValue hZ hZ' hY q
  have := kanComplex_pinnedValue hZ hZ' hV q
  let hp := fun {E E' : (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) ⥤ SSet.{0}} (τ : E ⟶ E') ↦
    NatTrans.congr_app (projValue_naturality Z τ) q
  let hs := fun {E E' : (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) ⥤ SSet.{0}} (τ : E ⟶ E') ↦
    NatTrans.congr_app (strictValue_naturality Z τ) q
  have w : (pinnedMap Z a).app q ≫ (pinnedMap Z f).app q =
      (pinnedMap Z b).app q ≫ (pinnedMap Z g).app q :=
    Codiagonal.hoPullback_map_square (hp a) (hs a) (hp f) (hs f) (hp b) (hs b) (hp g) (hs g)
      (h _ hD).w (h _ hS).w (h _ hA).w
  exact .of_isWeakEquivalence_lift w (HigherCat.Bridge.isWeakEquivalence_lift_hoPullback_map
    (hp a) (hs a) (hp b) (hs b) (hp f) (hs f) (hp g) (hs g) (h _ hD).isWeakEquivalence_lift
    (h _ hS).isWeakEquivalence_lift (h _ hA).isWeakEquivalence_lift w)

omit hZ hZ' in
/-- The levels of a target are Kan complexes. -/
theorem kanComplex_levelEval (a b : SimplexCategory) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)
    (hC : IsTarget C) : SSet.KanComplex ((levelEval m a b).obj C) :=
  Codiagonal.kanComplex_level hC _

omit hZ hZ' in
/-- The maps of an invariant over the grids. -/
theorem gridValue_map
    (F : (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2))
    {q q' : (Fin 2 → SimplexCategory)ᵒᵖ} (u : q ⟶ q') :
    (gridValue Z F E).map u = E.map (F.map ((gridPower Z).map u)) :=
  rfl

omit hZ' in
/-- Over a point of the rows nothing depends on the grid. -/
theorem isWeakEquivalence_gridRows_map (b : SimplexCategory)
    {q q' : (Fin 2 → SimplexCategory)ᵒᵖ} (u : q ⟶ q') :
    IsWeakEquivalence ((gridValue Z rowsConstant (levelEval m ⦋0⦌ b)).map u) := by
  rw [gridValue_map]
  refine isWeakEquivalence_levelEval_map (rowsConstant.map ((gridPower Z).map u)) m ⦋0⦌ b ?_
  have e : Codiagonal.rowLevels.obj (pairIndex ⦋0⦌ b) = pairIndex ⦋0⦌ ⦋0⦌ :=
    funext fun j ↦ by fin_cases j <;> rfl
  have key : ∀ k, k = pairIndex ⦋0⦌ ⦋0⦌ →
      IsWeakEquivalence ((((gridPower Z).map u).app (m : SegalGamma)).app (op k)) := by
    rintro k rfl
    exact isWeakEquivalence_gridPower_point hZ m u.unop
  rw [rowsConstant_map_app]
  exact key _ e

/-- Over a point of the rows the pinned levels are those of the décalages. -/
theorem isWeakEquivalence_pinnedFst (b : SimplexCategory) (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (hoPullback.fst ((projValue Z (levelEval m ⦋0⦌ b)).app q)
      ((strictValue Z (levelEval m ⦋0⦌ b)).app q)) := by
  have : SSet.KanComplex ((gridValue Z decalageFunctor (levelEval m ⦋0⦌ b)).obj q) :=
    kanComplex_levelEval _ b _ (isTarget_gridDecalage hZ hZ' q)
  have : SSet.KanComplex ((gridValue Z rowsConstant (levelEval m ⦋0⦌ b)).obj q) :=
    kanComplex_levelEval _ b _ (isTarget_rowsConstant hZ hZ' q)
  have : SSet.KanComplex ((colLevels.op ⋙ gridValue Z rowsConstant (levelEval m ⦋0⦌ b)).obj q) :=
    kanComplex_levelEval _ b _ (isTarget_rowsConstant hZ hZ' _)
  exact isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence _
    (isWeakEquivalence_gridRows_map hZ b _)

/-- **An edge with the base pinned is a pinned horizontal edge followed by a vertical edge.** -/
theorem isHomotopyPullback_pinnedEdge (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    IsHomotopyPullback ((pinnedHor Z m).app q) ((pinnedVer Z m).app q)
      ((pinnedVertex Z m 1).app q) ((verticalVertex Z m 0).app q) := by
  let hor := restrictNat m (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
    (Codiagonal.isBelow_const_zero _ _)
  let ver := restrictNat m (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋1⦌)
    (Codiagonal.isBelow_const_last _ _)
  let l : levelEval m ⦋1⦌ ⦋0⦌ ⟶ levelEval m ⦋0⦌ ⦋0⦌ :=
    levelEvalMap m (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋0⦌)
  let z : levelEval m ⦋0⦌ ⦋1⦌ ⟶ levelEval m ⦋0⦌ ⦋0⦌ :=
    levelEvalMap m (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
  have h := isHomotopyPullback_pinned hZ hZ' (a := hor) (b := ver) (f := l) (g := z)
    (fun C hC ↦ Codiagonal.kanComplex_obj hC _) (kanComplex_levelEval _ _)
    (kanComplex_levelEval _ _) (kanComplex_levelEval _ _)
    (fun C hC ↦ isHomotopyPullback_edge hC) q
  refine (isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_id _)
    (isWeakEquivalence_id _) (isWeakEquivalence_pinnedFst hZ hZ' ⦋1⦌ q)
    (isWeakEquivalence_pinnedFst hZ hZ' ⦋0⦌ q) ?_ ?_ ?_ ?_ h.w ?_).1 h
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (pinnedMap_fst Z ver q).trans (Category.id_comp _).symm
  · exact (pinnedMap_fst Z l q).trans (Category.id_comp _).symm
  · exact pinnedMap_fst Z z q
  · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (pinnedMap_fst Z hor q))).trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (Codiagonal.isPullback_edge _ m).w).trans (Category.assoc _ _ _).symm))

/-- A horizontal edge of the replacement of the décalage is its first vertex with its edge of the
base. -/
theorem isHomotopyPullback_gridSource (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    IsHomotopyPullback
      ((gridValueMap Z decalageFunctor
        (levelEvalMap m (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋0⦌))).app q)
      ((projValue Z (levelEval m ⦋1⦌ ⦋0⦌)).app q) ((projValue Z (levelEval m ⦋0⦌ ⦋0⦌)).app q)
      ((gridValueMap Z rowsConstant
        (levelEvalMap m (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋0⦌))).app q) := by
  refine isHomotopyPullback_levelEval_map (Codiagonal.decalageProj ((gridPower Z).obj q)) m
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋0⦌) ?_
  have h := Codiagonal.isHomotopyPullback_decalageProj (isTarget_gridPower hZ hZ' q) m
    (pairIndex ⦋1⦌ ⦋0⦌)
  have ep : Codiagonal.vertexHom (Codiagonal.colVertices (pairIndex ⦋1⦌ ⦋0⦌)) =
      pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋0⦌) := by
    funext i
    fin_cases i <;> rfl
  have hψ : ∀ k, (((Codiagonal.decalageProj ((gridPower Z).obj q)).app (m : SegalGamma)).app
      (op k)) = (Codiagonal.decalageProjDiagram ((gridPower Z).obj q)).app (Index.mk m k) :=
    fun _ ↦ Category.comp_id _
  rw [hψ, hψ, ← ep]
  simp only [Codiagonal.cellsAt_map_vertexIndex] at h
  exact h

/-- A map of grids which fixes the strict grid fixes the pinned base up to equivalence. -/
theorem isWeakEquivalence_pinnedRows_map (hE : ∀ C, IsTarget C → SSet.KanComplex (E.obj C))
    {q q' : (Fin 2 → SimplexCategory)ᵒᵖ} (u : q ⟶ q') [IsIso (colLevels.map u.unop)] :
    IsWeakEquivalence
      ((hoPullbackFunctor (𝟙 (gridValue Z rowsConstant E)) (strictValue Z E)).map u) := by
  have hr : ∀ k, SSet.KanComplex ((gridValue Z rowsConstant E).obj k) :=
    fun k ↦ hE _ (isTarget_rowsConstant hZ hZ' k)
  have hs : ∀ k, SSet.KanComplex ((colLevels.op ⋙ gridValue Z rowsConstant E).obj k) :=
    fun k ↦ hr _
  have hsnd : ∀ k, IsWeakEquivalence (hoPullback.snd
      ((𝟙 (gridValue Z rowsConstant E) : _ ⟶ _).app k) ((strictValue Z E).app k)) := by
    intro k
    have : IsIso ((𝟙 (gridValue Z rowsConstant E) : _ ⟶ _).app k) :=
      inferInstanceAs (IsIso (𝟙 _))
    have := hr k; have := hs k
    exact isWeakEquivalence_hoPullback_snd_of_isIso _ _
  refine IsWeakEquivalence.of_comp_right (hsnd q') ?_
  have : IsIso ((colLevels.op ⋙ gridValue Z rowsConstant E).map u) := by
    have : IsIso (colLevels.op.map u) := isIso_op (colLevels.map u.unop)
    exact Functor.map_isIso (gridValue Z rowsConstant E) (colLevels.op.map u)
  refine (congrArg IsWeakEquivalence ((hoPullbackFunctor.snd (𝟙 (gridValue Z rowsConstant E))
    (strictValue Z E)).naturality u)).mpr ?_
  exact (hsnd q).comp (isWeakEquivalence_of_isIso _)

/-- **Pinned horizontal edges move with their first vertex** along the maps of grids which fix
the strict grid. -/
theorem isHomotopyPullback_pinnedSource {q q' : (Fin 2 → SimplexCategory)ᵒᵖ} (u : q ⟶ q')
    [IsIso (colLevels.map u.unop)] :
    IsHomotopyPullback ((pinnedValue Z (levelEval m ⦋1⦌ ⦋0⦌)).map u)
      ((pinnedVertex Z m 0).app q) ((pinnedVertex Z m 0).app q')
      ((gridValue Z decalageFunctor (levelEval m ⦋0⦌ ⦋0⦌)).map u) := by
  let R := fun a ↦ gridValue Z rowsConstant (levelEval m a ⦋0⦌)
  let τ : levelEval m ⦋1⦌ ⦋0⦌ ⟶ levelEval m ⦋0⦌ ⦋0⦌ :=
    levelEvalMap m (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋0⦌)
  let R' := fun a ↦ hoPullbackFunctor (𝟙 (R a)) (strictValue Z (levelEval m a ⦋0⦌))
  have e1 : ∀ a, projValue Z (levelEval m a ⦋0⦌) ≫ 𝟙 (R a) =
      projValue Z (levelEval m a ⦋0⦌) ≫ 𝟙 (R a) := fun _ ↦ rfl
  have e2 : ∀ a, strictValue Z (levelEval m a ⦋0⦌) ≫ 𝟙 (R a) =
      𝟙 _ ≫ strictValue Z (levelEval m a ⦋0⦌) :=
    fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm
  let ψ : ∀ a, pinnedValue Z (levelEval m a ⦋0⦌) ⟶ R' a := fun a ↦
    hoPullbackFunctor.map (projValue Z (levelEval m a ⦋0⦌)) (𝟙 _) (𝟙 _) (e1 a) (e2 a)
  have e3 : 𝟙 (R ⦋1⦌) ≫ gridValueMap Z rowsConstant τ = gridValueMap Z rowsConstant τ ≫ 𝟙 (R ⦋0⦌) :=
    (Category.id_comp _).trans (Category.comp_id _).symm
  let δ : R' ⦋1⦌ ⟶ R' ⦋0⦌ := hoPullbackFunctor.map (gridValueMap Z rowsConstant τ)
    (Functor.whiskerLeft colLevels.op (gridValueMap Z rowsConstant τ))
    (gridValueMap Z rowsConstant τ) e3 (strictValue_naturality Z τ)
  let γ := pinnedMap Z τ
  have kP : ∀ a k, SSet.KanComplex ((pinnedValue Z (levelEval m a ⦋0⦌)).obj k) :=
    fun a k ↦ kanComplex_pinnedValue hZ hZ' (kanComplex_levelEval a _) k
  have kR : ∀ a k, SSet.KanComplex ((R a).obj k) :=
    fun a k ↦ kanComplex_levelEval a _ _ (isTarget_rowsConstant hZ hZ' k)
  have kS : ∀ a k, SSet.KanComplex ((colLevels.op ⋙ R a).obj k) := fun a k ↦ kR a _
  have kD : ∀ a k, SSet.KanComplex
      ((gridValue Z decalageFunctor (levelEval m a ⦋0⦌)).obj k) :=
    fun a k ↦ kanComplex_levelEval a _ _ (isTarget_gridDecalage hZ hZ' k)
  have kR' : ∀ a k, SSet.KanComplex ((R' a).obj k) := fun a k ↦
    have := kR a k; have := kS a k
    kanComplex_hoPullback _ _
  have key : ∀ k, IsHomotopyPullback (γ.app k) ((ψ ⦋1⦌).app k) ((ψ ⦋0⦌).app k) (δ.app k) := by
    intro k
    have hX := isHomotopyPullback_gridSource hZ hZ' (m := m) k
    have hY := (isHomotopyPullback_flip_iff _ _ _ _).1 (isHomotopyPullback_id_left
      ((gridValueMap Z rowsConstant τ).app (colLevels.op.obj k)))
    have hV := (isHomotopyPullback_flip_iff _ _ _ _).1 (isHomotopyPullback_id_left
      ((gridValueMap Z rowsConstant τ).app k))
    have c1 := NatTrans.congr_app (projValue_naturality Z τ) k
    have c2 := NatTrans.congr_app (strictValue_naturality Z τ) k
    have d1 := fun a ↦ NatTrans.congr_app (e1 a) k
    have d2 := fun a ↦ NatTrans.congr_app (e2 a) k
    have d3 := NatTrans.congr_app e3 k
    have w : γ.app k ≫ (ψ ⦋0⦌).app k = (ψ ⦋1⦌).app k ≫ δ.app k :=
      Codiagonal.hoPullback_map_square c1 c2 (d1 _) (d2 _) (d1 _) (d2 _) d3 c2 hX.w hY.w hV.w
    exact .of_isWeakEquivalence_lift w (HigherCat.Bridge.isWeakEquivalence_lift_hoPullback_map
      c1 c2 (d1 _) (d2 _) (d1 _) (d2 _) d3 c2 hX.isWeakEquivalence_lift
      hY.isWeakEquivalence_lift hV.isWeakEquivalence_lift w)
  have n0 := γ.naturality u
  have n1 := (ψ ⦋1⦌).naturality u
  have n2 := (ψ ⦋0⦌).naturality u
  have n3 := δ.naturality u
  have w' : γ.app q ≫ (pinnedValue Z (levelEval m ⦋0⦌ ⦋0⦌)).map u ≫ (ψ ⦋0⦌).app q' =
      ((pinnedValue Z (levelEval m ⦋1⦌ ⦋0⦌)).map u ≫ (ψ ⦋1⦌).app q') ≫ δ.app q' := by
    rw [← reassoc_of% n0, Category.assoc, (key q').w]
  have h1 := (isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_id _)
    (isWeakEquivalence_id _) (isWeakEquivalence_pinnedRows_map hZ hZ' (kanComplex_levelEval _ _) u)
    (isWeakEquivalence_pinnedRows_map hZ hZ' (kanComplex_levelEval _ _) u)
    ((Category.comp_id (γ.app q)).trans (Category.id_comp _).symm)
    (n1.symm.trans (Category.id_comp _).symm) (n2.symm.trans (Category.id_comp _).symm)
    n3.symm (key q).w w').1 (key q)
  have h2 := ((key q').paste_iff n0.symm).1 h1
  refine (isHomotopyPullback_flip_iff _ _ _ _).1 ?_
  refine (isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_id _)
    (isWeakEquivalence_pinnedFst hZ hZ' ⦋0⦌ q) (isWeakEquivalence_id _)
    (isWeakEquivalence_pinnedFst hZ hZ' ⦋0⦌ q') ?_ ?_ ?_ ?_ h2.w ?_).1 h2
  · exact (pinnedMap_fst Z τ q).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (hoPullbackFunctor.fst _ _).naturality u
  · exact (pinnedMap_fst Z τ q').trans (Category.id_comp _).symm
  · exact ((pinnedVertex Z m 0).naturality u).symm

end FusionFieldTheory.CosliceTwo
