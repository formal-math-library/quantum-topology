/-
A 2-morphism with a right adjoint in the cells of all 2-morphisms has one in a space of arrows.
-/
import Canon.CobordismGeneral.DualPart.Proofs.CellsLevels
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Cells
import Canon.FusionFieldTheory.Framed.Proofs.Converse.FibreReflect
import Canon.Lemmas.HigherCat.SegalSpaceInvariance
import Canon.Lemmas.HigherCat.VertexPower
import Canon.TensorCat.TC.Presentation

/-!
# Adjoints in a space of arrows from adjoints among all arrows

Let `X` be a complete (n+3)-fold Segal space with objects `x` and `y`. The space of all arrows of
`X` is levelwise equivalent to the homotopy fibre product of the end point map and the space of
pairs of objects, which lies over the constant space of those pairs with fibre the space of arrows
from `x` to `y`. So, when the loops of the loops of the pairs of objects at `(x, y)` are connected,
a 1-morphism of the space of arrows from `x` to `y` with a right adjoint among all 2-morphisms of
`X` has one in that space of arrows.

* `FusionFieldTheory.Converse.exists_isAdjointPair_homSpace`: the reflection.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  HomotopicalAlgebra SSet.modelCategoryQuillen HigherCat HigherCat.NUpleSimplicialSpace

namespace FusionFieldTheory.Converse

section Pairs

variable {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1))

/-- The degenerate images of the objects in the levels with first index `0`. -/
def objectsDegen : NUpleSimplicialSpace.const n X.core ⟶ X.curry _⦋0⦌ where
  app k := X.map (toZero ((consFunctor n).obj (⦋0⦌, k.unop))).op
  naturality k k' φ := by
    have h : toZero ((consFunctor n).obj (⦋0⦌, k'.unop)) =
        (consFunctor n).map ((𝟙 ⦋0⦌, φ.unop) :
          ((⦋0⦌, k'.unop) : SimplexCategory × (Fin n → SimplexCategory)) ⟶ (⦋0⦌, k.unop)) ≫
        toZero ((consFunctor n).obj (⦋0⦌, k.unop)) := hom_zeroIndex_ext _ _
    refine (Category.id_comp _).trans ?_
    rw [h, op_comp, X.map_comp]
    rfl

/-- The degenerate images of the pairs of objects. -/
noncomputable def pairsDegen :
    NUpleSimplicialSpace.const n (X.core ⊗ X.core) ⟶ X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌ where
  app k := (objectsDegen X).app k ⊗ₘ (objectsDegen X).app k
  naturality k k' φ := by
    have h := (objectsDegen X).naturality φ
    refine (Category.id_comp _).trans ?_
    refine (congrArg (fun t => t ⊗ₘ t) ((Category.id_comp _).symm.trans h)).trans ?_
    exact MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _ |>.symm

/-- The ends of arrows. -/
noncomputable def endsMap : X.curry _⦋1⦌ ⟶ X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌ :=
  lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)

/-- The arrows with paths from their ends to a varying pair of objects. -/
noncomputable def pairedArrows : NUpleSimplicialSpace.{u} n :=
  hoPullbackFunctor (endsMap X) (pairsDegen X)

/-- Forgetting the pair of objects. -/
noncomputable def pairedArrowsFst : pairedArrows X ⟶ X.curry _⦋1⦌ where
  app _ := hoPullback.fst _ _
  naturality _ _ _ := by
    dsimp only [pairedArrows, hoPullbackFunctor]
    exact hoPullback.map_fst _ _ _ _ _

/-- The pair of objects of a paired arrow. -/
noncomputable def pairedArrowsSnd :
    pairedArrows X ⟶ NUpleSimplicialSpace.const n (X.core ⊗ X.core) where
  app _ := hoPullback.snd _ _
  naturality _ _ _ := by
    dsimp only [pairedArrows, hoPullbackFunctor]
    exact hoPullback.map_snd _ _ _ _ _

/-- The arrows from `x` to `y` among the paired arrows. -/
noncomputable def homSpaceToPaired (x y : X.Obj) : X.homSpace x y ⟶ pairedArrows X :=
  hoPullbackFunctor.map (𝟙 _)
    ((Functor.const _).map (SSet.const ((x, y) : (X.core ⊗ X.core) _⦋0⦌) : Δ[0] ⟶ _)) (𝟙 _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    (by
      refine (Category.comp_id _).trans (NatTrans.ext (funext fun k => ?_))
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
        exact (SSet.const_comp _ _).symm)

/-- The arrows from `x` to `y`, as paired arrows, have the same underlying arrows. -/
theorem homSpaceToPaired_fst (x y : X.Obj) :
    homSpaceToPaired X x y ≫ pairedArrowsFst X =
      TensorCat.TCPresentation.homSpaceArrow X x y := by
  refine NatTrans.ext (funext fun k => ?_)
  dsimp [homSpaceToPaired, pairedArrowsFst, hoPullbackFunctor.map,
    TensorCat.TCPresentation.homSpaceArrow, pairedArrows, hoPullbackFunctor, homSpace]
  exact (hoPullback.map_fst _ _ _ _ _).trans (Category.comp_id _)

/-- The cells of paired arrows over the constant space of pairs. -/
noncomputable def pairedCellsBase : (pairedArrows X).cells 1 ⟶
    (Functor.const SimplexCategoryᵒᵖ).obj
      ((Functor.const SimplexCategoryᵒᵖ).obj (X.core ⊗ X.core)) where
  app a :=
    { app := fun m => (pairedArrowsSnd X).app (op ((cellIndexFunctor 1 n).obj (a.unop, m.unop)))
      naturality := fun _ _ _ => (pairedArrowsSnd X).naturality _ }
  naturality a a' θ := by
    refine NatTrans.ext (funext fun m => ?_)
    exact (pairedArrowsSnd X).naturality _

variable {X}

/-- Globularity makes the degenerate images of pairs weak equivalences. -/
theorem isWeakEquivalence_pairsDegen (hX : IsNFoldSegal X) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((pairsDegen X).app k) := by
  have hk : ∀ M, SSet.KanComplex (X.obj (op M)) := fun M => hX.1.kanComplex_obj 0 M
  have : SSet.KanComplex X.core := hk _
  have : SSet.KanComplex ((X.curry _⦋0⦌).obj k) := hk _
  have h : IsWeakEquivalence ((objectsDegen X).app k) :=
    CobordismGeneral.DualPart.isWeakEquivalence_map_of_globular (hX.2 0) _
      (fun m hm => absurd hm (Fin.not_lt_zero m)) rfl rfl
  exact isWeakEquivalence_tensorHom_of_kanComplex h h

/-- The paired arrows have Kan levels. -/
theorem kanComplex_pairedArrows (hX : IsNFoldSegal X) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((pairedArrows X).obj k) := by
  have hk : ∀ M, SSet.KanComplex (X.obj (op M)) := fun M => hX.1.kanComplex_obj 0 M
  have : SSet.KanComplex X.core := hk _
  have : SSet.KanComplex ((X.curry _⦋0⦌).obj k) := hk _
  have : SSet.KanComplex ((X.curry _⦋1⦌).obj k) := hk _
  have : SSet.KanComplex (((NUpleSimplicialSpace.const n (X.core ⊗ X.core))).obj k) :=
    kanComplex_tensor X.core X.core
  have : SSet.KanComplex ((X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).obj k) :=
    kanComplex_tensor ((X.curry _⦋0⦌).obj k) ((X.curry _⦋0⦌).obj k)
  exact kanComplex_hoPullback ((endsMap X).app k) ((pairsDegen X).app k)

/-- Forgetting the pair of objects is a weak equivalence. -/
theorem isWeakEquivalence_pairedArrowsFst (hX : IsNFoldSegal X)
    (k : (Fin n → SimplexCategory)ᵒᵖ) : IsWeakEquivalence ((pairedArrowsFst X).app k) := by
  have hk : ∀ M, SSet.KanComplex (X.obj (op M)) := fun M => hX.1.kanComplex_obj 0 M
  have : SSet.KanComplex X.core := hk _
  have : SSet.KanComplex ((X.curry _⦋0⦌).obj k) := hk _
  have : SSet.KanComplex ((X.curry _⦋1⦌).obj k) := hk _
  have := kanComplex_tensor X.core X.core
  have : SSet.KanComplex (((NUpleSimplicialSpace.const n (X.core ⊗ X.core))).obj k) :=
    kanComplex_tensor X.core X.core
  have : SSet.KanComplex ((X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).obj k) :=
    kanComplex_tensor ((X.curry _⦋0⦌).obj k) ((X.curry _⦋0⦌).obj k)
  exact isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence ((endsMap X).app k)
    (isWeakEquivalence_pairsDegen hX k)

end Pairs

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 3)}

/-- A 1-morphism of the space of arrows from `x` to `y` with a right adjoint among all
2-morphisms of `X` has one in that space of arrows, when the loops of the loops of the pairs of
objects at `(x, y)` are connected. -/
theorem exists_isAdjointPair_homSpace (hX : IsCompleteNFoldSegal X) {x y : X.Obj}
    (hK : Subsingleton (SSet.π₀ (hoPullback
      (SSet.const (mapSpace.idPoint ((Functor.const SimplexCategoryᵒᵖ).obj (X.core ⊗ X.core))
        ((x, y) : (X.core ⊗ X.core) _⦋0⦌)) : Δ[0] ⟶ _)
      (SSet.const (mapSpace.idPoint ((Functor.const SimplexCategoryᵒᵖ).obj (X.core ⊗ X.core))
        ((x, y) : (X.core ⊗ X.core) _⦋0⦌)) : Δ[0] ⟶ _))))
    {g : ((((X.homSpace x y).cells 1) _⦋1⦌) _⦋0⦌) _⦋0⦌}
    (h : ∃ r, AdmitsAdjoints.IsAdjointPair ((X.curry _⦋1⦌).cells 1)
      ((((Bridge.cellsMap 1 (TensorCat.TCPresentation.homSpaceArrow X x y)).app (op ⦋1⦌)).app
        (op ⦋0⦌)).app (op ⦋0⦌) g) r) :
    ∃ r, AdmitsAdjoints.IsAdjointPair ((X.homSpace x y).cells 1) g r := by
  have hk : ∀ M, SSet.KanComplex (X.obj (op M)) := hX.2.1
  have : SSet.KanComplex X.core := hk _
  have := kanComplex_tensor X.core X.core
  let φ := Bridge.cellsMap 1 (pairedArrowsFst X)
  let ι := Bridge.cellsMap 1 (homSpaceToPaired X x y)
  have kY : ∀ a b, SSet.KanComplex ((((X.curry _⦋1⦌).cells 1).obj a).obj b) := fun _ _ => hk _
  have kZ : ∀ a b, SSet.KanComplex ((((pairedArrows X).cells 1).obj a).obj b) :=
    fun _ _ => kanComplex_pairedArrows hX.1 _
  have wφ : ∀ a b, IsWeakEquivalence ((φ.app a).app b) :=
    fun _ _ => isWeakEquivalence_pairedArrowsFst hX.1 _
  have hrow : ∀ a, IsCompleteSegalSpace (((X.curry _⦋1⦌).cells 1).obj a) := fun a =>
    CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row (by omega)
      ((hX.2.2 (⟨2, by omega⟩ : Fin (n + 3))).curry_obj (i := ⟨1, by omega⟩) ⦋1⦌) a
  have hZ : ∀ a, IsSegalSpace (((pairedArrows X).cells 1).obj a) := fun a =>
    (isSegalSpace_iff_of_isWeakEquivalence (φ.app a) (fun _ => wφ a _) (fun _ => kZ a _)
      (fun _ => kY a _)).2 (hrow a).1
  have hY : ∀ a, IsSegalSpace (((X.homSpace x y).cells 1).obj a) := fun a =>
    (CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row (by omega)
      ((isCompleteNFoldSegal_homSpace hX x y).2.2 ⟨1, by omega⟩) a).1
  have hπ : ∀ a m, Fibration (((pairedCellsBase X).app a).app m) := fun a m => by
    have : SSet.KanComplex ((X.curry _⦋1⦌).obj
        (op ((cellIndexFunctor 1 (n + 2)).obj (a.unop, m.unop)))) := hk _
    have : SSet.KanComplex ((X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).obj
        (op ((cellIndexFunctor 1 (n + 2)).obj (a.unop, m.unop)))) := by
      have : SSet.KanComplex ((X.curry _⦋0⦌).obj
        (op ((cellIndexFunctor 1 (n + 2)).obj (a.unop, m.unop)))) := hk _
      exact kanComplex_tensor ((X.curry _⦋0⦌).obj _) ((X.curry _⦋0⦌).obj _)
    exact fibration_hoPullback_snd
      ((endsMap X).app (op ((cellIndexFunctor 1 (n + 2)).obj (a.unop, m.unop))))
      ((pairsDegen X).app (op ((cellIndexFunctor 1 (n + 2)).obj (a.unop, m.unop))))
  have hp : ∀ a m, IsPullback ((ι.app a).app m) (SSet.stdSimplex.isTerminalObj₀.from _)
      (((pairedCellsBase X).app a).app m) (SSet.const ((x, y) : (X.core ⊗ X.core) _⦋0⦌)) :=
    fun a m => by
    let k : (Fin (n + 2) → SimplexCategory)ᵒᵖ :=
      op ((cellIndexFunctor 1 (n + 2)).obj (a.unop, m.unop))
    have h' := isPullback_hoPullback_map_snd_of_eq
      (SSet.const ((x, y) : (X.core ⊗ X.core) _⦋0⦌) : Δ[0] ⟶ _)
      ((endsMap X).app k) ((pairsDegen X).app k)
      (g' := (lift (X.objPoint x) (X.objPoint y)).app k)
      (by
        rw [Category.comp_id]
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
          exact (SSet.const_comp _ _).symm)
    rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (hoPullback.snd _ _)
      (SSet.stdSimplex.isTerminalObj₀.from _)] at h'
    convert h' using 1 <;> rfl
  obtain ⟨r, ω, hω, ⟨e, he, hs, ht⟩, -⟩ := h
  obtain ⟨c, hc⟩ := (wφ (op ⦋4⦌) (op ⦋0⦌)).bijective_mapπ₀.2 (SSet.π₀.mk ω)
  obtain ⟨ω₀, rfl⟩ := SSet.π₀.mk_surjective c
  have hω₀ : AdmitsAdjoints.IsAdjunctionCell ((pairedArrows X).cells 1) ω₀ :=
    AdmitsAdjoints.IsAdjunctionCell.of_map φ kZ kY wφ
      (Bridge.isAdjunctionCell_of_π₀_eq kY ((SSet.mapπ₀_mk _ _).symm.trans hc).symm hω)
  have hg : SSet.π₀.mk (((ι.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) g) =
      SSet.π₀.mk (edgeOf _ ω₀ 1 2) := by
    refine (wφ (op ⦋1⦌) (op ⦋0⦌)).bijective_mapπ₀.1 ?_
    rw [← Bridge.π₀_mk_edgeOf_map, SSet.mapπ₀_mk]
    have hφι : ((φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
        (((ι.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) g) = e.src := by
      rw [hs, ← homSpaceToPaired_fst X x y]
      rfl
    rw [hφι, CobordismLow.DimensionTwo.DualPart.π₀_eq_of_isIso_arrow (hrow _) e he, ht]
    have h12 := congrArg (SSet.mapπ₀ ((((X.curry _⦋1⦌).cells 1).map
      (SimplexCategory.mkOfLe (1 : Fin 5) (1 ⊔ 2) le_sup_left).op).app (op ⦋0⦌)))
      ((SSet.mapπ₀_mk _ _).symm.trans hc)
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h12
    exact h12.symm
  exact exists_isAdjointPair_of_fibre (ι := ι) (π := pairedCellsBase X) hπ hp hY hZ hK kZ
    ⟨ω₀, hω₀, by
      have : SSet.KanComplex ((((pairedArrows X).cells 1) _⦋1⦌) _⦋0⦌) := kZ _ _
      exact Bridge.exists_isIso_of_π₀_eq hg, HoArrow.id _, HoArrow.isIso_id _, rfl, rfl⟩

end FusionFieldTheory.Converse
