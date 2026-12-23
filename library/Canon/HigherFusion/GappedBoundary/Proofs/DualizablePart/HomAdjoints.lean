import Canon.FusionFieldTheory.Framed.Proofs.Converse.HomReflect
import Canon.HigherFusion.GappedBoundary.Proofs.DualizablePart.FibreAdjunction

/-!
# Adjoints in a space of arrows from adjoints among all arrows

In a complete Segal space of dimension three or more a 1-morphism of the space of arrows between
two objects has adjoints there as soon as it has them among the arrows with free ends. The space
of arrows is the fibre of the paired arrows over the pairs of objects, and adjunctions of the
total space are moved into the fibre and found to be adjunctions there.

## Main results

* `HigherFusion.DualizablePart.exists_isAdjunctionCell_fibre`
* `HigherFusion.DualizablePart.hasAdjointCells_homSpace`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  HomotopicalAlgebra SSet.modelCategoryQuillen HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace FusionFieldTheory.Converse

namespace HigherFusion.DualizablePart

section Fibre

variable {Y Z : SimplicialObject (SimplicialObject SSet.{u})} {ι : Y ⟶ Z} {K : SSet.{u}}
  [SSet.KanComplex K] {e : K _⦋0⦌}
  {π : Z ⟶ (Functor.const SimplexCategoryᵒᵖ).obj ((Functor.const SimplexCategoryᵒᵖ).obj K)}
  (hπ : ∀ a m, Fibration ((π.app a).app m))
  (hp : ∀ a m, IsPullback ((ι.app a).app m) (SSet.stdSimplex.isTerminalObj₀.from _)
    ((π.app a).app m) (SSet.const e))
  (hY : ∀ a, IsSegalSpace (Y.obj a)) (hYc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))
  (hZ : ∀ a, IsSegalSpace (Z.obj a)) (hZc : ∀ b, IsSegalSpace (Z ⋙ (evaluation _ _).obj b))

include hπ hp hY hYc hZ hZc in
/-- An adjunction of the total space with a given side over a 1-morphism of the fibre gives one of
the fibre with that side. -/
theorem exists_isAdjunctionCell_fibre (hc : IsCompleteSegalSpace (Z _⦋2⦌)) {a b : Fin 5}
    (f : levelPoint Y 1) {z : levelPoint Z 4} (hz : AdmitsAdjoints.IsAdjunctionCell Z z)
    (h : SSet.π₀.mk (edgeOf Z z a b) = SSet.π₀.mk (mapPoint ι f)) :
    ∃ ω, AdmitsAdjoints.IsAdjunctionCell Y ω ∧
      SSet.π₀.mk (edgeOf Y ω a b) = SSet.π₀.mk f := by
  have kZ : ∀ m n, SSet.KanComplex ((Z.obj m).obj n) := fun m n => (hZ m).kanComplex_obj n
  have := hπ (op ⦋4⦌) (op ⦋0⦌)
  have := hπ (op ⦋1⦌) (op ⦋0⦌)
  let θ := SimplexCategory.mkOfLe a (a ⊔ b) le_sup_left
  obtain ⟨ω, hω, hf⟩ := exists_fibre_over (hp (op ⦋4⦌) (op ⦋0⦌)) (hp (op ⦋1⦌) (op ⦋0⦌))
    ((Z.map θ.op).app (op ⦋0⦌))
    ((congrArg (fun t => t.app (op ⦋0⦌)) (π.naturality θ.op)).trans (Category.comp_id _))
    ((Y.map θ.op).app (op ⦋0⦌)) (congrArg (fun t => t.app (op ⦋0⦌)) (ι.naturality θ.op)) z f h
  exact ⟨ω, isAdjunctionCell_of_fibre hπ hp hY hYc hZ hZc hc
    (isAdjunctionCell_of_π₀_eq kZ hω.symm hz), hf⟩

end Fibre

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 3)}

/-- **Spaces of arrows reflect adjoints.** A 1-morphism of the space of arrows from `x` to `y`
with adjoints among all 2-morphisms has adjoints in that space of arrows. -/
theorem hasAdjointCells_homSpace (hX : IsCompleteNFoldSegal X) {x y : X.Obj}
    {g : levelPoint ((X.homSpace x y).cells 1) 1}
    (h : HasAdjointCells ((X.curry _⦋1⦌).cells 1)
      (mapPoint (Bridge.cellsMap 1 (TensorCat.TCPresentation.homSpaceArrow X x y)) g)) :
    HasAdjointCells ((X.homSpace x y).cells 1) g := by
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
  have hZ : ∀ a, IsCompleteSegalSpace (((pairedArrows X).cells 1).obj a) := fun a =>
    (isCompleteSegalSpace_iff_of_isWeakEquivalence (φ.app a) (fun _ => wφ a _) (fun _ => kZ a _)
      (fun _ => kY a _)).2 (hrow a)
  have hc₁ : IsNUpleSegal (X.curry _⦋1⦌) := (hX.1.curry_obj ⦋1⦌).1
  have hZc : ∀ b, IsSegalSpace ((pairedArrows X).cells 1 ⋙ (evaluation _ _).obj b) := fun b => by
    have hb : IsSegalSpace ((X.curry _⦋1⦌).cells 1 ⋙ (evaluation _ _).obj b) :=
      hc₁.isSegalSpace_cells_column one_pos (by omega) b
    let ψ : (pairedArrows X).cells 1 ⋙ (evaluation _ _).obj b ⟶
        (X.curry _⦋1⦌).cells 1 ⋙ (evaluation _ _).obj b :=
      Functor.whiskerRight φ ((evaluation _ _).obj b)
    exact (isSegalSpace_iff_of_isWeakEquivalence ψ (fun m => wφ (op ⦋m⦌) b)
      (fun m => kZ (op ⦋m⦌) b) (fun m => kY (op ⦋m⦌) b)).2 hb
  have hH := isCompleteNFoldSegal_homSpace hX x y
  have hY : ∀ a, IsSegalSpace (((X.homSpace x y).cells 1).obj a) := fun a =>
    (CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row (by omega)
      (hH.2.2 ⟨1, by omega⟩) a).1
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
  have hg : HasAdjointCells ((pairedArrows X).cells 1) (mapPoint ι g) := by
    have eg : mapPoint (Bridge.cellsMap 1 (TensorCat.TCPresentation.homSpaceArrow X x y)) g =
        mapPoint φ (mapPoint ι g) := by
      rw [← homSpaceToPaired_fst X x y]
      rfl
    exact HasAdjointCells.of_map φ kZ kY wφ ((congrArg (HasAdjointCells _) eg).mp h)
  constructor
  · obtain ⟨z, hz, e⟩ := hg.1
    exact exists_isAdjunctionCell_fibre hπ hp hY
      (hH.1.1.isSegalSpace_cells_column one_pos (by omega)) (fun a => (hZ a).1) hZc (hZ _) g hz e
  · obtain ⟨z, hz, e⟩ := hg.2
    exact exists_isAdjunctionCell_fibre hπ hp hY
      (hH.1.1.isSegalSpace_cells_column one_pos (by omega)) (fun a => (hZ a).1) hZc (hZ _) g hz e

end HigherFusion.DualizablePart
