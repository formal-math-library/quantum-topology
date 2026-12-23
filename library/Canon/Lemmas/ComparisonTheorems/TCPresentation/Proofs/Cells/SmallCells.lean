import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Cells.Exhaustion
import Canon.PrTensor.Presentation.Proofs.Model4.Small.Classes

/-!
# Exhausted spaces are homotopically small

A complete fold Segal space exhausted by the images of cells of a space of a smaller universe has
small classes of cells in every dimension.

## Main results

* `ComparisonTheorems.TCPresentation.Cells.IsExhaustive.hasSmallClasses`
-/

universe w v u

open CategoryTheory MonoidalCategory Opposite Canon Canon.MultiSimplicialSpace HigherCat
  HigherCat.Bridge
open BraidedDualizability.BrTensModel.Small

namespace ComparisonTheorems.TCPresentation

/-- The path components of a homotopically small Kan complex form a small set. -/
theorem small_π₀ {K : SSet.{v}} [SSet.KanComplex K] (h : IsHoSmall.{w} K) :
    _root_.Small.{w} (SSet.π₀ K) := by
  obtain ⟨E, hE, -, -, hι⟩ := exists_smallModel h (fun _ ↦ ∅) fun _ ↦
    inferInstanceAs (_root_.Small.{w} (∅ : Set _))
  have : _root_.Small.{w} ((E : SSet.{v}).obj (op (.mk 0))) := hE _
  have : _root_.Small.{w} (SSet.π₀ E) := small_of_surjective SSet.π₀.mk_surjective
  exact small_of_surjective hι.bijective_mapπ₀.2

/-- A space with homotopically small Kan levels has small classes of cells. -/
theorem hasSmallClasses_of_isHoSmall : ∀ {n : ℕ} {X : NUpleSimplicialSpace.{v} n}
    (_ : ∀ K, SSet.KanComplex (X.obj K)) (_ : ∀ K, IsHoSmall.{w} (X.obj K)), HasSmallClasses.{w} X
  | 0, _, _, h => h _
  | n + 1, X, hK, h => by
    have := hK (op (zeroIndex (n + 1)))
    refine ⟨small_π₀ (h _), fun x y ↦ ⟨x, y, rfl, rfl,
      hasSmallClasses_of_isHoSmall (kanComplex_homSpace_obj hK x y) fun K ↦ ?_⟩⟩
    let A := (X.curry.obj (op (.mk 0))).obj K
    have : SSet.KanComplex A := hK _
    have : SSet.KanComplex ((X.curry.obj (op (.mk 1))).obj K) := hK _
    have : SSet.KanComplex (A ⊗ A) := kanComplex_tensor A A
    have : SSet.KanComplex (SSet.stdSimplex.{v}.obj (.mk 0)) := kanComplex_stdSimplex_zero
    have hA : IsHoSmall.{w} (A ⊗ A) := IsHoSmall.tensor (h _) (h _)
    have hp : IsHoSmall.{w} (SSet.stdSimplex.{v}.obj (.mk 0)) := isHoSmall_of_small fun m ↦
      have : Subsingleton ((SSet.stdSimplex.{v}.obj (.mk 0)).obj (op (.mk m))) :=
        ⟨fun _ _ ↦ SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)⟩
      small_subsingleton _
    exact IsHoSmall.hoPullback (Z := A ⊗ A) (h _) hp hA _ _

/-- A complete fold Segal space exhausted by the images of cells of a small space has small classes
of cells. -/
theorem Cells.IsExhaustive.hasSmallClasses : ∀ {n : ℕ} {I : CellLabels.{u} n}
    {Y : MultiSimplicialSpace.{w} n} {X : MultiSimplicialSpace.{v} n} {T : UTrans Y X}
    (_ : IsInjectivelyFibrant X) (_ : IsCompleteNFoldSegal X) {c : Cells I Y}
    (_ : (c.map T).IsExhaustive), HasSmallClasses.{w} X
  | _, .last _, Y, X, T, hX, _, c, hc => by
    have := hX.kanComplex_obj (op (zeroIndex 0))
    have : _root_.Small.{w} (SSet.π₀ (X.obj (op (zeroIndex 0)))) :=
      small_of_surjective (f := fun y : Y.Object ↦ SSet.π₀.mk (onObject T y)) fun z ↦ by
        obtain ⟨i, hi⟩ := hc.1.2 z
        exact ⟨c i, hi⟩
    refine isHoSmall_of_isHomotopyDiscrete ⟨_, _, isWeakEquivalence_toComponents_of_components
      fun z ↦ ?_⟩
    obtain ⟨i, rfl⟩ := hc.1.2 z
    exact hc.2 i
  | _, .cons O H, Y, X, T, hX, hX', c, hc => by
    refine hasSmallClasses_of_family (ι := { y : Y.Object // ∃ i, c.1 i = y })
      (fun y ↦ onObject T y.1) (fun x ↦ ?_) ?_
    · obtain ⟨i, hi⟩ := hc.1 (SSet.π₀.mk x)
      exact ⟨⟨_, i, rfl⟩, hi⟩
    · rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩
      let x := onObject T (c.1 i)
      let y := onObject T (c.1 j)
      have kX : ∀ K, SSet.KanComplex (X.obj K) := hX.kanComplex_obj
      have hY := isInjectivelyFibrant_hom x y hX
      have kH := kanComplex_homSpace_obj kX x y
      have hw := isWeakEquivalence_homTo hX x y
      have hY' := (isCompleteNFoldSegal_iff_of_levelwise (homTo X x y) hY.kanComplex_obj kH hw).2
        (isCompleteNFoldSegal_homSpace hX' x y)
      refine hasSmallClasses_of_isHoSmall kH fun K ↦ ?_
      have := hY.kanComplex_obj K
      have := kH K
      exact (isHoSmall_congr (hw K)).1
        (isHoSmall_level hY' (hasSmallClasses hY hY' (hc.2 i j)) K)

end ComparisonTheorems.TCPresentation
