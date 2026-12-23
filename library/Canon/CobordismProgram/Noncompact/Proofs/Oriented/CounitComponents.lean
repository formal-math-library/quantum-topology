import Canon.CobordismProgram.Noncompact.Proofs.Oriented.ChainComparison

/-!
# Calabi–Yau objects as components of pairs

When the pairs over the round discs which are counits at all cuts are exactly those in chosen
components, and evaluation at the round discs is a weak equivalence onto these components,
evaluation of theories is a weak equivalence onto the Calabi–Yau objects.

## Main results

* `CobordismProgram.Oriented.exists_equivalence_calabiYauSpace`
* `CobordismProgram.Oriented.isWeakEquivalence_toUnit_zero`: the values at the unit.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat HigherBord Bundle
open CobordismLow.Local (Index)
open scoped SSet.modelCategoryQuillen
open CobordismProgram.Noncompact (LiftsTo liftsTo_comp_iff)
open Canon (componentsSubcomplex componentsLift)

noncomputable section

namespace CobordismProgram.Oriented

/-- The values at the unit of a symmetric monoidal target are contractible. -/
theorem isWeakEquivalence_toUnit_zero {n : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (hC : IsSymmetricMonoidal C) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence (SemiCartesianMonoidalCategory.toUnit
      ((Functor.uncurry.obj C).obj (((0 : ℕ), k) : SegalGamma × _))) := by
  let Y : Fin 0 → SSet.{0} := fun β ↦ β.elim0
  have hT : IsIso (SemiCartesianMonoidalCategory.toUnit
      (∏ᶜ fun β : Fin 0 ↦ (C.obj (1 : ℕ)).obj k : SSet.{0})) :=
    ⟨Pi.lift fun β ↦ β.elim0, limit.hom_ext fun j ↦ j.as.elim0,
      SemiCartesianMonoidalCategory.toUnit_unique _ _⟩
  have := (hC.2 0 k).comp (isWeakEquivalence_of_isIso (SemiCartesianMonoidalCategory.toUnit
    (∏ᶜ fun β : Fin 0 ↦ (C.obj (1 : ℕ)).obj k : SSet.{0})))
  rwa [SemiCartesianMonoidalCategory.toUnit_unique (_ ≫ _)
    (SemiCartesianMonoidalCategory.toUnit _)] at this

variable {X : Type} [TopologicalSpace X] (E : X → Type) [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}

/-- **Evaluation is a weak equivalence onto the Calabi–Yau objects** when these are chosen
components of the pairs over the round discs and evaluation at the discs is one onto them. -/
theorem exists_equivalence_calabiYauSpace
    (hC : IsSymmetricMonoidalComplete C) (hG : ∀ e, SSet.KanComplex ((Functor.uncurry.obj C).obj e))
    {S : Set (SSet.π₀ (discLifts (roundDiscFaces E) (Functor.uncurry.obj C)))}
    (hS : LiftsTo S (evalFamily (roundDiscFaces E) (Functor.uncurry.obj C)))
    (hcounit : ∀ y : (discLifts (roundDiscFaces E) (Functor.uncurry.obj C)) _⦋0⦌,
      (∀ k T, IsCircleCut E k T →
        IsCounitCut (F := Functor.uncurry.obj (ncPart E)) (roundDiscFaces E) C y k T) ↔
          SSet.π₀.mk y ∈ S) :
    ∃ φ : (symmMonoidalFun (ncPart E) C).core ⟶ (calabiYauSpace E C hC : SSet.{0}),
      φ ≫ (calabiYauSpace E C hC).ι = evalDiscs E C hC ∧ HigherCat.IsWeakEquivalence φ := by
  have := isIso_roundLifts E C hC
  have := isIso_precomp_oneCell (ncPart E) (Functor.uncurry.obj C)
  have := kanComplex_discLifts (d := roundDiscFaces E) hG
  have : SSet.KanComplex (circleLifts E C hC) :=
    HomotopicalAlgebra.isFibrant_of_fibration (inv (roundLifts E C hC))
  let H := SSet.mapπ₀ (roundLifts E C hC) '' S
  have hiso : Canon.IsWeakEquivalence (roundLifts E C hC) := Canon.IsWeakEquivalence.of_isIso _
  have key : LiftsTo H (evalDiscs E C hC) := by
    rw [evalDiscs_eq]
    exact (liftsTo_comp_iff (Canon.IsWeakEquivalence.of_isIso
      (coherentNat.precomp (oneCell (ncPart E)) (Functor.uncurry.obj C))) _).2 (hS.postcomp hiso)
  have hmem : ∀ x : (circleLifts E C hC) _⦋0⦌,
      IsCounitLift E C hC x ↔ SSet.π₀.mk x ∈ H := fun x ↦ by
    obtain ⟨y, rfl⟩ : ∃ y, (roundLifts E C hC).app _ y = x := ⟨(inv (roundLifts E C hC)).app _ x, by
      rw [← NatTrans.comp_app_apply, IsIso.inv_hom_id]; rfl⟩
    rw [isCounitLift_roundLifts_iff C E hC, hcounit, ← SSet.mapπ₀_mk (roundLifts E C hC),
      hiso.bijective_mapπ₀.1.mem_set_image]
  have e : calabiYauSpace E C hC = componentsSubcomplex (circleLifts E C hC) H := by
    ext Δ s
    constructor
    · intro h i
      exact (hmem _).1 (h (SimplexCategory.const ⦋0⦌ Δ.unop i))
    · intro h v
      obtain ⟨i, rfl⟩ : ∃ i, v = SimplexCategory.const ⦋0⦌ Δ.unop i :=
        ⟨v.toOrderHom 0, SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j ↦ by
          rw [Subsingleton.elim (α := Fin 1) j 0]; rfl))⟩
      exact (hmem _).2 (h i)
  obtain ⟨hin, hw⟩ := key
  rw [e]
  exact ⟨componentsLift H (evalDiscs E C hC) hin, Canon.componentsLift_ι _ _ _,
    (HigherCat.Bridge.isWeakEquivalence_iff _).1 hw⟩

end CobordismProgram.Oriented

end
