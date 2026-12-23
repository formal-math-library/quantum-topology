import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.Bridge.Proofs.HigherCat.Tower.Shift

/-!
# The diagonal of a double tower

The diagonal is initial among the indices of a double tower: it has the maximum as an adjoint, so
restricting the homotopy limit of a double tower to its diagonal is a homotopy equivalence.

## Main results

* `HigherCat.Bridge.isWeakEquivalence_diagonalRestrict`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite

namespace HigherCat.Bridge

/-- The homotopy limit of a double tower. -/
abbrev doubleHolim (W : ℕᵒᵖ × ℕᵒᵖ ⥤ SSet.{u}) : SSet.{u} :=
  coherentNat (𝟙_ (ℕᵒᵖ × ℕᵒᵖ ⥤ SSet.{u})) W

/-- The diagonal of the indices. -/
abbrev diagonalIndex : ℕᵒᵖ ⥤ ℕᵒᵖ × ℕᵒᵖ :=
  Functor.prod' (𝟭 ℕᵒᵖ) (𝟭 ℕᵒᵖ)

/-- The larger of the two indices. -/
def maxIndex : ℕᵒᵖ × ℕᵒᵖ ⥤ ℕᵒᵖ where
  obj p := op (max p.1.unop p.2.unop)
  map f := (homOfLE (max_le_max (leOfHom f.1.unop) (leOfHom f.2.unop))).op

/-- The larger index maps to both. -/
def maxCounit : maxIndex ⋙ diagonalIndex ⟶ 𝟭 (ℕᵒᵖ × ℕᵒᵖ) where
  app p := ((homOfLE (le_max_left p.1.unop p.2.unop)).op,
    (homOfLE (le_max_right p.1.unop p.2.unop)).op)
  naturality _ _ _ := CategoryTheory.Prod.hom_ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- Restriction of the homotopy limit of a double tower to its diagonal. -/
def diagonalRestrict (W : ℕᵒᵖ × ℕᵒᵖ ⥤ SSet.{u}) :
    doubleHolim W ⟶ towerHolim (diagonalIndex ⋙ W) :=
  coherentNat.reindex diagonalIndex (𝟙_ (ℕᵒᵖ × ℕᵒᵖ ⥤ SSet.{u})) W

/-- Extension of a family on the diagonal along the larger index. -/
def diagonalExtend (W : ℕᵒᵖ × ℕᵒᵖ ⥤ SSet.{u}) :
    towerHolim (diagonalIndex ⋙ W) ⟶ doubleHolim W :=
  coherentNat.reindex maxIndex (𝟙_ (ℕᵒᵖ ⥤ SSet.{u})) (diagonalIndex ⋙ W) ≫
    coherentNat.postcomp _ (Functor.whiskerRight maxCounit W)

/-- The value of a family of maps out of the point at equal strings. -/
theorem coherentFamily_app_congr {G : ℕᵒᵖ ⥤ SSet.{u}} {K : SSet.{u}}
    (φ : CoherentFamily (𝟙_ (ℕᵒᵖ ⥤ SSet.{u})) G K) {n : ℕ} {σ σ' : ComposableArrows ℕᵒᵖ n}
    (e : σ' = σ) (f : σ'.right ⟶ σ.right) : φ n σ' ≫ G.map f = φ n σ := by
  subst e
  rw [Subsingleton.elim f (𝟙 _), G.map_id]
  exact Category.comp_id _

/-- Restriction to the diagonal is a weak equivalence of homotopy limits. -/
theorem isWeakEquivalence_diagonalRestrict (W : ℕᵒᵖ × ℕᵒᵖ ⥤ SSet.{u}) :
    IsWeakEquivalence (diagonalRestrict W) := by
  refine isWeakEquivalence_of_homotopyInverse _ (diagonalExtend W) ?_ (congrArg _ ?_)
  · refine Eq.trans ?_ ((homotopyClass_reindex maxCounit _ W).trans ?_)
    · rfl
    · refine congrArg HomotopyClass.mk ?_
      ext Δ φ
      exact Subtype.ext rfl
  · refine SSet.hom_ext fun Δ ↦ ConcreteCategory.hom_ext _ _ fun φ ↦ Subtype.ext ?_
    funext n σ
    refine Eq.trans ?_ (coherentFamily_app_congr φ.1 (σ' := σ ⋙ diagonalIndex ⋙ maxIndex)
      (CategoryTheory.Functor.hext (fun i ↦ congrArg op (max_self (σ.obj i).unop))
        fun i j f ↦ Subsingleton.helim (congrArg₂ (· ⟶ ·) (congrArg op (max_self _))
          (congrArg op (max_self _))) _ _)
      (homOfLE (le_max_left σ.right.unop σ.right.unop)).op)
    exact congrArg (fun t ↦ φ.1 n (σ ⋙ diagonalIndex ⋙ maxIndex) ≫ W.map t)
      (CategoryTheory.Prod.hom_ext rfl (Subsingleton.elim _ _))

end HigherCat.Bridge
