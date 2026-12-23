import Canon.HigherCat.Adjoints
import Canon.Lemmas.CobordismProgram.HalfDualizable.OrderedNerve
import Canon.Lemmas.HigherCat.AdjunctionUnit
import Canon.Lemmas.HigherCat.ZeroLineNerve

/-!
# Adjunctions in the double nerve of a category with ordered hom-sets

Without the isomorphisms of chains the nerve of a category with ordered hom-sets is a bisimplicial
set.  A pair of morphisms `l`, `r` with `𝟙 ≤ l ≫ r` and `r ≫ l ≤ 𝟙` is an adjoint pair in it.

## Main definitions and results

* `CobordismProgram.HalfDualizableTarget.doubleNerve D`: the double nerve, with discrete levels.
* `CobordismProgram.HalfDualizableTarget.isAdjointPair_doubleNerve`
-/

open CategoryTheory Simplicial Opposite HigherCat

namespace CobordismProgram.HalfDualizableTarget

/-- The double nerve: at `(a, b)` the discrete set of sequences of `a` composable chains of
length `b`. -/
def doubleNerve (D : OrderedCat) : SimplicialObject (SimplicialObject SSet.{0}) :=
  (chainDiagram.obj D ⋙ nerveFunctor).flip ⋙
    (Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj discrete

variable {D : OrderedCat}

/-- The constant chain of a morphism. -/
abbrev constChainHom {b : SimplexCategory} {x y : D} (f : x ⟶ y) :
    (⟨x⟩ : ChainCat D b) ⟶ ⟨y⟩ :=
  OrderHom.const _ f

/-- A chain of length one from an inequality. -/
abbrev stepChainHom {x y : D} {f g : x ⟶ y} (h : f ≤ g) : (⟨x⟩ : ChainCat D ⦋1⦌) ⟶ ⟨y⟩ :=
  ⟨![f, g], Fin.monotone_iff_le_succ.2 (Fin.forall_fin_one.2 h)⟩

/-- The edge of a morphism. -/
abbrev chainEdge {x y : D} (f : x ⟶ y) : (((doubleNerve D) _⦋1⦌) _⦋0⦌) _⦋0⦌ :=
  ComposableArrows.mk₁ (constChainHom (b := ⦋0⦌) f)

/-- In a category with ordered hom-sets a morphism with a right adjoint absorbs the round
trip. -/
theorem comp_comp_eq {p q : D} {l : p ⟶ q} {r : q ⟶ p} (hu : 𝟙 p ≤ l ≫ r) (hc : r ≫ l ≤ 𝟙 q) :
    l ≫ r ≫ l = l ∧ r ≫ l ≫ r = r := by
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · simpa using D.comp_le (le_refl l) hc
  · simpa using D.comp_le hu (le_refl l)
  · simpa using D.comp_le hc (le_refl r)
  · simpa using D.comp_le (le_refl r) hu

/-- **Inequalities of an adjunction give an adjoint pair of the double nerve.** -/
theorem isAdjointPair_doubleNerve {p q : D} {l : p ⟶ q} {r : q ⟶ p} (hu : 𝟙 p ≤ l ≫ r)
    (hc : r ≫ l ≤ 𝟙 q) :
    AdmitsAdjoints.IsAdjointPair (doubleNerve D) (chainEdge l) (chainEdge r) := by
  obtain ⟨hl, hr⟩ := comp_comp_eq hu hc
  let ω : (((doubleNerve D) _⦋4⦌) _⦋0⦌) _⦋0⦌ :=
    ComposableArrows.mk₄ (constChainHom (b := ⦋0⦌) r) (constChainHom l) (constChainHom r)
      (constChainHom l)
  refine ⟨ω, (unitCounitCell_iff_adjunctionArrows _).2 ?_,
    ⟨HoArrow.id _, HoArrow.isIso_id _, rfl, ?_⟩, ⟨HoArrow.id _, HoArrow.isIso_id _, rfl, ?_⟩⟩
  · have hT : triangleOf (doubleNerve D) ω 2 3 4 = triangleOf (doubleNerve D) ω 0 1 2 :=
      ComposableArrows.ext₂ rfl rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm
        ((Category.id_comp _).trans (Category.comp_id _)).symm
    rw [hT]
    refine adjunctionArrows_of_edges (doubleNerve D) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (ComposableArrows.mk₂ (stepChainHom hu) (constChainHom l))
      (ComposableArrows.mk₂ (constChainHom l) (stepChainHom hc))
      (ComposableArrows.mk₂ (constChainHom r) (stepChainHom hu))
      (ComposableArrows.mk₂ (stepChainHom hc) (constChainHom r))
      (ComposableArrows.mk₁ (constChainHom (b := ⦋2⦌) l))
      (ComposableArrows.mk₁ (constChainHom (b := ⦋2⦌) r))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals first
      | rfl
      | (refine ComposableArrows.ext₂ rfl rfl rfl ?_ ?_ <;>
          refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm <;>
          refine ChainCat.hom_ext fun t => ?_ <;> fin_cases t <;> rfl)
      | (refine ComposableArrows.ext₁ rfl rfl ?_
         refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
         refine ChainCat.hom_ext fun t => ?_
         fin_cases t <;>
           first
             | rfl
             | exact (Category.id_comp l).symm
             | exact (Category.comp_id l).symm
             | exact (Category.id_comp r).symm
             | exact (Category.comp_id r).symm
             | exact ((Category.assoc l r l).trans hl).symm
             | exact ((Category.assoc r l r).trans hr).symm
             | exact hl.symm
             | exact hr.symm)
  · exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  · exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

end CobordismProgram.HalfDualizableTarget
