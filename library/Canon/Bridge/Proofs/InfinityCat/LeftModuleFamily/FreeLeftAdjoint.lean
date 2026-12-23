import Canon.Bridge.Proofs.InfinityCat.LeftModuleFamily.FreeAdjunction
import Canon.Bridge.Proofs.InfinityCat.LeftModuleFamily.FreeArrowsZeroSpan
import Canon.Bridge.Proofs.InfinityCat.SectionKan.FreeArrows

/-!
# Left modules have free ones

Underlying functors of the left modules over an algebra in a module over a symmetric monoidal
infinity-category have left adjoints relative to the bases, the free modules (Lurie, *Higher
algebra*, Proposition 4.2.4.2 and Corollary 4.2.4.8).

## Main results

* `InfinityCat.leftModuleFamily.IsUnderlyingFunctor.exists_adjunction_isOver`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.leftModuleFamily

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
  {A : (algebraObjects (associativeMonoidal q)) _⦋0⦌} {U : leftModuleFamily q s r A ⟶ M}

/-- **Free left modules**: an underlying functor of the left modules over an algebra has a left
adjoint relative to the fibre product of `q` and the sets with a marked point.  It preserves
coCartesian edges, and its units are universal in the fibres over the sets. -/
theorem IsUnderlyingFunctor.exists_adjunction_isOver (hU : IsUnderlyingFunctor q s r A U)
    (h : IsCommutativeModule q s r) :
    ∃ (F : (⟨M, h.quasicategory⟩ : SSet.QCat.{u}) ⟶
          ⟨leftModuleFamily q s r A, quasicategory A h⟩)
      (adj : InfinityCat.Adjunction F (ObjectProperty.homMk U)),
      adj.IsOver (pullback.lift r s h.comp_eq)
          (pullback.lift (toAlgebra q s r A) (toBase q s r A) (toAlgebra_comp q s r A)) ∧
        (∀ e, IsCoCartesianEdge s e → IsCoCartesianEdge (toBase q s r A) (F.hom.app _ e)) ∧
          ∀ (p : (NMarked.{u} Unit) _⦋0⦌) (y : (fibre s p : SSet.{u}) _⦋0⦌),
            ∃ (x : (fibre (toBase q s r A) p : SSet.{u}) _⦋0⦌)
              (a : Edge y ((fibreMap U hU.comp_base p).app _ x)),
              F.hom.app _ y.1 = x.1 ∧
                SSet.yonedaEquiv (lift (SSet.const y.1) (𝟙 Δ[1]) ≫ adj.unit) = a.edge.1 ∧
                  IsUniversalArrow (fibreMap U hU.comp_base p) a := by
  have hU' := hU
  obtain ⟨H, hs, -, h₀, hc, h₁⟩ := hU'
  exact exists_adjunction_isOver_of_free h hU hs h₀ hc h₁
    (exists_universalArrow_free_zero h hU hs h₀ hc h₁
      (SectionKan.exists_free_arrow h.isLeftTensored A))

end InfinityCat.leftModuleFamily
