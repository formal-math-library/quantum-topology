/-
Ribbon equivalent categories of modular objects give comparisons of their pseudomonoids.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Category.FunctorSquares
import Canon.Lemmas.BordismPresentation.Presentation.Classification.Compare
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Classification.Assembly
import Canon.Lemmas.TensorCat.Equivalence.Modular
import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Data
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Solve

/-!
# From ribbon equivalences to comparisons of pseudomonoids

* `Classification.exists_cellsCompare_of_isRibbonEquivalent`: if the categories of two
  anomaly-free modular objects of `LinCat^ss_k` with the second hexagon are ribbon equivalent,
  an equivalence of their objects has squares which compare their balanced pseudomonoids.
-/

universe k₀ vC uC w v u

open CategoryTheory Bicategory TensorCat
open scoped CategoryTheory.Prod

namespace BordismPresentation

namespace Classification

open FinSemisimpleLinCat DeligneSymMonBicat TransportSquares

/-- A linear equivalence of categories has an inverse 1-cell up to invertible 2-cells. -/
theorem nonempty_weakInverse_of_isEquivalence {k : Type w} [Field k]
    {A A' : FinSemisimpleLinCat.{w, v, u} k} (g : A ⟶ A') [g.functor.IsEquivalence] :
    Nonempty (Σ g' : A' ⟶ A, Canon.WeakInverse g g') := by
  let e : A.carrier ≌ A'.carrier := g.functor.asEquivalence
  have := g.linear
  have : e.functor.Additive := inferInstanceAs g.functor.Additive
  have : e.functor.Linear k := inferInstanceAs (g.functor.Linear k)
  have : e.inverse.Additive := inferInstance
  have : e.inverse.Linear k := inferInstance
  exact ⟨⟨⟨e.inverse⟩, ⟨Hom.isoMk e.unitIso, Hom.isoMk e.counitIso⟩⟩⟩

variable {k : Type k₀} [Field k] [IsAlgClosed k]

/-- If the categories of two anomaly-free modular objects with both hexagons are ribbon
equivalent, some equivalence of their objects has squares comparing their pseudomonoids. -/
theorem exists_cellsCompare_of_isRibbonEquivalent (V : DeligneSymMonBicat.{k₀, vC, uC} k)
    {D D' : ModularObjectData V.toSymMonBicat} (hD : D.IsAnomalyFree) (hD' : D'.IsAnomalyFree)
    (hH : BalancedPseudomonoid.HexagonLaw' V.symmetric.hexagonators D.mul D.assoc D.braid)
    (hH' : BalancedPseudomonoid.HexagonLaw' V.symmetric.hexagonators D'.mul D'.assoc D'.braid)
    {C C' : ModularCat.{k₀, vC, uC} k} (hC : IsCategoryOfData V D C.carrier C.twist)
    (hC' : IsCategoryOfData V D' C'.carrier C'.twist)
    (h : IsRibbonEquivalent k C.twist C'.twist) :
    ∃ (g : D.obj ⟶ D'.obj) (_ : Nonempty (Σ g' : D'.obj ⟶ D.obj, Canon.WeakInverse g g'))
      (sm : V.toSymMonBicat.monoidal.tensorHom g g ≫ D'.mul ≅ D.mul ≫ g)
      (se : 𝟙 V.toSymMonBicat.monoidal.tensorUnit.unit ≫ D'.unit ≅ D.unit ≫ g),
      CellsCompare V.toSymMonBicat g sm se D.assoc D.leftUnit D.rightUnit D.braid D.twist
        D'.assoc D'.leftUnit D'.rightUnit D'.braid D'.twist := by
  let A : FinSemisimpleLinCat.{k₀, vC, uC} k := D.obj
  let A' : FinSemisimpleLinCat.{k₀, vC, uC} k := D'.obj
  obtain ⟨i, j, hR, (θA : 𝟭 A.carrier ≅ 𝟭 A.carrier), hθ, hθA, hA⟩ :=
    CategoryOfModularObject.exists_isAnomalyFree_category V D hD hH
  obtain ⟨i', j', hR', (θA' : 𝟭 A'.carrier ≅ 𝟭 A'.carrier), hθ', hθA', hA'⟩ :=
    CategoryOfModularObject.exists_isAnomalyFree_category V D' hD' hH'
  let _ : MonoidalCategory A.carrier := i
  let _ : BraidedCategory A.carrier := j
  let _ : RightRigidCategory A.carrier := hR
  let _ : MonoidalCategory A'.carrier := i'
  let _ : BraidedCategory A'.carrier := j'
  let _ : RightRigidCategory A'.carrier := hR'
  obtain ⟨-, -, F, hFB, hFA, hFL, hFθ⟩ := isRibbonEquivalent_iff_exists_equivalence.1
    (((isRibbonEquivalent_category V (A := A) hθ.1.2.1 hθA hA C hC.2).symm.trans h).trans
      (isRibbonEquivalent_category V (A := A') hθ'.1.2.1 hθA' hA' C' hC'.2))
  let G : A.carrier ⥤ A'.carrier := F.functor
  let _ : G.Braided := hFB
  have : G.Additive := hFA
  have : G.Linear k := hFL
  let g : A ⟶ A' := ⟨G⟩
  have : g.functor.IsEquivalence := F.isEquivalence_functor
  let _ : g.functor.Monoidal := inferInstanceAs G.Monoidal
  obtain ⟨sm, se, ha, hl, hr, hc⟩ := exists_functor_squares
    (CategoryOfModularObject.cells hA) (CategoryOfModularObject.cells hA') g
    fun x y => Functor.LaxBraided.braided (F := G) x y
  refine ⟨g, nonempty_weakInverse_of_isEquivalence g, sm, se, ha, hl, hr, hc, ?_⟩
  rw [← hθA, ← hθA']
  exact twist_square g hFθ

end Classification

end BordismPresentation
