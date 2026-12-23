import Canon.ChainFactorization.DefectTriple.Proofs.Additivity.FullUniqueness
import Canon.ChainFactorization.DefectTriple.Proofs.Additivity.PartialGridUniqueness
import Canon.ChainFactorization.DefectTriple.Proofs.Additivity.PatternRule

/-!
# Algebras over little discs are determined by their iterated algebras

Two algebras over little discs of positive dimension which restrict along grids to one iterated
algebra, or to equivalent ones, are equivalent: restriction along the additivity map is injective
on equivalence classes.

## Main results

* `Canon.DiscAlgebra.isEquivalentTo_of_restrictsTo_restrictsTo`
* `Canon.DiscAlgebra.isEquivalentTo_of_smallGrid`
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon.DiscAlgebra

variable {n : ℕ} {S : SymmetricMonoidalQuasicategory.{u}}

/-- **Algebras over little discs which restrict to equivalent iterated algebras are equivalent.** -/
theorem isEquivalentTo_of_restrictsTo_restrictsTo (hn : 1 ≤ n) {D D' : DiscAlgebra n S}
    {A A' : EnAlgebra ((S.gridDiagram n).obj (SegalGamma.mk 1))} (hA : D.RestrictsTo A)
    (hA' : D'.RestrictsTo A') (h : A.1.IsEquivalentTo A'.1.app) :
    D.toSection.IsEquivalentTo D'.toSection.app := by
  have hF := fun X ↦ S.isQuasicategory X
  obtain ⟨a, ha, hPG, hfull⟩ := exists_patternSection D
  obtain ⟨a', ha', hPG', hfull'⟩ := exists_patternSection D'
  have hD := hfull A' (hA.trans_isEquivalentTo h)
  have hD' := hfull' A' hA'
  obtain ⟨t, ht⟩ := hD'.exists_eq
  have hfulls : (a.pullback (nerveMap (CellPattern.full n))).IsEquivalentTo
      (a'.pullback (nerveMap (CellPattern.full n))).app := by
    obtain ⟨K, k₀, k₁, hK⟩ := hD
    obtain ⟨K', k₀', k₁', hK'⟩ := hD'
    exact NerveSection.IsEquivalentTo.trans hF (t := t)
      ⟨K, k₀, fun x ↦ (k₁ x).trans (ht x).symm, hK⟩ (NerveSection.IsEquivalentTo.symm hF
        ⟨K', k₀', fun x ↦ (k₁' x).trans (ht x).symm, hK'⟩)
  have hp := CellPattern.isEquivalentTo_of_full hn a a' ha ha' hfulls
  refine isEquivalentTo_of_partialGrid hn D D' ?_
  obtain ⟨b, hb⟩ := hPG.exists_eq
  obtain ⟨b', hb'⟩ := hPG'.exists_eq
  obtain ⟨K, k₀, k₁, hK⟩ := hPG
  obtain ⟨K', k₀', k₁', hK'⟩ := hPG'
  have hbase : nerveMap (PartialGrid.toPattern n) ≫ nerveMap (CellPattern.occupied n) =
      (PartialGrid.toLittleDiscs n).ofNerve ≫ LittleDiscs.toGamma n :=
    ((LittleDiscs.DiscRule.rowGrid n).comp_part_toGamma _
      PartialGrid.toPatternPart_base).symm.trans
        (congrArg (· ≫ LittleDiscs.toGamma n) PartialGrid.toPatternPart_discs)
  have hmid : b.IsEquivalentTo b'.app := NerveSection.IsEquivalentTo.congr (h := hp) hbase
    (fun c ↦ heq_of_eq (hb c).symm) fun c ↦ heq_of_eq (hb' c).symm
  exact NerveSection.IsEquivalentTo.trans hF (t := b)
    ⟨K, k₀, fun x ↦ (k₁ x).trans (hb x).symm, hK⟩ (hmid.trans hF
      (NerveSection.IsEquivalentTo.symm hF ⟨K', k₀', fun x ↦ (k₁' x).trans (hb' x).symm, hK'⟩))

/-- **Algebras over little discs which agree on small grids up to equivalence are equivalent.** -/
theorem isEquivalentTo_of_smallGrid (hn : 1 ≤ n) {D D' : DiscAlgebra n S}
    (h : ((D.toSection.pullback (GridDiscs.toLittleDiscs n).ofNerve).pullback
        (nerveMap (SmallGrid.toGrid n))).IsEquivalentTo
      ((D'.toSection.pullback (GridDiscs.toLittleDiscs n).ofNerve).pullback
        (nerveMap (SmallGrid.toGrid n))).app) :
    D.toSection.IsEquivalentTo D'.toSection.app := by
  have hF := fun X ↦ S.isQuasicategory X
  obtain ⟨A, hA⟩ := exists_restrictsTo D
  obtain ⟨A', hA'⟩ := exists_restrictsTo D'
  let p := SmallGrid.toBase n
  let a₀ : NerveSection (nerveMap (p ⋙ SegalGamma.ofSimplices n)) S.diagram :=
    (labelledSection A.1).pullback (nerveMap p)
  let a₁ : NerveSection (nerveMap (p ⋙ SegalGamma.ofSimplices n)) S.diagram :=
    (labelledSection A'.1).pullback (nerveMap p)
  let d₀ : NerveSection (nerveMap (p ⋙ SegalGamma.ofSimplices n)) S.diagram :=
    (D.toSection.pullback (GridDiscs.toLittleDiscs n).ofNerve).pullback
      (nerveMap (SmallGrid.toGrid n))
  let d₁ : NerveSection (nerveMap (p ⋙ SegalGamma.ofSimplices n)) S.diagram :=
    (D'.toSection.pullback (GridDiscs.toLittleDiscs n).ofNerve).pullback
      (nerveMap (SmallGrid.toGrid n))
  have h₀ : d₀.IsEquivalentTo a₀.app := by
    obtain ⟨K, e₀, e₁, hK⟩ := NerveSection.IsEquivalentTo.pullback hA
      (nerveMap (SmallGrid.toGrid n))
    exact ⟨K, fun c ↦ e₀ c, fun c ↦ e₁ c, hK⟩
  have h₁ : d₁.IsEquivalentTo a₁.app := by
    obtain ⟨K, e₀, e₁, hK⟩ := NerveSection.IsEquivalentTo.pullback hA'
      (nerveMap (SmallGrid.toGrid n))
    exact ⟨K, fun c ↦ e₀ c, fun c ↦ e₁ c, hK⟩
  have hd : d₀.IsEquivalentTo d₁.app := h
  exact isEquivalentTo_of_restrictsTo_restrictsTo hn hA hA'
    (isEquivalentTo_of_labelledSection (NerveSection.isEquivalentTo_of_pullback p hF
      (SmallGrid.toBase_surjective n) SmallGrid.isWeakEquivalence_nerve_structuredArrow_toOver
      (s := labelledSection A.1) (t := labelledSection A'.1)
      (((h₀.symm hF).trans hF hd).trans hF h₁)))

end Canon.DiscAlgebra
