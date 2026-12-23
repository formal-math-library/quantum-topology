import Canon.Bridge.Proofs.FactorizationHomology.Finality.ComponentParts
import Canon.CobordismLow.DimensionOne.Proofs.Cells.Base
import Canon.CobordismLow.DimensionOne.Proofs.Cells.Extends
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.Good

/-!
# Restriction of the maps out of the lists to the good pairings

If the diagram of a pairing is local in a subdiagram of the lists, this subdiagram extends over
good pairings to all lists, and every map out of the lists restricts to a good pairing, then
restriction is a weak equivalence onto the good pairings.

## Main definitions

* `CobordismLow.DimensionOne.IsGoodData`: maps out of a subdiagram restricting to good pairings.

## Main results

* `CobordismLow.DimensionOne.exists_restrict_goodPairings_of_extends`: the restriction.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open Canon (mapSpace)

namespace CobordismLow.DimensionOne

open Local

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1} {base : Sub Lists.listsDiagram}

/-- A map out of a subdiagram of the lists which restricts to a good pairing. -/
def IsGoodData (hC : IsSymmetricMonoidalComplete C) (b : dualBase ⟶ base.toDiagram)
    (q : (mapSpace base.toDiagram (model C)) _⦋0⦌) : Prop :=
  IsGoodPairing hC ((Canon.mapSpace.precomp b (model C) ≫
    (Bridge.coherentNatIso dualBase (Functor.uncurry.obj C)).inv).app (op ⦋0⦌) q)

/-- Restriction of the maps out of the lists to the good pairings is a weak equivalence, when
the pairings are local in a subdiagram which extends over good data to all lists, goodness is
constant on components and every map out of the lists is good. -/
theorem exists_restrict_goodPairings_of_extends (hC : IsSymmetricMonoidalComplete C)
    (b : dualBase ⟶ base.toDiagram) (hb : b ≫ base.ι = baseToList) (hl : IsLocal b)
    (h : base ≤ Sub.full Lists.listsDiagram) (he : ExtendsOn (IsGoodData hC b) le_rfl h)
    (hinv : ∀ {Z W : (coherentNat dualBase (Functor.uncurry.obj C)) _⦋0⦌},
      SSet.Edge Z W → (IsGoodPairing hC Z ↔ IsGoodPairing hC W))
    (hgood : ∀ Z, IsGoodPairing hC
      ((coherentNat.precomp baseToList (Functor.uncurry.obj C)).app (op ⦋0⦌) Z)) :
    ∃ r : coherentNat Lists.listsDiagram (Functor.uncurry.obj C) ⟶ (goodPairings hC : SSet.{0}),
      r ≫ (goodPairings hC).ι = coherentNat.precomp baseToList _ ∧ IsWeakEquivalence r := by
  let G := model C
  let e := Bridge.coherentNatIso Lists.listsDiagram (Functor.uncurry.obj C)
  let g := Canon.mapSpace.precomp b G ≫
    (Bridge.coherentNatIso dualBase (Functor.uncurry.obj C)).inv
  have hg : Canon.IsWeakEquivalence g := by
    refine Canon.IsWeakEquivalence.comp ?_ (Canon.IsWeakEquivalence.of_isIso _)
    refine (Canon.IsWeakEquivalence.comp_iff_right (Canon.IsWeakEquivalence.of_isIso
      (Bridge.coherentNatIso base.toDiagram (Functor.uncurry.obj C)).hom)).1 ?_
    rw [← Bridge.precomp_coherentNatIso]
    exact ((Bridge.isWeakEquivalence_iff _).2
      (hl C (isTarget_of_isSymmetricMonoidalComplete hC))).comp
        (Canon.IsWeakEquivalence.of_isIso _)
  have hbase : ∀ z, IsGoodData hC b ((Canon.mapSpace.precomp base.ι G).app (op ⦋0⦌) z) :=
    fun z => by
      have h₁ : e.inv ≫ coherentNat.precomp baseToList (Functor.uncurry.obj C) =
          Canon.mapSpace.precomp base.ι G ≫ g := by
        rw [Iso.inv_comp_eq, ← Category.assoc, ← Category.assoc, Iso.eq_comp_inv,
          Bridge.precomp_coherentNatIso, Category.assoc, ← Canon.mapSpace.precomp_comp, hb]
      have h₂ := hgood (e.inv.app _ z)
      rwa [← NatTrans.comp_app_apply, h₁] at h₂
  let r := e.hom ≫ restrictGood hbase ≫
    (SSet.fullSubcomplex_o (coherentNat dualBase (Functor.uncurry.obj C))
      (IsGoodPairing hC)).fromPreimage g
  refine ⟨r, ?_, (Bridge.isWeakEquivalence_iff _).1 ((Canon.IsWeakEquivalence.of_isIso _).comp
    ((isWeakEquivalence_restrictGood he hbase).comp (hg.fromPreimage_fullSubcomplex hinv)))⟩
  change e.hom ≫ Canon.mapSpace.precomp base.ι G ≫ g = _
  rw [← Category.assoc, ← Category.assoc, Iso.comp_inv_eq, Bridge.precomp_coherentNatIso,
    Category.assoc, ← Canon.mapSpace.precomp_comp, hb]

end CobordismLow.DimensionOne
