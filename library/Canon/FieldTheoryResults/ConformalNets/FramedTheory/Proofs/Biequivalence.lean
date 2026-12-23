/-
Equivalences of tricategories on homotopy 2-categories.
-/
import Canon.Lemmas.Bicategory.InverseBiequivalence
import Canon.StatementNotions.Triequivalence
import Canon.StatementNotions.Trifunctor.HomotopyPseudofunctor
import Canon.FieldTheoryResults.ConformalNets.FramedTheory.Proofs.SegalAdjunctions
import Canon.Lemmas.Bicategory.EquivalenceBiequivalence

/-!
# Equivalences of tricategories on homotopy 2-categories

An equivalence from a complete 3-fold Segal space to the tricategory of a dicategory object is a
biequivalence on homotopy 2-categories, and it reflects the 2-morphisms with one adjoint on both
sides.

## Main results

* `StatementNotions.areEquivalent_iff`: equivalent objects of the tricategory of a dicategory object.
* `StatementNotions.Trifunctor.isBiequivalence_homotopyPseudofunctor`
* `StatementNotions.Trifunctor.isAmbidextrousCell_of_map₂`
-/

universe w u v

noncomputable section

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace CobordismLurie FieldTheoryResults

namespace StatementNotions

open HomotopyOneCategory HomotopyTwoCategory

variable {V : NUpleSimplicialSpace.{w} 3} {hV : IsNFoldSegal V} (hc : IsCompleteNFoldSegal V)
  {K : ConcreteTwoCategory.{u, v}} {C : Dicategory K}
  {E : Trifunctor (homotopyTricategory hV) C.tricategory} (hE : E.IsTriequivalence)

/-- Objects are equivalent in the tricategory if and only if classes of 1-morphisms are inverse
isomorphisms between them. -/
theorem areEquivalent_iff {a b : C.tricategory.Obj} : AreEquivalent a b ↔
    Nonempty ((⟨⟨a⟩⟩ : HomotopyOneCategory (HomotopyTwoCategory C)) ≅ ⟨⟨b⟩⟩) := by
  constructor
  · rintro ⟨f, g, h, h'⟩
    exact ⟨homMk (⟨f⟩ : (⟨a⟩ : HomotopyTwoCategory C) ⟶ ⟨b⟩), homMk ⟨g⟩,
      homMk_eq_iff.2 (nonempty_iso_iff_equivalent.2 h),
      homMk_eq_iff.2 (nonempty_iso_iff_equivalent.2 h')⟩
  · rintro ⟨u, v, h, h'⟩
    obtain ⟨f, rfl⟩ := Quotient.exists_rep u
    obtain ⟨g, rfl⟩ := Quotient.exists_rep v
    exact ⟨f.as, g.as, nonempty_iso_iff_equivalent.1 (homMk_eq_iff.1 h),
      nonempty_iso_iff_equivalent.1 (homMk_eq_iff.1 h')⟩

namespace Trifunctor

include hc hE

/-- It is an equivalence on categories of 1-morphisms. -/
theorem isEquivalence_arrows (a b : V.Obj) : (E.arrows a b).IsEquivalence := by
  have h₁ : (Simplices.classes hV (LabelledSimplex.pair a b)).IsEquivalence :=
    isEquivalence_componentFunctor (n := 0) (isCompleteNFoldSegal_homSpace hc a b)
  have h₂ := isEquivalence_map _ (hE.isEquivalence_hom a b).isBiequivalence
  exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ h₁ h₂

omit hc in
/-- Every object is equivalent to a value. -/
theorem exists_equivalence (c : HomotopyTwoCategory C) :
    ∃ a : V.Obj, Nonempty ((⟨E.obj a⟩ : HomotopyTwoCategory C) ≌ c) := by
  obtain ⟨a, h⟩ := hE.exists_areEquivalent c.cell
  obtain ⟨f, g, ⟨η⟩, ⟨ε⟩⟩ := nonempty_iso_iff_equivalent.1 (areEquivalent_iff.1 h)
  exact ⟨a, ⟨Equivalence.mkOfAdjointifyCounit η ε⟩⟩

/-- **An equivalence of tricategories is a biequivalence on homotopy 2-categories.** -/
theorem isBiequivalence_homotopyPseudofunctor : E.homotopyPseudofunctor.IsBiequivalence :=
  ⟨fun c => (exists_equivalence hE c).imp' (fun a => ⟨a⟩) fun _ => id,
    fun a b => isEquivalence_arrows hc hE a.obj b.obj⟩

/-- It reflects the 2-morphisms with one adjoint on both sides. -/
theorem isAmbidextrousCell_of_map₂ {a b : HomotopyBicategory V hV} {f g : a ⟶ b} {η : f ⟶ g}
    (h : IsAmbidextrous (E.homotopyPseudofunctor.map₂ η)) : IsAmbidextrousCell (n := 0) η := by
  let p : (simplexSpace V ![a.obj, b.obj]).Obj := HomotopyBicategory.Hom.arrow f
  let q : (simplexSpace V ![a.obj, b.obj]).Obj := HomotopyBicategory.Hom.arrow g
  have k := (ambidextrous_map_iff (hE.isEquivalence_hom a.obj b.obj).isBiequivalence
    (η := (Simplices.classes hV (LabelledSimplex.pair a.obj b.obj)).map η)).1 h
  obtain ⟨w, v, hw, hv, e⟩ := exists_component_of_ambidextrous (n := 0) (p := p) (q := q)
    (W' := V.homSpace a.obj b.obj) rfl (hW' := hV.homSpace a.obj b.obj)
    (isCompleteNFoldSegal_homSpace hc a.obj b.obj)
    (h' := isSegalSpace_simplexSpace hV ![a.obj, b.obj]) HEq.rfl HEq.rfl η k
  exact isAmbidextrousCell_of_adjunctions hw hv (homOfComponent_eq (arrowOf w) e)

end Trifunctor

end StatementNotions
