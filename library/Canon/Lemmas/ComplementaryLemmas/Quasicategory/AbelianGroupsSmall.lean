import Canon.Lemmas.ComplementaryLemmas.Quasicategory.AbelianGroupLimits
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SpacesFillers
import Canon.Lemmas.InfinityCat.CatTransfer.Formulas
import Canon.Lemmas.InfinityCat.DiscreteSpacesEquivalence
import Canon.Lemmas.InfinityCat.MultilinearCurrying
import Canon.Lemmas.InfinityCat.SectionsSmall.FunctorCategory
import Canon.Lemmas.InfinityCat.SectionsSmall.Invariance
import Canon.Lemmas.SSet.NerveSmall

/-!
# Abelian groups in spaces are locally small

Every lattice is isomorphic to some `ℤⁿ`, so functors on lattices are determined by their values on
a small category, and the abelian group objects in spaces have essentially small mapping spaces.

## Main result

* `ComplementaryLemmas.hasSmallFillers_abelianGroups`
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory Opposite InfinityCat

noncomputable section

namespace ComplementaryLemmas

/-- The group `ℤⁿ` in a given universe. -/
def freeLatticeEquiv (n : ℕ) : (Fin n → ULift.{u} ℤ) ≃+ (Fin n → ℤ) :=
  AddEquiv.piCongrRight fun _ ↦ AddEquiv.ulift

/-- The lattice `ℤⁿ`. -/
def freeLattice (n : ℕ) : AbLattice.{u} :=
  ⟨AddCommGrpCat.of (Fin n → ULift.{u} ℤ), n, ⟨freeLatticeEquiv n⟩⟩

/-- The opposite of the category of the lattices `ℤⁿ`. -/
abbrev FreeLattices : Type (u + 1) :=
  InducedCategory AbLattice.{u}ᵒᵖ fun n : ULift.{u + 1} ℕ ↦ op (freeLattice n.down)

/-- Every lattice is isomorphic to some `ℤⁿ`. -/
instance essSurj_freeLattices :
    (inducedFunctor fun n : ULift.{u + 1} ℕ ↦ op (freeLattice.{u} n.down)).EssSurj where
  mem_essImage L := by
    obtain ⟨n, ⟨e⟩⟩ := L.unop.property
    exact ⟨⟨n⟩, ⟨Iso.op (ObjectProperty.isoMk _
      (AddEquiv.toAddCommGrpIso (e.trans (freeLatticeEquiv n).symm)))⟩⟩

/-- **Abelian groups in spaces have essentially small mapping spaces.** -/
theorem hasSmallFillers_abelianGroups : HasSmallFillers.{u} abelianGroups.{u} := by
  have : Quasicategory infinityCategoryOfSpaces.{u} := SSet.quasicategory_infinityCategoryOfSpaces
  have : (inducedFunctor fun n : ULift.{u + 1} ℕ ↦ op (freeLattice.{u} n.down)).IsEquivalence := {}
  have : Small.{u} FreeLattices.{u} := Countable.toSmall (ULift.{u + 1} ℕ)
  have h := (FoundationalLemmas.SigmaInfinity.hasSmallFillers_spaces.{u}.functors
    (small_nerve_obj_of_locallySmall.{u} FreeLattices.{u})).of_isEquivalence
      (CatTransfer.isEquivalence_pre (isEquivalence_nerveMap_of_isEquivalence
        (inducedFunctor fun n : ULift.{u + 1} ℕ ↦ op (freeLattice.{u} n.down))) _)
  exact h.fullSubcomplex {F | SSet.PreservesFiniteProducts (homOfVertex F)}

end ComplementaryLemmas

end
