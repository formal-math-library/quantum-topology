import Canon.Lemmas.FurtherTheorems.PerfectStacks.Rigid

/-!
# Dualisable objects have dualisable duals

The dualisable objects of a symmetric monoidal infinity-category form a symmetric monoidal
infinity-category, in which every object has a dual.

See more: Lurie, *Higher algebra*, Section 4.6.1.

## Main results

* `ComplementaryLemmas.DGCategory.isDualisable_dualisables`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory InfinityCat InfinityCat.Operators
open FurtherTheorems.PerfectStacks

namespace ComplementaryLemmas.DGCategory

/-- The dualisable objects of a symmetric monoidal infinity-category, as one themselves. -/
noncomputable abbrev dualisables (V : SymmetricMonoidalInfinityCategory.{u}) :
    SymmetricMonoidalInfinityCategory.{u} :=
  ⟨_, (InfinityCat.fullSubcomplex V.total (dualisableFamilies V)).ι ≫ V.proj,
    isSymmetricMonoidal_dualisableFamilies⟩

variable (V : SymmetricMonoidalInfinityCategory.{u})

/-- The inclusion of the dualisable objects is a symmetric monoidal functor. -/
theorem isSymMonFunctor_dualisables_ι : IsSymMonFunctor (dualisables V).proj V.proj
    (InfinityCat.fullSubcomplex V.total (dualisableFamilies V)).ι :=
  isSymMonFunctor_fullSubfamily_ι V.isSymmetricMonoidal.isCoCartesianFibration
    isPushforwardClosed_dualisableFamilies

/-- **Every dualisable object has a dual that is dualisable.** -/
theorem isDualisable_dualisables (M : (underlying (dualisables V).proj : SSet.{u}) _⦋0⦌) :
    IsDualisable (dualisables V).proj M := by
  let R := ofSymMon (C := dualisables V) (D := V) (isSymMonFunctor_dualisables_ι V)
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have := V.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory V.total := quasicategory_of_innerFibration V.proj
  have : R.functor.Full := ⟨fun {a b} => (bijective_map_ι_fullSubcomplex a.as.as b.as.as).2⟩
  have : R.functor.Faithful := ⟨fun {a b} => by
    exact (bijective_map_ι_fullSubcomplex a.as.as b.as.as).1⟩
  have := faithful_colourFunctor (isOperatorCategory_homotopyIndex (dualisables V))
    (isOperatorCategory_homotopyIndex V) R
  have := full_colourFunctor (isOperatorCategory_homotopyIndex (dualisables V))
    (isOperatorCategory_homotopyIndex V) R
  let F := colourFunctor (isOperatorCategory_homotopyIndex (dualisables V))
    (isOperatorCategory_homotopyIndex V) R
  let M' : (underlying V.proj : SSet.{u}) _⦋0⦌ := ⟨M.1.1, M.2⟩
  have hM : M'.1 ∈ dualisableFamilies V := (vertex_mem_fullSubcomplex_iff _).1 M.1.2
  obtain ⟨y, ⟨p⟩⟩ := (isDualisable_iff_exactPairing (C := V)).1 (mem_dualisableFamilies_iff.1 hM)
  obtain ⟨v, hv⟩ := exists_fibreObj_eq V y.1 y.2
  obtain rfl : (underlyingToColours V).obj (Truncated.HomotopyCategory.mk v) = y :=
    Subtype.ext hv
  have hv' : v.1 ∈ (InfinityCat.fullSubcomplex V.total (dualisableFamilies V)).obj _ :=
    (vertex_mem_fullSubcomplex_iff _).2 (mem_dualisableFamilies_iff.2
      ((isDualisable_iff_exactPairing (C := V)).2
        ⟨_, ⟨BraidedCategory.exactPairing_swap (colourAt V M') _⟩⟩))
  let N : (underlying (dualisables V).proj : SSet.{u}) _⦋0⦌ := ⟨⟨v.1, hv'⟩, v.2⟩
  have q : ExactPairing (F.obj (colourAt (dualisables V) M)) (F.obj (colourAt (dualisables V) N)) :=
    p
  exact (isDualisable_iff_exactPairing (C := dualisables V)).2
    ⟨_, ⟨ExactPairing.ofFullyFaithful F _ (colourAt (dualisables V) N)⟩⟩

end ComplementaryLemmas.DGCategory
