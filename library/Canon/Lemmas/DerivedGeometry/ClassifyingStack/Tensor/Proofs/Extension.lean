import Canon.Bridge.Proofs.InfinityCat.SymMonExtension
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Tensor.InvertsQuasiIso

/-!
# Symmetric monoidal functors out of the derived category of representations

If a symmetric monoidal functor `l` out of the complexes of comodules is the localisation of all
tuples at the quasi-isomorphisms, a symmetric monoidal functor that inverts the
quasi-isomorphisms of complexes extends along it to a symmetric monoidal functor; two of them
that agree after `l` agree over pointed finite sets, by
`InfinityCat.areNaturallyEquivalentOver_of_comp_localization`.

## Main results

* `DerivedGeometry.ComoduleTuple.exists_symMonFunctor_extension`
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat

noncomputable section

namespace DerivedGeometry.ComoduleTuple

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]

/-- A symmetric monoidal functor that inverts the quasi-isomorphisms of complexes extends along a
symmetric monoidal localisation of the tuples to a symmetric monoidal functor. -/
theorem exists_symMonFunctor_extension {L V : SSet.{u + 1}} {p : L ⟶ NFin.{u + 1}}
    {l : nerve (ComoduleTuple k H) ⟶ L} (hp : IsSymmetricMonoidal p)
    (hl : IsSymMonFunctor (proj k H) p l)
    (hloc : IsLocalizationAt (nerveEdges (comoduleTupleQuasiIsos k H)) l)
    {q : V ⟶ NFin.{u + 1}} (hq : IsSymmetricMonoidal q) {h : nerve (ComoduleTuple k H) ⟶ V}
    (hh : IsSymMonFunctor (proj k H) q h)
    (hinv : ∀ e ∈ quasiIsoEdges (k := k) (H := H),
      V.IsInvertibleEdge (h.app _ ((underlying (proj k H)).ι.app _ e))) :
    ∃ φ : L ⟶ V, IsSymMonFunctor p q φ ∧ AreNaturallyEquivalentOver q (l ≫ φ) h := by
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : InnerFibration p := hp.isCoCartesianFibration.1
  have : Quasicategory L := quasicategory_of_innerFibration p
  have : InnerFibration q := hq.isCoCartesianFibration.1
  have : Quasicategory V := quasicategory_of_innerFibration q
  exact InfinityCat.exists_symMonFunctor_extension hloc (isCoCartesianFibration_proj k H) hl
    hq.isCoCartesianFibration hh (invertsEdges_of_underlying hq hh hinv)

end DerivedGeometry.ComoduleTuple
