import Canon.Lemmas.InfinityCat.LeftModuleFamily.Conservative
import Canon.Lemmas.InfinityCat.LeftModuleUnderlying
import Canon.Lemmas.InfinityCat.ModuleUnit.FibreTransformations
import Canon.Lemmas.InfinityCat.Monadicity.Transfer

/-!
# The underlying functor of left modules on the fibre over the set without points

Over the set without points the edge that defines an underlying functor lies over an identity and
is coCartesian, hence invertible.  So there the underlying functor is the value at `[0]` up to
natural equivalence, and is conservative (Lurie, *Higher algebra*, Corollary 4.2.3.2).

## Main results

* `InfinityCat.leftModuleFamily.IsUnderlyingFunctor.areNaturallyEquivalent_underlyingMap`
* `InfinityCat.leftModuleFamily.IsUnderlyingFunctor.isConservative_fibreMap`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.leftModuleFamily.IsUnderlyingFunctor

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
  {A : (algebraObjects (associativeMonoidal q)) _⦋0⦌} {U : leftModuleFamily q s r A ⟶ M}

/-- Over the set without points an underlying functor is the value at `[0]`. -/
theorem areNaturallyEquivalent_underlyingMap (h : IsCommutativeModule q s r)
    (hU : IsUnderlyingFunctor q s r A U) :
    AreNaturallyEquivalent (underlyingMap A) (fibreMap U hU.comp_base (NMarked.pt 0)) := by
  have := h.isCoCartesianFibration.1
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory M := h.isIsofibration.1
  obtain ⟨H, hs, -, h₀, hc, h₁⟩ := id hU
  let ι := (fibre (toBase q s r A) (NMarked.pt 0)).ι
  have hq : (ι ▷ Δ[1] ≫ H) ≫ s = SSet.const (NMarked.pt 0) := by
    rw [Category.assoc, hs, whiskerRight_fst_assoc, fibre_ι_comp, comp_const]
  refine areNaturallyEquivalent_fibre (ι ▷ Δ[1] ≫ H) ?_ ?_ hq fun k => ?_
  · rw [ι₀_comp_assoc, h₀, underlyingMap, Subcomplex.lift_ι, valueAtZero, ← Category.assoc,
      comp_lift, comp_const, Category.comp_id]
  · rw [ι₁_comp_assoc, h₁, fibreMap, Subcomplex.lift_ι]
  · refine (isInvertibleEdge_iff_edge _).2 (IsCoCartesianEdge.isInvertibleEdge_of_base
      h.isCoCartesianFibration.1 _ ?_ ((isInvertibleEdge_iff_edge (Edge.map _ s)).1 ?_))
    · change IsCoCartesianEdge s (SSet.yonedaEquiv _)
      rw [lift_whiskerRight_assoc, const_comp]
      exact hc _
    · refine isInvertibleEdge_of_edge_eq (f := Edge.id (NMarked.pt 0)) ?_ (isInvertibleEdge_id _)
      change _ = s.app _ (SSet.yonedaEquiv _)
      rw [← SSet.yonedaEquiv_comp, Category.assoc, hq, comp_const]
      exact congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ => (NMarked.{u} Unit).map f.op (NMarked.pt 0))
        (Subsingleton.elim _ _)

/-- Over the set without points an underlying functor is conservative. -/
theorem isConservative_fibreMap (h : IsCommutativeModule q s r)
    (hU : IsUnderlyingFunctor q s r A U) :
    IsConservative (fibreMap U hU.comp_base (NMarked.pt 0)) := by
  have := (isCoCartesianFibration_toBase A h).1
  have := h.isCoCartesianFibration.1
  have := quasicategory_fibre (toBase q s r A) (NMarked.pt 0)
  have := quasicategory_fibre s (NMarked.pt.{u} (ι := Unit) 0)
  exact (isConservative_underlyingMap A h).of_areNaturallyEquivalent
    (hU.areNaturallyEquivalent_underlyingMap h)

end InfinityCat.leftModuleFamily.IsUnderlyingFunctor
