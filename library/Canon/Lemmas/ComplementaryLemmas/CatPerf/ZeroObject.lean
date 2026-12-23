import Canon.AlgebraicTopology.KTheory.Noncommutative.Presheaf
import Canon.Lemmas.ComplementaryLemmas.CatEx.ZeroObject
import Canon.Lemmas.InfinityCat.Stable.FullInclusion
import Canon.Lemmas.FurtherTheorems.PerfectStacks.SmallTensor.StableTensorProduct

/-!
# The zero object of the ∞-category of small idempotent complete stable ∞-categories

The simplicial set `SSet.catPerf` is the full part, on the idempotent complete stable ∞-categories,
of the homotopy coherent nerve of the simplicial category of small stable ∞-categories.  So the
point is a zero object of it.

## Main definitions and results

* `ComplementaryLemmas.isIso_perfPartMap`: `catPerf` is a full part of the coherent nerve.
* `ComplementaryLemmas.isZeroVertex_catPerfZero`: the point is a zero object.
-/

universe u

open CategoryTheory Simplicial Opposite SimplicialCategory MonoidalCategory
open SSet hiding fullSubcomplex
open InfinityCat hiding IsRightExact

noncomputable section

namespace ComplementaryLemmas

/-- The idempotent complete objects of the homotopy coherent nerve of the simplicial category of
small stable ∞-categories. -/
def perfPart : (CatExInfinity.{u, u} Cardinal.aleph0).Subcomplex :=
  fullSubcomplex _ {T | IsIdempotentComplete (EnrichedFunctor.obj T ⟨⟨0⟩⟩).obj.obj}

/-- The idempotent complete part of the coherent nerve, in `catPerf`. -/
def perfPartMap : (perfPart.{u} : SSet.{u + 1}) ⟶ (catPerf.{u} : SSet.{u + 1}) :=
  Subcomplex.lift (perfPart.ι ≫
    CoherentNerve.mapOfEnriched (catExInclusion.{u, u} Cardinal.aleph0)) (by
      rintro ⟨n⟩ _ ⟨T, rfl⟩
      refine ⟨fun i => ⟨?_, ?_⟩, fun e => ?_⟩
      · exact (EnrichedFunctor.obj T.1 ⟨⟨i.toOrderHom 0⟩⟩).obj.property.1
      · exact T.2 i
      · exact (FurtherTheorems.PerfectStacks.isExactFunctor_iff_isRightExact
          (EnrichedFunctor.obj T.1 ⟨⟨e.toOrderHom 0⟩⟩).obj.property.1
          (EnrichedFunctor.obj T.1 ⟨⟨e.toOrderHom 1⟩⟩).obj.property.1).2
          (preservesCardinalSmallColimits_aleph0_iff.1 (preservesCardinalSmallColimits_vertex
            ((EnrichedFunctor.map ((CatExInfinity.{u, u} Cardinal.aleph0).map e.op T.1)
              ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app _ _))))

/-- `catPerf` is the idempotent complete part of the coherent nerve. -/
theorem isIso_perfPartMap : IsIso perfPartMap.{u} := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun n => (isIso_iff_bijective _).2 ⟨fun S T h => ?_,
    fun ⟨S, hS⟩ => ?_⟩
  · exact Subtype.ext (CoherentNerve.comp_injective (injective_catExInclusion_obj _)
      (fun X Y d => Subtype.val_injective) (congrArg Subtype.val h))
  · obtain ⟨T, rfl⟩ := exists_mapOfEnriched_catExInclusion_eq.{u, u} S
      (fun i =>
        have h := (hS.1 i).1
        have := h.quasicategory
        ⟨h, fun _ => inferInstance,
          hasCardinalSmallColimits_aleph0_iff.2 (hasFiniteColimits_of_stable h)⟩)
      fun e => (FurtherTheorems.PerfectStacks.isExactFunctor_iff_isRightExact
        (hS.1 (SimplexCategory.δ 1 ≫ e)).1 (hS.1 (SimplexCategory.δ 0 ≫ e)).1).1 (hS.2 e)
    exact ⟨⟨T, fun i => (hS.1 i).2⟩, rfl⟩

/-- The point is idempotent complete. -/
theorem isIdempotentComplete_point : IsIdempotentComplete (Δ[0] : SSet.{u}) := fun p =>
  have h := SSet.ZeroCategory.isTerminalCoconeSpace stdSimplex.isTerminalObj₀ p
  ⟨SSet.yonedaEquiv (h.from _), (SSet.ZeroCategory.isZeroVertex_of_isTerminal h _).1⟩

/-- The point, as a vertex of `catPerf`. -/
def catPerfZero : (catPerf.{u} : SSet.{u + 1}) _⦋0⦌ :=
  perfPartMap.app _ ⟨CoherentNerve.vertexOf catExPoint, fun _ => isIdempotentComplete_point⟩

/-- **The point is a zero object** of the ∞-category of small idempotent complete stable
∞-categories. -/
theorem isZeroVertex_catPerfZero : IsZeroVertex (catPerf.{u} : SSet.{u + 1}) catPerfZero :=
  have := isIso_perfPartMap.{u}
  isZeroVertex_app_iso (asIso perfPartMap.{u}) <|
    (isFullInclusion_infinityCat_fullSubcomplex _).isZeroVertex_of_app
      isZeroVertex_vertexOf_catExPoint.{u, u}

end ComplementaryLemmas
