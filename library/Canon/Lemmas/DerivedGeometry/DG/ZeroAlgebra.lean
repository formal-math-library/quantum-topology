import Canon.DerivedGeometry.DG.ModuleMaps
import Canon.InfinityCat.LaxSymmetricMonoidalFunctor
import Canon.Lemmas.DerivedGeometry.DG.ZeroTuples
import Canon.Lemmas.DerivedGeometry.QCohInitialPoint
import Canon.Lemmas.InfinityCat.CoherentVertices

/-!
# The zero algebra

The tuples of modules without generators over one algebra form a commutative algebra, whose
underlying module is zero.

## Main results

* `DerivedGeometry.exists_zeroAlgebra`
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory Limits
  InfinityCat DerivedGeometry.Koszul

namespace DerivedGeometry

/-- The zero complexes form a commutative algebra. -/
theorem exists_zeroAlgebra {k : Type u} [CommRing k]
    (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    ∃ s : NFin.{u + 1} ⟶ (Mod (algebraVertex R) : SSet.{u + 1}),
      s ≫ modProj (algebraVertex R) = 𝟙 _ ∧
      (∀ e, NFin.IsInertEdge e → IsCoCartesianEdge (modProj (algebraVertex R)) (s.app _ e)) ∧
      s.app _ (NFin.pt 1) = (moduleObject R (zeroSemifree R)).1 := by
  have sq := Prestack.isPullback_mod (algebraVertex R)
  obtain ⟨s, hs₁, hs₂⟩ := sq.exists_lift (lift (SSet.const (algebraVertex R)) (𝟙 _) ≫ zeroTuples k)
    (𝟙 NFin.{u + 1}) (by rw [Category.assoc, zeroTuples_proj, Category.comp_id, Category.id_comp])
  refine ⟨s, hs₂, fun e he => IsCoCartesianEdge.of_isPullback sq ?_, Subtype.ext ?_⟩
  · refine (congrArg (fun φ => IsCoCartesianEdge _ (φ.app (op ⦋1⦌) e)) hs₁).mpr
      (isCoCartesianEdge_zeroTuples k _ fun j => ?_)
    obtain ⟨i, hi, hu⟩ := he j
    exact ⟨i, Finset.ext fun a => ⟨fun h => Finset.mem_singleton.2 (hu a (mem_fibre.1 h)),
      fun h => mem_fibre.2 (Finset.mem_singleton.1 h ▸ hi)⟩⟩
  · refine (congrArg (fun φ => φ.app (op ⦋0⦌) (NFin.pt 1)) hs₁).trans ?_
    exact CoherentNerve.eq_vertexOf_obj (C := (moduleTuples k).Obj) _

end DerivedGeometry
