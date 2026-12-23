import Canon.Lemmas.DerivedGeometry.AnimatedDG.ResolvedPoints
import Canon.Lemmas.DerivedGeometry.Cells.PolynomialExtension
import Canon.Lemmas.DerivedGeometry.Postnikov.Comparison
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues

/-!
# Fibres over discrete dg algebras

A dg algebra that is concentrated in degree zero is its algebra of cycles of degree zero, and the
animated algebra of its resolution is the discrete animated algebra of that algebra.  So a map of
left fibrations that is a weak equivalence on the fibres over ordinary algebras is one over the
animated algebras of dg algebras concentrated in degree zero.

## Main results

* `DerivedGeometry.isWeakEquivalence_fibre_resolvedPoint_of_discrete`
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat CommDGAlgCat
open SSet (overFibreMap leftFibrations)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]
  {X Y : Over (animatedAlgebras k : SSet.{u + 1})}

/-- **Fibres over discrete dg algebras are fibres over ordinary algebras.** -/
theorem isWeakEquivalence_fibre_resolvedPoint_of_discrete (hX : leftFibrations X.hom)
    (hY : leftFibrations Y.hom) (f : X ⟶ Y)
    (h : ∀ R : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence (overFibreMap f
      ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm R))))
    {B : CommDGAlgCat.{u} k} (hB : ∀ i ≠ 0, B.obj.deg i = ⊥) :
    HigherCat.IsWeakEquivalence (overFibreMap f (resolvedPoint B)) := by
  have := animatedAlgebras.quasicategory k
  have hmem : ∀ x : B.obj.carrier, x ∈ zeroCycles B := by
    intro x
    have hx : x ∈ B.obj.deg 0 := by
      classical
      rw [← DirectSum.sum_support_decompose B.obj.deg x]
      refine sum_mem fun i _ => ?_
      by_cases hi : i = 0
      · subst hi
        exact Submodule.coe_mem _
      · rw [(Submodule.eq_bot_iff _).1 (hB i hi) _ (Submodule.coe_mem _)]
        exact zero_mem _
    exact ⟨hx, (Submodule.eq_bot_iff _).1 (hB (0 - 1) (by decide)) _ (B.obj.d_mem hx)⟩
  let R := CommAlgCat.of k (zeroCycles B)
  let g : ofAlgebra k (zeroCycles B) ⟶ B := ofZeroCyclesHom (AlgHom.id k (zeroCycles B))
  refine (isWeakEquivalence_fibre_resolvedPoint_iff hX hY f
    (fun i hi => (Submodule.eq_bot_iff _).2 fun a ha => eq_zero_of_mem_degreeZeroDeg hi.ne ha)
    (fun i hi => hB i hi.ne) g (fun x => ⟨⟨x, hmem x⟩, rfl⟩)
    (fun a ha _ => ⟨0, map_zero _, (map_zero _).trans (Subtype.ext ha).symm⟩)).1 ?_
  obtain ⟨e, he⟩ := (areNaturallyEquivalent_resolvedPoints_toAnimated k).exists_edge
    (nerveEquiv.symm R)
  have hv : (resolvedPoints k ≫ toAnimated k).app (op ⦋0⦌) (nerveEquiv.symm R) =
      resolvedPoint (ofAlgebra k (zeroCycles B)) :=
    congrArg (fun v => (toAnimated k).app _ ((CoherentNerve.ofNerve _).app _ v))
      (ComposableArrows.ext₀ rfl)
  rw [← hv]
  exact (SSet.isWeakEquivalence_fibre_iff_of_isInvertibleEdge hX hY f.left (Over.w f) e he).2 (h R)

end DerivedGeometry
