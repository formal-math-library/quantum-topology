import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Tangent.CoordinateFunctionals
import Canon.Lemmas.DerivedGeometry.SingularSupport.ZeroLocusClasses

/-!
# Points of the singularities of a derived zero locus

Let `f₁, …, fₘ` be polynomials and `a` a common zero.  A point of the singularities of their derived
zero locus over `a` is a linear relation between the gradients of the `fⱼ` at `a`.  There is only
the zero relation when the locus is smooth of the expected dimension at `a`.

## Main results

* `DerivedGeometry.DG.exists_singularityFunctionals_equiv_relations`: the relations.
* `DerivedGeometry.DG.subsingleton_singularityFunctionals_iff`: smooth points.
-/

universe u

open CategoryTheory CommDGAlgCat MvPolynomial

noncomputable section

namespace DerivedGeometry.DG

variable {k : Type u} [CommRing k] [Algebra ℚ k] {n m : ℕ} (f : Fin m → MvPolynomial (Fin n) k)
  {K : Type u} [CommRing K] [Algebra k K]

variable [IsNoetherianRing k] (a : Fin n → K) (ha : ∀ j, aeval a (f j) = 0)

/-- **The points of the singularities over a point of a derived zero locus** are the linear
relations between the gradients of the equations there. -/
theorem exists_singularityFunctionals_equiv_relations :
    Nonempty (singularityFunctionals (zeroLocusEval f a ha) ≃ₗ[K]
      LinearMap.ker (Fintype.linearCombination K fun j l => aeval a (pderiv l (f j)))) := by
  classical
  obtain ⟨e⟩ := exists_degreeTwoClass_equiv_jacobian f
  let H := (Koszul.algebra f).zeroHomology
  let s : Set (Fin m → H) := Set.range fun l j =>
    Presentation.classMap (Koszul.coordinate f) (pderiv l (f j))
  let c : Fin m → DegreeTwoClass (Koszul.algebra f) := fun j =>
    e (Submodule.Quotient.mk (Pi.single j 1))
  have hc : Fintype.linearCombination H c = e.toLinearMap.comp (Submodule.span H s).mkQ :=
    LinearMap.pi_ext' fun j => LinearMap.ext_ring
      ((Fintype.linearCombination_apply_single H c j (1 : H)).trans (one_smul H (c j)))
  have hsurj : Function.Surjective (Fintype.linearCombination H c) := by
    rw [hc]
    exact e.surjective.comp (Submodule.mkQ_surjective _)
  have hker : LinearMap.ker (Fintype.linearCombination H c) = Submodule.span H s := by
    rw [hc, LinearEquiv.ker_comp, Submodule.ker_mkQ]
  let Φ : singularityFunctionals (zeroLocusEval f a ha) →ₗ[K] (Fin m → K) :=
    { toFun := fun A j => A.1 (c j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hΦ : Function.Injective Φ := fun A B h =>
    singularityFunctionals_ext_of_surjective hsurj (congrFun h)
  refine ⟨(LinearEquiv.ofInjective Φ hΦ).trans (LinearEquiv.ofEq _ _ ?_)⟩
  ext lam
  have key := exists_singularityFunctionals_apply_eq_iff (ev := zeroLocusEval f a ha) hsurj hker lam
  rw [Set.forall_mem_range] at key
  simp only [zeroLocusEval_classMap] at key
  rw [LinearMap.mem_range, LinearMap.mem_ker, Fintype.linearCombination_apply, funext_iff]
  refine (exists_congr fun A => funext_iff).trans (key.trans (forall_congr' fun l => ?_))
  rw [Finset.sum_apply]
  simp [mul_comm]

/-- **Smooth points.** Over a point of a derived zero locus the singularities have one point exactly
when the gradients of the equations are independent there. -/
theorem subsingleton_singularityFunctionals_iff :
    Subsingleton (singularityFunctionals (zeroLocusEval f a ha)) ↔
      LinearIndependent K fun (j : Fin m) (l : Fin n) => aeval a (pderiv l (f j)) := by
  obtain ⟨e⟩ := exists_singularityFunctionals_equiv_relations f a ha
  rw [e.toEquiv.subsingleton_congr, linearIndependent_iff_injective_fintypeLinearCombination,
    ← LinearMap.ker_eq_bot, Submodule.subsingleton_iff_eq_bot]

end DerivedGeometry.DG

end
