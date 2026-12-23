import Canon.Lemmas.DerivedGeometry.Laft.KoszulSpec

/-!
# Spectra of polynomial rings are locally almost of finite type

The polynomials in finitely many variables, as an animated algebra without higher homotopy, are
equivalent to the semifree algebra on the variables.

## Main results

* `DerivedGeometry.Koszul.isLocallyAlmostOfFiniteType_spec_mvPolynomial`
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat CommDGAlgCat DerivedGeometry.Prestack

noncomputable section

namespace DerivedGeometry.Koszul

/-- **Spectra of polynomial rings in finitely many variables are locally almost of finite type.** -/
theorem isLocallyAlmostOfFiniteType_spec_mvPolynomial (k : Type u) [CommRing k] [Algebra ℚ k]
    (n : ℕ) :
    IsLocallyAlmostOfFiniteType (Spec ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (CommAlgCat.of k (MvPolynomial (Fin n) k))))) := by
  have := animatedAlgebras.quasicategory k
  let B := CommAlgCat.of k (MvPolynomial (Fin n) k)
  obtain ⟨φ, hφ⟩ := exists_isHomologyBijective_variableAlgebra (A := (resolvedObj k B).1)
    (fun q hq x hx hdx => (mem_homogeneousBoundaries_resolvedObj B hq ⟨x, hx, hdx⟩).imp
      fun _ h => h.2)
    (AlgEquiv.ofBijective (resolvedZeroProj B) (bijective_resolvedZeroProj B)).symm
  have h := (isLocallyAlmostOfFiniteType_spec_iff (R := semifreeVariables k n)
    (S := resolvedObj k B) hφ).1 (isLocallyAlmostOfFiniteType_spec_variableAlgebra n)
  obtain ⟨e, he⟩ := (areNaturallyEquivalent_resolvedPoints_toAnimated k).exists_edge
    (nerveEquiv.symm B)
  obtain ⟨I⟩ := he.nonempty_invStruct
  rw [← resolvedPoints_app_vertex] at h
  exact isLocallyAlmostOfFiniteType_spec_of_invStruct I h

end DerivedGeometry.Koszul

end
