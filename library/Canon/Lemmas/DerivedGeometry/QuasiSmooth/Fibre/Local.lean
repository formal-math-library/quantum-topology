import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Fibre.Construction
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Koszul.SmoothClassical
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Localisation.Presentation

/-!
# A quasi-smooth algebra is locally a derived fibre

Near every prime of `H₀` of a quasi-smooth semifree algebra, with `H₀` of finite type over a
Noetherian ring, the localisation at some cycle is the derived fibre over `0` of a polynomial map
of affine spaces.

* `DerivedGeometry.Localisation.exists_derivedFibrePresentation_near`.
-/

universe u

open CategoryTheory CommDGAlgCat

namespace DerivedGeometry.Localisation

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- A localisation of a semifree algebra is semifree. -/
theorem isSemifree_algebra {A : CommDGAlgCat.{u} k} (a : A.zeroCycles) (hA : IsSemifree A) :
    IsSemifree (algebra a) :=
  CellExtension.isSemifree_total _ (CellExtension.isSemifree_total _ hA)

/-- **Near every prime a quasi-smooth algebra is the derived fibre over `0` of a map of affine
spaces.** -/
theorem exists_derivedFibrePresentation_near [IsNoetherianRing k]
    (A : {A : CommDGAlgCat.{u} k // IsSemifree A}) [Algebra.FiniteType k A.1.zeroHomology]
    (hA : DGModule.IsPerfectOfTorAmplitude (DG.differentials A.1) 0 1)
    (p : Ideal A.1.zeroHomology) [p.IsPrime] :
    ∃ a : A.1.zeroCycles, A.1.toZeroHomology a ∉ p ∧
      ∃ (n m : ℕ) (f : Fin m → MvPolynomial (Fin n) k)
        (θ : MvPolynomial (Fin n) k →ₐ[k] (algebra a).zeroHomology),
        Nonempty (DerivedFibrePresentation f ⟨algebra a, isSemifree_algebra a A.2⟩ θ) := by
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree A.2
  have : IsNoetherianRing A.1.zeroHomology := Algebra.FiniteType.isNoetherianRing k _
  obtain ⟨n, π, hπ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1
    (inferInstance : Algebra.FiniteType k A.1.zeroHomology)
  choose x hx using fun l =>
    (Ideal.Quotient.mk_surjective : Function.Surjective A.1.toZeroHomology) (π (MvPolynomial.X l))
  have hclass : Function.Surjective (Presentation.classMap x) := by
    rw [show Presentation.classMap x = π from MvPolynomial.algHom_ext fun l => by
      show A.1.toZeroHomology (MvPolynomial.aeval x (MvPolynomial.X l)) = _
      rw [MvPolynomial.aeval_X]
      exact hx l]
    exact hπ
  obtain ⟨a, ha, M, f, φ, -, hφ⟩ := exists_koszul_map_near G x hA hclass p
  obtain ⟨hinj, hsurj⟩ :=
    Koszul.homology_bijective_of_hasAcyclicLinearFibre (generators a G) hφ
  exact ⟨a, ha, _, M, f, _, Koszul.nonempty_derivedFibrePresentation f
    ⟨algebra a, isSemifree_algebra a A.2⟩ φ hinj hsurj⟩

end DerivedGeometry.Localisation
