import Canon.AlgebraicGeometry.IndCoh.Singularities.Sanity
import Canon.DerivedGeometry.DG.SingularSupport
import Canon.DerivedGeometry.DG.SingularSupport.Sanity
import Canon.Lemmas.DerivedGeometry.SingularSupport.ZeroLocusClasses

/-!
# Singularities in coordinates and in terms of the tangent complex

The functions on the stack of singularities of the derived zero locus of some polynomials, written
with generators and relations, are the singularity ring of the Koszul algebra of the polynomials.
The singular support for a system of cohomological operators is the canonical one whenever the
operators are the canonical ones.
-/

section

universe u w w'

open CategoryTheory MvPolynomial AlgebraicGeometry.QuasiSmooth DerivedGeometry
open DerivedGeometry.DG hiding zeroSection

namespace RefinedNotions.SingRing

variable {k : Type u} [CommRing k] [Algebra ℚ k] {n m : ℕ} (f : Fin m → MvPolynomial (Fin n) k)

/-- `𝒪(Sing Z)` is the singularity ring of the Koszul algebra of the equations of `Z`: the functions
go to their classes, and the zero sections are the same. -/
theorem exists_equiv_singularityRing [IsNoetherianRing k] :
    ∃ e : SingRing f ≃+* SingularityRing (Koszul.algebra f),
      (∀ a, e (algebraMap (MvPolynomial (Fin n ⊕ Fin m) k) _ (rename Sum.inl a)) =
        algebraMap _ _ (Presentation.classMap (Koszul.coordinate f) a)) ∧
      PrimeSpectrum.comap e.toRingHom ⁻¹' zeroSection f =
        zeroSectionLocus (Koszul.algebra f) := by
  obtain ⟨g⟩ := exists_degreeTwoClass_equiv_jacobian f
  obtain ⟨e, he, he'⟩ := exists_equiv_symmetricAlgebra (Koszul.classMap_surjective f)
    (Koszul.ker_classMap f) g
  refine ⟨e, he, Set.ext fun p => ?_⟩
  rw [Set.mem_preimage, zeroSection, zeroSectionLocus, PrimeSpectrum.mem_zeroLocus,
    PrimeSpectrum.mem_zeroLocus, Set.range_subset_iff, Set.range_subset_iff]
  have hp (j) : algebraMap (MvPolynomial (Fin n ⊕ Fin m) k) (SingRing f) (X (Sum.inr j)) ∈
      (PrimeSpectrum.comap e.toRingHom p).asIdeal ↔ _ := (congrArg (· ∈ p.asIdeal) (he' j)).to_iff
  refine ⟨fun h v => ?_, fun h j => (hp j).2 (h _)⟩
  obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (g.symm v)
  rw [← g.apply_symm_apply v, ← hw, ← Finset.univ_sum_single w, ← Submodule.mkQ_apply, map_sum,
    map_sum, map_sum]
  refine Ideal.sum_mem _ fun j _ => ?_
  rw [← mul_one (w j), ← smul_eq_mul, Pi.single_smul', map_smul, map_smul, map_smul,
    Algebra.smul_def]
  exact Ideal.mul_mem_left _ _ ((hp j).1 (h j))

variable {E : Type w} [Category.{w'} E] [Preadditive E] [HasShift E ℤ]

/-- The singular support for a system of operators is the canonical one if the graded endomorphisms
are, as a module over the functions on the stack of singularities, those of a coherent module. -/
theorem mem_singularSupport_iff (d : CohomologicalOperators f E) (M : d.isCoh.FullSubcategory)
    (F : SemifreeModule (Koszul.algebra f).obj) (hF : F.toDGModule.IsCoherent)
    (e : SingRing f ≃+* SingularityRing (Koszul.algebra f)) (g : GradedEnd M.obj ≃+ TotalHom F F)
    (hg : ∀ r x, letI := d.endModule M.obj; g (r • x) = e r • g x)
    (p : PrimeSpectrum (SingularityRing (Koszul.algebra f))) :
    p ∈ singularSupport F ↔ PrimeSpectrum.comap e.toRingHom p ∈ d.singSupp M := by
  rw [singularSupport_eq_support]
  swap
  · exact hF
  let _ := d.endModule M.obj
  change _ ↔ _ ∈ Module.support (SingRing f) (GradedEnd M.obj)
  rw [Module.mem_support_iff', Module.mem_support_iff']
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨g.symm x, fun r hr h => hx (e r) hr ?_⟩
    rw [← g.apply_symm_apply x, ← hg, h, map_zero]
  · rintro ⟨x, hx⟩
    refine ⟨g x, fun r hr h => ?_⟩
    obtain ⟨r, rfl⟩ := e.surjective r
    exact hx r hr (g.injective ((hg r x).trans (h.trans (map_zero g).symm)))

end RefinedNotions.SingRing

end
