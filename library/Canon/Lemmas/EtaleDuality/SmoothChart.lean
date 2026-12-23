import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# Smooth schemes are étale over affine spaces

Every point of a smooth scheme over a field has an affine open neighbourhood that is étale over an
affine space.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace EtaleDuality

/-- Every point of a smooth scheme over a field has an affine open neighbourhood that is étale over
an affine space. -/
theorem exists_etale_affineSpace {F : Type u} [Field F] {X : Scheme.{u}} (s : X ⟶ Spec (.of F))
    [Smooth s] (x : X) :
    ∃ (V : X.Opens) (d : ℕ) (h : V.toScheme ⟶ Spec (.of (MvPolynomial (Fin d) F))),
      x ∈ V ∧ IsAffineOpen V ∧ Etale h ∧
        h ≫ Spec.map (CommRingCat.ofHom MvPolynomial.C) = V.ι ≫ s := by
  obtain ⟨U, hU, V, hV, hx, e, h⟩ := Smooth.exists_isStandardSmooth s x
  obtain rfl : U = ⊤ := by
    ext y
    have : Subsingleton (Spec (.of F)) := inferInstanceAs (Subsingleton (PrimeSpectrum F))
    simpa [Subsingleton.elim y (s x)] using e hx
  have h' : ((Scheme.ΓSpecIso (.of F)).inv ≫ s.appLE ⊤ V e).hom.IsStandardSmooth :=
    RingHom.isStandardSmooth_respectsIso.2 _
      (Scheme.ΓSpecIso (.of F)).symm.commRingCatIsoToRingEquiv h
  obtain ⟨d, g, hg, hg'⟩ := h'.exists_etale_mvPolynomial
  have : Etale (Spec.map (CommRingCat.ofHom g)) := HasRingHomProperty.Spec_iff.2 hg'
  refine ⟨V, d, hV.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom g), hx, hV, inferInstance, ?_⟩
  rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hg, ← hV.isoSpec_hom_fromSpec,
    Category.assoc, ← hU.SpecMap_appLE_fromSpec s hV e]
  simp [IsAffineOpen.fromSpec_top]

end EtaleDuality
