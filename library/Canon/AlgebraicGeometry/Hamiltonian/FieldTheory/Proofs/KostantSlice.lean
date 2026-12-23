/-
The conjecture of Moore and Tachikawa for `SL₂` with the Kostant slice of any triple.
-/
import Canon.AlgebraicGeometry.Hamiltonian.FieldTheory
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Assembly.Theory
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SliceConjugate
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlTwo.KostantSlice
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlTwo.Trinion
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SpecialLinearIntegral

/-!
# The Kostant slice of `SL₂` as the cap

Every principal triple of `𝔰𝔩₂` is conjugate to the standard one, so the field theory of `SL₂`
also has `G` times the Kostant slice of the Killing form as the value of the disc out of the
circle.  Gluing is reduction of the reduced zero locus; the conjecture asks it of the
scheme-theoretic zero fibre.

## Main results

* `GarsideBaxter.MooreTachikawa.exists_isReducedFieldTheory_kostantSlice`: the field theory.
-/

noncomputable section

open CategoryTheory ComplexAlgebraicGroup

namespace GarsideBaxter.MooreTachikawa

/-- For a principal triple of `𝔰𝔩₂` there is a field theory through reduced zero loci that sends
the disc out of the circle to `SL₂` times the Kostant slice of the triple. -/
theorem exists_isReducedFieldTheory_kostantSlice (e h f : _root_.SlTwo.Lie)
    [LieAlgebra.IsSemisimple ℂ _root_.SlTwo.Lie] (hehf : IsPrincipalSl2Triple e h f) :
    ∃ Z : ∀ {M N : BordismB.ClosedOrientedManifold 1}, (M ⟶ N) →
        HamiltonianAlgebra fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦
          specialLinear 2,
      HamiltonianAlgebra.IsReducedFieldTheory Z False ∧
      (∀ {M N : BordismB.ClosedOrientedManifold 1} (W : M ⟶ N),
        Algebra.FiniteType ℂ (Z W).carrier ∧ IsReduced (Z W).carrier) ∧
      ∃ S, HamiltonianAlgebra.IsSliceBundle (kostantSlice hehf) S ∧
        HamiltonianAlgebra.IsCapValue Z S := by
  have := _root_.SlTwo.smooth_functions
  obtain ⟨μ, hμ⟩ := exists_isNormalizedIntegral_specialLinearGroup 2
  obtain ⟨D, -, hD⟩ := exists_trinion_specialLinear
  obtain ⟨Z, hZ, hfin, -, hcap, -⟩ :=
    (D.family hμ).exists_isReducedFieldTheory hμ (D.family_value_cotangent hμ)
  obtain ⟨a, ha⟩ := SlTwo.exists_kostantSlice_eq hehf
  refine ⟨Z, hZ, hfin, D.cap, ?_, isCapValue_iff.2
    (isomorphic_trans (isomorphic_symm (D.family_value_cap hμ)) (isCapValue_iff.1 hcap))⟩
  rw [ha]
  exact isSliceBundle_coadjointImage hD a ⟨inferInstance, e, h, f, hehf, ha.symm⟩

end GarsideBaxter.MooreTachikawa
