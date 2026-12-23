/-
Proof that the refined Bloch invariant is well defined.
-/
import Canon.Hyperbolic.BlochInvariant.Proofs.Cusps
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.Existence
import Canon.Lemmas.FiniteTypeFoundations.RefinedBlochInvariant.Conjugate
import Canon.Lemmas.FiniteTypeFoundations.RefinedBlochInvariant.Existence
import Canon.Lemmas.FiniteTypeFoundations.RefinedBlochInvariant.Independence
import Canon.Hyperbolic.RefinedBlochInvariant.Statements

/-!
# The refined Bloch invariant is well defined: proof

Flattenings of the tetrahedra are decorations of their lifts by vectors of the plane up to sign, so
their class in the extended pre-Bloch group is the value of one linear map on a relative cycle of
the manifold. Degree one fixes that cycle up to boundaries and multiples, and admissible data with
the principal decorations show existence and compare the class with the Bloch invariant.
-/

noncomputable section

namespace Hyperbolic

universe u

/-- The refined Bloch invariant is well defined.

Route: a map of degree one with an idealization exists
(`Hyperbolic.CompleteStructure.exists_admissibleData`), its vertices can be moved to their points at
infinity (`Hyperbolic.IdealizationData.exists_straight`), and it has a strong flattening, from the
principal decorations of the lifts by vectors
(`Hyperbolic.CompleteStructure.IsCuspCoordinates.exists_flattenings`). Departures: in place of
Neumann's homological obstruction, his moves between triangulations and the developing map at the
filled cusps, admissible flattenings are decorations of the lifts
(`FurtherNotions.FilledCusps.exists_framed_cycle`). Near the core of a filled cusp the vectors are
multiplied by the holonomy; as the second homology of an infinite cyclic group is zero, the class is
also that of a cycle of decorated tetrahedra without multipliers
(`FurtherNotions.FilledCusps.exists_decorated_cycle`). The boundary relations of decorated simplices are
lifted five-term relations, so the class is the value of a linear map at a relative cycle of the
manifold (`Hyperbolic.CompleteStructure.IsCuspCoordinates.exists_chain_value`), it lies in the
extended Bloch group (`Hyperbolic.DegreeOneTriangulation.flatteningClass_mem_blochGroup`), and it
depends on the degree alone (`Hyperbolic.DegreeOneTriangulation.flatteningClass_eq`). Without the
integers it is the Bloch invariant
(`Hyperbolic.DegreeOneTriangulation.toPreBloch_flatteningClass`); conjugation uses the transported
data. -/
theorem refinedBlochInvariant_wellDefined_proved {M : Type u} [TopologicalSpace M]
    (S : CompleteStructure M) (hS : S.IsOriented) (hvol : S.volume < ⊤) :
    (∃ (K : OrderedGluing) (ε : Fin K.numTet → ℤ) (f : C(K.Space, CuspCompactification S.Γ)),
      HasDegreeOne K ε f ∧ Nonempty (IdealizationData S.Γ K f)) ∧
    (∀ (K : OrderedGluing) (ε : Fin K.numTet → ℤ) (f : C(K.Space, CuspCompactification S.Γ))
      (D : IdealizationData S.Γ K f), HasDegreeOne K ε f →
      ∃ (R : DegreeOneTriangulation S.Γ) (F : Fin R.gluing.numTet → FlattenedBloch.Flattening),
        R.IsStraightening ε D ∧ R.IsAdmissible F ∧
          FlattenedBloch.IsStrongFlattening R.gluing R.sign F) ∧
    (∀ (R : DegreeOneTriangulation S.Γ) F, R.IsAdmissible F →
      FlattenedBloch.flatteningClass R.sign F ∈ FlattenedBloch.blochGroup) ∧
    (∀ (R R' : DegreeOneTriangulation S.Γ) F F', R.IsAdmissible F → R'.IsAdmissible F' →
      FlattenedBloch.flatteningClass R.sign F = FlattenedBloch.flatteningClass R'.sign F') ∧
    (∀ S' : CompleteStructure M, S.IsConjugate S' →
      ∀ (R : DegreeOneTriangulation S.Γ) (R' : DegreeOneTriangulation S'.Γ) F F',
        R.IsAdmissible F → R'.IsAdmissible F' →
        FlattenedBloch.flatteningClass R'.sign F' = FlattenedBloch.flatteningClass R.sign F) ∧
    (∀ (R : DegreeOneTriangulation S.Γ) F, R.IsAdmissible F →
      FlattenedBloch.toPreBloch (FlattenedBloch.flatteningClass R.sign F) = R.blochClass) ∧
    ∀ (R : DegreeOneTriangulation S.Γ) (D : AdmissibleData S.Γ),
      D.idealization.blochClass = R.blochClass := by
  obtain ⟨k, m, l, g, a, b, hc⟩ := CompleteStructure.exists_isCuspCoordinates hS hvol
  obtain ⟨D₀⟩ := CompleteStructure.exists_admissibleData hS hc
  refine ⟨⟨D₀.gluing, D₀.sign, _, D₀.hasDegreeOne hS hc, ⟨D₀.idealization⟩⟩,
    fun K ε f D hf => ?_,
    fun R F hF => DegreeOneTriangulation.flatteningClass_mem_blochGroup hS hc hF,
    fun R R' F F' hF hF' => DegreeOneTriangulation.flatteningClass_eq hS hc hvol hF hF',
    fun S' hconj R R' F F' hF hF' => ?_,
    fun R F hF => DegreeOneTriangulation.toPreBloch_flatteningClass hF,
    fun R D => (D.blochClass_toDegreeOne hS hc hvol).symm.trans
      (DegreeOneTriangulation.blochClass_eq hS hc hvol _ R)⟩
  · obtain ⟨F, hz, hF⟩ := hf.exists_isStrongFlattening hS hc hvol D
    exact ⟨hf.toDegreeOne hS hc hvol D, F, hf.isStraightening_toDegreeOne hS hc hvol D,
      DegreeOneTriangulation.isAdmissible_of_isStrongFlattening hz hF, hF⟩
  have hS' := hS.of_isConjugate hconj
  have hvol' := CompleteStructure.volume_lt_top_of_isConjugate hconj hvol
  obtain ⟨k', m', l', g', a', b', hc'⟩ := CompleteStructure.exists_isCuspCoordinates hS' hvol'
  obtain ⟨A, hA⟩ := hconj
  obtain ⟨F₀, hz₀, hF₀⟩ :=
    hc.exists_flattenings hS D₀.homeo.continuous D₀.idealization D₀.isOrientation_sign
  have hsign : (D₀.conj hA).sign = D₀.sign := funext fun t => D₀.sign_conj hA t
  have e := IdealizationData.shape_eq_of_point_eq
    ((D₀.hasDegreeOne hS hc).point_toDegreeOne hS hc hvol D₀.idealization)
  have e' := IdealizationData.shape_eq_of_point_eq
    (((D₀.conj hA).hasDegreeOne hS' hc').point_toDegreeOne hS' hc' hvol' (D₀.conj hA).idealization)
  have h : (D₀.toDegreeOne hS hc hvol).IsAdmissible F₀ :=
    DegreeOneTriangulation.isAdmissible_of_isStrongFlattening
      (fun t => (hz₀ t).trans (congrFun e t).symm) hF₀
  have h' : ((D₀.conj hA).toDegreeOne hS' hc' hvol').IsAdmissible F₀ :=
    DegreeOneTriangulation.isAdmissible_of_isStrongFlattening
      (fun t => ((hz₀ t).trans (D₀.shape_conj hA t).symm).trans (congrFun e' t).symm) (by
        show FlattenedBloch.IsStrongFlattening D₀.gluing (D₀.conj hA).sign F₀
        rwa [hsign])
  exact (DegreeOneTriangulation.flatteningClass_eq hS' hc' hvol' hF' h').trans
    ((congrArg (FlattenedBloch.flatteningClass · F₀) hsign).trans
      (DegreeOneTriangulation.flatteningClass_eq hS hc hvol h hF))

end Hyperbolic
