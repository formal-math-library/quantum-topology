/-
The groups of the coherent systems of a based diagram, compared between diagrams.
-/
import Canon.HeegaardFloer.Holomorphic.Orientation
import Canon.Lemmas.FloerApplications.Based.HAT.DiagramCurves
import Canon.Lemmas.FloerApplications.Based.ISO.Chain
import Canon.Lemmas.FloerApplications.Based.Isotopy.SmallMoves
import Canon.Lemmas.FloerApplications.Signs.Triangular.Matching
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists

/-!
# Hat groups of systems of orientations

On a based diagram the signed hat complex counts the classes of index one without multiplicity at
the basepoints.  Two diagrams have the same hat groups when, for all data, every system on either
has one on the other with isomorphic homology for generic paths, the system being chosen before
the paths.  This relation is symmetric and transitive, so it can be traced through isotopies as
soon as diffeomorphisms keep it.

## Main definitions

* `FarFloer.Based.IsHatClass`, `FarFloer.Based.hatGroup`: the classes and the group.
* `FarFloer.Based.HasSameHatGroups`: the relation.

## Main results

* `FarFloer.Based.isMoveRelation_hasSameHatGroups`: it can be traced through isotopies.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis

noncomputable section

namespace FarFloer.Based

/-- A class counted by the hat differential: of index one and no other, and of multiplicity zero
at every basepoint. -/
def IsHatClass (D : BasedDiagram) (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y) : Prop :=
  (∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ ↔ μ = 1) ∧
    ∀ i n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ n ↔ n = 0

/-- The coherent systems for analytic data of a based diagram. -/
abbrev Systems {D : BasedDiagram} (A : AnalyticData D) : Type :=
  CoherentOrientation {J | A.IsPath J} (torus (range ∘ D.lower)) (torus (range ∘ D.upper))

/-- The homology over the integers of the signed hat complex of a system. -/
abbrev hatGroup {D : BasedDiagram} {A : AnalyticData D} (o : Systems A)
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) :
    ModuleCat ℤ :=
  o.signedHomology J (IsHatClass D) univ

/-- Every system of the second diagram has one on the first with the same group for generic
paths. -/
def HasHatPartners (P Q : BasedDiagram) : Prop :=
  ∀ (A : AnalyticData P) (A' : AnalyticData Q) (o' : Systems A'), ∃ o : Systems A,
    A'.HoldsForGenericPath fun J' => A.HoldsForGenericPath fun J =>
      Nonempty (hatGroup o' J' ≃+ hatGroup o J)

/-- The two diagrams have the same hat groups: each has partners for the systems of the other. -/
def HasSameHatGroups (P Q : BasedDiagram) : Prop :=
  HasHatPartners P Q ∧ HasHatPartners Q P

/-- Every based diagram has analytic data. -/
theorem nonempty_analyticData (D : BasedDiagram) : Nonempty (AnalyticData D) := by
  obtain ⟨B, V, g, hWB, hmeet, hV, hJ⟩ := Diag.exists_analyticData
    (Diag.isCurveFamily_of_isSmoothEmbedding D.lower_isSmoothEmbedding D.lower_disjoint)
    (Diag.isCurveFamily_of_isSmoothEmbedding D.upper_isSmoothEmbedding D.upper_disjoint)
    D.transverse (finite_range D.w)
    (disjoint_left.2 (by
      rintro _ ⟨m, rfl⟩ h
      exact D.w_notMem m (by rwa [← iUnion_union_distrib])))
  exact ⟨⟨⟨B, V, g, hJ.elim fun _ h => h.1, hmeet⟩, hV, fun m => hWB (mem_range_self m)⟩⟩

/-- A property implied by a generic one is generic. -/
theorem NearlySymmetricData.HoldsForGenericPath.mono {D : BasedDiagram}
    {A : NearlySymmetricData D}
    {P P' : (ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) → Prop}
    (h : A.HoldsForGenericPath P) (hPP : ∀ J, P J → P' J) : A.HoldsForGenericPath P' :=
  let ⟨G, hG, hd, hP⟩ := h
  ⟨G, hG, hd, fun J hJ => hPP _ (hP J hJ)⟩

/-- A generic property may be taken together with being a path of the data. -/
theorem NearlySymmetricData.HoldsForGenericPath.and_isPath {D : BasedDiagram}
    {A : NearlySymmetricData D}
    {P : (ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) → Prop}
    (h : A.HoldsForGenericPath P) : A.HoldsForGenericPath fun J => P J ∧ A.IsPath J :=
  let ⟨G, hG, hd, hP⟩ := h
  ⟨G, hG, hd, fun J hJ => ⟨hP J hJ, A.nearlySymmetricPaths_eq.le J.2⟩⟩

/-- Partners compose through a middle diagram. -/
theorem HasHatPartners.trans {P Q S : BasedDiagram} (h : HasHatPartners P Q)
    (h' : HasHatPartners Q S) : HasHatPartners P S := fun A A'' o'' => by
  obtain ⟨A'⟩ := nonempty_analyticData Q
  obtain ⟨o', hiso'⟩ := h' A' A'' o''
  obtain ⟨o, hiso⟩ := h A A' o'
  refine ⟨o, NearlySymmetricData.HoldsForGenericPath.mono hiso' fun J'' hJ'' => ?_⟩
  obtain ⟨J', hJ', ⟨e⟩⟩ := A'.exists_of_holdsForGenericPath hiso hJ''
  exact NearlySymmetricData.HoldsForGenericPath.mono hJ' fun J ⟨f⟩ => ⟨e.trans f⟩

/-- The signed differential of the hat complex. -/
abbrev hatSigned {D : BasedDiagram} {A : AnalyticData D} (o : Systems A)
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) :
    (↥(univ : Set D.Generator) →₀ ℤ) →ₗ[ℤ] (↥(univ : Set D.Generator) →₀ ℤ) :=
  o.signedDifferential J (IsHatClass D) univ

/-- The relation can be traced through isotopies once diffeomorphisms keep it. -/
theorem isMoveRelation_hasSameHatGroups
    (hdiff : ∀ (P Q : BasedDiagram) (e : P.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface),
      P.IsAdmissible → Q.IsAdmissible → P.IsPointedDiffeomorphism Q e → HasSameHatGroups P Q) :
    Isotopy.IsMoveRelation HasSameHatGroups where
  symm h := h.symm
  trans h h' := ⟨h.1.trans h'.1, h'.2.trans h.2⟩
  diffeomorphism e hP hQ he := hdiff _ _ e hP hQ he

end FarFloer.Based

end
