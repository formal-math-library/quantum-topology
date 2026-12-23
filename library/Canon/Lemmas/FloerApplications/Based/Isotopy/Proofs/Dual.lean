/-
Lemmas only: interchanging the families of circles keeps the hat groups of based diagrams.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.DualData
import Canon.Lemmas.FloerApplications.Based.Isotopy.Slide
import Canon.Lemmas.FloerApplications.Based.Signs.Finger.Proofs.Pair
import Canon.Lemmas.FloerApplications.Based.Signs.Proofs.TriangleSystems
import Canon.Lemmas.FloerApplications.Signs.Dual.Count
import Canon.Lemmas.FloerApplications.Signs.Dual.Transpose
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.Dual.Basic

/-!
# Interchanged families and the hat groups

For the reversed path a system of the interchanged based diagram turns into one of the diagram
whose signed hat counts are the transposed ones up to signs of the sources.  As the counts square
to zero on admissible diagrams, the hat groups are the same, so based diagrams whose interchanged
diagrams have the same hat groups have the same hat groups themselves.

## Main results

* `FarFloer.Based.exists_turned_hatGroup_addEquiv`: one diagram.
* `FarFloer.Based.hasSameHatGroups_of_dual`: two diagrams.
-/

open Set Function Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open FarFloer.Signs (revPath revPath_revPath swapPoint turnedOrientation
  isNearlySymmetricPathFor_revPath)
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Based

variable {D : BasedDiagram}

/-- A class is counted by the hat differential exactly when the turned one is. -/
theorem isHatClass_classEquiv_iff {x y : D.Generator}
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y) :
    IsHatClass D.dual (swapPoint _ _ y) (swapPoint _ _ x) (Duality.classEquiv φ) ↔
      IsHatClass D x y φ := by
  refine and_congr (forall_congr' fun μ => iff_congr (Duality.hasClassMaslovIndex_classEquiv_iff
    (fun p p' => SymmetricProductSpace.mk_eq_mk_iff p p') D.isCurveFamily_lower
    D.isCurveFamily_upper D.transverse φ μ) Iff.rfl) ?_
  exact forall_congr' fun i => forall_congr' fun n =>
    iff_congr (Duality.hasClassMultiplicity_classEquiv_iff φ n) Iff.rfl

/-- **A system turned.**  A system of the interchanged diagram gives one of the diagram with the
same hat groups for the reversed path, where its count squares to zero. -/
theorem exists_turned_hatGroup_addEquiv (A : AnalyticData D) (o : Systems (dualData A)) :
    ∃ o' : Systems A, ∀ J, A.IsPath J →
      hatSigned o (revPath J) ∘ₗ hatSigned o (revPath J) = 0 →
        Nonempty (hatGroup o' J ≃+ hatGroup o (revPath J)) := by
  classical
  let E := D.dual
  obtain ⟨F, hF⟩ := exists_framedTori E.isCurveFamily_lower E.isCurveFamily_upper E.transverse
    (fun k => contMDiff_circle_angle (E.lower_isSmoothEmbedding k))
    (fun k => contMDiff_circle_angle (E.upper_isSmoothEmbedding k))
  have h' : MapsTo revPath {K | A.IsPath K} {K | (dualData A).IsPath K} := fun K hK =>
    isNearlySymmetricPathFor_revPath hK
  have h𝒥 : ∀ K ∈ {K | (dualData A).IsPath K}, IsTamedPath (torus (range ∘ E.lower))
      (torus (range ∘ E.upper)) K := fun K hK => isTamedPath_of_isPath hK
  obtain ⟨s, hs⟩ := Signs.exists_signs_signedCount_turnedOrientation o hF h𝒥 h'
  refine ⟨turnedOrientation o hF h𝒥 h', fun J hJ hsq => ?_⟩
  have hrev : revPath (revPath J) = J := revPath_revPath J
  let g : ↥(univ : Set D.Generator) ≃ ↥(univ : Set E.Generator) :=
    (Equiv.Set.univ _).trans ((swapPoint _ _).trans (Equiv.Set.univ _).symm)
  have := E.finite_generator
  have := D.finite_generator
  have hent := fun x y : ↥(univ : Set E.Generator) =>
    hs (revPath J) (h' hJ) (hrev.symm ▸ hJ) x.1 y.1 (IsHatClass E x y)
      (IsHatClass D (swapPoint _ _ y.1) (swapPoint _ _ x.1))
      fun φ => isHatClass_classEquiv_iff (D := E) φ
  refine Signs.nonempty_homology_addEquiv_of_transpose g (fun x => s x.1)
    (LinearMap.congr_fun hsq) (fun x y hne => (hent x y).2 ?_) fun x y => ?_
  · rwa [← hatSigned_single_apply]
  · have h := (hent (g x) (g y)).1
    rw [hrev] at h
    exact ((hatSigned_single_apply (E := D) (A := A) (turnedOrientation o hF h𝒥 h')
      J y x).trans h).trans
      (congrArg (_ * ·) (hatSigned_single_apply o (revPath J) (g x) (g y)).symm)

/-- Partners of the interchanged diagrams give partners. -/
theorem hasHatPartners_of_dual {P Q : BasedDiagram} (hP : HasHatSquareZero P.dual)
    (hQ : HasHatSquareZero Q) (h : HasHatPartners P.dual Q.dual) : HasHatPartners P Q := by
  intro A A' o'
  obtain ⟨od', hod'⟩ := exists_turned_hatGroup_addEquiv (D := Q.dual) (dualData A') o'
  obtain ⟨od, hd⟩ := h (dualData A) (dualData A') od'
  obtain ⟨o, ho⟩ := exists_turned_hatGroup_addEquiv A od
  have hd' : A'.HoldsForGenericPath fun J' => (dualData A).HoldsForGenericPath fun K =>
      Nonempty (hatGroup od' (revPath J') ≃+ hatGroup od K) :=
    Duality.holdsForGenericPath_reverse hd
  refine ⟨o, NearlySymmetricData.HoldsForGenericPath.mono
    (NearlySymmetricData.HoldsForGenericPath.and hd' (hQ A')).and_isPath
    fun J' ⟨⟨hJ', hsq'⟩, hJ'p⟩ => ?_⟩
  have hin : A.HoldsForGenericPath fun J => Nonempty (hatGroup od' (revPath J') ≃+
        hatGroup od (revPath J)) ∧ hatSigned od (revPath J) ∘ₗ hatSigned od (revPath J) = 0 :=
    Duality.holdsForGenericPath_reverse (NearlySymmetricData.HoldsForGenericPath.and hJ'
      (NearlySymmetricData.HoldsForGenericPath.mono (hP (dualData A)) fun _ h => h od))
  refine NearlySymmetricData.HoldsForGenericPath.mono hin.and_isPath
    fun J ⟨⟨⟨e⟩, hsqJ⟩, hJp⟩ => ?_
  obtain ⟨e1⟩ := ho J hJp hsqJ
  have e2 := hod' (revPath J') (isNearlySymmetricPathFor_revPath hJ'p)
    ((congrArg (fun K => hatSigned o' K ∘ₗ hatSigned o' K = 0) (revPath_revPath J')).mpr
      (hsq' o'))
  obtain ⟨e2⟩ := (congrArg (fun K => Nonempty (_ ≃+ hatGroup o' K)) (revPath_revPath J')).mp e2
  exact ⟨e2.symm.trans (e.trans e1.symm)⟩

/-- **Interchanged families.**  Admissible based diagrams whose interchanged diagrams have the
same hat groups have the same hat groups themselves, the counts squaring to zero. -/
theorem hasSameHatGroups_of_dual (hsq : ∀ D : BasedDiagram, D.IsAdmissible → HasHatSquareZero D)
    (P Q : BasedDiagram) (hP : P.IsAdmissible) (hQ : Q.IsAdmissible)
    (h : HasSameHatGroups P.dual Q.dual) : HasSameHatGroups P Q :=
  ⟨hasHatPartners_of_dual (hsq _ (BasedDiagram.isAdmissible_dual hP)) (hsq _ hQ) h.1,
    hasHatPartners_of_dual (hsq _ (BasedDiagram.isAdmissible_dual hQ)) (hsq _ hP) h.2⟩

end FarFloer.Based

end
