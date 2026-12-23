/-
Lemmas only: partners from one pair of regular paths.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.SamePaths

/-!
# Partners from one pair of paths

On admissible based diagrams the groups of a system do not depend on the regular path or the
data, once the system is continued to all tamed paths.  So partners at one pair of regular paths
for one choice of data give partners.

## Main results

* `FarFloer.Based.nonempty_hatGroup_equiv_of_extension`: one extension, any data and paths.
* `FarFloer.Based.hasHatPartners_of_regular_pair`: partners from one pair of paths.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open FarFloer.Signs (restrictPaths)

noncomputable section

namespace FarFloer.Based

/-- **One extension, any data and paths**: systems of two choices of data that give the discs the
signs of one system for all tamed paths have the same groups at regular paths. -/
theorem nonempty_hatGroup_equiv_of_extension {D : BasedDiagram} (hD : D.IsAdmissible)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) {A A₂ : AnalyticData D} (o : Systems A)
    (o₂ : Systems A₂)
    (õ : CoherentOrientation
      {J | IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J}
      (torus (range ∘ D.lower)) (torus (range ∘ D.upper)))
    {J J₂ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : A.IsPath J) (hJ₂ : A₂.IsPath J₂) (hr : D.IsHatRegular p J) (hr₂ : D.IsHatRegular p J₂)
    (hõ : ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : SymmetricProductSpace D.Surface D.d) y)
      (O : Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
      õ.diskSign J φ O = o.diskSign J φ O)
    (hõ₂ : ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : SymmetricProductSpace D.Surface D.d) y)
      (O : Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
      õ.diskSign J₂ φ O = o₂.diskSign J₂ φ O) :
    Nonempty (hatGroup o J ≃+ hatGroup o₂ J₂) := by
  have key : ∀ A' : AnalyticData D, ∀ K K', A'.IsPath K → A'.IsPath K' →
      D.IsHatRegular p K → D.IsHatRegular p K' →
      Nonempty (FarFloer.CyclesModBoundaries (Signs.weightedDifferential õ (fun _ _ _ => 1) K)
        ≃ₗ[ℤ] FarFloer.CyclesModBoundaries
          (Signs.weightedDifferential õ (fun _ _ _ => 1) K')) :=
    fun A' K K' hK hK' hk hk' =>
      Signs.nonempty_cyclesModBoundaries_equiv_of_isHatRegular (A := A')
        (P := fun _ _ _ => True) hD hp hp' (fun _ h => isTamedPath_of_isPath h) õ _
        (fun _ _ _ _ _ _ _ => (one_mul 1).symm) (fun _ _ _ _ _ => trivial)
        (fun _ _ _ _ _ => trivial) hK hK' hk hk'
  obtain ⟨e⟩ := nonempty_hatGroup_equiv_weighted o õ hõ (Signs.finite_hatOrbit A hp hp' hD hJ hr)
  obtain ⟨e₂⟩ :=
    nonempty_hatGroup_equiv_weighted o₂ õ hõ₂ (Signs.finite_hatOrbit A₂ hp hp' hD hJ₂ hr₂)
  obtain ⟨L, hL, hL₂, hLr⟩ := A.exists_common_path A₂ _
    fun A'' _ => A''.holdsForGenericPath_isHatRegular (p := p) hp hp'
  exact ⟨((e.trans (key A J L hJ hL hr hLr).some.toAddEquiv).trans
    (key A₂ L J₂ hL₂ hJ₂ hLr hr₂).some.toAddEquiv).trans e₂.symm⟩

/-- **Partners from one pair of paths.**  When for one choice of data and one pair of regular
paths every system of the second diagram has one on the first with the same group, the diagram
has partners. -/
theorem hasHatPartners_of_regular_pair {P Q : BasedDiagram} (hP : P.IsAdmissible)
    (hQ : Q.IsAdmissible) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    {A₁ : AnalyticData P} {A₁' : AnalyticData Q}
    {L : EndomorphismPath 𝓘(ℝ, Fin P.d → ℂ) (SymmetricProductSpace P.Surface P.d)}
    {L' : EndomorphismPath 𝓘(ℝ, Fin Q.d → ℂ) (SymmetricProductSpace Q.Surface Q.d)}
    (hL : A₁.IsPath L) (hL' : A₁'.IsPath L') (hr : P.IsHatRegular p L) (hr' : Q.IsHatRegular p L')
    (h : ∀ o' : Systems A₁', ∃ o : Systems A₁, Nonempty (hatGroup o' L' ≃+ hatGroup o L)) :
    HasHatPartners P Q := by
  intro A A' o'
  obtain ⟨õ', hõ'⟩ := exists_tamed_extension o'
  obtain ⟨o₁, ⟨e⟩⟩ := h (restrictPaths õ' (paths_subset_tamed A₁'))
  obtain ⟨õ, hõ⟩ := exists_tamed_extension o₁
  refine ⟨restrictPaths õ (paths_subset_tamed A), ?_⟩
  refine NearlySymmetricData.HoldsForGenericPath.mono
    (NearlySymmetricData.HoldsForGenericPath.and_isPath
      (A'.holdsForGenericPath_isHatRegular (p := p) hp hp')) fun J' ⟨hJ'r, hJ'⟩ => ?_
  refine NearlySymmetricData.HoldsForGenericPath.mono
    (NearlySymmetricData.HoldsForGenericPath.and_isPath
      (A.holdsForGenericPath_isHatRegular (p := p) hp hp')) fun J ⟨hJr, hJ⟩ => ?_
  obtain ⟨e₁⟩ := nonempty_hatGroup_equiv_of_extension hQ hp hp' o'
    (restrictPaths õ' (paths_subset_tamed A₁')) õ' hJ' hL' hJ'r hr' (hõ' J' hJ')
    fun x y φ O => Signs.diskSign_eq_of_sign_eq (o := restrictPaths õ' (paths_subset_tamed A₁'))
      hL' (paths_subset_tamed A₁' hL') (fun _ _ _ _ => rfl) O
  obtain ⟨e₂⟩ := nonempty_hatGroup_equiv_of_extension hP hp hp' o₁
    (restrictPaths õ (paths_subset_tamed A)) õ hL hJ hr hJr (hõ L hL)
    fun x y φ O => Signs.diskSign_eq_of_sign_eq (o := restrictPaths õ (paths_subset_tamed A))
      hJ (paths_subset_tamed A hJ) (fun _ _ _ _ => rfl) O
  exact ⟨(e₁.trans e).trans e₂⟩

end FarFloer.Based

end
