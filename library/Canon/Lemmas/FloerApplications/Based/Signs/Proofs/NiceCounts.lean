/-
Lemmas only: the signed pairs of hat orbits of a based diagram cancel.
-/
import Canon.Lemmas.FloerApplications.Based.NICE.Proofs.NiceShape
import Canon.Lemmas.FloerApplications.Based.Signs.Proofs.HatSquare
import Canon.Lemmas.FloerApplications.Based.Signs.Proofs.PolygonCounts
import Canon.Lemmas.FloerApplications.Based.Sutured.NotTaut.Proofs.PolygonPersistence
import Canon.Lemmas.FloerApplications.Signs.Balanced.Proofs.EndDirections
import Canon.Lemmas.FloerAnalysis.EN.Domain

/-!
# The pairs of a based diagram

At generic paths the signed pairs of hat orbits over every class cancel when the half lines run in
the directions of the signs (Ozsváth and Szabó, proof of Theorem 4.1).

## Main results

* `FarFloer.Based.holdsForGenericPath_hasHatPairSums`: the pairs cancel.
-/

open Set Filter Function HeegaardFloer FloerAnalysis
open FarFloer.Signs (HatOrbit HasEndDirections)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FarFloer.Based

variable {D : BasedDiagram}

/-- The signed pairs of hat orbits over every class cancel. -/
def HasHatPairSums {A : AnalyticData D} (o : Systems A)
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) : Prop :=
  ∀ (x v : D.Generator) (χ : WhitneyClass (TR.lowerTorus D) (TR.upperTorus D) x.1 v.1),
    ∑ᶠ t : {t : Σ y : D.Generator, HatOrbit J x y × HatOrbit J y v //
        juxtapose t.2.1.1.1 t.2.2.1.1 = χ},
      o.diskSign (x := x) (y := t.1.1) J t.1.2.1.1.1 t.1.2.1.2.1 *
        o.diskSign (x := t.1.1) (y := v) J t.1.2.2.1.1 t.1.2.2.2.1 = 0

/-- **The pairs cancel and the square is zero** on generic paths of an admissible diagram, for
every system, from the directions of the half lines. -/
theorem holdsForGenericPath_hasHatPairSums (A : AnalyticData D) (hD : D.IsAdmissible)
    (hend : HasEndDirections D) :
    A.HoldsForGenericPath fun J =>
      ∀ o : Systems A, HasHatPairSums o J ∧ hatSigned o J ∘ₗ hatSigned o J = 0 := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  obtain ⟨N, e, T⟩ := A.toNearlySymmetricData.exists_isStripTarget
  obtain ⟨U, hU, hd, h⟩ := A.toNearlySymmetricData.holdsForGenericPath_forall
    (ι := Fin 1) (P := fun _ => D.IsHatRegular 3)
    fun _ => A.holdsForGenericPath_isHatRegular hp hp'
  refine ⟨U, hU, hd, fun J hJ o => ?_⟩
  have hdir := hend A 3 J hp hp' J.2.1 (h J hJ 0) N e T _ (fun _ hK => hK) o
  exact ⟨fun x v χ => finsum_hatOrbitPairs_eq_zero A T (fun _ hK => hK) o hp hp' J.2.1 (h J hJ 0)
      x v χ (hdir x v χ),
    hatSigned_comp_self_eq_zero A T hp hp' J.2.1 (h J hJ 0) hD o hdir⟩

end FarFloer.Based

end
