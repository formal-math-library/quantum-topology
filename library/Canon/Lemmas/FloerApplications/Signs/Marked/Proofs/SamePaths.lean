/-
Lemmas only: every rigid marked diagram has the same groups of the levels as itself.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.Continuation
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.SameData

/-!
# Independence of path and data

On a rigid marked diagram the groups of the levels over the integers depend neither on the
regular path nor on the choice of analytic data.

## Main results

* `FarFloer.Signs.nonempty_lineGroup_addEquiv_of_isRigid`: any two paths of one data regular for
  the hat complex.
* `FarFloer.Signs.hasSameLineGroups_self`: any two choices of data.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.BP
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FarFloer.Signs

/-- **Independence of the path** on a rigid marked diagram: paths regular for the hat complex give
the same groups. -/
theorem nonempty_lineGroup_addEquiv_of_isRigid {P : MarkedDiagram} (hR : IsRigid P.1 P.2)
    {A : AnalyticData P.1} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (o : CoherentOrientation {J | A.IsPath J} (torus (range ∘ P.1.lower))
      (torus (range ∘ P.1.upper)))
    {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin P.1.d → ℂ) (SymmetricProductSpace P.1.Surface P.1.d)}
    (hJ₀ : A.IsPath J₀) (hr₀ : P.1.IsHatRegular p J₀)
    (hJ₁ : A.IsPath J₁) (hr₁ : P.1.IsHatRegular p J₁)
    {L : P.1.Generator → ℤ} (hL : P.1.IsLevel P.2 L) (b : ℤ) :
    Nonempty (lineGroup P.1 P.2 o J₀ L b ≃+ lineGroup P.1 P.2 o J₁ L b) :=
  nonempty_lineGroup_addEquiv_of_paths P.2 A hp hp' hR.isAdmissible
    (fun _ hq => hR.vanishes.mem_offCurves hq) hJ₀ hr₀ hJ₁ hr₁ o hL b

/-- **Every rigid marked diagram has the same groups as itself**: neither the path nor the data
matter. -/
theorem hasSameLineGroups_self (P : MarkedDiagram) (hR : IsRigid P.1 P.2) :
    HasSameLineGroups P P :=
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  hasSameLineGroups_self_of_paths (p := 3) (by norm_num) (by simp)
    fun _ o _ _ hJ₀ hr₀ hJ₁ hr₁ _ hL b =>
      nonempty_lineGroup_addEquiv_of_isRigid hR (by norm_num) (by simp) o hJ₀ hr₀.isHatRegular hJ₁
        hr₁.isHatRegular hL b

end FarFloer.Signs

end
