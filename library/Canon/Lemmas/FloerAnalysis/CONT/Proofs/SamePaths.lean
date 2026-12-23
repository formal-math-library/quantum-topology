/-
Any two paths that are regular for the hat complex give equivalent hat complexes.
-/
import Canon.Lemmas.FloerAnalysis.ALG.HatPartners
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.GenericExists
import Canon.Lemmas.FloerAnalysis.CONT.DataChange
import Canon.Lemmas.FloerAnalysis.CONT.Proofs.FixedDiagram

/-!
# Two regular paths of one diagram

A generic family joins any two paths of the data, and at paths that are regular for the hat
complex its continuation map is an equivalence, which respects the classes of generators (Ozsváth and
Szabó, Holomorphic disks, p.50).  So the homology of every class does not depend on the choice
among the regular paths, nor on the data.

## Main results

* `FloerAnalysis.AnalyticData.areEquivalent_of_two_isHatRegular`: the equivalence.
* `FloerAnalysis.AnalyticData.haveIsomorphicClasses_of_isHatRegular_data`: the classes of regular
  paths of any two choices of data have isomorphic homology.
* `FloerAnalysis.AnalyticData.holdsForGenericPath_haveIsomorphicClasses`: so for generic
  paths of any two choices.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerAnalysis.AnalyticData

variable {D : PointedDiagram} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

/-- **Two paths regular for the hat complex give equivalent complexes.** -/
theorem areEquivalent_of_two_isHatRegular (A : AnalyticData D) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hD : D.IsAdmissible) (hJ₀ : A.IsPath J₀) (hJ₁ : A.IsPath J₁)
    (hr₀ : D.IsHatRegular p J₀) (hr₁ : D.IsHatRegular p J₁) (z : Finset D.Surface) :
    AreHatEquivalent D J₀ z D J₁ z := by
  obtain ⟨K, h, hK, hreg⟩ := Continuation.exists_genericFamily A hp hp' hJ₀ hJ₁
  exact (A.areEquivalent_of_isHatRegular hp hp' hD hr₀ hr₁ h hK
    (fun x y φ _ u hu => hreg x y φ u hu) z).1

/-- **Two paths regular for the hat complex have isomorphic classes.** -/
theorem haveIsomorphicClasses_of_two_isHatRegular (A : AnalyticData D) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hD : D.IsAdmissible) (hJ₀ : A.IsPath J₀) (hJ₁ : A.IsPath J₁)
    (hr₀ : D.IsHatRegular p J₀) (hr₁ : D.IsHatRegular p J₁) :
    HaveIsomorphicClasses D J₀ J₁ := by
  obtain ⟨K, h, hK, hreg⟩ := Continuation.exists_genericFamily A hp hp' hJ₀ hJ₁
  exact (A.areEquivalent_of_isHatRegular hp hp' hD hr₀ hr₁ h hK
    (fun x y φ _ u hu => hreg x y φ u hu) ∅).2

/-- **Regular paths of two choices of data have isomorphic classes.** -/
theorem haveIsomorphicClasses_of_isHatRegular_data (A A' : AnalyticData D) (hp : 2 < p)
    (hp' : p ≠ ⊤) (hD : D.IsAdmissible) (hJ₀ : A.IsPath J₀) (hr₀ : D.IsHatRegular p J₀)
    (hJ₁ : A'.IsPath J₁) (hr₁ : D.IsHatRegular p J₁) : HaveIsomorphicClasses D J₀ J₁ :=
  A.rel_of_two_data A' (D.IsHatRegular p)
    (R := HaveIsomorphicClasses D) (fun _ _ _ h h' => h.trans h')
    (fun _ _ h h' r r' => A.haveIsomorphicClasses_of_two_isHatRegular hp hp' hD h h' r r')
    (fun _ _ h h' r r' => A'.haveIsomorphicClasses_of_two_isHatRegular hp hp' hD h h' r r')
    (fun B _ => holdsForGenericPath_isHatRegular B hp hp')
    hJ₀ hr₀ hJ₁ hr₁

/-- For generic paths of any two choices of data the classes are isomorphic. -/
theorem holdsForGenericPath_haveIsomorphicClasses (A A' : AnalyticData D) (hD : D.IsAdmissible) :
    A.HoldsForGenericPath fun J => A'.HoldsForGenericPath fun J' =>
      HaveIsomorphicClasses D J J' := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  obtain ⟨G, hG, hd, h⟩ := A.holdsForGenericPath_isHatRegular (p := 3) (by norm_num) (by norm_num)
  refine ⟨G, hG, hd, fun J hJ => ?_⟩
  obtain ⟨G', hG', hd', h'⟩ :=
    A'.holdsForGenericPath_isHatRegular (p := 3) (by norm_num) (by norm_num)
  exact ⟨G', hG', hd', fun J' hJ' => A.haveIsomorphicClasses_of_isHatRegular_data A' (J₀ := J.1)
    (J₁ := J'.1) (by norm_num) (by norm_num) hD J.2.1 (h J hJ) J'.2.1 (h' J' hJ')⟩

end FloerAnalysis.AnalyticData
