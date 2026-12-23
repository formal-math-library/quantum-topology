/-
Domains of a based diagram with a witness of admissibility.
-/
import Canon.Lemmas.FloerApplications.Based.IND.DiagramIndexFormula
import Canon.Lemmas.FloerApplications.Based.Isotopy.HatGroups
import Canon.Lemmas.FloerApplications.Based.TR.DiagramFacts
import Canon.Lemmas.FloerAnalysis.CLS.Periodic

/-!
# Domains and hat classes

Where a set is a witness of admissibility, two non-negative domains between the same generators
that agree at the basepoints are equal as soon as one vanishes at the witness.  A class with the
domain of a hat class is a hat class.

## Main results

* `FarFloer.Based.eq_of_isCircleWitness`: domains between the same ends.
* `FarFloer.Based.isHatClass_of_isDomain`: classes with the same domain.
-/

open Set Filter Topology HeegaardFloer Manifold3 FloerAnalysis
open FloerAnalysis.Isotopy (IsCircleWitness)
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Based

variable {D : BasedDiagram} {Q : Set D.Surface} {x y : D.Generator}
  {φ ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
    (x : SymmetricProductSpace D.Surface D.d) y}
  {f g : D.Surface → ℤ}

/-- **A witness tells non-negative domains apart**: if the domains of two classes agree at the
basepoints, the first vanishes at the witness and the second is non-negative, they agree. -/
theorem eq_of_isCircleWitness (hwit : IsCircleWitness (range D.w) Q D.lower D.upper)
    (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    (hg : IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ g)
    (hw : ∀ m, f (D.w m) = g (D.w m)) (hfQ : ∀ q ∈ Q, f q = 0)
    (hg0 : ∀ v ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ g v) :
    ∀ v ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), g v = f v := by
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  intro v hv
  have hP := IsDomain.isPeriodicDomain_sub (fun i => (D.isClosed_circles i).1)
    (fun i => (D.isClosed_circles i).2) hf hg (B := range D.w) (by rintro _ ⟨m, rfl⟩; exact hw m)
  have : Nonempty (Fin D.k) :=
    ⟨(D.lower_component v fun h' => hv (Or.inl h')).exists.choose⟩
  have hQ : ∀ q ∈ Q, 0 ≤ (g - f) q := fun q hq => by
    rw [Pi.sub_apply, hfQ q hq, sub_zero]
    exact hg0 q fun h => disjoint_left.1 hwit.1 (Or.inr hq) h
  have h0 := hwit.split_eq_zero (range_nonempty _) (fun p hp => exists_crossingChart D hp)
    (FloerAnalysis.isSplit_of_isPeriodicDomain
      (isClosed_iUnion_of_finite fun i => (D.isClosed_circles i).1)
      (isClosed_iUnion_of_finite fun i => (D.isClosed_circles i).2)
      (fun p hp => exists_crossingChart D hp) hP)
    hP.2.1 hQ hv
  exact sub_eq_zero.1 h0

/-- A class with the domain of a hat class is a hat class. -/
theorem isHatClass_of_isDomain (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1) (hfw : ∀ m, f (D.w m) = 0)
    (hψ : IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f) : IsHatClass D x y ψ := by
  obtain ⟨ν, hν, huniq⟩ := TR.existsUnique_isMaslovIndex ψ
  have he : (ν : ℚ) = ((1 : ℤ) : ℚ) :=
    (D.maslovIndex_eq_measures x y hν hψ).trans (D.maslovIndex_eq_measures x y hμ hf).symm
  obtain rfl : ν = 1 := Int.cast_injective he
  exact ⟨fun μ => ⟨fun h => huniq μ h, fun h => h ▸ hν⟩,
    fun m n => (hψ _ (D.w_notMem m) n).trans (by rw [hfw m, eq_comm])⟩

end FarFloer.Based

end
