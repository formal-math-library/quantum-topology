/-
Classes with prescribed domains on a pointed diagram with one circle in each family.
-/
import Canon.Lemmas.FloerAnalysis.CLS.ClassFromDomainOne
import Canon.Lemmas.FloerAnalysis.CLS.DomainDetermines.OffPoint
import Canon.Lemmas.FloerAnalysis.CLS.PeriodicCorners
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves

/-!
# Realisation of domains with one circle in each family

With one circle in each family the surface has genus at most one, so a function with the corners
of two generators is, up to a constant, the domain of a class between them.

## Main results

* `FloerAnalysis.PointedDiagram.genus_le_one`: the genus.
* `FloerAnalysis.PointedDiagram.exists_isDomain_add_of_hasCorners`: the class.
* `FloerAnalysis.PointedDiagram.exists_isDomain_add_of_isPeriodicDomain`: periodic domains.
-/

noncomputable section

open Set Filter Topology HeegaardFloer HeegaardFloer.CurveFamily

namespace FloerAnalysis

namespace PointedDiagram

variable (D : PointedDiagram)

/-- With one circle in each family the genus is at most one. -/
theorem genus_le_one (hd : D.d = 1) : D.genus ≤ 1 := by
  have := D.d_add_one
  have := DomainDetermines.one_le_k D
  omega

variable {D} {x y : SymmetricProductSpace D.Surface D.d} {f : D.Surface → ℤ}

/-- With one circle in each family a function on the regions with the corners of `x` and `y` is,
up to a constant, the domain of a class from `x` to `y`. -/
theorem exists_isDomain_add_of_hasCorners (hd : D.d = 1)
    (hx : x ∈ torus (range ∘ D.lower) ∩ torus (range ∘ D.upper))
    (hy : y ∈ torus (range ∘ D.lower) ∩ torus (range ∘ D.upper))
    (hf : ∀ z ∉ (⋃ k, range (D.lower k)) ∪ ⋃ k, range (D.upper k),
      ∀ w ∈ connectedComponentIn ((⋃ k, range (D.lower k)) ∪ ⋃ k, range (D.upper k))ᶜ z,
        f w = f z)
    (hK : DomainBoundary.HasCorners (⋃ k, range (D.lower k)) (⋃ k, range (D.upper k)) f x y) :
    ∃ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y) (c : ℤ),
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ fun p => f p + c := by
  obtain ⟨s, t, s', t', hs, ht, hs', ht', hja, hjb⟩ := DomainBoundary.exists_boundary
    D.isCurveFamily_lower D.isCurveFamily_upper D.crosses hf hK hx hy
  have hja' := fun k θ h => hja k θ fun hh => (mem_iUnion.1 hh).elim h
  have hjb' := fun k θ h => hjb k θ fun hh => (mem_iUnion.1 hh).elim h
  have key : ∀ {d : ℕ} {a b : Fin d → Circle → D.Surface}, d = 1 → ∀ (ha : IsCurveFamily a)
      (hb : IsCurveFamily b), Crosses a b → ∀ {x y : SymmetricProductSpace D.Surface d}
      {s t s' t' : Fin d → ℝ},
      SymmetricProductSpace.mk (fun k => a k (Circle.exp (s k))) = x →
      SymmetricProductSpace.mk (fun k => a k (Circle.exp (t k))) = y →
      SymmetricProductSpace.mk (fun k => b k (Circle.exp (s' k))) = y →
      SymmetricProductSpace.mk (fun k => b k (Circle.exp (t' k))) = x →
      (∀ p ∈ offCurves (range ∘ a) (range ∘ b), ∀ᶠ z in 𝓝 p, f z = f p) →
      (∀ k θ, (∀ j, a k (Circle.exp θ) ∉ range (b j)) →
        HasJump f (a k) θ (crossCount θ (s k) (t k))) →
      (∀ k θ, (∀ j, b k (Circle.exp θ) ∉ range (a j)) →
        HasJump f (b k) θ (crossCount θ (s' k) (t' k))) →
      ∃ (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y) (c : ℤ),
        IsDomain (range ∘ a) (range ∘ b) φ fun p => f p + c := by
    intro d a b hd1 ha hb hab x y s t s' t' hs ht hs' ht' hloc hja hjb
    subst hd1
    exact exists_isDomain_add_of_smallGenus D.isOfType (D.genus_le_one hd) ha hb hab hs ht hs' ht'
      hloc hja hjb
  exact key hd D.isCurveFamily_lower D.isCurveFamily_upper D.crosses hs ht hs' ht'
    (fun p hp => DomainBoundary.eventually_eq_of_regions
      (DomainBoundary.isClosed_curves D.isCurveFamily_lower)
      (DomainBoundary.isClosed_curves D.isCurveFamily_upper) hf hp) hja' hjb'

/-- With one circle in each family a periodic domain is, up to a constant, the domain of a class
from every generator to itself. -/
theorem exists_isDomain_add_of_isPeriodicDomain (hd : D.d = 1)
    (hx : x ∈ torus (range ∘ D.lower) ∩ torus (range ∘ D.upper)) {B : Set D.Surface}
    (hf : Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D.lower)
      (Manifold3.circleSet D.upper) B f) :
    ∃ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x x) (c : ℤ),
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ fun p => f p + c :=
  exists_isDomain_add_of_hasCorners hd hx hx (DomainBoundary.eq_on_regions_of_isPeriodicDomain hf)
    (DomainBoundary.hasCorners_of_isPeriodicDomain D.isCurveFamily_lower D.isCurveFamily_upper
      D.crosses hf x)

end PointedDiagram

end FloerAnalysis
