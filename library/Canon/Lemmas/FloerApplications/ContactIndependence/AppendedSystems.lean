/-
Systems of orientations of two families of curves and of the families with a pair appended.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.AppendedDomains
import Canon.Lemmas.FloerApplications.ContactIndependence.GluedSystems

/-!
# Systems of orientations and appended pairs of curves

Let the families of curves of a surface be those of another surface, carried holomorphically, with a
pair of curves appended that meet once, in `c`.  Some systems of orientations of the two pairs of
tori give equal signs to discs whose boundaries correspond, and such discs have the same domain on
the carried part, up to a constant.

## Main results

* `Supplements.ContactIndependence.IsAppendedPair.exists_orientsImages`: the systems.
* `Supplements.ContactIndependence.IsAppendedPair.exists_domain_eq_of_isBorderImage`: the domains.
-/

open scoped Manifold ContDiff Topology
open Set Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Stab
open FloerAnalysis.Orientation
open SymmetricProductSpace (points)

noncomputable section

namespace Supplements.ContactIndependence

variable {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] {d n : ℕ}
  {e : OpenPartialHomeomorph S S'} {W A B : Set S'} {c : S'} {a b : Fin d → Circle → S}
  {a' b' : Fin n → Circle → S'} {F : SymmetricProductSpace S d → SymmetricProductSpace S' n}

/-- A map that adds the point `c` to the carried tuples is gluing this point. -/
theorem eqOn_gluePoint {F : SymmetricProductSpace S d → SymmetricProductSpace S' (d + 1)}
    (hF : ∀ x, (∀ q ∈ points x, q ∈ e.source) → points (F x) = c ::ₘ (points x).map e) :
    EqOn (fun x => gluePoint e (x, c)) F {x | ∀ q ∈ points x, q ∈ e.source} := fun x hx =>
  SymmetricProductSpace.ext ((points_gluePoint _).trans (hF x hx).symm)

/-- The torus of a family of curves in an open set consists of tuples in this set. -/
theorem torus_subset (h : ∀ i, range (a i) ⊆ e.source) :
    torus (range ∘ a) ⊆ {x | ∀ q ∈ points x, q ∈ e.source} := by
  rintro _ ⟨p, hp, rfl⟩ q hq
  obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 hq
  exact h k (hp k)

variable [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] [ChartedSpace ℂ S'] [RiemannSurface S']
  [Nonempty S'] [T2Space (SymmetricProductSpace S d)] [T2Space (SymmetricProductSpace S' n)]
  (hn : n = d + 1) (h : IsAppendedPair e W A B c a b a' b')
  (hF : ∀ x, (∀ q ∈ points x, q ∈ e.source) → points (F x) = c ::ₘ (points x).map e)
  (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b) (ha' : IsCurveFamily a')
  (hb' : IsCurveFamily b')
include hn h hF ha hb hab ha' hb'

/-- **Systems of orientations** of two families of curves and of the families with a pair appended
that give equal signs to discs whose boundaries correspond. -/
theorem IsAppendedPair.exists_orientsImages (hd : 0 < d)
    (has : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun t : ℝ => a k (Circle.exp t))
    (hbs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun t : ℝ => b k (Circle.exp t)) (hab' : Crosses a' b')
    (has' : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun t : ℝ => a' k (Circle.exp t))
    (hbs' : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun t : ℝ => b' k (Circle.exp t))
    {P : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    {P' : Set (EndomorphismPath 𝓘(ℝ, Fin n → ℂ) (SymmetricProductSpace S' n))}
    (hP : ∀ J ∈ P, IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) J)
    (hP' : ∀ J ∈ P', IsTamedPath (torus (range ∘ a')) (torus (range ∘ b')) J)
    (hi : complexStructurePath _ ∈ P) (hi' : complexStructurePath _ ∈ P') :
    ∃ (o : CoherentOrientation P (torus (range ∘ a)) (torus (range ∘ b)))
      (o' : CoherentOrientation P' (torus (range ∘ a')) (torus (range ∘ b'))),
      OrientsImages F (complexStructurePath _) (complexStructurePath _) o o' := by
  subst hn
  obtain ⟨θ, ξ, η, hg⟩ := h.exists_isGluedCrossing ha' hb' hab' has' hbs'
  obtain ⟨o, o', ho⟩ := hg.exists_orientsImages hd ha hb hab has hbs hP hP' hi hi'
  have hα := torus_subset h.lower_source
  have hβ := torus_subset h.upper_source
  have hFe := eqOn_gluePoint hF
  refine ⟨o, o', fun x y x' y' hx hy φ φ' κ r r' b hr hr' him => ho x y x' y' ?_ ?_ φ φ' κ r r' b
    hr hr' (him.congr (SymmetricProductSpace.isOpen_setOf_forall_mem e.open_source) hα hβ hFe.symm
      hr)⟩
  · exact (hFe (hα x.2.1)).trans hx
  · exact (hFe (hα y.2.1)).trans hy

omit [T2Space (SymmetricProductSpace S d)] in
/-- **The domains** of discs whose boundaries correspond agree on the carried part, up to a
constant. -/
theorem IsAppendedPair.exists_domain_eq_of_isBorderImage [PreconnectedSpace S]
    {x y : ↥(torus (range ∘ a) ∩ torus (range ∘ b))}
    {x' y' : ↥(torus (range ∘ a') ∩ torus (range ∘ b'))} (hx : F x = x') (hy : F y = y')
    {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) (x : SymmetricProductSpace S d) y}
    {ψ : WhitneyClass (torus (range ∘ a')) (torus (range ∘ b')) (x' : SymmetricProductSpace S' n)
      y'} {κ : Fin d ↪ Fin n} {r : StripRep d (SymmetricProductSpace S d)}
    {r' : StripRep n (SymmetricProductSpace S' n)} (hr : r.IsOver φ) (hr' : r'.IsOver ψ)
    (him : IsBorderImage F κ r r') {f f₀ : S → ℤ} {g : S' → ℤ} {m : ℤ}
    (hf : IsDomain (range ∘ a) (range ∘ b) φ f) (hg : IsDomain (range ∘ a') (range ∘ b') ψ g)
    (hf₀ : ∀ p ∈ offCurves (range ∘ a) (range ∘ b), ∀ᶠ z in 𝓝 p, f₀ z = f₀ p)
    (hfg : ∀ p ∈ e.source, p ∈ offCurves (range ∘ a) (range ∘ b) → g (e p) = f₀ p + m) :
    ∃ k : ℤ, ∀ p ∈ offCurves (range ∘ a) (range ∘ b), f₀ p = f p + k := by
  subst hn
  have hα := torus_subset h.lower_source
  have hFe := eqOn_gluePoint hF
  have him' := him.congr (SymmetricProductSpace.isOpen_setOf_forall_mem e.open_source) hα
    (torus_subset h.upper_source) hFe.symm hr
  obtain ⟨⟨u, hu, rfl, hru⟩, -⟩ := hr
  obtain ⟨⟨v, hv, rfl, hrv⟩, -⟩ := hr'
  exact h.exists_domain_eq_add ha hb hab ha' hb' hu hv (fun z hz => him'.eq_on_circle hu hv
    ((hFe (hα x.2.1)).trans hx) ((hFe (hα y.2.1)).trans hy) hru hrv hz) hf hg hf₀ hfg

end Supplements.ContactIndependence

end
