/-
The indeterminacy of the relative grading is the divisibility of the first Chern class.
-/
import Canon.HeegaardFloer.RelativeGrading
import Canon.HeegaardFloer.RelativeGrading.Witnesses.DualMaps
import Canon.Lemmas.FloerAnalysis.SpinClass.BallIndependence
import Canon.Lemmas.FloerAnalysis.SpinClass.GeneratorClass
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.PairingLaws
import Canon.Lemmas.FurtherNotions.RelativeGrading.Divisibility

/-!
# The indeterminacy of the relative grading and the first Chern class

The indeterminacy of the relative grading of the generators of `s` is the greatest common divisor
of the values of `c₁(s)` on the periodic domains of the diagram.  Every map to the circle is dual
to one, so it is the greatest common divisor of the numbers `⟨c₁(s), ξ⟩` over `ξ ∈ H₂(M; ℤ)`.

## Main results

* `HeegaardFloer.ChernNumbers.hasChernPairing_maslovIndex`: the value on a periodic class.
* `HeegaardFloer.ChernNumbers.dvd_gradingIndeterminacy_iff`: the indeterminacy from the values on
  the domains of the diagram.
* `HeegaardFloer.ChernNumbers.dvd_gradingIndeterminacy_iff_degree`: the indeterminacy from the
  values on all of `H₂(M; ℤ)`.
-/

open scoped Manifold ContDiff
open Set Function Module FloerAnalysis

noncomputable section

namespace HeegaardFloer.ChernNumbers

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {s : Manifold.VectorFieldClass (𝓡 3) M}

/-- A constant added to a domain does not change its value. -/
theorem hasChernPairing_add_const {g : ℕ} {H₁ H₂ : Set M} {α β : Fin g → Circle → M}
    {φ : M → ℤ} {k : ℤ} (h : HasChernPairing o H₁ H₂ α β φ s k) (c : ℤ) :
    HasChernPairing o H₁ H₂ α β (fun y => φ y + c) s k := by
  obtain ⟨e, he, u, hu, θ, ho, hs, hus, hθ, hθ1, ⟨F₁, F₂, f₁, f₂, hF₁, hF₂, hc₁, hc₂, e₁, e₂, ej⟩,
    hk⟩ := h
  refine ⟨e, he, u, hu, θ, ho, hs, hus, hθ, hθ1, ⟨F₁, F₂, fun y => f₁ y + c, f₂, hF₁, hF₂,
    hc₁.add continuousOn_const, hc₂, fun y hy => ?_, e₂, fun y hy => ?_⟩, hk⟩
  · rw [e₁ y hy, mul_add, Circle.exp_add, mul_comm (2 * Real.pi) (c : ℝ), Circle.exp_int_mul_two_pi,
      mul_one]
  · rw [Int.cast_add, ← ej y hy]
    ring

variable {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
    (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
  (D : AnalyticDiagram o)
include he ho

/-- The Maslov index of a class from a generator of `s` to itself, of multiplicity zero at the
basepoint, is the value of `c₁(s)` on its domain. -/
theorem hasChernPairing_maslovIndex (hg : 0 < D.genus) {x : D.Generator}
    (hx : x ∈ D.spinGenerators s)
    {ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) x}
    {μ : ℤ} {f : D.Surface → ℤ} (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ μ)
    (hf : FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f) (hz : f D.basepoint = 0) :
    HasChernPairing o D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) (extend D.inclusion f 0) s μ := by
  have hι := D.isDiagram.complexStructure
  let P := AnalyticBridge.pointed D (by omega)
  simpa [hz] using (FurtherNotions.RelativeGrading.hasChernPairing_loop he ho D.isDiagram.isPointed
    hι.contMDiff hι.isEmbedding hι.injective_mfderiv hι.range_eq P.isCurveFamily_lower
    P.isCurveFamily_upper P.crosses P.contMDiff_lower P.contMDiff_upper x.2 hx hμ hf).2

/-- The indeterminacy from the values on all domains, of any multiplicity at the basepoint. -/
theorem dvd_gradingIndeterminacy_iff (hs : (D.spinGenerators s).Nonempty) (c : ℤ) :
    c ∣ D.gradingIndeterminacy (D.spinGenerators s) ↔ ∀ (φ : M → ℤ) (k : ℤ),
      HasChernPairing o D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
        (fun i => D.inclusion ∘ D.upper i) φ s k → c ∣ k := by
  rw [FurtherNotions.RelativeGrading.dvd_gradingIndeterminacy_iff he ho D hs]
  refine ⟨fun h φ k hk => ?_, fun h φ k _ hk => h φ k hk⟩
  have hk' := hasChernPairing_add_const hk (-φ (D.inclusion D.basepoint))
  obtain ⟨-, -, -, -, θ, -, -, -, hθ, hθ1, hdual, -⟩ := id hk'
  exact h _ k (SpinAdmissible.isPeriodicDomain_of_isDual hθ.continuous hθ1 hdual fun y hy => by
    rw [mem_singleton_iff.1 hy, add_neg_cancel]) hk'

/-- **The indeterminacy is `gcd ⟨c₁(s), ξ⟩` over `ξ ∈ H₂(M; ℤ)`**: for a smooth field `u` of class
`s` an integer divides the indeterminacy of the generators of `s` exactly when it divides twice the
degree of `(θ, u / |u|) : M → S¹ × S²` for every smooth map `θ` to the circle. -/
theorem dvd_gradingIndeterminacy_iff_degree (hs : (D.spinGenerators s).Nonempty)
    {u : (x : M) → TangentSpace (𝓡 3) x} (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
    (hus : Manifold.VectorFieldClass.mk u hu = s)
    (hsm : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M)) (c : ℤ) :
    c ∣ D.gradingIndeterminacy (D.spinGenerators s) ↔ ∀ θ : M → ℂ,
      ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ → (∀ x, ‖θ x‖ = 1) → ∀ k : ℤ,
        (k : ℝ) = 2 * SeibergWitten.IsTuraevClass.degree o he θ u → c ∣ k := by
  rw [dvd_gradingIndeterminacy_iff he ho D hs]
  refine ⟨fun h θ hθ hθ1 k hk => ?_, fun h φ k hk => ?_⟩
  · obtain ⟨x, p, hpx, hp⟩ := hs
    obtain ⟨w, hw, -⟩ := SpinBalls.isGeneratorSpinClass_iff.1 hp
    have hι := D.isDiagram.complexStructure.isEmbedding
    have hH := D.isDiagram.isPointed.isHeegaardSplitting.union_eq_univ
    have := hι.t2Space
    obtain ⟨ha, hb, -⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram
      (a := D.lower) (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
    obtain ⟨φ, hφ⟩ := exists_isDual (SpinClass.continuous_frameMap he)
      (SpinClass.injective_frameMap he) hw hH
      (fun i => hι.comp ((ha.continuous i).isClosedEmbedding (ha.injective i)).isEmbedding)
      (fun i => hι.comp ((hb.continuous i).isClosedEmbedding (hb.injective i)).isEmbedding)
      ⟨fun y => ⟨θ y, mem_sphere_zero_iff_norm.2 (hθ1 y)⟩, hθ.continuous.subtype_mk _⟩
    exact h φ k ⟨e, he, u, hu, θ, ho, hus, hsm, hθ, hθ1, hφ, hk⟩
  · subst hus
    obtain ⟨θ, hθ, hθ1, -, hk'⟩ := SpinAdmissible.exists_degree_of_hasChernPairing he ho hu hsm hk
    exact h θ hθ hθ1 k hk'

end HeegaardFloer.ChernNumbers
