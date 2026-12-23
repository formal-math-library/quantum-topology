/-
The hat complexes of the two ends of a family with regular solutions are equivalent.
-/
import Canon.Lemmas.FloerAnalysis.ALG.HatPartners
import Canon.Lemmas.FloerAnalysis.CONT.Assembly
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.Finiteness
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberChartPair

/-!
# Regular families

When every solution of a joining family in a class that avoids the basepoints is regular, the
index of its linearisation being the index of the class, there are no solutions of negative
index, those of index one have charts on the line, and those of index zero are isolated, so
finitely many; compactness gives the chains.  What remains for the equivalence of the two hat
complexes is gluing at the pairs.

## Main results

* `FloerAnalysis.areEquivalent_of_regularFamily`: the equivalence from regularity and gluing.
-/

open Filter Set Topology Metric
open HeegaardFloer
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerAnalysis

open GLUB (stripCurve IsSplicedAt)
open Continuation (IsPathJoining discs IsRegularMember equation)
open TR (IsDiscChart IsSectionOf StripSections lowerTorus upperTorus)

variable {D : PointedDiagram}

/-- The classes of Whitney discs between two generators. -/
private abbrev Cls (x y : D.Generator) : Type :=
  WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
    (x : SymmetricProductSpace D.Surface D.d) (y : SymmetricProductSpace D.Surface D.d)

/-- The classes of a given index that avoid the basepoints. -/
private abbrev Avoids {x y : D.Generator} (μ : ℤ) (φ : Cls x y) : Prop :=
  IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ ∧
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ

/-- The discs of a class up to translation. -/
private abbrev Orbits
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    {x y : D.Generator} (φ : Cls x y) :=
  unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
    (torus (range ∘ D.upper)) (x : SymmetricProductSpace D.Surface D.d)
    (y : SymmetricProductSpace D.Surface D.d) φ

/-- The solutions of a class. -/
private abbrev Members
    (K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    {x y : D.Generator} (φ : Cls x y) :=
  discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
    (x : SymmetricProductSpace D.Surface D.d) (y : SymmetricProductSpace D.Surface D.d) φ

/-- The line as the Euclidean space of dimension one. -/
private def lineEquiv : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
  (EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)

variable {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **A family with regular solutions gives equivalent hat complexes**, when the two paths have
finite counts that square to zero and index bounds, the linearisation at a regular solution has
kernel of dimension the index of its class, and every pair can be glued. -/
theorem areEquivalent_of_regularFamily (A : AnalyticData D) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hD : D.IsAdmissible) (h : IsPathJoining K J₀ J₁ 1) (hK : ∀ t, A.IsPath (K t))
    (z : Finset D.Surface)
    (hsq₀ : D.hatDifferential J₀ ∘ₗ D.hatDifferential J₀ = 0)
    (hsq₁ : D.hatDifferential J₁ ∘ₗ D.hatDifferential J₁ = 0)
    (hcls₀ : ∀ x y : D.Generator, {φ : Cls x y | Avoids 1 φ ∧ (Orbits J₀ φ).Nonempty}.Finite)
    (horb₀ : ∀ (x y : D.Generator) (φ : Cls x y), Avoids 1 φ → (Orbits J₀ φ).Finite)
    (hcls₁ : ∀ x y : D.Generator, {φ : Cls x y | Avoids 1 φ ∧ (Orbits J₁ φ).Nonempty}.Finite)
    (horb₁ : ∀ (x y : D.Generator) (φ : Cls x y), Avoids 1 φ → (Orbits J₁ φ).Finite)
    (hge₀ : ∀ (x y : D.Generator) (φ : Cls x y),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ, (∃ c c', u c ≠ u c') →
        ∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ → 1 ≤ μ)
    (hge₁ : ∀ (x y : D.Generator) (φ : Cls x y),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₁ (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ, (∃ c c', u c ≠ u c') →
        ∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ → 1 ≤ μ)
    (hreg : ∀ (x y : D.Generator) (φ : Cls x y),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ → ∀ u ∈ Members K φ,
        IsRegularMember p K (lowerTorus D) (upperTorus D) x.1 y.1 u)
    (hker : ∀ (x y : D.Generator) (φ : Cls x y) (u), u ∈ Members K φ →
      ∀ (Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d)
        (Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ)
        (V : Set ((ℝ × ℝ) × (Fin D.d → ℂ)))
        (W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)) (ρ R : ℝ),
        IsDiscChart (lowerTorus D) (upperTorus D) x.1 y.1 Φ Ψ V W ρ R →
        ∀ ξ : StripSections D.d p, IsSectionOf Φ ρ ξ u →
          Function.Surjective (fderiv ℝ (equation Φ K) ξ) →
          ∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ →
            FiniteDimensional ℝ (fderiv ℝ (equation (p := p) Φ K) ξ).ker ∧
              (Module.finrank ℝ (fderiv ℝ (equation (p := p) Φ K) ξ).ker : ℤ) = μ)
    {N : ℕ} {e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin N)}
    (Tg : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) e)
    (hglue₀ : ∀ (x y v : D.Generator) (χ : Cls x v) (φ : Cls x y) (ψ : Cls y v),
      Avoids 1 φ → Avoids 0 ψ → juxtapose φ ψ = χ →
      ∀ r ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ,
      ∀ q ∈ Members K ψ,
      ∃ Φ : Members K χ → ℝ → ℝ, Continuous (fun z : Members K χ × ℝ => Φ z.1 z.2) ∧
        (∃ δ > 0, ∀ η > 0, ∃ ε > 0, ∀ (u : Members K χ) t,
          IsSplicedAt (stripCurve e r) (stripCurve e q) ε t 0 (stripCurve e u.1) →
            ∃ t', |t' - t| ≤ η ∧ Φ u t' = 0 ∧
              ∀ t'', |t'' - t| ≤ δ → Φ u t'' = 0 → t'' = t') ∧
        (∀ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∃ u : Members K χ,
          IsSplicedAt (stripCurve e r) (stripCurve e q) ε (-T) 0 (stripCurve e u.1) ∧
            Φ u (-T) = 0) ∧
        ∃ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ u u' : Members K χ,
          IsSplicedAt (stripCurve e r) (stripCurve e q) ε (-T) 0 (stripCurve e u.1) →
            Φ u (-T) = 0 →
          IsSplicedAt (stripCurve e r) (stripCurve e q) ε (-T) 0 (stripCurve e u'.1) →
            Φ u' (-T) = 0 → u = u')
    (hglue₁ : ∀ (x y v : D.Generator) (χ : Cls x v) (φ : Cls x y) (ψ : Cls y v),
      Avoids 0 φ → Avoids 1 ψ → juxtapose φ ψ = χ →
      ∀ q ∈ Members K φ,
      ∀ r ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₁ (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) y.1 v.1 ψ,
      ∃ Φ : Members K χ → ℝ → ℝ, Continuous (fun z : Members K χ × ℝ => Φ z.1 z.2) ∧
        (∃ δ > 0, ∀ η > 0, ∃ ε > 0, ∀ (u : Members K χ) t,
          IsSplicedAt (stripCurve e q) (stripCurve e r) ε 0 t (stripCurve e u.1) →
            ∃ t', |t' - t| ≤ η ∧ Φ u t' = 0 ∧
              ∀ t'', |t'' - t| ≤ δ → Φ u t'' = 0 → t'' = t') ∧
        (∀ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∃ u : Members K χ,
          IsSplicedAt (stripCurve e q) (stripCurve e r) ε 0 T (stripCurve e u.1) ∧
            Φ u T = 0) ∧
        ∃ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ u u' : Members K χ,
          IsSplicedAt (stripCurve e q) (stripCurve e r) ε 0 T (stripCurve e u.1) → Φ u T = 0 →
          IsSplicedAt (stripCurve e q) (stripCurve e r) ε 0 T (stripCurve e u'.1) → Φ u' T = 0 →
            u = u') :
    AreHatEquivalent D J₀ z D J₁ z ∧ HaveIsomorphicClasses D J₀ J₁ := by
  have hchart : ∀ (x y : D.Generator) (φ : Cls x y) (n : ℕ), Avoids (n : ℤ) φ →
      ∀ u : Members K φ, ∃ e : OpenPartialHomeomorph (Members K φ) (EuclideanSpace ℝ (Fin n)),
        u ∈ e.source := fun x y φ n hφ u =>
    Continuation.exists_chart_of_isRegularMember h hK hp hp' u (hreg x y φ hφ.1 _ u.2)
      fun Φ Ψ V W ρ R hc ξ hξ hs =>
        (hker x y φ _ u.2 Φ Ψ V W ρ R hc ξ hξ hs _ hφ.2).imp_right Nat.cast_inj.1
  have hgeK : ∀ (x y : D.Generator) (φ : Cls x y),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ → ∀ u ∈ Members K φ,
        ∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ → 0 ≤ μ := by
    intro x y φ hφ u hu μ hμ
    obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ, -⟩ := hreg x y φ hφ u hu
    have hs := Continuation.surjective_fderiv_equation_of_isRegularMember h hK hp hp' hu
      (hreg x y φ hφ u hu) hc hξ
    exact (hker x y φ u hu Φ Ψ V W ρ R hc ξ hξ hs μ hμ).2 ▸ Int.natCast_nonneg _
  have hge : ∀ {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)},
      (∀ (x y : D.Generator) (φ : Cls x y),
        IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
        ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
            (torus (range ∘ D.upper)) x.1 y.1 φ, (∃ c c', u c ≠ u c') →
          ∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ → 1 ≤ μ) →
      ∀ (a b : SymmetricProductSpace D.Surface D.d)
      (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) a b),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w ψ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) a b ψ, (∃ c c', u c ≠ u c') →
        ∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ μ → 1 ≤ μ :=
    fun hJ a b ψ hf u hu hn => hJ ⟨a, (ends_mem_tori hu.2.choose).1⟩
      ⟨b, (ends_mem_tori hu.2.choose).2⟩ ψ hf u hu hn
  have hgeK' : ∀ (a b : SymmetricProductSpace D.Surface D.d)
      (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) a b),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w ψ →
      ∀ u ∈ discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) a b ψ,
        ∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ μ → 0 ≤ μ :=
    fun a b ψ hf u hu => hgeK ⟨a, (ends_mem_tori hu.2.choose).1⟩
      ⟨b, (ends_mem_tori hu.2.choose).2⟩ ψ hf u hu
  refine areEquivalent_of_isPathJoining A hD h hK z hsq₀ hsq₁ hcls₀ horb₀ hcls₁ horb₁ hge₀ hge₁
    hgeK (fun x y => ?_) (fun x y φ hφ => ?_) Tg.isClosedEmbedding.isEmbedding
    (fun x v χ hχ u => ?_)
    (fun x v χ hχ u => Continuation.exists_subseq_chain_of_class A h hK Tg hχ.1 u) hglue₀ hglue₁
  · exact (Continuation.finite_classes_of_isAdmissible A h hK hD x y).subset
      fun φ hφ => ⟨hφ.1.1, hφ.2⟩
  · exact Continuation.finite_discs_of_index_zero A h hK (hge hge₀) (hge hge₁) hgeK' hφ.1 hφ.2
      (hchart x y φ 0 hφ)
  · obtain ⟨Φ, hΦ⟩ := hchart x v χ 1 hχ u
    exact ⟨Φ.trans lineEquiv.toHomeomorph.toOpenPartialHomeomorph, by simp [hΦ]⟩

end FloerAnalysis
