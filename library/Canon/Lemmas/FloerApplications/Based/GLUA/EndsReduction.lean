/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.CPT.DiscChain
import Canon.Lemmas.FloerApplications.Based.GLUB.Reduction
import Canon.Lemmas.FloerAnalysis.GLUA.EndsReduction

/-!
# The ends for one path, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.GLUA.EndsReduction`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open Filter Set Topology Metric
open HeegaardFloer
open scoped Manifold ContDiff

namespace FarFloer.Based.GLUA

open FloerAnalysis
open FloerAnalysis.GLUA

open FarFloer.Based.GLUB (BrokenPair)
open FloerAnalysis.GLUB (IsGluable)

variable {D : BasedDiagram}
  {J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}

/-- The multiplicity of the class of a holomorphic disk is non-negative off the circles. -/
theorem isClassMultiplicity_nonneg (A : NearlySymmetricData D) (hJ : A.IsPath J)
    {x y : SymmetricProductSpace D.Surface D.d}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      x y φ) {p : D.Surface} (hp : p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) {n : ℤ}
    (hn : IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) p φ n) : 0 ≤ n := by
  obtain ⟨J₀, ⟨-, -, hV, -, hBV, -, -⟩, -⟩ := A.exists_isNearlySymmetric
  rw [offCurves_eq] at hp
  exact hasClassMultiplicity_nonneg (fun i => (D.isClosed_circles i).1)
    (fun i => (D.isClosed_circles i).2) A.meetsEveryRegion hV hBV hJ.2.1 hu hp hn

/-- **There are finitely many broken pairs** in a class: both members have non-negative domains,
so their domains are bounded by that of the class. -/
theorem finite_brokenPairs (A : NearlySymmetricData D) (hJ : A.IsPath J)
    (hbdd : ∀ (x y : D.Generator) (M : ℕ), {φ : WhitneyClass (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 |
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ ∧
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
        (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ).Nonempty ∧
        ∀ z ∈ A.marked, ∀ n, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower)
          (range ∘ D.upper) z φ n → n ≤ (M : ℤ)}.Finite)
    (horb : ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
        (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ).Finite)
    (x z : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 z.1) :
    Finite (BrokenPair D J φ) := by
  obtain ⟨J₀, ⟨hfin, hoff, -⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨M, hM⟩ := exists_natCast_bound hfin hoff φ
  have hmarked : ∀ q ∈ A.marked, q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) :=
    fun q hq => by
      rw [offCurves_eq]
      exact Set.disjoint_left.1 hoff hq
  -- the members of a pair have bounded domains
  have hle : ∀ (y : D.Generator)
      (φ₁ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
      (φ₂ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) y.1 z.1),
      juxtapose φ₁ φ₂ = φ →
      ∀ u₁ ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ₁,
      ∀ u₂ ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) y.1 z.1 φ₂,
      ∀ q ∈ A.marked,
        (∀ n, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) q
          φ₁ n → n ≤ (M : ℤ)) ∧
        ∀ n, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) q
          φ₂ n → n ≤ (M : ℤ) := by
    intro y φ₁ φ₂ hj u₁ hu₁ u₂ hu₂ q hq
    have hp := hmarked q hq
    obtain ⟨f₁, hf₁⟩ := exists_isDomain φ₁
    obtain ⟨f₂, hf₂⟩ := exists_isDomain φ₂
    have h₁ := (hf₁ q hp _).2 rfl
    have h₂ := (hf₂ q hp _).2 rfl
    have hsum := hM q hq _ (hj ▸ isClassMultiplicity_juxtapose hp x.2 y.2 z.2 h₁ h₂)
    have p₁ := isClassMultiplicity_nonneg A hJ hu₁ hp h₁
    have p₂ := isClassMultiplicity_nonneg A hJ hu₂ hp h₂
    constructor <;> intro n hn
    · rw [(hf₁ q hp n).1 hn]
      omega
    · rw [(hf₂ q hp n).1 hn]
      omega
  have := D.finite_generator
  have hfin' : ∀ x y : D.Generator, Finite ↥{φ : WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 |
    IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ ∧
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
      (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ).Nonempty ∧
      ∀ z ∈ A.marked, ∀ n, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper) z φ n → n ≤ (M : ℤ)} := fun x y => (hbdd x y M).to_subtype
  have horb₁ : ∀ (x y : D.Generator) (ψ : ↥{φ : WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 |
    IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ ∧
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
      (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ).Nonempty ∧
      ∀ z ∈ A.marked, ∀ n, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper) z φ n → n ≤ (M : ℤ)}),
      Finite ↥(unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 ψ.1) :=
    fun x y ψ => (horb x y ψ.1 ψ.2.1 ψ.2.2.1).to_subtype
  let T := fun x y : D.Generator => Σ ψ : ↥{φ : WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 |
    IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ ∧
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
      (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ).Nonempty ∧
      ∀ z ∈ A.marked, ∀ n, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper) z φ n → n ≤ (M : ℤ)},
    ↥(unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 ψ.1)
  refine Finite.of_injective (β := Σ y : D.Generator, T x y × T y z)
    (fun i => ⟨i.1,
      ⟨⟨i.2.1.1, i.2.1.2.1, i.2.1.2.2, ⟨_, i.2.2.2.1.2⟩, fun q hq => by
        obtain ⟨u₁, hu₁, -⟩ := i.2.2.2.1.2
        obtain ⟨u₂, hu₂, -⟩ := i.2.2.2.2.2
        exact (hle _ _ _ i.2.2.1.2.2.2 u₁ hu₁ u₂ hu₂ q hq).1⟩, i.2.2.2.1⟩,
      ⟨⟨i.2.2.1.1, i.2.2.1.2.1, i.2.2.1.2.2.1, ⟨_, i.2.2.2.2.2⟩, fun q hq => by
        obtain ⟨u₁, hu₁, -⟩ := i.2.2.2.1.2
        obtain ⟨u₂, hu₂, -⟩ := i.2.2.2.2.2
        exact (hle _ _ _ i.2.2.1.2.2.2 u₁ hu₁ u₂ hu₂ q hq).2⟩, i.2.2.2.2⟩⟩) ?_
  rintro ⟨y, ⟨a, ha⟩, ⟨b, hb⟩, O₁, O₂⟩ ⟨y', ⟨a', ha'⟩, ⟨b', hb'⟩, O₁', O₂'⟩ h
  cases h
  rfl

/-- **The ends for one path.**  If index one moduli spaces are finite, finitely many classes of
bounded domain carry disks, non-constant disks have index at least one, sequences subconverge to
chains, the orbit space of the class has charts on the line and every broken pair can be glued,
the orbit space is the interior of a compact one-manifold with boundary in bijection with the
broken pairs. -/
theorem exists_compactification_of_path (A : AnalyticData D) (hJ : A.IsPath J)
    (hbdd : ∀ (x y : D.Generator) (M : ℕ), {φ : WhitneyClass (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 |
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ ∧
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
        (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ).Nonempty ∧
        ∀ z ∈ A.marked, ∀ n, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower)
          (range ∘ D.upper) z φ n → n ≤ (M : ℤ)}.Finite)
    (horb : ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
        (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ).Finite)
    (h1 : ∀ p ∈ torus (range ∘ D.lower) ∩ torus (range ∘ D.upper),
      ∀ q ∈ torus (range ∘ D.lower) ∩ torus (range ∘ D.upper),
      ∀ ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) p q,
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w ψ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) p q ψ,
        (∃ c c', u c ≠ u c') →
          ∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ μ → 1 ≤ μ)
    {W : Type*} [MetricSpace W] {e : SymmetricProductSpace D.Surface D.d → W}
    (he : IsEmbedding e) (x z : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 z.1)
    (hfree : IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ)
    (h2 : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 2)
    (hchain : ∀ u : ℕ → moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 z.1 φ,
      HasChainSubseq (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) e J fun n => (u n).1)
    (hline : ∀ p : UnparametrizedModuliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 z.1 φ,
      ∃ Φ : OpenPartialHomeomorph _ ℝ, p ∈ Φ.source)
    (hglue : ∀ b : BrokenPair D J φ, ∀ u₁ ∈ b.2.2.2.1.1, ∀ u₂ ∈ b.2.2.2.2.1,
      IsGluable 𝓘(ℝ, Fin D.d → ℂ) J φ e u₁ u₂) :
    ∃ (P : Type) (_ : TopologicalSpace P) (_ : CompactSpace P) (_ : T2Space P)
      (_ : ChartedSpace (EuclideanHalfSpace 1) P),
      Nonempty (UnparametrizedModuliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 z.1 φ ≃ₜ ↥((𝓡∂ 1).interior P)) ∧
        Nonempty (↥((𝓡∂ 1).boundary P) ≃ BrokenPair D J φ) := by
  refine GLUB.exists_compactification_of_gluing_data D J he.continuous he.injective
    (fun u hu => ?_) (fun a b ψ hψ u hu => ?_) hline
    (finite_brokenPairs A.toNearlySymmetricData hJ hbdd horb x z φ) hglue fun u => ?_
  · obtain ⟨-, h, hφ, -⟩ := hu
    exact exists_ne_of_isMaslovIndex D.isCurveFamily_lower D.isCurveFamily_upper D.crosses x.2 h2
      two_ne_zero h hφ
  · obtain ⟨-, h, hφ, -⟩ := hu
    exact exists_ne_of_isMaslovIndex D.isCurveFamily_lower D.isCurveFamily_upper D.crosses a.2 hψ
      one_ne_zero h hφ
  refine (exists_tendsto_or_isNearBroken D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
    (fun m => D.w_notMem m) hfree h2
    (fun p q ψ v hv l n hn =>
      isClassMultiplicity_nonneg A.toNearlySymmetricData hJ hv (D.w_notMem l) hn)
    h1 he (fun v => (hchain v).exists_discs he (v 0).2.1 fun n =>
      let ⟨h, _⟩ := (v n).2.2
      h) u).imp_right ?_
  rintro ⟨y, hy, ψ₁, ψ₂, hψ₁, hψ₂, u₁, hu₁, u₂, hu₂, j, hj, hnear⟩
  exact ⟨⟨⟨y, hy⟩, ⟨ψ₁, hψ₁⟩, ⟨ψ₂, hψ₂⟩, ⟨_, u₁, hu₁, rfl⟩, ⟨_, u₂, hu₂, rfl⟩⟩,
    u₁, HeegaardFloer.IsTranslate.refl u₁,
    u₂, HeegaardFloer.IsTranslate.refl u₂, j, hj, hnear⟩

end FarFloer.Based.GLUA
