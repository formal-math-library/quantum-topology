/-
A holomorphic triangle has a non-negative domain.
-/
import Canon.FloerAnalysis.TriangleMap
import Canon.Lemmas.FloerAnalysis.HS.TriangleJumps
import Canon.Lemmas.FloerAnalysis.TRI.PolygonClass
import Canon.Lemmas.FloerAnalysis.TRI.Positivity
import Canon.Lemmas.FloerAnalysis.TRI.TriangleMultiplicity

/-!
# The domain of a holomorphic triangle

A class of triangles has as domain the windings of any of its representatives.  When it contains
a triangle holomorphic for structures that are the complex structure near the divisors of marked
points, one at least in every region, this domain is non-negative.

## Main results

* `FloerAnalysis.HS.exists_nonneg_isTriangleDomain`: the domain and its sign.
* `FloerAnalysis.HS.rigidTriangles_domain`: for a rigid triangle it also avoids the basepoints.
-/

open Set Filter Metric Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open scoped Manifold ContDiff

namespace FloerAnalysis.HS

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {B : Set S} {V : Set (SymmetricProductSpace S d)}
  {J : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {x y v : SymmetricProductSpace S d}

/-- **Positivity.**  The class of a triangle holomorphic for structures that are the complex
structure on a neighbourhood `V` of the divisors of the marked points has, as the domain of the
triangle, one without negative values, which gives all its multiplicities. -/
theorem exists_nonneg_isTriangleDomain (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hV : IsOpen V)
    (hBV : SymmetricProductSpace.mk '' {p : Fin d → S | ∃ k, p k ∈ B} ⊆ V)
    (hJ : ∀ z ∈ ball (0 : ℂ) 1, ∀ x ∈ V, ∀ v : Fin d → ℂ, J z x v = Complex.I • v)
    (hB : ∀ p ∈ (univ \ (circleSet a ∪ circleSet b)) \ circleSet c,
      (connectedComponentIn ((univ \ (circleSet a ∪ circleSet b)) \ circleSet c) p ∩ B).Nonempty)
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) J ψ) :
    ∃ f : S → ℤ, IsTriangleDomain a b c x y v f ∧
      (∀ p ∈ (univ \ (circleSet a ∪ circleSet b)) \ circleSet c, 0 ≤ f p) ∧
      ∀ p, p ∉ circleSet a → p ∉ circleSet b → p ∉ circleSet c →
        ∀ n, IsTriangleMultiplicity p ψ n ↔ n = f p := by
  obtain ⟨h, rfl, hsm, hhol⟩ := hu
  obtain ⟨f, hwind, hf⟩ := exists_isTriangleDomain ha hb hc h
  have hmult : ∀ p, p ∉ circleSet a → p ∉ circleSet b → p ∉ circleSet c → ∀ n,
      IsTriangleMultiplicity p
        (Quot.mk _ ⟨u, h⟩ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b))
          (torus (range ∘ c)) x y v) n ↔ n = f p :=
    fun p h₁ h₂ h₃ n => (isTriangleMultiplicity_mk_iff (fun k hk => h₁ (mem_iUnion.2 ⟨k, hk⟩))
      (fun k hk => h₂ (mem_iUnion.2 ⟨k, hk⟩)) (fun k hk => h₃ (mem_iUnion.2 ⟨k, hk⟩)) h).trans
      ⟨fun h' => h'.unique SymmetricProductSpace.isQuotientMap_mk.surjective (hwind p h₁ h₂ h₃),
        fun e => e ▸ hwind p h₁ h₂ h₃⟩
  refine ⟨f, hf, fun p hp => ?_, hmult⟩
  obtain ⟨q, hqc, hqB⟩ := hB p hp
  rw [← hf.const p hp q hqc]
  have hq := connectedComponentIn_subset _ _ hqc
  have h₁ : q ∉ circleSet a := fun h' => hq.1.2 (Or.inl h')
  have h₂ : q ∉ circleSet b := fun h' => hq.1.2 (Or.inr h')
  obtain ⟨u', h', he, hn⟩ := (hmult q h₁ h₂ hq.2 (f q)).2 rfl
  refine (Polygon.nonneg_of_homotopicWith hV ?_ hJ hsm (fun z hz _ => hhol z hz)
    (P := IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v)
    (fun g hg z hz hmem => ?_) ((Polygon.triangleClass_mk_eq_iff ⟨u', h'⟩ ⟨u, h⟩).1 he) hn).1
  · rintro _ ⟨P, ⟨k, hk⟩, rfl⟩
    exact hBV ⟨P, ⟨k, hk ▸ hqB⟩, rfl⟩
  · obtain ⟨P, ⟨k, hk⟩, hP⟩ := hmem
    have key : ∀ {γ : Fin d → Circle → S}, q ∉ circleSet γ → g z ∉ torus (range ∘ γ) := by
      rintro γ hγ ⟨P', hP', he'⟩
      obtain ⟨σ, rfl⟩ := (mk_fibres P' P).1 (he'.trans hP.symm)
      exact hγ (hk ▸ mem_iUnion.2 ⟨σ k, hP' (σ k)⟩)
    rcases le_total 0 (z : ℂ).re with hre | hre
    · exact key h₁ (hg.2.2.2.1 z hz hre)
    · rcases le_total (z : ℂ).im 0 with him | him
      · exact key h₂ (hg.2.2.2.2.1 z hz hre him)
      · exact key hq.2 (hg.2.2.2.2.2 z hz hre him)

variable {k : ℕ} {w : Fin k → S}

/-- A rigid triangle has a non-negative domain that vanishes at the basepoints and gives all
multiplicities of its class. -/
theorem rigidTriangles_domain (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c)
    (hV : IsOpen V) (hBV : SymmetricProductSpace.mk '' {p : Fin d → S | ∃ k, p k ∈ B} ⊆ V)
    (hJ : ∀ z ∈ ball (0 : ℂ) 1, ∀ x ∈ V, ∀ v : Fin d → ℂ, J z x v = Complex.I • v)
    (hB : ∀ p ∈ (univ \ (circleSet a ∪ circleSet b)) \ circleSet c,
      (connectedComponentIn ((univ \ (circleSet a ∪ circleSet b)) \ circleSet c) p ∩ B).Nonempty)
    (hw : ∀ i, w i ∉ circleSet a ∧ w i ∉ circleSet b ∧ w i ∉ circleSet c)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : u ∈ rigidTriangles (range ∘ a) (range ∘ b) (range ∘ c) w J x y v) :
    ∃ (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v)
      (f : S → ℤ), IsWFreeTriangle w ψ ∧ IsTriangleDomain a b c x y v f ∧
        (∀ p ∈ range w, f p = 0) ∧
        (∀ p ∈ (univ \ (circleSet a ∪ circleSet b)) \ circleSet c, 0 ≤ f p) ∧
        ∀ p, p ∉ circleSet a → p ∉ circleSet b → p ∉ circleSet c →
          ∀ n, IsTriangleMultiplicity p ψ n ↔ n = f p := by
  obtain ⟨ψ, hψ, -, hmem⟩ := hu
  obtain ⟨f, hf, hnn, hmult⟩ := exists_nonneg_isTriangleDomain ha hb hc hV hBV hJ hB hmem
  refine ⟨ψ, f, hψ, hf, ?_, hnn, hmult⟩
  rintro _ ⟨i, rfl⟩
  exact (hψ i (f (w i))).1 ((hmult _ (hw i).1 (hw i).2.1 (hw i).2.2 _).2 rfl)

end FloerAnalysis.HS
