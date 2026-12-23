/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.TRI.Proofs.TriangleLimitAtComplexStructure
import Canon.Lemmas.FloerAnalysis.HS.Proofs.SmallTriangleLimit

/-!
# Triangles near the one small triangle, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.HS.Proofs.SmallTriangleLimit`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open Complex Filter Set Metric HeegaardFloer
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarFloer.Based

open FloerAnalysis

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}

variable {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
  {D₀ : Set D.Surface} {u₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  (h₀ : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) x.1 y.1 v.1 u₀)
  {J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {F : ℕ → FamilySpace.Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

include Δ in
/-- **Near the one triangle.**  When the triangles of the complex structure in the classes of
multiplicity zero at `D₀` are `u₀` alone, those of families that tend to it are eventually in
every neighbourhood of `u₀` and in its class. -/
theorem eventually_near_triangle (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hw : range D.w ⊆ D₀)
    (hoff : ∀ q ∈ D₀, ∀ k, q ∉ range (D.curve i k) ∧ q ∉ range (D.curve j k) ∧
      q ∉ range (D.curve l k))
    (hpos₁ : D.HasPositiveDiscsAt D₀ x) (hpos₂ : D.HasPositiveDiscsAt D₀ y)
    (hpos₃ : D.HasPositiveDiscsAt D₀ v)
    (hbd : ∃ M : ℕ, ∀ c : D.TriClass x y v, (∀ q ∈ D₀, IsTriangleMultiplicity q c 0) →
      (∀ z ∈ Δ.marked, ∀ m, IsTriangleMultiplicity z c m → 0 ≤ m) →
      ∀ z ∈ Δ.marked, ∀ m, IsTriangleMultiplicity z c m → m ≤ (M : ℤ))
    (huniq : {w | ∃ c : D.TriClass x y v, (∀ q ∈ D₀, IsTriangleMultiplicity q c 0) ∧
      w ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (fun _ => StandardDisk.smulI 0) c} = {u₀})
    (hJ : ∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J n k))
    (hfam : ∀ n, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric (J n 0) (J n 1) (J n 2) 1 (F n))
    (hF : Tendsto F atTop (𝓝 fun _ => complexStructure (SymmetricProductSpace D.Surface D.d)))
    {U : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} (hU : U ∈ 𝓝 u₀) :
    ∀ᶠ n in atTop, ∀ c : D.TriClass x y v, (∀ q ∈ D₀, IsTriangleMultiplicity q c 0) →
      ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (F n) c, u ∈ U ∧ c = Quot.mk _ ⟨u₀, h₀⟩ := by
  obtain ⟨O, hOU, hO, hu₀⟩ := mem_nhds_iff.1 hU
  refine (Δ.eventually_mem_near_complexStructure hij hjl hil hw hoff hpos₁ hpos₂ hpos₃ hbd hO
    (P := fun c => c = Quot.mk _ ⟨u₀, h₀⟩) (fun c hc W hW => ?_) hJ hfam hF).mono
    fun n hn c hc u hu => ⟨hOU (hn c hc u hu).1, (hn c hc u hu).2⟩
  obtain rfl : W = u₀ := huniq.le ⟨c, hc, hW⟩
  obtain ⟨h, e, -⟩ := hW
  exact ⟨hu₀, e.symm⟩

end MultiAnalyticData

end FarFloer.Based

end
