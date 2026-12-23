/-
One blocked triangle near the complex structure from one along sequences.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.TriangleMaps
import Canon.Lemmas.FloerAnalysis.HS.NearbyFamilies

/-!
# The near counts of a move

Let test points contain the basepoints and the marked points, and let the rigid triangles of a
pair be those of index zero in the classes that vanish at all test points.  Then these are the
blocked triangles of the pair as well, and one of them along all families that tend to the complex
structure gives the near counts.

## Main results

* `FarFloer.Signs.blockedTriangles_eq`: the blocked triangles by test points.
* `FarFloer.Signs.hasNearTriangleCounts_of_eventually`: the near counts.
-/

open Set Function Filter HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.HS
open FloerAnalysis.Isotopy
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarFloer.Signs

variable {D : PointedDiagram} {z : Finset D.Surface} {a b c : Fin D.d → Circle → D.Surface}
  {ha : IsDiagramFamily D a} {hb : IsDiagramFamily D b} {hc : IsDiagramFamily D c}
  {hab : CurveFamily.Crosses a b} {hbc : CurveFamily.Crosses b c}
  {hac : CurveFamily.Crosses a c} {h3 : circleSet a ∩ circleSet b ∩ circleSet c = ∅}

variable (Δ : MultiAnalyticData (moveTriple ha hb hc hab hbc hac h3))

/-- **The blocked triangles by test points.** -/
theorem blockedTriangles_eq {P : Set D.Surface} (hP : range D.w ∪ ↑z ⊆ P)
    (hoff : ∀ p ∈ P, p ∉ circleSet a ∧ p ∉ circleSet b ∧ p ∉ circleSet c)
    {x θ v : SymmetricProductSpace D.Surface D.d}
    {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hfam : IsTriangleFamily (range ∘ a) (range ∘ b) (range ∘ c) Δ.marked Δ.nearDiagonal
      Δ.metric Jab Jbc Jac 1 K)
    (hrigid : rigidTriangles (range ∘ a) (range ∘ b) (range ∘ c) D.w K x θ v =
      {u | ∃ ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ v,
        (∀ p ∈ P, IsTriangleMultiplicity p ψ 0) ∧
        (∀ μ, IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ μ ↔ μ = 0) ∧
          u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ}) :
    {u | ∃ ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ v,
        IsBlockedTriangle (withCircles ha hc hac) z a b c ψ ∧
          u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ} =
      {u | ∃ ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ v,
        (∀ p ∈ P, IsTriangleMultiplicity p ψ 0) ∧
        (∀ μ, IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ μ ↔ μ = 0) ∧
          u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ} := by
  ext u
  constructor <;> rintro ⟨ψ, h⟩
  · obtain ⟨⟨hμ, hw, -⟩, hu⟩ := h
    exact hrigid.subset ⟨ψ, hw, hμ, hu⟩
  · obtain ⟨hψ, hμ, hu⟩ := h
    obtain ⟨f, -, -, hmult⟩ :=
      exists_nonneg_domain_of_mem_triangleModuli Δ (i := 0) (j := 1) (l := 2) hfam hu
    have hm : ∀ p ∈ P, ∀ m, IsTriangleMultiplicity p ψ m ↔ m = 0 := fun p hp m => by
      have h := hmult p (hoff p hp).1 (hoff p hp).2.1 (hoff p hp).2.2
      rw [(h 0).1 (hψ p hp)]
      exact h m
    exact ⟨ψ, ⟨hμ, fun i => hm _ (hP (Or.inl (mem_range_self i))),
      fun p hp => hm p (hP (Or.inr hp))⟩, hu⟩

/-- **The near counts from sequences.** -/
theorem hasNearTriangleCounts_of_eventually {θ : SymmetricProductSpace D.Surface D.d}
    {R : SymmetricProductSpace D.Surface D.d → SymmetricProductSpace D.Surface D.d → Prop}
    (hpair : ∀ (x : (withCircles ha hb hab).Generator) (v : (withCircles ha hc hac).Generator),
      R x.1 v.1 → ∃ P : Set D.Surface, range D.w ∪ ↑z ⊆ P ∧
        (∀ p ∈ P, p ∉ circleSet a ∧ p ∉ circleSet b ∧ p ∉ circleSet c) ∧
        (∀ {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
            (SymmetricProductSpace D.Surface D.d)}
          {K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)},
          IsTriangleFamily (range ∘ a) (range ∘ b) (range ∘ c) Δ.marked Δ.nearDiagonal Δ.metric
            Jab Jbc Jac 1 K →
          rigidTriangles (range ∘ a) (range ∘ b) (range ∘ c) D.w K x.1 θ v.1 =
            {u | ∃ ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
                x.1 θ v.1,
              (∀ p ∈ P, IsTriangleMultiplicity p ψ 0) ∧
              (∀ μ, IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ μ ↔ μ = 0) ∧
                u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ}) ∧
        ∀ J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
            (SymmetricProductSpace D.Surface D.d),
          (∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
            (J n k)) →
          (∀ k, Tendsto (fun n => J n k) atTop (𝓝 (complexStructurePath _))) →
          ∀ K : ℕ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ)
              (SymmetricProductSpace D.Surface D.d),
            (∀ n, IsTriangleFamily (range ∘ a) (range ∘ b) (range ∘ c) Δ.marked Δ.nearDiagonal
              Δ.metric (J n 0) (J n 1) (J n 2) 1 (K n)) →
            Tendsto K atTop
              (𝓝 fun _ => complexStructure (SymmetricProductSpace D.Surface D.d)) →
            ∀ᶠ n in atTop, {u | ∃ ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b))
                (torus (range ∘ c)) x.1 θ v.1,
              (∀ p ∈ P, IsTriangleMultiplicity p ψ 0) ∧
              (∀ μ, IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ μ ↔ μ = 0) ∧
                u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (K n) ψ}.ncard = 1) :
    HasNearTriangleCounts z Δ θ R := by
  have : Finite (withCircles ha hb hab).Generator := (withCircles ha hb hab).finite_generator
  have : Finite (withCircles ha hc hac).Generator := (withCircles ha hc hac).finite_generator
  obtain ⟨_, hJ₀⟩ := Δ.exists_isNearlySymmetric
  obtain ⟨O, hO, h⟩ := exists_nhds_forall_generic (hJ₀ 0 1).1 (hJ₀ 1 2).1
    (Q := fun K => ∀ (x : (withCircles ha hb hab).Generator)
        (v : (withCircles ha hc hac).Generator), R x.1 v.1 →
      {u | ∃ ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
          x.1 θ v.1, IsBlockedTriangle (withCircles ha hc hac) z a b c ψ ∧
        u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ}.ncard = 1)
    fun J hJ hlim K hK hKlim => eventually_all.2 fun x => eventually_all.2 fun v => by
      by_cases hR : R x.1 v.1
      · obtain ⟨P, hP, hoff, hrigid, hone⟩ := hpair x v hR
        filter_upwards [hone J hJ hlim K hK hKlim] with n hn _
        rwa [blockedTriangles_eq Δ hP hoff (hK n) (hrigid (hK n))]
      · exact Eventually.of_forall fun n hn => absurd hn hR
  exact ⟨O, hO, fun J₁ h₁ J₂ h₂ J₃ h₃ p₁ p₂ p₃ => h J₁ h₁ J₂ h₂ J₃ h₃ p₁ p₂ p₃⟩

end FarFloer.Signs

end
