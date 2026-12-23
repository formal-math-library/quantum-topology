/-
The triangle on small regions that other strands cross.
-/
import Canon.Lemmas.FloerAnalysis.HS.CrossedTriangles
import Canon.Lemmas.FloerAnalysis.HS.SmallTriangles

/-!
# Small triangles crossed by strands

Let disjoint triangular regions have their right sides on a closed part `E` of the first family,
the rest of which meets them in a closed set, and their other sides on the second and third one.
Then, also when strands of the first family cross the regions, there is for the complex structure
exactly one holomorphic triangle with their vertices and with multiplicity zero at a dense set of
points outside them and off the curves.

## Main results

* `FloerAnalysis.setOf_crossedTriangle_eq`: exactly one triangle.
-/

open Set Metric Complex HeegaardFloer SymmetricProductSpace
open scoped Manifold ContDiff

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Set S} {K : Fin d → Set S} {Φ : Fin d → S → ℂ} {Ψ : Fin d → ℂ → S}

/-- **Exactly one triangle on crossed regions.** -/
theorem setOf_crossedTriangle_eq {E : Set S}
    (hR : ∀ k, IsTriangleRegion (K k) E ((⋃ j, b j) ∪ ⋃ j, c j) (Φ k) (Ψ k))
    (ha : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → (mk fun k => Ψ k z) ∈ torus a)
    (hb : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → z.im ≤ 0 → (mk fun k => Ψ k z) ∈ torus b)
    (hc : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → 0 ≤ z.im → (mk fun k => Ψ k z) ∈ torus c)
    {x y v : SymmetricProductSpace S d} (hx : x = mk fun k => Ψ k (-I))
    (hy : y = mk fun k => Ψ k (-1)) (hv : v = mk fun k => Ψ k I)
    (hdisj : Pairwise (Function.onFun Disjoint K)) (hE : IsClosed E)
    (hrest : IsClosed (((⋃ j, a j) ∩ ⋃ k, K k) \ E)) (hvE : ∀ k, Ψ k (-I) ∈ E)
    {D : Set S} (hD : (⋃ k, K k)ᶜ ⊆ closure D) (hDa : ∀ p ∈ D, p ∉ (⋃ j, a j))
    (hDb : ∀ p ∈ D, p ∉ (⋃ j, b j)) (hDc : ∀ p ∈ D, p ∉ (⋃ j, c j))
    (hDK : ∀ p ∈ D, ∀ k, p ∉ K k) :
    ∃ (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))
      (h : IsWhitneyTriangle (torus a) (torus b) (torus c) x y v u),
      (∀ z, u z = mk fun k => Ψ k z) ∧
      (∀ p ∈ D, IsTriangleMultiplicity p
        (Quot.mk _ ⟨u, h⟩ : TriangleClass (torus a) (torus b) (torus c) x y v) 0) ∧
      {w | ∃ ψ : TriangleClass (torus a) (torus b) (torus c) x y v,
        (∀ p ∈ D, IsTriangleMultiplicity p ψ 0) ∧
          w ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) (fun _ => StandardDisk.smulI 0) ψ} = {u} := by
  obtain ⟨u, h, hu, hmem, hmult⟩ := exists_smallTriangle ha hb hc hx hy hv hR
  refine ⟨u, h, hu, fun p hp => hmult p (hDK p hp), Set.eq_singleton_iff_unique_mem.2
    ⟨⟨_, fun p hp => hmult p (hDK p hp), hmem⟩, fun w hw => ?_⟩⟩
  obtain ⟨ψ, hψ, hwψ⟩ := hw
  have havoid := fun (z : closedBall (0 : ℂ) 1) (_ : ‖(z : ℂ)‖ < 1) p (hp : p ∈ D) =>
    notMem_points_of_multiplicity_zero hDa hDb hDc hψ hwψ z hp
  obtain ⟨h', -, hsm, hhol⟩ := hwψ
  refine ContinuousMap.ext fun z => (eq_productTriangle_of_crossed hR hdisj hE hrest hvE
    ⟨hsm, hhol⟩ (fun z h1 h2 p hp => mem_iUnion_of_mem_points (h'.2.2.2.1 z h1 h2) hp)
    (fun z h1 h2 p hp => ?_) (fun z hz => ?_) hD havoid z).trans (hu z).symm
  · rcases le_total (z : ℂ).im 0 with h3 | h3
    · exact Or.inl (mem_iUnion_of_mem_points (h'.2.2.2.2.1 z h1 h2 h3) hp)
    · exact Or.inr (mem_iUnion_of_mem_points (h'.2.2.2.2.2 z h1 h2 h3) hp)
  · rcases hz with hz | hz | hz
    · rw [h'.1 z hz, hx, hz]
    · rw [h'.2.1 z hz, hy, hz]
    · rw [h'.2.2.1 z hz, hv, hz]

end FloerAnalysis
