/-
The Alexander norm of a fibred class of a 3-manifold with first Betti number one: proof.
-/
import Canon.Lemmas.FurtherTheorems.AlexanderNorm.Proofs.FibredGenerator
import Canon.FurtherTheorems.AlexanderNorm.Statements

/-!
# The Alexander norm of a fibred generator: proof

The Alexander module of a class that a bundle over the circle represents is the first homology of
the fibre, and the fibre has the least complexity among the surfaces dual to the class.

* `FurtherTheorems.AlexanderNorm.alexanderNorm_eq_thurstonNormOfHom_add_proved`: the theorem.
-/

open scoped Manifold ContDiff
open Manifold3

-- The statement reads the norm of `ℂ` through the normed field, not through its C⋆-algebra.
attribute [local instance 10000] NormedField.toNormedCommRing

namespace FurtherTheorems.AlexanderNorm

/-- **McMullen's bound for first Betti number one is an equality on fibred classes**, proved.

Route: McMullen's proof.  The Alexander norm of a generator is the breadth of an order of its
Alexander module (`FurtherTheorems.AlexanderNorm.alexanderNorm_realClass_eq_of_breadth_eq`).  The
fundamental group of the fibre is the kernel of the class
(`Topology.CircleBundle.injective_map_component_and_range_eq_ker`), so this module is the first
homology of the fibre, and the breadth is its rank
(`FurtherTheorems.AlexanderNorm.exists_isOfType_fibre_and_finrank`).  By Thurston's theorem the fibre
has the least complexity in its class
(`Topology.CircleBundle.mul_chiMinusOfType_le_of_isDualSurface`).  Departures: the bundle need not
be smooth, so the fibre is first shown to be homeomorphic to a smooth surface
(`FurtherTheorems.AlexanderNorm.exists_isOfType_of_injective_prod_real`); the exceptions, bundles of
spheres and discs, are identified
(`FurtherTheorems.AlexanderNorm.eulerCharacteristic_fibre_nonpos_iff`). -/
theorem alexanderNorm_eq_thurstonNormOfHom_add_proved
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (o : Manifold.Orientation (𝓡∂ 3) M) {k : ℕ} (hbd : Nonempty (BoundaryTori M k)) (x₀ : M)
    (hb : AlgebraicTopology.bettiNumber 1 M = 1)
    (φ : FundamentalGroup M x₀ →* Multiplicative ℤ) (hφ : Subgroup.zpowers φ = ⊤)
    {F : Type} [TopologicalSpace F] [T2Space F] [CompactSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] (f : C(M, Circle)) (hf : Bundle.IsFiberBundle F f)
    (hfφ : ∀ γ : FundamentalGroup M x₀,
      Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) = φ γ) :
    (AlgebraicTopology.eulerCharacteristic F ≤ 0 ↔
      ¬ Nonempty (M ≃ₜ Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
        ¬ Nonempty (M ≃ₜ Circle × Metric.closedBall (0 : ℂ) 1)) ∧
    (AlgebraicTopology.eulerCharacteristic F ≤ 0 →
      (∃ Δ, IsAlexanderPolynomial x₀ Δ) ∧
      ∀ Δ, ∀ hΔ : IsAlexanderPolynomial x₀ Δ,
        ∃ m b : ℕ, thurstonNormOfHom φ = m ∧ AlgebraicTopology.bettiNumber 3 M = b ∧
          alexanderNorm hΔ (realClass φ) = m + 1 + b) := by
  obtain ⟨⟨_, _, hn⟩, h3, hΔ, -⟩ := alexanderNorm_le_thurstonNormOfHom_add_proved o hbd x₀ hb φ hφ
  have hn : Module.finrank ℤ (FreeFirstHomology M x₀) = 1 := by exact_mod_cast hn.trans hb
  -- the fibres are homeomorphic to `F`
  have hf' : ∀ b : Circle, ∃ e : Bundle.Trivialization (f ⁻¹' {b}) f, b ∈ e.baseSet := fun b => by
    obtain ⟨e, he⟩ := hf b
    exact ⟨e.transFiberHomeomorph (e.preimageSingletonHomeomorph he).symm, he⟩
  obtain ⟨e, he⟩ := hf (f x₀)
  have hF : TopManifold.IsTopologicalManifold 2 ↥(f ⁻¹' {f x₀}) :=
    (TopManifold.isTopologicalManifold_of_compactSpace fun x : F =>
      ⟨chartAt (EuclideanHalfSpace 2) x, mem_chart_source _ x⟩).of_homeomorph
        (e.preimageSingletonHomeomorph he).symm
  rw [← AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph (e.preimageSingletonHomeomorph he)]
  refine ⟨eulerCharacteristic_fibre_nonpos_iff o hbd (surjective_of_zpowers_eq_top hn hφ) f hf' hfφ
    hF, fun hχ => ⟨hΔ, fun Δ hΔ => ?_⟩⟩
  obtain ⟨m, hm, hA⟩ := exists_alexanderNorm_eq_add o hn hφ f hf' hfφ hF hχ
  exact ⟨m, _, hm, by rw [h3]; split_ifs <;> simp, hA hΔ⟩

end FurtherTheorems.AlexanderNorm
