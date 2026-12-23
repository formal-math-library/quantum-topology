/-
The differential squares to zero, from curves through the trajectories of index two.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.PairClauses
import Canon.InstantonFloer.Closed.Proofs.Gluing.PairFamily
import Canon.InstantonFloer.Closed.Proofs.Gluing.PairOrientationSign
import Canon.InstantonFloer.Closed.Proofs.Gluing.PairSurjective

/-!
# The broken pairs of admissible data

At every broken pair of admissible data the first piece, normalised, and the second have glued
trajectories of index two, and translates of these contain what comes near the pair.  So they
make the half-line with its phases which `differential_comp_differential_of_phases` asks for,
with the product of the signs of the pieces for the determinant of the phases on positive
tangents.

## Main results

* `FarTopology.InstantonClosed.exists_gaugeTransform_eq_of_pair`: ends of glued trajectories.
* `FarTopology.InstantonClosed.differential_comp_differential_of_indexTwoCurves`: the law.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter MeasureTheory InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element}

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
/-- An image of a form under the transformations is an image of its image under two of them. -/
theorem exists_gaugeTransform_eq_of_pair {h k g : M → ℍ[ℝ]} (hh : h ∈ gaugeGroup M)
    (hk : k ∈ gaugeGroup M) (hg : g ∈ gaugeGroup M) (Y : Form M) :
    ∃ g' ∈ gaugeGroup M,
      gaugeTransform e g' (gaugeTransform e h (gaugeTransform e k Y)) = gaugeTransform e g Y := by
  set K := fun x => k x * h x with hK
  have hKm : K ∈ gaugeGroup M := mul_mem_gaugeGroup hk hh
  have hm := mul_mem_gaugeGroup (star_mem_gaugeGroup hKm) hg
  refine ⟨fun x => star (K x) * g x, hm, ?_⟩
  rw [← gaugeTransform_mul e hk hh, ← hK, ← gaugeTransform_mul e hKm hm]
  congr 1
  funext x
  rw [← mul_assoc, mul_star_of_mem_gaugeGroup hKm x, one_mul]

variable [ConnectedSpace M]

/-- **The differential squares to zero** for admissible data on an integral homology sphere, given
curves through the normalised trajectories of index two with positive tangents and phases moving
along them. -/
theorem differential_comp_differential_of_indexTwoCurves
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (hπ : IsAdmissible P π)
    (hS : HasSwitchTheory P π) (d : OrientationData P π)
    (hcurves : ∀ η : ℝ, 0 < η → (∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π,
        perturbedChernSimons P π q < perturbedChernSimons P π p →
          η < perturbedChernSimons P π p - perturbedChernSimons P π q) →
      (∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ k : ℤ,
        0 < perturbedChernSimons P π p - perturbedChernSimons P π q + k →
          2 * η ≤ perturbedChernSimons P π p - perturbedChernSimons P π q + k) →
      ∀ a c, ∃ G : trajectoryModuli d η a c → ℝ → trajectoryModuli d η a c,
      (∀ x, ContinuousOn (G x) (Icc (-1) 1)) ∧ (∀ x, InjOn (G x) (Icc (-1) 1)) ∧
      (∀ x, G x 0 = x) ∧ (∀ x ε, 0 < ε → ε ≤ 1 → G x '' Ioo (-ε) ε ∈ 𝓝 x) ∧
      (∀ x, ∀ᶠ r in 𝓝 (0 : ℝ), ∃ k, IsPositiveTangent d a c (G x r).1 k ∧
        ∀ (t : ℝ) (h : Form M), IsConnection h →
          (∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ →
            l2Inner e (covDeriv e (pathForm (G x r).1 t) ψ) h = 0) →
          HasDerivAt (fun s => l2Inner e (pathForm (G x s).1 t) h) (l2Inner e (k t).2 h) r) ∧
      ∀ x, ∃ k, IsPositiveTangent d a c x.1 k ∧
        ∀ (ρ : ℝ → ℝ) (R t : ℝ) (V : ℝ → Form M), Continuous ρ → (∀ s, R < |s| → ρ s = 0) →
          (∀ i, Continuous fun p : ℝ × M => V p.1 i p.2) →
          (∀ s, |s| ≤ R → IsConnection (V (t + s)) ∧
            ∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ →
              l2Inner e (covDeriv e (pathForm x.1 (t + s)) ψ) (V (t + s)) = 0) →
          HasDerivAt (fun r => neckPhase e ρ 1 (fun _ => V) t (G x r).1)
            (-∫ s, ρ s * l2Inner e (k (t + s)).2 (V (t + s))) 0) :
    differential d ∘ₗ differential d = 0 := by
  obtain ⟨f, hinv, -, -, hindexOne, hindexTwo⟩ := exists_trajectoryPotential hM hπ
  refine differential_comp_differential_of_phases hM hπ hS d hcurves
    fun η hη hquantum _ a c p σ τ hσ hτ => ?_
  clear hcurves
  obtain ⟨⟨L, hL, hLO⟩, hσ'⟩ := id hσ
  obtain ⟨⟨⟨B, k⟩, hB, hBO⟩, hτ'⟩ := id hτ
  obtain ⟨L, h⟩ := L
  change translationOrbit L = _ at hLO
  obtain ⟨A, hA, hAO, hA0⟩ := exists_normalised_piece hπ d hindexOne hη hquantum hL
  replace hAO := hAO.trans hLO
  obtain ⟨hbc, hne'⟩ := ends_ne_of_mem_indexOneTrajectories hπ d hB
  obtain ⟨-, hne⟩ := ends_ne_of_mem_indexOneTrajectories hπ d hA
  obtain ⟨δ, T₁, R, L₀, ρ, v, u, g, W, Z, P₀, hδ, -, hρ, hρK, hZ, hP, hlip, hW, hv, hEP, hslow,
    hbound, hvel, hvel'⟩ := exists_pairFamily hπ d hindexOne hquantum hinv hindexTwo hA hB
  have ha := rep_mem_criticalSet d a
  have hb := rep_mem_criticalSet d p.1.1
  have hβ := gaugeTransform_mem_criticalSet P π hA.1 hb
  have hk' := gaugeTransform_mem_criticalSet P π hB.1 (rep_mem_criticalSet d c)
  have hγ := gaugeTransform_mem_criticalSet P π hA.1 hk'
  have hβi : IsIrreducible e (gaugeTransform e h (d.rep p.1.1)) :=
    isIrreducible_gaugeTransform (isIrreducible_rep d _) hA.1
  have hγi : IsIrreducible e (gaugeTransform e h (gaugeTransform e k (d.rep c))) :=
    isIrreducible_gaugeTransform (isIrreducible_gaugeTransform (isIrreducible_rep d _) hB.1) hA.1
  have hB' := isFlowLine_gaugeTransform hA.1 hb.1 hk'.1 hB.2.1
  have hnep : gaugeTransform e h (d.rep p.1.1) ≠
      gaugeTransform e h (gaugeTransform e k (d.rep c)) := fun heq => hne' (by
    have := congrArg (gaugeTransform e fun x => star (h x)) heq
    rwa [gaugeTransform_star_gaugeTransform hA.1, gaugeTransform_star_gaugeTransform hA.1] at this)
  have hdrop : perturbedChernSimons P π (gaugeTransform e h (d.rep p.1.1)) -
      perturbedChernSimons P π (gaugeTransform e h (gaugeTransform e k (d.rep c))) =
      perturbedChernSimons P π (d.rep p.1.1) -
        perturbedChernSimons P π (gaugeTransform e k (d.rep c)) := by
    rw [perturbedChernSimons_gaugeTransform P π hb.1 hA.1,
      perturbedChernSimons_gaugeTransform P π hk'.1 hA.1]
    ring
  have honeB : HasIndexOne P π fun s => gaugeTransform e h (B s) :=
    (hindexOne _ hβ hβi _ hγ hγi _ hB').2 (by
      rw [hdrop, hinv h hA.1 _ hb.1, hinv h hA.1 _ hk'.1]
      exact (hindexOne _ hb (isIrreducible_rep d _) _ hk'
        (isIrreducible_gaugeTransform (isIrreducible_rep d c) hB.1) B hB.2.1).1 hB.2.2)
  have hgs : ∀ T, ∃ g' : M → ℍ[ℝ], T₁ ≤ T → g' ∈ gaugeGroup M ∧
      InstantonFloer.Closed.IsFlowLine P π (d.rep a)
        (gaugeTransform e g' (gaugeTransform e h (gaugeTransform e k (d.rep c)))) (W T) := by
    intro T
    by_cases hT : T₁ ≤ T
    · obtain ⟨g', hg', hgg⟩ :=
        exists_gaugeTransform_eq_of_pair (e := e) hA.1 hB.1 (hW T hT).1 (d.rep c)
      exact ⟨g', fun _ => ⟨hg', by rw [hgg, ← (hW T hT).2.2.2.1]; exact (hW T hT).2.1.1⟩⟩
    · exact ⟨fun _ => 1, fun h => absurd h hT⟩
  choose g' hg' using hgs
  have hZW : ∀ T, T₁ ≤ T → ∀ t x i, Z T (t, x) i = W T t i x := fun T hT t x i => by
    rw [← (hW T hT).2.2.2.1]
    rfl
  have hsurj := eventually_exists_translate_eq_glued (β := gaugeTransform e h (d.rep p.1.1))
    (γ := gaugeTransform e h (gaugeTransform e k (d.rep c))) (Z := Z) (P₀ := P₀) (B := W)
    (g := u) (η := η) (c := c) d hπ hA.2.1 hB' hβ hγ hβi hγi hne hnep
    (hπ.2.2 _ ha _ hβ A hA.2.1) hA.2.2 (hπ.2.2 _ hβ _ hγ _ hB') honeB hδ hρ hρK
    (fun T hT => (hv T hT).1) (fun T hT => (hv T hT).2.1) (fun T hT => (hv T hT).2.2.2)
    (fun T hT => (hv T hT).2.2.1) (fun T hT => (hW T hT).2.2.2.2.2)
    (fun T hT => (hW T hT).2.2.2.2.1) hg' hZW hZ hP hlip hEP
  have hσA : IsTrajectorySign P π (d.framing a)
      ((d.framing p.1.1).transport (gaugeConj h) (gaugeConj h⁻¹)) A σ := hσ' (A, h) hA hAO
  have hτB : IsTrajectorySign P π (d.framing p.1.1)
      ((d.framing c).transport (gaugeConj k) (gaugeConj k⁻¹)) B τ := hτ' (B, k) hB hBO
  have hsign := eventually_pos_of_pairTrajectories hM hπ hS d η a p.1.1 c A B h k σ τ hA hB
    hσA hτB δ T₁ R v u g Z P₀ hδ
    (fun T hT => ⟨(hv T hT).1, (hv T hT).2.2.1⟩)
  have hpath : ∀ T, T₁ ≤ T → g T ∈ gaugeGroup M ∧
      IsIndexTwoTrajectory P π (d.rep a) (gaugeTransform e (g T) (d.rep c)) (pathForm (Z T)) ∧
      (∀ t, u T t ∈ gaugeGroup M) ∧ ∀ t, pathForm (Z T) t =
        gaugeTransform e (u T t) (preglue (gaugeTransform e h (d.rep p.1.1)) A
          (fun s => gaugeTransform e h (B s)) T (t - T) + (v T t).2) := fun T hT => by
    obtain ⟨h₁, h₂, -, h₄, h₅, -, -, -, h₉, -⟩ := hW T hT
    exact ⟨h₁, h₂, h₉, fun t => by rw [h₄]; exact h₅ t⟩
  replace hsign := hsign hpath hP hEP
  exact exists_pairClauses_of_trajectories (σ := σ) (τ' := τ) (g := g) (P₀ := P₀) d hη p hbc hA
    hAO hA0 hB hBO hZ (fun T hT => (hW T hT).1) (fun T hT => (hW T hT).2.1)
    (fun T hT => (hW T hT).2.2.1) hP hEP hslow hbound hvel hvel' hsurj hsign

end FarTopology.InstantonClosed

end
