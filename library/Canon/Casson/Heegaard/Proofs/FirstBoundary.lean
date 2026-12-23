/-
The count of a Heegaard splitting whose surface is the boundary of the first handlebody.
-/
import Canon.Casson.Heegaard.Proofs
import Canon.Bridge.Proofs.Heegaard.SmoothExistence
import Canon.Bridge.Proofs.Heegaard.Stabilise
import Canon.Lemmas.Alexander.ConwayNormalized
import Canon.Lemmas.HomologySphere.ThreeSphere
import Canon.Lemmas.Knot.TorusKnotFraming
import Canon.Lemmas.Knot.TorusKnotTubeOrientation
import Canon.Lemmas.Manifold3.SmoothHeegaard
import Canon.Lemmas.Manifold3.SurgeryHomologySphere

/-!
# Casson's formula and the orientation of the Heegaard surface

Casson's formula holds when the Heegaard surface is oriented as the boundary of the handlebody whose
locus comes second.  For the other orientation the intersection number is minus twice the Casson
invariant in every genus, and `(-1) ^ g` times it depends on the splitting.

## Main results

* `Casson.intersectionNumber_eq_neg_two_mul`
* `Casson.exists_forall_neg_one_pow_mul_ne`
-/

open scoped Manifold ContDiff LaurentPolynomial
open SU2Rep Casson.HeegaardSign

namespace Casson

/-- A homomorphism has at most one restriction map of irreducible loci. -/
theorem eq_of_isRestriction {Γ Γ' : Type*} [Group Γ] [Group Γ'] {φ : Γ' →* Γ}
    {r s : irreducibleLocus Γ → irreducibleLocus Γ'}
    (hr : ∀ x, RepSpace.IsRestriction φ x.1 (r x).1)
    (hs : ∀ x, RepSpace.IsRestriction φ x.1 (s x).1) : r = s := by
  funext x
  obtain ⟨_, ρ, rfl, hρ⟩ := x
  exact Subtype.ext ((eq_mk_of_isRestriction (hr ⟨_, ρ, rfl, hρ⟩)).trans
    (eq_mk_of_isRestriction (hs ⟨_, ρ, rfl, hρ⟩)).symm)

/-- **The count for the surface as the boundary of the first handlebody.**  The intersection number
of the moved locus of the first handlebody and that of the second is minus twice the Casson
invariant, whatever the genus. -/
theorem intersectionNumber_eq_neg_two_mul {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    {lam : ∀ (N : Type) [TopologicalSpace N] [T2Space N]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N],
      Manifold.Orientation (𝓡 3) N → Manifold3.IsIntegralHomologySphere (𝓡 3) N → ℤ}
    (hlam : IsCassonInvariant lam) {g : ℕ} {H₁ H₂ : Set M}
    (hs : Manifold3.IsHeegaardSplitting g H₁ H₂) {x₀ : M} (hx₀ : x₀ ∈ H₁ ∩ H₂)
    [HasTraceCharts (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩) (3 * g - 3)]
    [HasTraceCharts (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩) (3 * g - 3)]
    [HasTraceCharts (FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩) (6 * g - 6)]
    {r₁ : irreducibleLocus (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩) →
      irreducibleLocus (FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩)}
    {r₂ : irreducibleLocus (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩) →
      irreducibleLocus (FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩)}
    (hr₁ : ∀ x, RepSpace.IsRestriction (FundamentalGroup.map ⟨Set.inclusion Set.inter_subset_left,
      continuous_inclusion Set.inter_subset_left⟩ ⟨x₀, hx₀⟩) x.1 (r₁ x).1)
    (hr₂ : ∀ x, RepSpace.IsRestriction (FundamentalGroup.map ⟨Set.inclusion Set.inter_subset_right,
      continuous_inclusion Set.inter_subset_right⟩ ⟨x₀, hx₀⟩) x.1 (r₂ x).1)
    {o₁ : Manifold.Orientation (𝓡 (3 * g - 3))
      (irreducibleLocus (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩))}
    {o₂ : Manifold.Orientation (𝓡 (3 * g - 3))
      (irreducibleLocus (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩))}
    {oS : Manifold.Orientation (𝓡 (6 * g - 6))
      (irreducibleLocus (FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩))}
    (hor : IsCassonOrientation g o H₁ H₂ x₀ hx₀ hs o₁ o₂ oS)
    {ψ : ℝ → irreducibleLocus (FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩)
      ≃ₘ⟮𝓡 (6 * g - 6), 𝓡 (6 * g - 6)⟯
      irreducibleLocus (FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩)}
    (hψ : Manifold.IsCompactlySupportedIsotopy (𝓡 (6 * g - 6)) ψ)
    (ht : Manifold.Transverse (𝓡 (3 * g - 3)) (𝓡 (3 * g - 3)) (𝓡 (6 * g - 6)) (ψ 1 ∘ r₁) r₂) :
    Manifold.intersectionNumber o₁ o₂ oS (ψ 1 ∘ r₁) r₂ = -(2 * lam M o hM) := by
  have : T2Space (RepSpace (FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩)) := t2Space_repSpace
  obtain ⟨n, -, hn, hcount⟩ := heegaard_formula_proved M o hM
  obtain ⟨s₂, s₁, _, _, _, hs₂, hs₁, -, -, -, hval⟩ := hcount g H₂ H₁ hs x₀ hx₀
  rw [eq_of_isRestriction hs₁ hr₁, eq_of_isRestriction hs₂ hr₂] at hval
  have h := hval o₂ o₁ oS hor _ hψ.symm ((Manifold.transverse_diffeomorph_comp_iff (ψ 1)
    ((contMDiff_of_isRestriction hr₁).mdifferentiable (by simp))
    ((contMDiff_of_isRestriction hr₂).mdifferentiable (by simp))).1 ht)
  obtain ⟨-, ⟨_, _, _, _, _, x₂, -⟩, -⟩ := hor
  rw [hn lam hlam, intersectionNumber_eq_neg_one_pow_mul hr₂ hr₁ x₂ hψ, ← h, pow_succ]
  ring

/-- There is an integral homology sphere with, for every integer `m`, a Heegaard splitting on which
the following holds.  For Casson's orientations, the surface being the boundary of the first
handlebody, `(-1) ^ g` times the intersection number is not `m`.  So for this orientation of the
surface the sign `(-1) ^ g` of Casson's formula is wrong. -/
theorem exists_forall_neg_one_pow_mul_ne :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N) (_ : IsManifold (𝓡 3) ∞ N)
      (o : Manifold.Orientation (𝓡 3) N),
      Manifold3.IsIntegralHomologySphere (𝓡 3) N ∧ ∀ m : ℤ,
        ∃ (g : ℕ) (H₁ H₂ : Set N) (hs : Manifold3.IsHeegaardSplitting g H₁ H₂) (x₀ : N)
          (hx₀ : x₀ ∈ H₁ ∩ H₂)
          (_ : HasTraceCharts (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩) (3 * g - 3))
          (_ : HasTraceCharts (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩) (3 * g - 3))
          (_ : HasTraceCharts (FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩) (6 * g - 6))
          (r₁ : irreducibleLocus (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩) →
              irreducibleLocus (FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩))
          (r₂ : irreducibleLocus (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩) →
              irreducibleLocus (FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩))
          (o₁ : Manifold.Orientation (𝓡 (3 * g - 3))
            (irreducibleLocus (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩)))
          (o₂ : Manifold.Orientation (𝓡 (3 * g - 3))
            (irreducibleLocus (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩)))
          (oS : Manifold.Orientation (𝓡 (6 * g - 6))
            (irreducibleLocus (FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩)))
          (ψ : ℝ → irreducibleLocus (FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩)
              ≃ₘ⟮𝓡 (6 * g - 6), 𝓡 (6 * g - 6)⟯
              irreducibleLocus (FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩)),
          IsCassonOrientation g o H₁ H₂ x₀ hx₀ hs o₁ o₂ oS ∧
          (∀ x, RepSpace.IsRestriction (FundamentalGroup.map
              ⟨Set.inclusion Set.inter_subset_left,
                continuous_inclusion Set.inter_subset_left⟩ ⟨x₀, hx₀⟩) x.1 (r₁ x).1) ∧
          (∀ x, RepSpace.IsRestriction (FundamentalGroup.map
              ⟨Set.inclusion Set.inter_subset_right,
                continuous_inclusion Set.inter_subset_right⟩ ⟨x₀, hx₀⟩) x.1 (r₂ x).1) ∧
          Manifold.IsCompactlySupportedIsotopy (𝓡 (6 * g - 6)) ψ ∧
          Manifold.Transverse (𝓡 (3 * g - 3)) (𝓡 (3 * g - 3)) (𝓡 (6 * g - 6)) (ψ 1 ∘ r₁) r₂ ∧
          (-1) ^ g * Manifold.intersectionNumber o₁ o₂ oS (ψ 1 ∘ r₁) r₂ ≠ m := by
  have h23 : Int.gcd 2 3 = 1 := rfl
  obtain ⟨N, _, _, _, _, o, hs₁, hN⟩ :=
    Manifold3.exists_isOrientedDehnSurgery_torusKnot_and_isIntegralHomologySphere 2 3 h23 1
  obtain ⟨_, ⟨lam, hlam⟩, -, hcount⟩ := heegaard_formula_proved N o hN
  -- the Casson invariant of the surgery with coefficient `+1` on the trefoil is `1`
  have hΔ := (Alexander.isAlexanderPolynomial_torusKnot_two_three_and_isConwayNormalized_iff h23
    (LaurentPolynomial.T 1 - 1 + LaurentPolynomial.T (-1))).2 rfl
  have hjump := hlam.2.2 _ (Manifold.sphereOrientation 3)
    HomologySphere.isIntegralHomologySphere_unitSphere _ _ 1 0 N o hN _
    (Manifold.sphereOrientation 3) HomologySphere.isIntegralHomologySphere_unitSphere _
    (Knot.TorusKnotTube.isZeroFramed_tube 2 3 h23)
    rfl hs₁ (Manifold3.isOrientedDehnSurgery_one_zero _ _
      (Knot.TorusKnotTube.preservesOrientation_tube 2 3 h23 _)) hΔ
  rw [IsCassonInvariant.IsSurgeryJump,
    Alexander.eval₂_one_derivative_derivative_torusKnot_two_three h23 hΔ.1 hΔ.2,
    hlam.2.1] at hjump
  have h1 : lam N o hN = 1 := by omega
  refine ⟨N, inferInstance, inferInstance, inferInstance, inferInstance, o, hN, fun m => ?_⟩
  obtain ⟨-, -, _, -, _, -⟩ := id hN
  -- splittings of both parities
  obtain ⟨g₀, A₀, B₀, h₀⟩ := Bridge.exists_isSmoothHeegaardSplitting o
  obtain ⟨A₁, B₁, s₁⟩ := Bridge.exists_isStabilisation h₀
  have h₁ := Bridge.isSmoothHeegaardSplitting_of_isStabilisation o h₀ s₁
  obtain ⟨g, H₁, H₂, hs, hne⟩ : ∃ (g : ℕ) (H₁ H₂ : Set N),
      Manifold3.IsHeegaardSplitting g H₁ H₂ ∧ (-1 : ℤ) ^ g * -2 ≠ m := by
    by_contra! hc
    have e₀ := hc g₀ A₀ B₀ h₀.isHeegaardSplitting
    have e₁ := hc (g₀ + 1) A₁ B₁ h₁.isHeegaardSplitting
    rw [← e₀, pow_succ] at e₁
    rcases neg_one_pow_eq_or ℤ g₀ with e | e <;> rw [e] at e₁ <;> omega
  obtain ⟨x₀, hx₀⟩ := hs.isConnected_inter.nonempty
  obtain ⟨r₂, r₁, i₂, i₁, iS, hr₂, hr₁, -, ⟨o₂, o₁, oS, hor⟩, ⟨ψ, hψ, ht⟩, -⟩ :=
    hcount g H₂ H₁ hs x₀ hx₀
  have : T2Space (RepSpace (FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩)) := t2Space_repSpace
  have ht' := (Manifold.transverse_diffeomorph_comp_iff (ψ 1)
    ((contMDiff_of_isRestriction hr₂).mdifferentiable (by simp))
    ((contMDiff_of_isRestriction hr₁).mdifferentiable (by simp))).1 ht
  refine ⟨g, H₁, H₂, hs, x₀, hx₀, i₁, i₂, iS, r₁, r₂, o₁, o₂, oS, _, hor, hr₁, hr₂, hψ.symm, ht',
    ?_⟩
  rwa [intersectionNumber_eq_neg_two_mul hN hlam hs hx₀ hr₁ hr₂ hor hψ.symm ht', h1]

end Casson
