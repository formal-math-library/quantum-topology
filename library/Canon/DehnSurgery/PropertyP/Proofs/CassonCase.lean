/-
Non-abelian representations in SU(2) detected by the Casson invariant.
-/
import Canon.Casson.Heegaard.Proofs
import Canon.Casson.Proofs.Existence
import Canon.DehnSurgery.PropertyP.Proofs.Group
import Canon.DehnSurgery.PropertyP.Proofs.SplittingGlue
import Canon.Lemmas.HomologySphere.ThreeSphere
import Canon.Lemmas.Manifold3.SurgeryHomologySphere
import Canon.Lemmas.SU2Rep.Invariant
import Canon.Lemmas.TopManifold.Closed
import Canon.Manifold3.HeegaardSplitting.Proofs

/-!
# The unit surgeries with non-zero Casson invariant

By Casson's formula the invariant of a homology sphere counts the meetings of the irreducible loci
of the two handlebodies of a splitting. Where it is non-zero the loci meet, and two representations
that agree on the surface glue to one of the homology sphere. By the surgery formula this happens
for the surgeries of slope `±1` on every knot with `Δ''(1) ≠ 0`, a case of the theorem of
Kronheimer and Mrowka that needs no gauge theory.

## Main results

* `LowDimensionalTopology.exists_nonabelian_of_cassonInvariant_ne_zero`
* `LowDimensionalTopology.exists_su2_nonabelian_of_unit_of_secondDeriv_ne_zero`
-/

open scoped Manifold ContDiff LaurentPolynomial
open Metric Set

noncomputable section

namespace LowDimensionalTopology

/-- A homology sphere on which a Casson invariant is not zero has a representation in `SU(2)`
with non-commutative image at some base point. -/
theorem exists_nonabelian_of_cassonInvariant_ne_zero
    {lam : ∀ (N : Type) [TopologicalSpace N] [T2Space N]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N],
      Manifold.Orientation (𝓡 3) N → Manifold3.IsIntegralHomologySphere (𝓡 3) N → ℤ}
    (hlam : Casson.IsCassonInvariant lam) {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (h0 : lam M o hM ≠ 0) :
    ∃ (x : M) (ρ : FundamentalGroup M x →* Matrix.specialUnitaryGroup (Fin 2) ℂ),
      ∃ a b, ρ a * ρ b ≠ ρ b * ρ a := by
  obtain ⟨n, -, hn, hcount⟩ := Casson.heegaard_formula_proved M o hM
  have : CompactSpace M := hM.2.2.1
  have : ConnectedSpace M := hM.2.2.2.2.1
  obtain ⟨g, H₁, H₂, hs, -⟩ := Manifold3.exists_isHeegaardSplitting_proved M
    TopManifold.IsClosedManifold.of_chartedSpace
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3) ▸
      (Manifold.isOrientableB_iff_nonempty_orientation (I := 𝓡 3) (M := M)).1 ⟨o⟩)
  obtain ⟨eS⟩ := hs.nonempty_homeomorph_inter_standard
  have : PathConnectedSpace (Surface.standard g) :=
    isPathConnected_iff_pathConnectedSpace.1 (Surface.StandardModel.isPathConnected_carrier g)
  obtain ⟨⟨x₀, hx₀⟩⟩ : Nonempty ↥(H₁ ∩ H₂) := eS.symm.surjective.pathConnectedSpace
    eS.symm.continuous |>.nonempty
  obtain ⟨r₂, r₁, h₂, h₁, hS, hr₂, hr₁, -, ⟨o₂, o₁, oS, hor⟩, -, hall⟩ :=
    hcount g H₂ H₁ hs x₀ hx₀
  by_contra hno
  push Not at hno
  have hdisj : ∀ a b, r₁ a ≠ r₂ b := fun a b hab => by
    obtain ⟨ρ₁, hρ₁, hres₁⟩ := hr₁ a
    obtain ⟨ρ₂, -, hres₂⟩ := hr₂ b
    obtain ⟨c, hc⟩ : ∃ c : Matrix.specialUnitaryGroup (Fin 2) ℂ,
        SU2Rep.conj c (ρ₂.comp (FundamentalGroup.map
          ⟨Set.inclusion inter_subset_right, continuous_inclusion inter_subset_right⟩ ⟨x₀, hx₀⟩)) =
        ρ₁.comp (FundamentalGroup.map
          ⟨Set.inclusion inter_subset_left, continuous_inclusion inter_subset_left⟩ ⟨x₀, hx₀⟩) :=
      Quotient.exact ((hres₂.trans (congrArg Subtype.val hab.symm)).trans hres₁.symm)
    obtain ⟨F, hF⟩ := exists_monoidHom_comp_map_fst hs hx₀ ρ₁ (SU2Rep.conj c ρ₂) (by
      rw [← hc]; rfl)
    obtain ⟨ρ, hρ, hirr⟩ := a.2
    obtain ⟨d, hd⟩ : ∃ d : Matrix.specialUnitaryGroup (Fin 2) ℂ, SU2Rep.conj d ρ₁ = ρ :=
      Quotient.exact (hρ₁.trans hρ.symm)
    obtain ⟨γ, δ, hγδ⟩ := (SU2Rep.forall_invariant_iff_exists_not_commute ρ).1 hirr
    refine hγδ ?_
    rw [← hd, ← hF]
    show MulAut.conj d (F _) * MulAut.conj d (F _) = MulAut.conj d (F _) * MulAut.conj d (F _)
    exact (map_mul _ _ _).symm.trans ((congrArg _ (hno x₀ F _ _)).trans (map_mul _ _ _))
  have hψ : Manifold.IsCompactlySupportedIsotopy (𝓡 (6 * g - 6)) (fun _ : ℝ =>
      Diffeomorph.refl (𝓡 (6 * g - 6))
        (SU2Rep.irreducibleLocus (FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩)) ∞) :=
    ⟨contMDiff_snd, rfl, ∅, isCompact_empty, fun _ _ _ => rfl⟩
  have hz := hall o₂ o₁ oS hor _ hψ fun b a hab => absurd hab.symm (hdisj a b)
  rw [Diffeomorph.coe_refl, Function.id_comp, Manifold.intersectionNumber_eq_zero_of_forall_ne _ _ _
      (fun b a hab => hdisj a b hab.symm), mul_zero] at hz
  have := hn lam hlam
  omega

/-- **A special case of the theorem of Kronheimer and Mrowka.** For a knot whose normalised
Alexander polynomial has non-zero second derivative at `1` the surgeries of slope `±1` have
representations in `SU(2)` with non-commutative image. -/
theorem exists_su2_nonabelian_of_unit_of_secondDeriv_ne_zero
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
    {Δ : ℤ[T;T⁻¹]} (hΔ : Alexander.IsNormalizedAlexanderPolynomial K.complement Δ)
    (h2 : LaurentPolynomial.eval₂ (RingHom.id ℤ) 1
      (LaurentPolynomial.derivative (LaurentPolynomial.derivative Δ)) ≠ 0)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (hM : DehnSurgery.IsKnotFilling T 1 ε M) (x : M) :
    ∃ ρ : FundamentalGroup M x →* Matrix.specialUnitaryGroup (Fin 2) ℂ,
      ∃ a b, ρ a * ρ b ≠ ρ b * ρ a := by
  obtain ⟨hT, oM, hs⟩ := id hM
  have hTo : T.PreservesOrientation (Manifold.sphereOrientation 3) := hs.2.1
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨N, _, _, _, _, oN, hN, hH⟩ :=
    Manifold3.exists_isOrientedDehnSurgery_and_isIntegralHomologySphere
      (Manifold.sphereOrientation 3) T hT hTo ε
  obtain ⟨lam, hlam, -⟩ := Casson.existsUnique_invariant_proved
  have hS := HomologySphere.isIntegralHomologySphere_unitSphere
  have h00 := hlam.2.1 (Manifold.sphereOrientation 3) hS
  have hid := Manifold3.isOrientedDehnSurgery_one_zero (Manifold.sphereOrientation 3) T hTo
  have hne : lam N oN hH ≠ 0 := fun hz => h2 <| by
    rcases hε with rfl | rfl
    · have h := hlam.2.2 _ (Manifold.sphereOrientation 3) hS K T 1 0 N oN hH _ _ hS Δ hT
        (by norm_num [Casson.IsCassonInvariant.IsConsecutive]) hN
        hid hΔ
      rw [Casson.IsCassonInvariant.IsSurgeryJump, hz, h00] at h
      linarith
    · have h := hlam.2.2 _ (Manifold.sphereOrientation 3) hS K T 0 (-1) _ _ hS N oN hH Δ hT
        (by norm_num [Casson.IsCassonInvariant.IsConsecutive])
        hid hN hΔ
      rw [Casson.IsCassonInvariant.IsSurgeryJump, hz, h00] at h
      linarith
  obtain ⟨y, hρ⟩ := exists_nonabelian_of_cassonInvariant_ne_zero hlam oN hH hne
  obtain ⟨b, μ, l, hμ, hl⟩ := exists_meridian_parallel T
  have hfN : DehnSurgery.IsKnotFilling T 1 ε N := ⟨hT, oN, hN⟩
  rw [exists_nonabelian_hom_filling_iff hfN μ l hμ hl] at hρ
  exact (exists_nonabelian_hom_filling_iff hM μ l hμ hl _ x).2 hρ

end LowDimensionalTopology
