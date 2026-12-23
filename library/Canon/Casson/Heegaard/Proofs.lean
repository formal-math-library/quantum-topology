/-
Proof of Casson's formula for the Casson invariant through a Heegaard splitting.
-/
import Canon.Casson.Heegaard.Statements
import Canon.Bridge.Proofs.Casson.Heegaard.Formula
import Canon.Bridge.Proofs.Casson.Heegaard.IndependenceMarkings

/-!
# The Casson invariant via Heegaard splittings: proof
-/

open scoped Manifold ContDiff
open SU2Rep Casson.IsCassonOrientation Casson.HeegaardSign

namespace Casson

/-- **The Casson invariant via Heegaard splittings.**

Route: the classical one, in which the intersection number of the moved loci of the two
handlebodies in the locus of the surface is the signed count of meetings of tuples of matrices
(`Casson.HeegaardLift.exists_hasIntersectionNumber_intersectionNumber`,
`Casson.HeegaardSign.intersectionSign_eq_sign_det`). This count does not depend on the isotopy
(`Canon.CassonHeegaard.IsSplittingPair.intersectionNumber_eq`), on the marking
(`Canon.CassonHeegaard.intersectionNumber_eq_of_markings`) or, by the theorem of Reidemeister and
Singer (`Canon.IsHeegaardSplitting.iff_of_moves`), on the splitting. Under surgery it changes by the
second derivative of the Alexander polynomial
(`Canon.CassonHeegaard.IsSplittingPair.intersectionNumber_twistRight`,
`Canon.CassonHeegaard.secondDerivAtOne_eq_twistDet`). `Canon.cassonInvariant_heegaard_proved` puts
these together.
Departure: the invariant is not defined by the count but exists beforehand, and the count is
compared with it by induction along crossing switches of a surgery link, inside the proof of
`Canon.cassonInvariant_heegaard_proved`; the count is taken with the locus of `H₂` first and moved,
and the two loci change places by `Casson.HeegaardSign.neg_one_pow_mul_intersectionNumber_eq`;
orientations that follow every marking come from the action of relator automorphisms on homology
(`Bridge.exists_isCassonOrientation`). -/
theorem heegaard_formula_proved
    (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) :
    ∃ n : ℤ,
      (∃ lam : ∀ (N : Type) [TopologicalSpace N] [T2Space N]
            [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N],
            Manifold.Orientation (𝓡 3) N → Manifold3.IsIntegralHomologySphere (𝓡 3) N → ℤ,
          IsCassonInvariant lam) ∧
      (∀ lam : ∀ (N : Type) [TopologicalSpace N] [T2Space N]
            [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N],
            Manifold.Orientation (𝓡 3) N → Manifold3.IsIntegralHomologySphere (𝓡 3) N → ℤ,
          IsCassonInvariant lam → 2 * lam M o hM = n) ∧
      ∀ (g : ℕ) (H₁ H₂ : Set M) (hs : Manifold3.IsHeegaardSplitting g H₂ H₁),
        ∀ (x₀ : M) (hx₀ : x₀ ∈ H₂ ∩ H₁),
        ∃ (r₁ : SU2Rep.irreducibleLocus (FundamentalGroup ↥H₁ ⟨x₀, hx₀.2⟩) →
              SU2Rep.irreducibleLocus (FundamentalGroup ↥(H₂ ∩ H₁) ⟨x₀, hx₀⟩))
          (r₂ : SU2Rep.irreducibleLocus (FundamentalGroup ↥H₂ ⟨x₀, hx₀.1⟩) →
              SU2Rep.irreducibleLocus (FundamentalGroup ↥(H₂ ∩ H₁) ⟨x₀, hx₀⟩))
          (_ : SU2Rep.HasTraceCharts (FundamentalGroup ↥H₁ ⟨x₀, hx₀.2⟩) (3 * g - 3))
          (_ : SU2Rep.HasTraceCharts (FundamentalGroup ↥H₂ ⟨x₀, hx₀.1⟩) (3 * g - 3))
          (_ : SU2Rep.HasTraceCharts (FundamentalGroup ↥(H₂ ∩ H₁) ⟨x₀, hx₀⟩) (6 * g - 6)),
          (∀ x, SU2Rep.RepSpace.IsRestriction (FundamentalGroup.map
              ⟨Set.inclusion Set.inter_subset_right,
                continuous_inclusion Set.inter_subset_right⟩ ⟨x₀, hx₀⟩) x.1 (r₁ x).1) ∧
          (∀ x, SU2Rep.RepSpace.IsRestriction (FundamentalGroup.map
              ⟨Set.inclusion Set.inter_subset_left,
                continuous_inclusion Set.inter_subset_left⟩ ⟨x₀, hx₀⟩) x.1 (r₂ x).1) ∧
          IsCompact (Set.range r₁ ∩ Set.range r₂) ∧
            (∃ (o₁ : Manifold.Orientation (𝓡 (3 * g - 3))
                (SU2Rep.irreducibleLocus (FundamentalGroup ↥H₁ ⟨x₀, hx₀.2⟩)))
              (o₂ : Manifold.Orientation (𝓡 (3 * g - 3))
                (SU2Rep.irreducibleLocus (FundamentalGroup ↥H₂ ⟨x₀, hx₀.1⟩)))
              (oS : Manifold.Orientation (𝓡 (6 * g - 6))
                (SU2Rep.irreducibleLocus (FundamentalGroup ↥(H₂ ∩ H₁) ⟨x₀, hx₀⟩))),
              IsCassonOrientation g o H₂ H₁ x₀ hx₀ hs o₂ o₁ oS) ∧
            (∃ ψ : ℝ → SU2Rep.irreducibleLocus (FundamentalGroup ↥(H₂ ∩ H₁) ⟨x₀, hx₀⟩)
                  ≃ₘ⟮𝓡 (6 * g - 6), 𝓡 (6 * g - 6)⟯
                  SU2Rep.irreducibleLocus (FundamentalGroup ↥(H₂ ∩ H₁) ⟨x₀, hx₀⟩),
                Manifold.IsCompactlySupportedIsotopy (𝓡 (6 * g - 6)) ψ ∧
                  Manifold.Transverse (𝓡 (3 * g - 3)) (𝓡 (3 * g - 3)) (𝓡 (6 * g - 6))
                    (ψ 1 ∘ r₁) r₂) ∧
            ∀ (o₁ : Manifold.Orientation (𝓡 (3 * g - 3))
                (SU2Rep.irreducibleLocus (FundamentalGroup ↥H₁ ⟨x₀, hx₀.2⟩)))
              (o₂ : Manifold.Orientation (𝓡 (3 * g - 3))
                (SU2Rep.irreducibleLocus (FundamentalGroup ↥H₂ ⟨x₀, hx₀.1⟩)))
              (oS : Manifold.Orientation (𝓡 (6 * g - 6))
                (SU2Rep.irreducibleLocus (FundamentalGroup ↥(H₂ ∩ H₁) ⟨x₀, hx₀⟩))),
              IsCassonOrientation g o H₂ H₁ x₀ hx₀ hs o₂ o₁ oS →
              ∀ ψ : ℝ → SU2Rep.irreducibleLocus (FundamentalGroup ↥(H₂ ∩ H₁) ⟨x₀, hx₀⟩)
                  ≃ₘ⟮𝓡 (6 * g - 6), 𝓡 (6 * g - 6)⟯
                  SU2Rep.irreducibleLocus (FundamentalGroup ↥(H₂ ∩ H₁) ⟨x₀, hx₀⟩),
                Manifold.IsCompactlySupportedIsotopy (𝓡 (6 * g - 6)) ψ →
                Manifold.Transverse (𝓡 (3 * g - 3)) (𝓡 (3 * g - 3)) (𝓡 (6 * g - 6))
                  (ψ 1 ∘ r₁) r₂ →
                (-1) ^ g * Manifold.intersectionNumber o₁ o₂ oS (ψ 1 ∘ r₁) r₂ = n := by
  obtain ⟨⟨f, hf, -⟩, hcount⟩ := Canon.cassonInvariant_heegaard_proved
  set S := Canon.OrientedHomologySphere.ofData M o hM
  refine ⟨2 * f S, ⟨toOurs f, isCassonInvariant_toOurs hf⟩,
    fun lam h => by rw [h.eq_toOurs hf]; rfl, fun g H₁ H₂ hs x₀ hx₀ => ?_⟩
  obtain ⟨ψ₀, hψ₀, ℓ, c, x₂, x₁, m, hm, hw⟩ :=
    Bridge.exists_isMarking_heegaardMarking hM hs o x₀ hx₀
  have hab := Bridge.isStandardGenerators_of_isMarking hs hm
  set j₁ := FundamentalGroup.map (X := ↥(H₂ ∩ H₁)) (Y := ↥H₁)
    ⟨Set.inclusion Set.inter_subset_right, continuous_inclusion Set.inter_subset_right⟩ ⟨x₀, hx₀⟩
  set j₂ := FundamentalGroup.map (X := ↥(H₂ ∩ H₁)) (Y := ↥H₂)
    ⟨Set.inclusion Set.inter_subset_left, continuous_inclusion Set.inter_subset_left⟩ ⟨x₀, hx₀⟩
  set a : Fin g → FundamentalGroup ↥(H₂ ∩ H₁) ⟨x₀, hx₀⟩ := fun i => FundamentalGroup.map
    ⟨Set.inclusion fun _ hy => hy.1, continuous_inclusion fun _ hy => hy.1⟩ ⟨x₀, hψ₀⟩
    (evenTerms c i)
  set b : Fin g → FundamentalGroup ↥(H₂ ∩ H₁) ⟨x₀, hx₀⟩ := fun i => FundamentalGroup.map
    ⟨Set.inclusion fun _ hy => hy.1, continuous_inclusion fun _ hy => hy.1⟩ ⟨x₀, hψ₀⟩
    (oddTerms c i)
  have hwords : HeegaardLift.generatorWords a b x₂ j₂ = m.leftWord ∧
      HeegaardLift.generatorWords a b x₁ j₁ = m.rightWord := by
    have e0 : ∀ i : Fin g, (Bridge.pairIdx g).symm (i, 0) = ⟨2 * i, by omega⟩ := fun i =>
      (Equiv.symm_apply_eq _).2 (Bridge.pairIdx_even i).symm
    have e1 : ∀ i : Fin g, (Bridge.pairIdx g).symm (i, 1) = ⟨2 * i + 1, by omega⟩ := fun i =>
      (Equiv.symm_apply_eq _).2 (Bridge.pairIdx_odd i).symm
    constructor <;> funext ⟨i, k⟩ <;> fin_cases k
    · refine Eq.trans ?_ (hw (i, 0)).1
      rw [e0]
      exact congrArg x₂.repr (FundamentalGroup.map_comp_apply _ _ _ _).symm
    · refine Eq.trans ?_ (hw (i, 1)).1
      rw [e1]
      exact congrArg x₂.repr (FundamentalGroup.map_comp_apply _ _ _ _).symm
    · refine Eq.trans ?_ (hw (i, 0)).2
      rw [e0]
      exact congrArg x₁.repr (FundamentalGroup.map_comp_apply _ _ _ _).symm
    · refine Eq.trans ?_ (hw (i, 1)).2
      rw [e1]
      exact congrArg x₁.repr (FundamentalGroup.map_comp_apply _ _ _ _).symm
  have hp : Canon.CassonHeegaard.IsSplittingPair
      (HeegaardLift.generatorWords a b x₂ j₂) (HeegaardLift.generatorWords a b x₁ j₁) := by
    rw [hwords.1, hwords.2]
    exact Canon.HeegaardMarking.isSplittingPair (M := S) m
  have hdet : 0 < (Canon.CassonHeegaard.homologyMatrix
      (HeegaardLift.generatorWords a b x₂ j₂) (HeegaardLift.generatorWords a b x₁ j₁)).det := by
    rw [hwords.1, hwords.2]
    refine lt_of_lt_of_eq hm.2.2.2 (Bridge.det_homologyMatrix_eq _ x₂ x₁ _ _ _ _
      (fun s => ?_) fun s => ?_)
    · simpa using (hw (Bridge.pairIdx g s)).1
    · simpa using (hw (Bridge.pairIdx g s)).2
  have h₁ := hasTraceCharts_of_freeGroupBasis_fin x₁
  have h₂ := hasTraceCharts_of_freeGroupBasis_fin x₂
  have hS := hab.hasTraceCharts
  obtain ⟨r₁, hr₁⟩ := exists_isRestriction_of_surjective
    (surjective_of_surjective_lift_generatorWords hp.surjective_right)
  obtain ⟨r₂, hr₂⟩ := exists_isRestriction_of_surjective
    (surjective_of_surjective_lift_generatorWords hp.surjective_left)
  obtain ⟨o₂, o₁, oS, hor⟩ := Bridge.exists_isCassonOrientation hM hs o hx₀
  obtain ⟨_, _, hall⟩ := id hor
  obtain ⟨hpres, hsymp⟩ := hall ψ₀ hψ₀ ℓ c x₂ x₁ hm
  have hcompact := HeegaardLift.isCompact_range_inter_loci hab hp hr₂ hr₁
  rw [Set.inter_comm (Set.range r₂)] at hcompact
  refine ⟨r₁, r₂, h₁, h₂, hS, hr₁, hr₂, hcompact, ⟨o₁, o₂, oS, hor⟩,
    exists_transverse_isotopy_snd hab hp hr₂ hr₁ hpres hsymp, fun o₁' o₂' oS' hor' ψ hψ ht => ?_⟩
  obtain ⟨_, _, hall'⟩ := hor'
  obtain ⟨hpres', hsymp'⟩ := hall' ψ₀ hψ₀ ℓ c x₂ x₁ hm
  refine neg_one_pow_mul_intersectionNumber_eq hab hp hr₂ hr₁ hpres' hsymp' hdet
    (fun Φ k hΦ hn => ?_) hψ ht
  rw [hwords.1, hwords.2] at hn
  exact ((hcount f hf S g H₂ H₁ m.splitting).2 m).2.2.2.2 Φ k hΦ hn

end Casson
