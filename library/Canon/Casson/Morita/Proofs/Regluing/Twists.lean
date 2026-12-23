import Canon.Casson.Basic
import Canon.Casson.Morita.Proofs.Regluing.BicollarSmoothing
import Canon.Casson.Morita.Proofs.Regluing.Unique
import Canon.Lemmas.FiniteTypeFoundations.Regluing.AlexanderTransfer
import Canon.Lemmas.FiniteTypeFoundations.Regluing.Model
import Canon.Lemmas.FiniteTypeFoundations.Regluing.SurfaceLoops
import Canon.Lemmas.Manifold3.SurgeryHomologySphere

/-!
# The manifolds of the subgroup of separating twists

Following a mapping class by a separating twist or its inverse is a surgery with coefficient
`±1` on one zero-framed knot, whose normalised Alexander polynomial is that of the knot in the
manifold of the identity.  Hence every class in the subgroup has a manifold, an integral homology
sphere, and the jump of the Casson invariant at a twist does not depend on the class before it.

## Main results

* `exists_twistModel_of_generator`: the model of a separating twist or of its inverse;
* `exists_surgery_of_isMappingClassRegluing`: the step;
* `exists_isMappingClassRegluing`, `isIntegralHomologySphere_of_isMappingClassRegluing`;
* `casson_jump`: the jump of a Casson invariant at a twist.
-/

open Set Topology LaurentPolynomial
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.Regluing

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {oM : Manifold.Orientation (𝓡 3) M} {H₁ H₂ : Set M} {g gH : ℕ}
  {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {e : S → M}
  (hH : Manifold3.IsHeegaardSplitting gH H₁ H₂) (he : IsEmbedding e)
  (he' : range e ⊆ H₁ ∩ H₂)

/-- **A separating twist, or its inverse, has a spanned twist model.** -/
theorem exists_twistModel_of_generator (hS : Surface.IsOfType S g 1 0)
    {φ : Surface.Mod o (∅ : Set S)} {C : Set S}
    (hsep : ∃ x ∈ C, ¬ _root_.IsPreconnected (connectedComponent x \ C))
    (hpos : Surface.IsPositiveDehnTwist o ∅ C φ) (oM : Manifold.Orientation (𝓡 3) M) (k : ℤˣ) :
    ∃ (f : Surface.diffeoGroup o (∅ : Set S)) (c : ↥(H₁ ∩ H₂) × ℝ → M) (B : Set ↥(H₁ ∩ H₂))
      (D : TwistModel oM H₁ H₂ (classExtend hH he he' f)),
      (QuotientGroup.mk f : Surface.Mod o (∅ : Set S)) = φ ^ (k : ℤ) ∧
        IsBicollar H₁ H₂ c ∧ D.IsSpanned c B := by
  obtain ⟨bS, b, hbS, hsm, hor, hcore, hb, hrep⟩ :=
    exists_isTwistBand_of_isPositiveDehnTwist hH he he' hpos
  obtain ⟨f, ψ, hf, hψ, hψ', hband⟩ := hrep k
  obtain rfl := eq_classExtend hH he he' hψ hψ'
  rw [← hcore] at hsep
  obtain ⟨B, hBo, hBc, hBd, hfr, -, -⟩ :=
    exists_side_of_separating hS hH he he' hbS hsm hor hb hsep
  obtain ⟨c₀, hc₀⟩ := exists_isBicollar (isTwoSidedSplitting hH)
  obtain ⟨c, hc, hsmooth⟩ := exists_isBicollar_smooth_band hc₀ hband.isEmbedding
  obtain ⟨D, -, -, hspan⟩ := exists_twistModel oM hc hband hsmooth
  exact ⟨f, c, B, D, hf, hc, hspan B hBo hBc hBd hfr⟩

/-- **Following a class by a twist is a surgery**, on a zero-framed knot with the normalised
Alexander polynomial of the model. -/
theorem exists_surgery_of_isMappingClassRegluing (hS : Surface.IsOfType S g 1 0)
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) {φ : Surface.Mod o (∅ : Set S)}
    (hφ : φ ∈ Surface.separatingTwistSubgroup o) {N : Type} [TopologicalSpace N] [T2Space N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {oN : Manifold.Orientation (𝓡 3) N}
    (hN : Surface.IsMappingClassRegluing o oM H₁ H₂ e φ oN)
    {f : Surface.diffeoGroup o (∅ : Set S)} {c : ↥(H₁ ∩ H₂) × ℝ → M} {B : Set ↥(H₁ ∩ H₂)}
    (D : TwistModel oM H₁ H₂ (classExtend hH he he' f)) (hc : IsBicollar H₁ H₂ c)
    (hsp : D.IsSpanned c B) :
    ∃ (N' : Manifold.OrientedManifold.{0} (𝓡 3)) (K : Knot.Link (𝓡 3) N 1) (T : Knot.Tube K),
      Surface.IsMappingClassRegluing o oM H₁ H₂ e (φ * QuotientGroup.mk f) N'.orientation ∧
        Manifold3.IsOrientedDehnSurgery oN T (fun _ => 1) (fun _ => D.q) N'.orientation ∧
        T.PreservesOrientation oN ∧
        ∀ Δ, Alexander.IsNormalizedAlexanderPolynomial ↥D.knot.complement Δ →
          Alexander.IsNormalizedAlexanderPolynomial ↥K.complement Δ ∧ T.IsZeroFramed := by
  obtain ⟨-, -, -, -, fφ, ψ, hfφ, hψ, hψ', hr⟩ := hN
  obtain rfl := eq_classExtend hH he he' hψ hψ'
  obtain ⟨hs, -, j₁, j₂, h⟩ := isOrientedRegluing_iff.1 hr
  have := pathConnectedSpace_surface hH
  have : CompactSpace N := h.compactSpace hs
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨N', j₁', j₂', hsur, hd⟩ :=
    h.exists_surgery hs (classExtend hH he he' f).surjective D
  refine ⟨N', h.knot D, h.tube D, ?_, hsur, h.preservesOrientation_tube D, fun Δ hΔ =>
    h.isNormalizedAlexanderPolynomial_knot hs hM hc hsp
      (sameLoops_comap_classExtend hH he he' hS hφ fφ hfφ) hΔ⟩
  refine ⟨inferInstance, ⟨gH, hH⟩, he, he', fφ * f, classExtend hH he he' (fφ * f), by
    rw [QuotientGroup.mk_mul, hfφ], classExtend_apply hH he he' _,
    classExtend_of_notMem hH he he' _, isOrientedRegluing_iff.2
      ⟨hs, Homeomorph.isHomeomorph _, j₁', j₂', ?_⟩⟩
  rw [classExtend_mul]
  exact hd

include hH he he' in
/-- **Every class in the subgroup has a manifold.** -/
theorem exists_isMappingClassRegluing (hS : Surface.IsOfType S g 1 0)
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) {φ : Surface.Mod o (∅ : Set S)}
    (hφ : φ ∈ Surface.separatingTwistSubgroup o) :
    ∃ N : Manifold.OrientedManifold.{0} (𝓡 3),
      Surface.IsMappingClassRegluing o oM H₁ H₂ e φ N.orientation := by
  suffices key : ∀ x ∈ Surface.separatingTwistSubgroup o,
      (∃ N : Manifold.OrientedManifold.{0} (𝓡 3),
        Surface.IsMappingClassRegluing o oM H₁ H₂ e x N.orientation) →
      (∃ N : Manifold.OrientedManifold.{0} (𝓡 3),
        Surface.IsMappingClassRegluing o oM H₁ H₂ e (x * φ) N.orientation) ∧
      ∃ N : Manifold.OrientedManifold.{0} (𝓡 3),
        Surface.IsMappingClassRegluing o oM H₁ H₂ e (x * φ⁻¹) N.orientation by
    have : SecondCountableTopology M :=
      ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
    have h1 := key 1 (one_mem _) ⟨{ carrier := M, orientation := oM }, inferInstance, ⟨gH, hH⟩, he, he', 1,
      Homeomorph.refl _, rfl, fun _ _ h => h, fun _ _ => rfl,
      isOrientedRegluing_iff.2 ⟨isTwoSidedSplitting hH, Homeomorph.isHomeomorph _, id, id,
        isRegluingData_id (isTwoSidedSplitting hH)⟩⟩
    rw [one_mul] at h1
    exact h1.1
  induction hφ using Subgroup.closure_induction with
  | mem y hy =>
    intro x hx ⟨N, hN⟩
    obtain ⟨C, -, hsep, hpos⟩ := hy
    have step : ∀ k : ℤˣ, ∃ N' : Manifold.OrientedManifold.{0} (𝓡 3),
        Surface.IsMappingClassRegluing o oM H₁ H₂ e (x * y ^ (k : ℤ)) N'.orientation := by
      intro k
      obtain ⟨f, c, B, D, hf, hc, hsp⟩ :=
        exists_twistModel_of_generator hH he he' hS hsep hpos oM k
      obtain ⟨N', K, T, hN', -⟩ :=
        exists_surgery_of_isMappingClassRegluing hH he he' hS hM hx hN D hc hsp
      exact ⟨N', hf ▸ hN'⟩
    exact ⟨by simpa using step 1, by simpa using step (-1)⟩
  | one =>
    intro x hx hN
    simp only [inv_one, mul_one]
    exact ⟨hN, hN⟩
  | mul y z hym hzm hy hz =>
    intro x hx hN
    refine ⟨?_, ?_⟩
    · rw [← mul_assoc]
      exact (hz _ (mul_mem hx hym) (hy x hx hN).1).1
    · rw [mul_inv_rev, ← mul_assoc]
      exact (hy _ (mul_mem hx (inv_mem hzm)) (hz x hx hN).2).2
  | inv y _ hy =>
    intro x hx hN
    rw [inv_inv]
    exact (hy x hx hN).symm

include hH he he' in
/-- **The manifold of a class in the subgroup is an integral homology sphere.** -/
theorem isIntegralHomologySphere_of_isMappingClassRegluing (hS : Surface.IsOfType S g 1 0)
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) {φ : Surface.Mod o (∅ : Set S)}
    (hφ : φ ∈ Surface.separatingTwistSubgroup o) {N : Type} [TopologicalSpace N] [T2Space N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {oN : Manifold.Orientation (𝓡 3) N}
    (hN : Surface.IsMappingClassRegluing o oM H₁ H₂ e φ oN) :
    Manifold3.IsIntegralHomologySphere (𝓡 3) N := by
  obtain ⟨-, -, -, -, f, ψ, hf, hψ, hψ', hr⟩ := hN
  obtain rfl := eq_classExtend hH he he' hψ hψ'
  obtain ⟨hs, -, j₁, j₂, h⟩ := isOrientedRegluing_iff.1 hr
  have := pathConnectedSpace_surface hH
  exact h.isIntegralHomologySphere hs hM (sameLoops_comap_classExtend hH he he' hS hφ f hf)

variable {lam : ∀ (M : Type) [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M],
  Manifold.Orientation (𝓡 3) M → Manifold3.IsIntegralHomologySphere (𝓡 3) M → ℤ}

/-- The jump of a Casson invariant at a twist model is the coefficient times half the second
derivative of the Alexander polynomial of the model. -/
theorem casson_jump (hS : Surface.IsOfType S g 1 0) (hlam : Casson.IsCassonInvariant lam)
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    {f : Surface.diffeoGroup o (∅ : Set S)} {c : ↥(H₁ ∩ H₂) × ℝ → M} {B : Set ↥(H₁ ∩ H₂)}
    (D : TwistModel oM H₁ H₂ (classExtend hH he he' f)) (hc : IsBicollar H₁ H₂ c)
    (hsp : D.IsSpanned c B) {Δ : ℤ[T;T⁻¹]}
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial ↥D.knot.complement Δ)
    {φ : Surface.Mod o (∅ : Set S)} (hφ : φ ∈ Surface.separatingTwistSubgroup o)
    {N : Type} [TopologicalSpace N] [T2Space N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {oN : Manifold.Orientation (𝓡 3) N} (hN : Surface.IsMappingClassRegluing o oM H₁ H₂ e φ oN)
    (hNs : Manifold3.IsIntegralHomologySphere (𝓡 3) N)
    {N' : Type} [TopologicalSpace N'] [T2Space N']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N'] [IsManifold (𝓡 3) ∞ N']
    {oN' : Manifold.Orientation (𝓡 3) N'}
    (hN' : Surface.IsMappingClassRegluing o oM H₁ H₂ e (φ * QuotientGroup.mk f) oN')
    (hN's : Manifold3.IsIntegralHomologySphere (𝓡 3) N')
    (hmem : φ * QuotientGroup.mk f ∈ Surface.separatingTwistSubgroup o) :
    2 * (lam N' oN' hN's - lam N oN hNs) = D.q * LaurentPolynomial.eval₂ (RingHom.id ℤ) 1
      (LaurentPolynomial.derivative (LaurentPolynomial.derivative Δ)) := by
  obtain ⟨N₁, K, T, hN₁, hsur, hT, hdata⟩ :=
    exists_surgery_of_isMappingClassRegluing hH he he' hS hM hφ hN D hc hsp
  obtain ⟨hK, hT0⟩ := hdata Δ hΔ
  have hN₁s := isIntegralHomologySphere_of_isMappingClassRegluing hH he he' hS hM hmem hN₁
  obtain ⟨F, hF⟩ := diffeomorphic_of_isMappingClassRegluing hN₁ hN'
  rw [← hlam.1 N₁.carrier N₁.orientation hN₁s N' oN' hN's F hF]
  have hzero := Manifold3.isOrientedDehnSurgery_one_zero oN T hT
  rcases D.q_eq with hq | hq <;> rw [hq] at hsur ⊢
  · have := hlam.2.2 N oN hNs K T 1 0 N₁.carrier N₁.orientation hN₁s N oN hNs Δ hT0 rfl hsur
      hzero hK
    rw [Casson.IsCassonInvariant.IsSurgeryJump] at this
    linarith
  · have := hlam.2.2 N oN hNs K T 0 (-1) N oN hNs N₁.carrier N₁.orientation hN₁s Δ hT0
      (show (0 : ℤ) = -1 + 1 by norm_num) hzero hsur hK
    rw [Casson.IsCassonInvariant.IsSurgeryJump] at this
    linarith

end FiniteTypeFoundations.Regluing

end
