/-
Additivity of the Casson invariant and its reduction modulo two, from the other part of the library.
-/
import Canon.Casson.Basic
import Canon.Bridge.Proofs.Manifold.ConnectedSumHomologySphere
import Canon.Bridge.Proofs.Spin.Filling
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SignatureReduction
import Canon.Other.Proofs.Manifold.Casson.Rokhlin.Proofs

/-!
# Additivity and Rokhlin's congruence for functions that agree with a Casson invariant

A function of oriented homology spheres of this library which agrees with a Casson invariant of
the other part of the library is additive under connected sum and reduces to the Rokhlin invariant modulo
two.

## Main results

* `Casson.additive_of_agree`: additivity;
* `Casson.isRokhlinInvariantMod2_iff_of_agree`: the reduction modulo two.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Casson

variable {lam : ∀ (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M],
    Manifold.Orientation (𝓡 3) M → Manifold3.IsIntegralHomologySphere (𝓡 3) M → ℤ}
  {lam' : Canon.OrientedHomologySphere → ℤ}

/-- A function that agrees with a Casson invariant of the other part of the library is additive under
oriented connected sum. -/
theorem additive_of_agree (h' : Canon.IsCassonInvariant lam')
    (heq : ∀ (M : BordismB.ClosedOrientedManifold 3)
      (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier),
      lam M.carrier M.orientation hM = lam' (Canon.OrientedHomologySphere.ofBundled M hM))
    {M N P : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {oM : Manifold.Orientation (𝓡 3) M} (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    [TopologicalSpace N] [T2Space N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {oN : Manifold.Orientation (𝓡 3) N} (hN : Manifold3.IsIntegralHomologySphere (𝓡 3) N)
    [TopologicalSpace P] [T2Space P]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P]
    {oP : Manifold.Orientation (𝓡 3) P} (h : Manifold3.IsConnectedSum oM oN oP) :
    ∃ hP : Manifold3.IsIntegralHomologySphere (𝓡 3) P,
      lam P oP hP = lam M oM hM + lam N oN hN := by
  have hP := h.isIntegralHomologySphere hM hN
  have := hM.2.2.1
  have := hN.2.2.1
  have := hP.2.2.1
  have := hM.2.2.2.2.1
  have := hN.2.2.2.2.1
  refine ⟨hP, ?_⟩
  rw [heq ⟨P, oP⟩ hP, heq ⟨M, oM⟩ hM, heq ⟨N, oN⟩ hN]
  exact ((Canon.cassonInvariant_additive_rokhlin_proved lam' h').1
    (.ofBundled ⟨M, oM⟩ hM) (.ofBundled ⟨N, oN⟩ hN)).2 (.ofBundled ⟨P, oP⟩ hP)
    (h.toOther (m := 2) two_ne_zero)

/-- A function that agrees with a Casson invariant of the other part of the library reduces modulo two to the
Rokhlin invariant. -/
theorem isRokhlinInvariantMod2_iff_of_agree (h' : Canon.IsCassonInvariant lam')
    (heq : ∀ (M : BordismB.ClosedOrientedManifold 3)
      (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier),
      lam M.carrier M.orientation hM = lam' (Canon.OrientedHomologySphere.ofBundled M hM))
    {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (c : ZMod 2) :
    Manifold3.IsRokhlinInvariantMod2 o c ↔ c = (lam M o hM : ZMod 2) := by
  have := hM.2.2.1
  have := hM.2.2.2.2.1
  rw [heq ⟨M, o⟩ hM]
  set S := Canon.OrientedHomologySphere.ofBundled ⟨M, o⟩ hM
  obtain ⟨⟨σ, μ, hμ⟩, huniq⟩ := (Canon.cassonInvariant_additive_rokhlin_proved lam' h').2 S
  -- an eighth of a signature congruent to eight times the invariant has its parity
  have parity : ∀ k l : ℤ, ((8 * k : ℤ) : ZMod 16) = 8 * (l : ZMod 16) →
      (k : ZMod 2) = (l : ZMod 2) := fun k l h => by
    have h' : ((8 * k : ℤ) : ZMod 16) = ((8 * l : ℤ) : ZMod 16) := by rw [h]; push_cast; rfl
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h' ⊢
    push_cast at h' ⊢
    omega
  constructor
  · intro h
    obtain ⟨k, τ, rfl, hk⟩ :=
      Manifold3.IsRokhlinInvariantMod2.exists_isRokhlinSpinInvariant
        (M := S.toClosedOrientedManifold) h
    exact parity _ _ (huniq τ _ hk)
  · rintro rfl
    have : ConnectedSpace S.toClosedOrientedManifold.carrier := hM.2.2.2.2.1
    obtain ⟨B, hB, τ, ext⟩ := S.toClosedOrientedManifold.exists_spinFilling σ
    obtain ⟨z, hz⟩ := B.exists_isFundamentalCycle_filling
    obtain ⟨j, hj⟩ := Manifold.exists_isSignature_of_isFundamentalCycle (k := 1)
      (Manifold.IsFundamentalCycle.ofOther
        (o := Manifold.Orientation.ofOther B.orientation) (by simp) hz)
    have hj' := (B.isSignature_one_iff j).1 hj
    have hcongr := huniq σ _ ⟨B, τ, j, ext, hj', rfl⟩
    obtain ⟨k, rfl⟩ : (8 : ℤ) ∣ j := by
      have h' : ((j : ℤ) : ZMod 16) = ((8 * lam' S : ℤ) : ZMod 16) := by
        rw [hcongr]; push_cast; rfl
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h'
      push_cast at h'
      omega
    rw [← parity _ _ hcongr]
    obtain ⟨W, _, _, _, oW, D, hD⟩ := B.exists_copy
    exact Canon.Bordism.isRokhlinInvariantMod2_of_isSpinExtension hD hM ext hj'

end Casson
