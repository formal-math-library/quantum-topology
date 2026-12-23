/-
Gauge invariance of the Chern–Simons functional modulo the integers.
-/
import Canon.Bridge.Proofs.Gauge.ChernSimons
import Canon.Other.Proofs.Lemmas.Manifold.ChernSimonsWinding.ColumnReduction
import Canon.Gauge.GaugeEquivalence
import Canon.Lemmas.Manifold.HomeomorphPullbackDiffeomorph
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.TopHomologyNonzero

/-!
# Gauge invariance of the Chern–Simons functional modulo the integers

Gauge equivalent `SU(n)`-connections on a closed oriented three-manifold in any universe have
Chern–Simons functionals that differ by an integer: the invariant of `g⁻¹ dg` is an integer.

## Main results

* `Gauge.GaugeEquivalent.exists_int_chernSimons`.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator Topology
open Module

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
  {A A' : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin n) ℂ)}

/-- A closed oriented three-manifold has an oriented copy in the lowest universe. -/
theorem exists_otherModel (o : Manifold.Orientation (𝓡 3) M) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
      (_ : IsManifold (𝓡 3) ∞ N) (_ : T2Space N) (_ : CompactSpace N)
      (oN : Canon.ManifoldOrientation (𝓡 3) N) (Ψ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N),
      o.Preserves (Manifold.Orientation.ofOther oN) Ψ := by
  have : Small.{0} M :=
    Manifold.small_of_compactSpace_chartedSpace (EuclideanSpace ℝ (Fin 3)) M
  let ψ : Shrink.{0} M ≃ₜ M := (Shrink.homeomorph M).symm
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (Shrink.{0} M) := ψ.chartedSpacePullback
  have : IsManifold (𝓡 3) ∞ (Shrink.{0} M) := ψ.isManifold_pullback (𝓡 3) ∞
  let d : Shrink.{0} M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M := ψ.diffeomorphPullback (𝓡 3) ∞
  let o₀ : Manifold.Orientation (𝓡 3) (Shrink.{0} M) :=
    o.comap d (d.contMDiff.of_le (mod_cast le_top))
      fun x => (d.isLocalDiffeomorph x).bijective_mfderiv (by simp)
  refine ⟨_, _, _, inferInstance, ψ.symm.t2Space, ψ.symm.compactSpace, o₀.toOther, d.symm, ?_⟩
  rw [Manifold.Orientation.ofOther_toOther]
  exact Manifold.Orientation.Preserves.diffeomorph_symm
    (Manifold.Orientation.preserves_comap o _ _ _)

/-- **Gauge equivalent connections have functionals that differ by an integer.** -/
theorem GaugeEquivalent.exists_int_chernSimons (h : GaugeEquivalent A A') (hn : 2 ≤ n)
    (o : Manifold.Orientation (𝓡 3) M) :
    ∃ d : ℤ, chernSimons o A' = chernSimons o A + d := by
  obtain ⟨N, _, _, _, _, _, oN, Ψ, hΨ⟩ := exists_otherModel o
  obtain ⟨g, hg⟩ := h
  obtain ⟨AN, hAN, hAB⟩ := exists_other_of_connection Ψ A
  let G : N → Matrix (Fin n) (Fin n) ℂ := fun y => g (Ψ.symm y)
  let entry : ∀ i j : Fin n, Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ := fun i j =>
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)
  have hG : Canon.IsGaugeTransformation (𝓡 3) G :=
    ⟨fun y => g.mem' _, fun i j =>
      (entry i j).contMDiff.comp (g.smooth'.comp Ψ.symm.contMDiff)⟩
  have hAN' := hG.isSUConnection_gaugeTransform hAN
  have hAB' : ∀ x v, A' x ![v] =
      Canon.gaugeTransform G AN (Ψ x) (mfderiv (𝓡 3) (𝓡 3) Ψ x v) := by
    intro x v
    have hinv : Ring.inverse (g x) = (g x).conjTranspose := by
      have hu := Matrix.mem_unitaryGroup_iff.1 (Matrix.mem_specialUnitaryGroup_iff.1 (g.mem' x)).1
      have hu' := Matrix.mem_unitaryGroup_iff'.1
        (Matrix.mem_specialUnitaryGroup_iff.1 (g.mem' x)).1
      exact Ring.inverse_unit (⟨g x, star (g x), hu, hu'⟩ : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    have hD : ∀ i j, mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (fun y => G y i j) (Ψ x)
        (mfderiv (𝓡 3) (𝓡 3) Ψ x v) =
        entry i j (NormedSpace.fromTangentSpace (g x)
          (mfderiv (𝓡 3) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) g x v)) := by
      intro i j
      have hcomp : (fun y => G y i j) ∘ Ψ = entry i j ∘ g := funext fun z => by
        simp [G, entry, Matrix.entryLinearMap]
        rfl
      have hGd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) (fun y => G y i j) (Ψ x) :=
        (hG.smooth i j).mdifferentiableAt (by simp)
      have h1 := mfderiv_comp x hGd (Ψ.mdifferentiable (by simp) x)
      have h2 := mfderiv_comp x (entry i j).hasFDerivAt.hasMFDerivAt.mdifferentiableAt
        (g.smooth'.mdifferentiableAt (x := x) (by simp))
      rw [hcomp, h2] at h1
      have h3 := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ => L v) h1.symm
      refine h3.trans ?_
      rw [(entry i j).hasFDerivAt.hasMFDerivAt.mfderiv]
      rfl
    rw [hg x v, hinv, hAB]
    show _ = (G (Ψ x)).conjTranspose * (AN (Ψ x) (mfderiv (𝓡 3) (𝓡 3) Ψ x v) * G (Ψ x) +
      Canon.matrixDifferential (𝓡 3) G (Ψ x) (mfderiv (𝓡 3) (𝓡 3) Ψ x v))
    rw [mul_add, ← mul_assoc]
    congr 1
    · simp [G]
    · rw [show G (Ψ x) = g x by simp [G]]
      refine congrArg (fun X => (g x).conjTranspose * X) (Matrix.ext fun i j => ?_)
      exact (hD i j).symm
  obtain ⟨s, hs⟩ := (Canon.existsUnique_isChernSimonsInvariant oN
    finrank_euclideanSpace_fin hn hAN).exists
  obtain ⟨D, hD⟩ := (Canon.existsUnique_isChernSimonsInvariant oN
    finrank_euclideanSpace_fin hn
      (hG.isSUConnection_gaugeTransform Canon.isSUConnection_zero)).exists
  obtain ⟨d, rfl⟩ := hG.exists_int_chernSimons finrank_euclideanSpace_fin hD
  refine ⟨d, ?_⟩
  rw [chernSimons_eq_of_other Ψ hΨ hAB' (hs.gaugeTransform hG hD),
    chernSimons_eq_of_other Ψ hΨ hAB hs]
  push_cast
  rfl

end Gauge

end
