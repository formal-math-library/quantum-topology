/-
The invariants of a simple Lie algebra on integral homology spheres, carried from the other
development.
-/
import Canon.Lemmas.Braid.ClosureFraming
import Canon.Lemmas.QuantumInvariant.StrongKirbyLevel
import Canon.Bridge.Proofs.HabiroRing.Basic
import Canon.Bridge.Proofs.Manifold.HomologySphereModel
import Canon.Bridge.Proofs.QuantumGroup.LevelAlcove
import Canon.Bridge.Proofs.QuantumLie.LieValue
import Canon.Bridge.Proofs.QuantumLie.WRTRootOfLevel
import Canon.Bridge.Proofs.Surgery.LickorishWallace
import Canon.Lemmas.HabiroRing.Basic
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyColourInvariance
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.LevelKirby.WRTRoot
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.Separation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.UnifiedInvariant

/-!
# Unified invariants of a simple Lie algebra on homology spheres

The element of the Habiro ring that the other development attaches to an integral homology sphere
takes the values of `WRT.Lie.IsValueAt`, and it is the only one that does.

## Main results

* `WRT.Lie.exists_eval_eq_of_isValueAt`: the element and its values.
* `WRT.Lie.exists_isValueAt_of_levelRoot_eq`: the invariant is defined at `ξ = ζ ^ (2 D)` for
  every strong Kirby level `ζ`.
* `WRT.Lie.exists_habiroRing_eval_iff`: at the roots `ξ = ζ ^ (2 D)` of the strong Kirby levels `ζ`
  the value of the element is the only value of the invariant.
-/

noncomputable section

open scoped Manifold ContDiff
open QuantumGroup

universe u

namespace WRT.Lie

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {M : Type u}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- One element of the Habiro ring takes all the values of the invariant at the roots of
unity. -/
theorem exists_eval_eq_of_isValueAt (hC : C.IsSimple)
    (o : Manifold.Orientation (𝓡 3) M) (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) :
    ∃ J : HabiroRingB, ∀ (ξ : ℂ) (hξ : IsOfFinOrder ξ) (z : ℂ), IsValueAt C ξ M o z →
      HabiroRingB.eval ξ hξ J = z := by
  obtain ⟨T, Φ, hΦ⟩ := o.exists_orientedHomologySphere_other hM
  obtain ⟨J, hJ⟩ := Canon.ClosedOrientedManifold.exists_habiroRing_forall_isLieWRTInvariant
    (C.isNormalisedSimple_toOther hC) T.toClosedOrientedManifold T.isIntegralHomologySphere
  refine ⟨HabiroRingB.toOther.symm J, fun ξ hξ z hz => ?_⟩
  obtain ⟨ζ₀, hζξ, hz⟩ := hz
  obtain ⟨ζ, rfl⟩ : IsUnit ζ₀ := (isStrongKirbyLevel_iff.1 hz.1).2.1.isUnit
  have hpow : (ζ : ℂ) ^ (2 * C.toOther.connectionIndex) = ξ := by
    rw [← hζξ, IsValueAt.levelRoot, ← C.natCast_connectionIndex_toOther hC.1, ← zpow_natCast]
    norm_cast
  subst hpow
  exact (HabiroRingB.eval_toOther_symm _ hξ J).trans
    ((hJ ζ hξ hz.1.isWRTRoot).unique (hz.isLieWRTInvariant hz.1.isWRTRoot hΦ))

/-- An integral homology sphere has a value of the invariant at the root `ξ` of every strong
Kirby level. -/
theorem exists_isValueAt_of_levelRoot_eq (hC : C.IsSimple) (o : Manifold.Orientation (𝓡 3) M)
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) {ζ ξ : ℂ}
    (hζ : IsStrongKirbyLevel C ζ) (hξ : IsValueAt.levelRoot C ζ = ξ) :
    ∃ z : ℂ, IsValueAt C ξ M o z := by
  obtain ⟨N, ρ, col, w₀, hmod⟩ := exists_isColourModule C hC.1 ζ
  obtain ⟨m, L, hL⟩ := Kirby.exists_isSurgery_of_isIntegralHomologySphere M o hM
  obtain ⟨n, w, e, hw⟩ := L.exists_isFramedClosure
  exact ⟨_, ζ, hξ, hζ, N, ρ, col, w₀, n, w, hmod, ⟨m, L, e, hw, hL⟩, rfl⟩

/-- At the roots of the strong Kirby levels the invariant of an integral homology sphere has one
value, that of an element of the Habiro ring. The element is determined by the values at the roots
of large order. -/
theorem exists_habiroRing_eval_iff (hC : C.IsSimple)
    (o : Manifold.Orientation (𝓡 3) M) (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) :
    ∃ J : HabiroRingB,
      (∀ ζ ξ : ℂ, IsStrongKirbyLevel C ζ → ζ ^ (2 * C.index) = ξ →
        ∀ (hξ : IsOfFinOrder ξ) (z : ℂ), IsValueAt C ξ M o z ↔ HabiroRingB.eval ξ hξ J = z) ∧
      ∀ J' : HabiroRingB,
        (∀ ζ ξ : ℂ, IsStrongKirbyLevel C ζ → ζ ^ (2 * C.index) = ξ →
          C.lacingNumber * (C.dualCoxeterNumber - 1) < orderOf ξ →
            ∀ hξ : IsOfFinOrder ξ, IsValueAt C ξ M o (HabiroRingB.eval ξ hξ J')) → J' = J := by
  obtain ⟨J, hJ⟩ := exists_eval_eq_of_isValueAt hC o hM
  refine ⟨J, fun ζ ξ hζ hζξ hξ z => ⟨hJ ξ hξ z, ?_⟩, fun J' hJ' => ?_⟩
  · rintro rfl
    obtain ⟨z, hz⟩ := exists_isValueAt_of_levelRoot_eq hC o hM hζ hζξ
    rwa [hJ ξ hξ z hz]
  have hD := C.isNormalisedSimple_toOther hC
  refine HabiroRingB.toOther.injective (hD.eq_of_forall_kirbyLevelRoot fun ℓ hℓ0 hℓd hℓ hξ => ?_)
  have hord : orderOf ((C.toOther.kirbyLevelRoot ℓ ^ (2 * C.toOther.connectionIndex) : ℂˣ) : ℂ) =
      ℓ := by
    rw [orderOf_units, Canon.CartanDatum.orderOf_kirbyLevelRoot_pow
      hD.1.1.connectionIndex_pos.ne' hℓ0]
  have hlevel : ((C.toOther.kirbyLevelRoot ℓ : ℂˣ) : ℂ) ^ (2 * C.index) =
      ((C.toOther.kirbyLevelRoot ℓ ^ (2 * C.toOther.connectionIndex) : ℂˣ) : ℂ) := by
    rw [← C.natCast_connectionIndex_toOther hC.1]
    norm_cast
  rw [HabiroRingB.eval_toOther, HabiroRingB.eval_toOther]
  refine (hJ _ hξ _ (hJ' _ _ (isStrongKirbyLevel_of_isWRTRoot hC
    (hD.isWRTRoot_kirbyLevelRoot hℓd hℓ)) hlevel ?_ hξ)).symm
  rw [← C.lacingNumber_toOther hC, ← CartanDatum.dualCoxeterNumber_toOther hC, hord]
  rcases Nat.eq_zero_or_pos (C.toOther.lacingNumber * (C.toOther.dualCoxeterNumber - 1)) with h | h
  · exact h ▸ Nat.pos_of_ne_zero hℓ0
  · have h' := pos_of_mul_pos_right h (Nat.zero_le _)
    exact (Nat.mul_lt_mul_of_pos_left (by omega) (pos_of_mul_pos_left h h'.le)).trans_le hℓ

end WRT.Lie

end
