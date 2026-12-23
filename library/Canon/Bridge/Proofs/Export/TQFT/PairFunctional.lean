/-
The functional of the pair values of a connected three-manifold.
-/
import Canon.Bridge.Proofs.BHMV.PairExistence
import Canon.Bridge.Proofs.Export.Skein.ModuleThreading
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PairUnique

/-!
# The functional of the pair values of a connected three-manifold

The invariants of pairs of a connected closed oriented three-manifold and its framed links are the
values of one functional on the skein module of the manifold, which vanishes on links with the
Chebyshev colour below the order of `A ^ 4` on a component.

## Main results

* `Export.exists_pairFunctional_bridge`
-/

open scoped Manifold ContDiff

noncomputable section

namespace Export

open Skein Skein.OtherBridge

/-- The pair values of a connected closed oriented three-manifold are the values of one functional
on its skein module, which is zero on threaded bands with the colour `S (r - 1)` on one of them,
`r` the order of `A ^ 4`. -/
theorem exists_pairFunctional_bridge (M : Canon.ClosedOrientedManifold 3)
    [ConnectedSpace M.carrier] {p : ℕ} (hp : 3 ≤ p) {A : ℂˣ}
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) :
    ∃ Φ : SkeinModule (Manifold.Orientation.ofOther M.orientation) ℂ A →ₗ[ℂ] ℂ,
      (∀ (K : FramedLink (𝓡 3) M.carrier) (z : ℂ),
        WRT.IsPairValue p A M.carrier (Manifold.Orientation.ofOther M.orientation) K z →
          z = Φ (SkeinModule.mk (Manifold.Orientation.ofOther M.orientation) ℂ A K)) ∧
      ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M.carrier), IsBandFamily (𝓡 3) b →
        ∀ (R : Fin n → Polynomial ℂ) (i : Fin n),
          R i = Polynomial.Chebyshev.S ℂ ((orderOf (A ^ 4) : ℤ) - 1) →
            Φ (threadFamily (Manifold.Orientation.ofOther M.orientation) A R b) = 0 := by
  have : SecondCountableTopology M.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M.carrier
  obtain ⟨Φ, hv, h0⟩ := M.exists_pairFunctional hp hA
  set o := Manifold.Orientation.ofOther M.orientation with ho
  have hoo : M.orientation = o.toOther := (Manifold.Orientation.toOther_ofOther _).symm
  revert Φ
  rw [hoo]
  intro Φ hv h0
  let e := skeinModuleEquiv o finrank_euclideanSpace_fin ℂ A
  refine ⟨Φ.comp (e.symm.toLinearMap), fun K z hz => ?_, fun n b hb R i hR => ?_⟩
  · obtain ⟨L, hL⟩ := exists_linkClass_eq
      (Quotient.mk (FramedLink.isotopySetoid (𝓡 3) M.carrier) K)
    rw [hv L z (WRT.isPairValue_toOther hp hA hL hz),
      ← skeinModuleEquiv_mk o finrank_euclideanSpace_fin ℂ A L K hL]
    simp [e]
  · rw [← skeinModuleEquiv_threadEach o finrank_euclideanSpace_fin A hb R]
    simp [e, h0 (Canon.bandCoreLink hb) R i hR]

end Export
