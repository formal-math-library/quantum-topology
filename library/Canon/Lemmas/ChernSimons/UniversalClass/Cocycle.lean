/-
Universal classes of Chern–Simons theory from universal differential cocycles.
-/
import Canon.Geometry.Manifold.ChernSimons.Form.UniversalClass
import Canon.Lemmas.ChernSimons.UniversalClass.Homotopy
import Canon.Lemmas.Gauge.ConnectionExists

/-!
# Universal classes from universal differential cocycles

## Main definitions

* `FurtherTheory.UniversalCocycle.universalClass`: the universal class of a universal cocycle.
-/

open Bundle MulOpposite Manifold AlgebraicTopology
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheory.UniversalCocycle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : singularCohomologyB ℤ BG ℤ 4} {D : ChernSimons.UniversalData I G ξ lam}

/-- The universal class of a universal differential cocycle of even degree. -/
def universalClass {k : ℕ} {γ : singularCohomologyB ℤ BG ℤ (2 * k + 1 + 1)}
    (u : UniversalCocycle D γ) {pol : LieGroup.invariantForms I G (k + 1)}
    (hu : u.polynomial = .even pol) : ChernSimons.UniversalClass pol where
  EB := D.EB
  HB := D.HB
  IB := D.IB
  B := D.B
  bundle := D.bundle
  EP := D.EP
  HP := D.HP
  IP := D.IP
  isSmooth := D.isSmooth
  isUniversal {X} _ _ _ _ _ _ _ _ _ _ IQ Q _ _ hQ := by
    have : SecondCountableTopology X :=
      ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin (2 * k + 1))) X
    obtain ⟨A, hA⟩ := hQ.nonempty_connections
    obtain ⟨F, hF⟩ := (u.classifies _ IQ Q hQ A hA).1 (show Module.finrank ℝ _ ≤ _ by simp)
    exact ⟨⟨F, hF.1, hF.2.1⟩, fun F₀ h₀ F₁ h₁ => u.exists_homotopy (by simp) hQ h₀ h₁⟩
  connection := ⟨D.connection, D.isConnection⟩
  form := u.curvature
  pullback_form := u.pullback_curvature.trans (by rw [hu]; rfl)
  cls := smoothCohomology.mk u.cocycle
  hasRealImage := ⟨u.cocycle, rfl, fun z hz => by
    have h := u.cochain_boundary z
    rw [hz, map_zero] at h
    exact sub_eq_zero.1 h.symm⟩

end FurtherTheory.UniversalCocycle
