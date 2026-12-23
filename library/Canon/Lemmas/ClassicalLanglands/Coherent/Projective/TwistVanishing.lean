import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.Cohomology
import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.TwistFinite

/-!
# Vanishing of the higher cohomology of large twists

With projective chart data over a Noetherian ring, the cohomology of `𝒪(m)` vanishes in every
positive degree once `m` is large.

## Main results

* `AlgebraicGeometry.ProjectiveChartData.exists_forall_openCohomology_twist_eq_zero`.
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

namespace AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Scheme.Modules

namespace ProjectiveChartData

variable {A : CommRingCat.{u}} [IsNoetherianRing A] {Y : Scheme.{u}} {t : Y ⟶ Spec A}
  [Y.IsSeparated] (D : ProjectiveChartData (A := A) t)

/-- For all large `m` the cohomology of `𝒪(m)` vanishes in positive degrees. -/
theorem exists_forall_openCohomology_twist_eq_zero :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ n (α : openCohomology ⊤ (D.twist m) (n + 1)), α = 0 := by
  classical
  have := Fintype.ofFinite D.index
  let : LinearOrder D.index :=
    LinearOrder.lift' (Fintype.equivFin D.index) (Fintype.equivFin D.index).injective
  have : IsNoetherianRing Γ(Spec A, ⊤) :=
    isNoetherianRing_of_ringEquiv A (Scheme.ΓSpecIso A).symm.commRingCatIsoToRingEquiv
  obtain ⟨m₀, h⟩ := D.exists_forall_twistSystem t ⊤ (𝟙 (Spec A)) (isAffineOpen_top _)
    (Category.comp_id t)
  refine ⟨m₀, fun m hm n => ?_⟩
  have hexact := D.exact_cechSectionsSystem t ⊤ m n ((h m).2 hm (n + 1) (Nat.succ_pos n))
  rw [ShortComplex.ab_exact_iff] at hexact
  exact (forall_openCohomology_eq_zero_iff_cech (W := t ⁻¹ᵁ ⊤) (D.twist m) D.iSup_chart
    D.isAffineOpen_chart (fun j => by simpa using D.isAffineOpen_chart j) n).2 hexact

end ProjectiveChartData

end AlgebraicGeometry
