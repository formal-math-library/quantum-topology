import Canon.Lemmas.ComplementaryLemmas.ProfiniteVSite.MultiplicativeGroup
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-!
# The annulus `{|2| ≤ |x| ≤ 1}` of `ℚ₂`

Its translates by the powers of `2`, and by those of `1/2`, cover `ℚ₂ˣ`. So it gives two translation
domains on `𝔾_m` over profinite sets, which exhaust `𝔾_m` from its two ends.
-/

open CategoryTheory AlgebraicGeometry.Perfectoid PerfdData

namespace ComplementaryLemmas.ProfiniteVSite

/-- The annulus `{|2| ≤ |x| ≤ 1}` of `ℚ₂`. -/
def annulus : Set ℚ_[2] := {x | 2⁻¹ ≤ ‖x‖ ∧ ‖x‖ ≤ 1}

theorem zero_notMem_annulus : 0 ∉ annulus := by
  simp [annulus]

theorem isClopen_annulus : IsClopen annulus := by
  have h : annulus = (Metric.ball 0 2⁻¹)ᶜ ∩ Metric.closedBall 0 1 := by
    ext x
    simp [annulus]
  rw [h]
  exact (IsUltrametricDist.isClopen_ball 0 _).compl.inter
    (IsUltrametricDist.isClopen_closedBall 0 one_ne_zero)

theorem isCompact_annulus : IsCompact annulus :=
  (isCompact_closedBall (0 : ℚ_[2]) 1).of_isClosed_subset isClopen_annulus.isClosed fun x hx ↦ by
    simpa using hx.2

theorem two_zpow_mul_two_zpow_neg (m : ℤ) : (2 : ℝ) ^ m * (2 : ℕ) ^ (-m) = 1 := by
  rw [mul_comm, Nat.cast_ofNat, zpow_neg_mul_zpow_self m two_ne_zero]

theorem exists_norm_zpow_mul_eq_one {q : ℚ_[2]ˣ} (hq : ‖(q : ℚ_[2])‖ = 2⁻¹ ∨ ‖(q : ℚ_[2])‖ = 2)
    (x : ℚ_[2]) (hx : x ≠ 0) : ∃ m : ℤ, ‖((q ^ (-m) : ℚ_[2]ˣ) : ℚ_[2]) * x‖ = 1 := by
  rcases hq with hq | hq
  · refine ⟨x.valuation, ?_⟩
    rw [norm_mul, Units.val_zpow_eq_zpow_val, norm_zpow, hq, Padic.norm_eq_zpow_neg_valuation hx,
      inv_zpow', neg_neg, two_zpow_mul_two_zpow_neg]
  · refine ⟨-x.valuation, ?_⟩
    rw [norm_mul, Units.val_zpow_eq_zpow_val, norm_zpow, hq, Padic.norm_eq_zpow_neg_valuation hx,
      neg_neg, two_zpow_mul_two_zpow_neg]

/-- `𝔾_m` over the point with multiplication by `q`, where `|q|` is `1/2` or `2`, and the annulus. -/
noncomputable def annulusDomain {q : ℚ_[2]ˣ} (hq : ‖(q : ℚ_[2])‖ = 2⁻¹ ∨ ‖(q : ℚ_[2])‖ = 2) :
    TranslationDomain (perfdData ℚ_[2]) (idLocus ℚ_[2]) (toPt ℚ_[2]) :=
  translationDomain q isClopen_annulus isCompact_annulus zero_notMem_annulus fun x hx ↦
    (exists_norm_zpow_mul_eq_one hq x hx).imp fun _ hm ↦ ⟨by rw [hm]; norm_num, hm.le⟩

end ComplementaryLemmas.ProfiniteVSite
