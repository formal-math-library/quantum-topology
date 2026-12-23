import Canon.AlgebraicGeometry.Group.Reductive.GeometricSplitting
import Mathlib.FieldTheory.Finite.Basic

/-!
# The exponents of a character

A character over `F` of a group `G` has an exponent on every cocharacter of the maximal torus. It
does not change under the Galois group, so it is a homomorphism `π₁(G)_Γ → ℤ`.
-/

open CategoryTheory

noncomputable section

namespace ComplementaryLemmas.Kottwitz

/-- In an infinite field only the exponent `0` sends all units to `1`. -/
theorem eq_zero_of_zpow_eq_one {K : Type} [Field K] [Infinite K] {n : ℤ}
    (h : ∀ z : Kˣ, z ^ n = 1) : n = 0 := by
  by_contra hn
  have h0 : n.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hn
  have hz (z : K) : z ^ (n.natAbs + 1) = z := by
    rcases eq_or_ne z 0 with rfl | hz
    · exact zero_pow n.natAbs.succ_ne_zero
    · have h1 : (Units.mk0 z hz) ^ n.natAbs = 1 := by
        rcases Int.natAbs_eq n with e | e
        · rw [← zpow_natCast, ← e, h]
        · rw [← inv_inj, ← zpow_natCast, ← zpow_neg, ← e, h, inv_one]
      rw [pow_succ, show z ^ n.natAbs = 1 from congrArg Units.val h1, one_mul]
  refine FiniteField.X_pow_card_sub_X_ne_zero K (p := n.natAbs + 1) (by omega)
    (Polynomial.eq_zero_of_infinite_isRoot _ (Set.infinite_univ.mono fun z _ => ?_))
  simp [hz z]

variable {F : Type} [Field F] {G : CommAlgCat.{0} F ⥤ GrpCat.{0}} {Ω : Type} [Field Ω] [Algebra F Ω]
  {ι X Y : Type} [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X]
  [Module.Finite ℤ Y] (D : GeometricSplitting G Ω ι X Y)
  (χ : ∀ R : CommAlgCat.{0} F, G.obj R →* Rˣ)
  (hχ : ∀ {R S : CommAlgCat.{0} F} (φ : R ⟶ S) (g : G.obj R),
    χ S ((G.map φ).hom g) = Units.map (φ.hom : R →* S) (χ R g))
  (s : Y →ₗ[ℤ] ℤ) (hs : ∀ y (z : Ωˣ), χ (.of F Ω) (D.cocharacterValue y z) = z ^ s y)

include hχ hs

/-- The exponent of a character defined over `F` does not change under `Γ`. -/
theorem exponent_galois [Infinite Ω] {a : Y ≃ₗ[ℤ] Y} (ha : a ∈ D.cocharacterGalois) (y : Y) :
    s (a y) = s y := by
  induction ha using Subgroup.closure_induction generalizing y with
  | mem a ha =>
    obtain ⟨σ, hσ⟩ := ha
    obtain ⟨g, hg⟩ := hσ y
    refine (sub_eq_zero.1 (eq_zero_of_zpow_eq_one (K := Ω) fun z => ?_)).symm
    have h := congrArg (χ (.of F Ω)) (hg z)
    rw [hχ, hs, map_mul, map_mul, hs, map_inv, mul_inv_cancel_comm, map_zpow] at h
    have hz : Units.map (σ : Ω →* Ω) (Units.map (σ.symm : Ω →* Ω) z) = z :=
      Units.ext (σ.apply_symm_apply _)
    rw [zpow_sub, ← h, mul_inv_eq_one]
    exact congrArg (· ^ s y) hz.symm
  | one => rfl
  | mul a b _ _ ha hb => exact (ha (b y)).trans (hb y)
  | inv a _ ha =>
    exact (ha (a⁻¹ y)).symm.trans (congrArg s (a.apply_symm_apply y))

/-- The exponents of a character defined over `F`, on the group `π₁(G)_Γ`. -/
def exponent [Infinite Ω] (hroot : ∀ i, s (D.split.rootDatum.coroot i) = 0) :
    D.FundamentalCoinvariants →ₗ[ℤ] ℤ :=
  Submodule.liftQ _ s <| sup_le (Submodule.span_le.2 (Set.range_subset_iff.2 hroot)) <|
    Submodule.span_le.2 <| by
      rintro _ ⟨⟨a, y⟩, rfl⟩
      exact (map_sub s _ _).trans (sub_eq_zero.2 (exponent_galois D χ hχ s hs a.2 y))

end ComplementaryLemmas.Kottwitz
