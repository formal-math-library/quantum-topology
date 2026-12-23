import Canon.AlgebraicTopology.EllipticCohomology.TMF.Supersingular
import Mathlib.Algebra.CharP.Quotient

universe v u

open CategoryTheory Limits

namespace SupersingularSanity

section Series

variable {R : Type*} [CommRing R]

/-- The `n`-series has no constant term. -/
theorem constantCoeff_nSeries (F : FormalGroup R) (n : ℕ) :
    PowerSeries.constantCoeff (F.nSeries n) = 0 := by
  induction n with
  | zero => exact map_zero _
  | succ n ih =>
    exact MvPowerSeries.constantCoeff_subst_eq_zero
      (MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ by
        fin_cases s
        · exact ih
        · exact PowerSeries.constantCoeff_X)
      (fun s ↦ by
        fin_cases s
        · exact ih
        · exact PowerSeries.constantCoeff_X) F.zero_constantCoeff

/-- Base change along a ring map commutes with the `n`-series. -/
theorem nSeries_map {S : Type*} [CommRing S] (φ : R →+* S) (F : FormalGroup R) (n : ℕ) :
    (F.map φ).nSeries n = PowerSeries.map φ (F.nSeries n) := by
  induction n with
  | zero =>
    rw [show (F.map φ).nSeries 0 = 0 from rfl, show F.nSeries 0 = 0 from rfl, map_zero]
  | succ n ih =>
    rw [show (F.map φ).nSeries (n + 1) = MvPowerSeries.subst
      ![(F.map φ).nSeries n, PowerSeries.X] (F.map φ).toPowerSeries from rfl,
      show F.nSeries (n + 1) = MvPowerSeries.subst
      ![F.nSeries n, PowerSeries.X] F.toPowerSeries from rfl, ih]
    have hs : MvPowerSeries.HasSubst ![F.nSeries n, PowerSeries.X] :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ by
        fin_cases s
        · exact constantCoeff_nSeries F n
        · exact PowerSeries.constantCoeff_X
    rw [PowerSeries.map, MvPowerSeries.map_subst hs]
    congr 1
    · ext i : 1
      fin_cases i
      · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.isValue,
          Matrix.cons_val_zero]
      · exact (PowerSeries.map_X φ).symm

/-- The recursion `[n + 1](x) = [n](x) + x + [n](x) x` of `𝔾ₘ`. -/
theorem nSeries_gm_succ (n : ℕ) :
    (FormalGroup.𝔾ₘ : FormalGroup R).nSeries (n + 1) =
      (FormalGroup.𝔾ₘ : FormalGroup R).nSeries n + PowerSeries.X +
        (FormalGroup.𝔾ₘ : FormalGroup R).nSeries n * PowerSeries.X := by
  have ha : MvPowerSeries.HasSubst ![(FormalGroup.𝔾ₘ : FormalGroup R).nSeries n, PowerSeries.X] :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ by
      fin_cases s
      · exact constantCoeff_nSeries _ n
      · exact PowerSeries.constantCoeff_X
  show MvPowerSeries.subst _ (MvPowerSeries.X 0 + MvPowerSeries.X 1 +
    MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) = _
  rw [MvPowerSeries.subst_add ha, MvPowerSeries.subst_add ha, MvPowerSeries.subst_mul ha,
    MvPowerSeries.subst_X ha, MvPowerSeries.subst_X ha]
  rfl

/-- The `n`-series of `𝔾ₘ` is `(1 + x) ^ n - 1`. -/
theorem nSeries_gm (n : ℕ) :
    (FormalGroup.𝔾ₘ : FormalGroup R).nSeries n = (1 + PowerSeries.X) ^ n - 1 := by
  induction n with
  | zero => rw [show (FormalGroup.𝔾ₘ : FormalGroup R).nSeries 0 = 0 from rfl, pow_zero, sub_self]
  | succ n ih =>
    rw [nSeries_gm_succ, ih]
    ring

/-- In characteristic `p`, `[p]_{𝔾ₘ}(x) = x ^ p`. -/
theorem nSeries_gm_prime (p : ℕ) [Fact p.Prime] [CharP R p] :
    (FormalGroup.𝔾ₘ : FormalGroup R).nSeries p = PowerSeries.X ^ p := by
  have : ExpChar (PowerSeries R) p :=
    expChar_of_injective_ringHom (f := PowerSeries.C (R := R)) PowerSeries.C_injective p
  rw [nSeries_gm, add_pow_expChar, one_pow, add_sub_cancel_left]

/-- `p < p ^ 2` for a prime `p`, as `p ^ 1 < p ^ 2`. -/
theorem pow_one_lt_pow_two (p : ℕ) [hp : Fact p.Prime] : p ^ 1 < p ^ 2 :=
  Nat.pow_lt_pow_right hp.out.one_lt one_lt_two

end Series

open AlgebraicGeometry AlgebraicGeometry.EllipticCurve

variable {R : CommRingCat.{u}}

/-- Test (Behrens p. 31): a curve having a coordinate in which its formal group law is the
multiplicative law `𝔾ₘ` (height `1`) is not supersingular. -/
theorem not_isSupersingular_of_law_eq_gm (p : ℕ) [hp : Fact p.Prime] (hR : IsField R) [CharP R p]
    (E : EllipticCurve R) (c : E.Coordinate) (hc : c.law = FormalGroup.𝔾ₘ) :
    ¬ E.IsSupersingular p hR := by
  rintro ⟨-, h⟩
  have : Nontrivial R := ⟨hR.exists_pair_ne⟩
  have hu := (h c).2
  have hne : p ^ 2 ≠ p := by
    have := pow_one_lt_pow_two p
    rw [pow_one] at this
    exact this.ne'
  rw [hc, nSeries_gm_prime p, PowerSeries.coeff_X_pow, if_neg hne] at hu
  exact not_isUnit_zero hu

/-- Agreement with `EllipticCurve.IsOrdinary`: a supersingular curve is not ordinary. -/
theorem not_isOrdinary_of_isSupersingular (p : ℕ) [hp : Fact p.Prime] (hR : IsField R)
    [CharP R p] (E : EllipticCurve R) (h : E.IsSupersingular p hR) : ¬ E.IsOrdinary p := by
  rintro ⟨c, hc⟩
  have : Nontrivial R := ⟨hR.exists_pair_ne⟩
  have : CharP (R ⧸ Ideal.span {(p : R)}) p :=
    CharP.quotient R p (by rw [CharP.cast_eq_zero]; exact zero_mem_nonunits.2 zero_ne_one)
  have : Nontrivial (R ⧸ Ideal.span {(p : R)}) := CharP.nontrivial_of_char_ne_one hp.out.ne_one
  have hu := hc.2
  rw [nSeries_map, PowerSeries.coeff_map, (h.2 c).1 (p ^ 1) (pow_one_lt_pow_two p),
    map_zero] at hu
  exact not_isUnit_zero hu

/-- Degenerate case: every curve over the zero ring lies in `(M^ss_ell)_{ℤ(p)}` (`p = 0` is
nilpotent and there is no field-valued point). -/
theorem supersingularNeighborhood_of_subsingleton (p : ℕ) [Fact p.Prime] (X : LocalizedAt.{u} p)
    [Subsingleton X.obj.R] : LocalizedAt.supersingularNeighborhood p X := by
  refine ⟨⟨1, Subsingleton.elim _ _⟩, fun Y f hY _ => ?_⟩
  exfalso
  have : Nontrivial Y.R := ⟨hY.exists_pair_ne⟩
  have h := congrArg f.ring.hom (Subsingleton.elim (1 : X.obj.R) 0)
  rw [map_one, map_zero] at h
  exact one_ne_zero h

/-- Non-instance: a curve over a nonzero ring in which `p` is a unit (a `ℚ`-algebra, say) is not
in the formal neighbourhood, although it has no field-valued point of characteristic `p`. -/
theorem not_supersingularNeighborhood_of_isUnit (p : ℕ) [Fact p.Prime] (X : LocalizedAt.{u} p)
    [Nontrivial X.obj.R] (hu : IsUnit (p : X.obj.R)) :
    ¬ LocalizedAt.supersingularNeighborhood p X := by
  rintro ⟨⟨n, hn⟩, -⟩
  have h := hu.pow n
  rw [hn] at h
  exact not_isUnit_zero h

/-- Non-instance: a curve with a field-valued point of characteristic `p` at which some coordinate
has height `1` (an ordinary fibre) is not in the formal neighbourhood, even with `p` nilpotent. -/
theorem not_supersingularNeighborhood_of_height_one (p : ℕ) [Fact p.Prime]
    (X : LocalizedAt.{u} p) (Y : Total.{u}) (f : Y ⟶ X.obj) (hY : IsField Y.R) [CharP Y.R p]
    (c : Y.E.Coordinate) (hc : c.law.HasHeight p 1) :
    ¬ LocalizedAt.supersingularNeighborhood p X := by
  rintro ⟨-, h⟩
  have : Nontrivial Y.R := ⟨hY.exists_pair_ne⟩
  have hu := hc.2
  rw [((h Y f hY).2 c).1 (p ^ 1) (pow_one_lt_pow_two p)] at hu
  exact not_isUnit_zero hu

/-- Every object of `(M^ss_ell)_{ℤ(p)}` lives over a ring in which `p` is nilpotent. -/
theorem SupersingularNeighborhood.isNilpotent (p : ℕ) [Fact p.Prime]
    (X : SupersingularNeighborhood.{u} p) : IsNilpotent (p : X.obj.obj.R) :=
  X.property.1

section Fracture

open CategoryTheory.Pretriangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
  [HasProductsOfShape ℕ C] {p : ℕ} [Fact p.Prime] {T : MooreTower C p} {X : C} (K : ℕ∞ → C)
  [Reflective (ObjectProperty.rightOrthogonal fun W => (1 : ℕ∞) ∉ chromaticSupport K W).ι]
  [Reflective (ObjectProperty.rightOrthogonal fun W => (2 : ℕ∞) ∉ chromaticSupport K W).ι]
  (Y : PCompletion T X)

/-- The top-right corner `Tmf_{K(2)}` of the fracture square is `K(2)`-local. -/
theorem chromaticFractureSquare_X₂_isLocal :
    (ObjectProperty.rightOrthogonal fun W => (2 : ℕ∞) ∉ chromaticSupport K W)
      (Y.chromaticFractureSquare K).X₂ :=
  ((reflector (ObjectProperty.rightOrthogonal fun W => (2 : ℕ∞) ∉ chromaticSupport K W).ι).obj
    Y.obj).property

/-- The bottom-right corner `(Tmf_{K(2)})_{K(1)}` is `K(1)`-local: it is `L_{K(1)} L_{K(2)}`, not
`L_{K(2)} L_{K(1)}`. -/
theorem chromaticFractureSquare_X₄_isLocal :
    (ObjectProperty.rightOrthogonal fun W => (1 : ℕ∞) ∉ chromaticSupport K W)
      (Y.chromaticFractureSquare K).X₄ :=
  ((reflector (ObjectProperty.rightOrthogonal fun W => (1 : ℕ∞) ∉ chromaticSupport K W).ι).obj
    (Y.chromaticFractureSquare K).X₂).property

/-- If `X^∧_p` is already `K(2)`-local, the top map `X^∧_p → L_{K(2)} X^∧_p` is an isomorphism. -/
theorem chromaticFractureSquare_isIso_f₁₂
    (h : (ObjectProperty.rightOrthogonal fun W => (2 : ℕ∞) ∉ chromaticSupport K W) Y.obj) :
    IsIso (Y.chromaticFractureSquare K).f₁₂ :=
  Functor.essImage.unit_isIso
    (Functor.obj_mem_essImage
      (ObjectProperty.rightOrthogonal fun W => (2 : ℕ∞) ∉ chromaticSupport K W).ι ⟨Y.obj, h⟩)

end Fracture

end SupersingularSanity
