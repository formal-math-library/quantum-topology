import Canon.AlgebraicGeometry.Group.FiniteFlat.Basic.AlphaCoordinate
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Field.ZMod

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open scoped MonObj DualNumber

namespace AlgebraicGeometry

open Scheme

namespace GroupScheme.AlphaStructure

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] {p m : ℕ} [Fact p.Prime]

/-- If some `S`-scheme `T` has a nonzero function `b` with `b^{p^m} = 0`, the coordinate of any
`α_{p^m}`-structure is nonzero: every `p^m`-th root of zero is the pullback of the coordinate.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Example 7.1.7(3), pdf p. 87.
Catalogue: nt-def-alpha-p-m-group-scheme. -/
theorem coord_ne_zero (a : GroupScheme.AlphaStructure G p m) {T : Over S}
    (b : Γ(T.left, ⊤)) (hb : b ^ p ^ m = 0) (hb0 : b ≠ 0) : a.coord ≠ 0 := by
  intro h
  apply hb0
  have e := a.equiv_eq ((a.equiv T).symm ⟨b, hb⟩)
  rw [Equiv.apply_symm_apply, h, map_zero] at e
  exact e

end GroupScheme.AlphaStructure

namespace GroupScheme.LeafChecks

/-- The base `Spec 𝔽_2`.

Catalogue: nt-def-alpha-p-m-group-scheme. -/
noncomputable abbrev baseF2 : Scheme.{0} := Spec (.of (ZMod 2))

/-- `2 = 0` in `Γ(Spec 𝔽_2, O)`.

Catalogue: nt-def-alpha-p-m-group-scheme. -/
theorem two_eq_zero_baseF2 : ((2 : ℕ) : Γ(baseF2, ⊤)) = 0 := by
  rw [← map_natCast (Scheme.ΓSpecIso (.of (ZMod 2))).inv.hom]
  exact (congrArg _ (ZMod.natCast_self 2)).trans (map_zero _)

/-- The `𝔽_2`-scheme `Spec 𝔽_2[ε]` of dual numbers.

Catalogue: nt-def-alpha-p-m-group-scheme. -/
noncomputable abbrev dualF2 : Over baseF2 :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap (ZMod 2) (DualNumber (ZMod 2)))))

/-- The function `ε` on `Spec 𝔽_2[ε]`.

Catalogue: nt-def-alpha-p-m-group-scheme. -/
noncomputable abbrev epsF2 : Γ(dualF2.left, ⊤) :=
  (Scheme.ΓSpecIso (.of (DualNumber (ZMod 2)))).inv.hom ε

/-- `ε² = 0` on `Spec 𝔽_2[ε]`.

Catalogue: nt-def-alpha-p-m-group-scheme. -/
theorem epsF2_sq : epsF2 ^ 2 ^ 1 = 0 := by
  rw [pow_one, ← map_pow, sq, DualNumber.eps_mul_eps, map_zero]

/-- `ε ≠ 0` on `Spec 𝔽_2[ε]`.

Catalogue: nt-def-alpha-p-m-group-scheme. -/
theorem epsF2_ne_zero : epsF2 ≠ 0 := by
  intro h
  have h' := congrArg (Scheme.ΓSpecIso (.of (DualNumber (ZMod 2)))).hom.hom h
  rw [map_zero, ← CommRingCat.comp_apply, Iso.inv_hom_id, CommRingCat.id_apply] at h'
  have h2 := congrArg TrivSqZeroExt.snd h'
  rw [DualNumber.snd_eps, TrivSqZeroExt.snd_zero] at h2
  exact one_ne_zero h2

/-- The test of `coord` and of `alphaAdditiveStructure`: the coordinate of `α_2` over `Spec 𝔽_2`
is not the zero function (a mis-reading with a constant coordinate, or with a structure that sends
every point to `0`, fails here). The proof evaluates the coordinate at the point over
`Spec 𝔽_2[ε]` with coordinate `ε`, where `ε² = 0` but `ε ≠ 0`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Example 7.1.7(3), p. 87.
Catalogue: nt-def-alpha-p-m-group-scheme. -/
theorem alpha_two_coord_ne_zero :
    (alphaAdditiveStructure baseF2 2 1 two_eq_zero_baseF2).coord ≠ 0 :=
  (alphaAdditiveStructure baseF2 2 1 two_eq_zero_baseF2).coord_ne_zero epsF2 epsF2_sq
    epsF2_ne_zero

/-- The point of `α_2` over `Spec 𝔽_2[ε]` with coordinate `ε`.

Catalogue: nt-def-alpha-p-m-group-scheme. -/
noncomputable abbrev epsPoint : dualF2 ⟶ (alpha baseF2 2 1 two_eq_zero_baseF2).X :=
  ((alphaAdditiveStructure baseF2 2 1 two_eq_zero_baseF2).equiv dualF2).symm ⟨epsF2, epsF2_sq⟩

/-- The point of `α_2` with coordinate `ε` is not the identity point: the structure separates the
dual-number points (a structure that identified all points would fail).
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Example 7.1.7(3), pdf p. 87.
Catalogue: nt-def-alpha-p-m-group-scheme. -/
theorem epsPoint_ne_one : epsPoint ≠ 1 := by
  intro h
  have e := congrArg
    (fun x => ((alphaAdditiveStructure baseF2 2 1 two_eq_zero_baseF2).equiv dualF2 x).1) h
  simp only [Equiv.apply_symm_apply] at e
  exact epsF2_ne_zero (e.trans
    ((alphaAdditiveStructure baseF2 2 1 two_eq_zero_baseF2).equiv_one_val dualF2))

/-- The group law of `α_2` is addition of coordinates: the point with coordinate `ε` has order `2`,
its square having coordinate `ε + ε = 2ε = 0` (the group law is the one induced from addition
on `𝔾_a`).
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Example 7.1.7(3), p. 87.
Catalogue: nt-def-alpha-p-m-group-scheme. -/
theorem epsPoint_mul_self : epsPoint * epsPoint = 1 := by
  apply ((alphaAdditiveStructure baseF2 2 1 two_eq_zero_baseF2).equiv dualF2).injective
  apply Subtype.ext
  rw [(alphaAdditiveStructure baseF2 2 1 two_eq_zero_baseF2).map_mul,
    (alphaAdditiveStructure baseF2 2 1 two_eq_zero_baseF2).equiv_one_val, Equiv.apply_symm_apply,
    ← two_mul]
  have h2 : (2 : Γ(dualF2.left, ⊤)) = 0 := by
    rw [← map_ofNat (dualF2.hom.appTop.hom) 2, ← Nat.cast_ofNat, two_eq_zero_baseF2, map_zero]
  rw [h2, zero_mul]

/-- The defining relation of `α_2`, evaluated at its coordinate: the coordinate squares to zero.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Example 7.1.7(3), p. 87.
Catalogue: nt-def-alpha-p-m-group-scheme. -/
theorem alpha_two_coord_sq :
    (alphaAdditiveStructure baseF2 2 1 two_eq_zero_baseF2).coord ^ 2 = 0 :=
  (alphaAdditiveStructure baseF2 2 1 two_eq_zero_baseF2).coord_pow

/-- The `𝔽_2`-scheme `Spec 𝔽_2[X]/(X⁴)`.

Catalogue: nt-def-alpha-p-m-group-scheme. -/
noncomputable abbrev quartF2 : Over baseF2 :=
  Over.mk (Spec.map (CommRingCat.ofHom
    (algebraMap (ZMod 2) (AdjoinRoot (Polynomial.X ^ 4 : Polynomial (ZMod 2))))))

/-- The function `X` on `Spec 𝔽_2[X]/(X⁴)`.

Catalogue: nt-def-alpha-p-m-group-scheme. -/
noncomputable abbrev xF2 : Γ(quartF2.left, ⊤) :=
  (Scheme.ΓSpecIso (.of (AdjoinRoot (Polynomial.X ^ 4 : Polynomial (ZMod 2))))).inv.hom
    (AdjoinRoot.root _)

/-- `X^{2^2} = 0` on `Spec 𝔽_2[X]/(X⁴)`.

Catalogue: nt-def-alpha-p-m-group-scheme. -/
theorem xF2_pow : xF2 ^ 2 ^ 2 = 0 := by
  rw [← map_pow, ← AdjoinRoot.mk_X, ← map_pow, show 2 ^ 2 = 4 from rfl, AdjoinRoot.mk_self,
    map_zero]

/-- `X² ≠ 0` on `Spec 𝔽_2[X]/(X⁴)`.

Catalogue: nt-def-alpha-p-m-group-scheme. -/
theorem xF2_mul_self_ne_zero : xF2 * xF2 ≠ 0 := by
  intro h
  have h' := congrArg
    (Scheme.ΓSpecIso (.of (AdjoinRoot (Polynomial.X ^ 4 : Polynomial (ZMod 2))))).hom.hom h
  rw [← map_mul, map_zero, ← CommRingCat.comp_apply, Iso.inv_hom_id,
    CommRingCat.id_apply, ← AdjoinRoot.mk_X, ← map_mul, ← sq, AdjoinRoot.mk_eq_zero,
    pow_dvd_pow_iff Polynomial.X_ne_zero Polynomial.not_isUnit_X] at h'
  omega

/-- `2 = 0` in `Γ(T, O_T)` for every `𝔽_2`-scheme `T`.

Catalogue: nt-def-alpha-p-m-group-scheme. -/
theorem two_eq_zero_over (T : Over baseF2) : (2 : Γ(T.left, ⊤)) = 0 := by
  rw [← map_ofNat (T.hom.appTop.hom) 2, ← Nat.cast_ofNat, two_eq_zero_baseF2, map_zero]

/-- The group law of `α_4` over `Spec 𝔽_2` is addition of coordinates: the point with coordinate
`X` over `Spec 𝔽_2[X]/(X⁴)` squares to the point with coordinate `X + X = 0`, while `X² ≠ 0`; so the
law is neither the grouplike one (`T` multiplicative, coordinate `X · X`) nor the law of `μ` in the
coordinate `T - 1` (coordinate `X + X + X · X`). This checks that the product of points is sent to
the sum of their coordinates.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Example 7.1.7(3), p. 87.
Catalogue: nt-def-alpha-p-m-group-scheme. -/
theorem alpha_four_law_square :
    ((alphaAdditiveStructure baseF2 2 2 two_eq_zero_baseF2).equiv quartF2
        (((alphaAdditiveStructure baseF2 2 2 two_eq_zero_baseF2).equiv quartF2).symm
            ⟨xF2, xF2_pow⟩ *
          ((alphaAdditiveStructure baseF2 2 2 two_eq_zero_baseF2).equiv quartF2).symm
            ⟨xF2, xF2_pow⟩)).1 = 0 ∧
      xF2 * xF2 ≠ 0 ∧ xF2 + xF2 + xF2 * xF2 ≠ 0 := by
  have h2 : xF2 + xF2 = 0 := by rw [← two_mul, two_eq_zero_over, zero_mul]
  refine ⟨?_, xF2_mul_self_ne_zero, ?_⟩
  · rw [(alphaAdditiveStructure baseF2 2 2 two_eq_zero_baseF2).map_mul, Equiv.apply_symm_apply]
    exact h2
  · rw [h2, zero_add]
    exact xF2_mul_self_ne_zero

end GroupScheme.LeafChecks

end AlgebraicGeometry
