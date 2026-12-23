import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Geometry.Manifold.Instances.Quotient
import Canon.Lemmas.Manifold.QuotientManifold

/-!
# The complex torus and the Weierstrass curve of a lattice

A lattice of the complex plane is given by a pair of periods, Mathlib's `PeriodPair`.

## Main definitions

* `PeriodPair.Torus L`: the quotient group of `ℂ` by the lattice, with the charts given by local
  inverses of the projection.
* `PeriodPair.isManifold_torus L`: the torus is a complex manifold of dimension one.
* `PeriodPair.Torus.mk L`: the projection of `ℂ` onto the torus.
* `PeriodPair.weierstrassCurve L`: the cubic with the invariants `g₂` and `g₃` of the lattice, in
  monic form.
-/

noncomputable section

namespace PeriodPair

/-- The complex torus of the lattice `Λ = ℤ ω₁ + ℤ ω₂` of a period pair: the group `ℂ ⧸ Λ`, on
which the local inverses of the projection `ℂ → ℂ ⧸ Λ` are the charts
(`PeriodPair.instChartedSpaceTorus`) of a holomorphic atlas (`PeriodPair.isManifold_torus`), so
that a function is holomorphic when its pull-back to `ℂ` is.

See more: Sutherland, 18.783 Elliptic Curves, Lecture 18 (2025), Example 18.6; curve E_L: Lecture 15,
Theorem 15.1; Ribet and Stein, Modular Forms, Hecke Operators, and Modular Abelian Varieties, 3.3;
Nicolaescu, Notes on Seiberg-Witten Theory
See more: zagier-elliptic-modular-forms-123 p.4
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p.123.
See more: Sutherland, 18.783 Elliptic Curves, Lecture 18 (2025), Example 18.6; curve E_L: Lecture 15,
Theorem 15.1; Ribet and Stein, Modular Forms, Hecke Operators, and Modular Abelian Varieties, 3.3;
Nicolaescu, Notes on Seiberg-Witten Theory
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p.10.
See more: Sutherland, 18.783 Elliptic Curves, Lecture 18 (2025), Example 18.6; curve E_L: Lecture 15,
Theorem 15.1; Ribet and Stein, Modular Forms, Hecke Operators, and Modular Abelian Varieties, 3.3;
Nicolaescu, Notes on Seiberg-Witten Theory
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p.41.
See more: Sutherland, 18.783 Elliptic Curves, Lecture 18 (2025), Example 18.6; Looijenga, Riemann
Surfaces, Examples 1.7; Edixhoven, van der Geer and Moonen, Abelian Varieties -/
abbrev Torus (L : PeriodPair) : Type :=
  ℂ ⧸ L.lattice.toAddSubgroup

/-- The projection `p : ℂ → ℂ ⧸ Λ` of the torus. -/
def Torus.mk (L : PeriodPair) : ℂ → L.Torus :=
  QuotientAddGroup.mk

instance properlyDiscontinuousVAdd_lattice_op (L : PeriodPair) :
    ProperlyDiscontinuousVAdd L.lattice.toAddSubgroup.op ℂ :=
  AddSubgroup.properlyDiscontinuousVAdd_opposite_of_tendsto_cofinite _
    (AddSubgroup.tendsto_coe_cofinite_of_discrete L.lattice.toAddSubgroup
      (isDiscrete_iff_discreteTopology.mpr (inferInstance : DiscreteTopology L.lattice)))

instance isCancelVAdd_lattice_op (L : PeriodPair) : IsCancelVAdd L.lattice.toAddSubgroup.op ℂ where
  left_cancel' a b c h := by simpa using h
  right_cancel' a b c h :=
    Subtype.ext (AddOpposite.unop_injective (add_left_cancel (a := c) h))

/-- The coordinate neighbourhoods that give the torus `ℂ ⧸ Λ` its complex structure: the charts are
local inverses `U → V ⊆ ℂ` of the projection from `ℂ`, so that a function on an open set is
holomorphic exactly when its pull-back along the projection is.

Convention: the complex structure is given as the holomorphic atlas of local sections of the projection `p`; transition maps are translations by lattice points, so the atlas is holomorphic (`PeriodPair.isManifold_torus`).

See more: Sutherland, 18.783 Elliptic Curves, Lecture 18 (2025), Example 18.6; curve E_L: Lecture 15,
Theorem 15.1; Ribet and Stein, Modular Forms, Hecke Operators, and Modular Abelian Varieties, 3.3;
Nicolaescu, Notes on Seiberg-Witten Theory
See more: zagier-elliptic-modular-forms-123 p.4
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p.123.
See more: Sutherland, 18.783 Elliptic Curves, Lecture 18 (2025), Example 18.6; curve E_L: Lecture 15,
Theorem 15.1; Ribet and Stein, Modular Forms, Hecke Operators, and Modular Abelian Varieties, 3.3;
Nicolaescu, Notes on Seiberg-Witten Theory
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p.10.
See more: Sutherland, 18.783 Elliptic Curves, Lecture 18 (2025), Example 18.6; curve E_L: Lecture 15,
Theorem 15.1; Ribet and Stein, Modular Forms, Hecke Operators, and Modular Abelian Varieties, 3.3;
Nicolaescu, Notes on Seiberg-Witten Theory
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p.41.
See more: Sutherland, 18.783 Elliptic Curves, Lecture 18 (2025), Example 18.6; Looijenga, Riemann
Surfaces, Examples 1.7; Edixhoven, van der Geer and Moonen, Abelian Varieties -/
instance instChartedSpaceTorus (L : PeriodPair) : ChartedSpace ℂ (ℂ ⧸ L.lattice.toAddSubgroup) :=
  AddAction.instChartedSpaceQuotient

open scoped Manifold ContDiff in
/-- The atlas of the torus is holomorphic: two of its charts differ by translations by lattice
points, so `ℂ ⧸ Λ` is a complex manifold of dimension one. -/
instance isManifold_torus (L : PeriodPair) :
    IsManifold 𝓘(ℂ) ω (ℂ ⧸ L.lattice.toAddSubgroup) :=
  IsLocalHomeomorph.isManifold_of_chartedSpaceOfRightInverse
    (isAddQuotientCoveringMap_quotientMk_of_properlyDiscontinuousVAdd
      (G := L.lattice.toAddSubgroup.op) (E := ℂ)).isCoveringMap.isLocalHomeomorph
    (Quotient.mk_surjective
      (s := AddAction.orbitRel L.lattice.toAddSubgroup.op ℂ)).hasRightInverse.choose_spec
    rfl fun x y h =>
      ⟨fun z => z + (y - x),
        (contMDiff_iff_contDiff.mpr (contDiff_id.add contDiff_const)).contMDiffAt,
        add_sub_cancel x y,
        Filter.Eventually.of_forall fun z =>
          ((QuotientAddGroup.eq (s := L.lattice.toAddSubgroup)).mpr <| by
            have hxy := (QuotientAddGroup.eq (s := L.lattice.toAddSubgroup)).mp h
            convert neg_mem hxy using 1
            ring)⟩

/-- The Weierstrass curve of a lattice in `ℂ`. The lattice is `Λ = PeriodPair.lattice L`, the
subgroup `ℤ ω₁ + ℤ ω₂` of `ℂ` spanned by the two `ℝ`-linearly independent periods of `L`. In monic
form the curve is `y² = x³ - (g₂/4) x - g₃/4`, for the
invariants `g₂ = 60 ∑' λ⁻⁴` and `g₃ = 140 ∑' λ⁻⁶` over the non-zero `λ ∈ Λ`, so it depends on `L`
only through `Λ`. The torus `ℂ ⧸ Λ` is sent bijectively onto its projective points by
`z ↦ (℘ z : ℘' z / 2 : 1)`.

Convention: a lattice in `ℂ` is the `ℤ`-span of two `ℝ`-independent periods; the model is monic: it is the image of `Y² Z = 4 X³ - g₂ X Z² - g₃ Z³` under `Y ↦ 2Y`.

See more: Sutherland, 18.783 Elliptic Curves, Lecture 18 (2025), Example 18.6; curve E_L: Lecture 15,
Theorem 15.1; Ribet and Stein, Modular Forms, Hecke Operators, and Modular Abelian Varieties, 3.3;
Nicolaescu, Notes on Seiberg-Witten Theory
See more: zagier-elliptic-modular-forms-123 p.4
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p.123.
See more: Sutherland, 18.783 Elliptic Curves, Lecture 18 (2025), Example 18.6; curve E_L: Lecture 15,
Theorem 15.1; Ribet and Stein, Modular Forms, Hecke Operators, and Modular Abelian Varieties, 3.3;
Nicolaescu, Notes on Seiberg-Witten Theory
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p.10.
See more: Sutherland, 18.783 Elliptic Curves, Lecture 18 (2025), Example 18.6; curve E_L: Lecture 15,
Theorem 15.1; Ribet and Stein, Modular Forms, Hecke Operators, and Modular Abelian Varieties, 3.3;
Nicolaescu, Notes on Seiberg-Witten Theory -/
def weierstrassCurve (L : PeriodPair) : WeierstrassCurve ℂ where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := -(L.g₂ / 4)
  a₆ := -(L.g₃ / 4)

end PeriodPair
