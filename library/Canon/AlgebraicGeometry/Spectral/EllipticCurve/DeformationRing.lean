import Canon.AlgebraicGeometry.Spectral.EllipticCurve.PreorientedSheaf
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.AdicCompletion.Basic

/-!
# The deformation ring of an elliptic curve

Let `E₀` be an elliptic curve over a perfect field `k` of characteristic `p`. Its universal
deformation as a preoriented elliptic curve lies over a connective ring spectrum `O⁰_κ`. The
preorientation gives an element `β` of `π₂O⁰_κ`, and `O_κ` is the ring spectrum `O⁰_κ[β⁻¹]`.

## Main definitions

* `ComplementaryLemmas.PreorientedCurve.IsDeformation`: the deformations of an elliptic curve over a field
  as a preoriented elliptic curve.
* `AlgebraicGeometry.Spectral.EllipticDeformationRing`: the ring spectra `O⁰_κ` and `O_κ`.
-/

open CategoryTheory Limits Opposite DirectSum FurtherNotions FurtherTheory ComplementaryLemmas SpectralScheme
  PreorientedCurve AlgebraicGeometry EllipticCurve

noncomputable section

/-- The deformations of an elliptic curve `E₀` over a field `k` as a preoriented elliptic curve: the
preoriented elliptic curves over ring spectra `A` together with an isomorphism from `E₀` to their
pullback along a map `π₀A → k`. The ring `π₀A` is Noetherian and complete with residue field `k`,
and the groups `π_nA` are finitely generated over it.

See more: lurie-elliptic-survey p.31, lurie-elliptic-survey p.30 -/
def ComplementaryLemmas.PreorientedCurve.IsDeformation {k : Type} [Field k] (E₀ : EllipticCurve (.of k)) :
    ObjectProperty (StructuredArrow (Total.mk _ E₀) classical) := fun D =>
  let A := (base.obj D.right).unop
  let r : FurtherNotions.homotopyRing.obj A →+* k := (Total.Hom.ring D.hom).hom
  IsNoetherianRing (FurtherNotions.homotopyRing.obj A) ∧ Function.Surjective r ∧
    IsAdicComplete (RingHom.ker r) (FurtherNotions.homotopyRing.obj A) ∧
      ∀ n, Module.Finite (HomotopyPiece A.obj 0) (HomotopyPiece A.obj n)

namespace AlgebraicGeometry.Spectral

/-- The connective ring spectrum `O⁰_κ` over which the universal deformation of the elliptic curve
`E₀` as a preoriented elliptic curve is given, and the ring spectrum `O_κ = O⁰_κ[β⁻¹]`. The element
`β` of `π₂O⁰_κ` comes from the preorientation and from a generator of the invariant differentials.

See more: lurie-elliptic-survey p.31
Convention: the universal property is asked in the category of deformations in which equivalences are inverted. -/
structure EllipticDeformationRing (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [CharP k p]
    [PerfectField k] (E₀ : EllipticCurve (.of k)) where
  /-- The universal deformation. -/
  deformation : (IsDeformation E₀).FullSubcategory
  nonempty_isTerminal : Nonempty (IsTerminal ((equivalences ((IsDeformation E₀).ι ⋙
    StructuredArrow.proj (Total.mk _ E₀) classical)).Q.obj deformation))
  subsingleton_of_neg (n : ℤ) : n < 0 → Subsingleton
    ((underlyingSpectrum.obj (base.obj deformation.obj.right).unop).homotopyGroup n)
  /-- The generator of the invariant differentials. -/
  generator : hodge (classical.obj deformation.obj.right).E
  bijective_smul : Function.Bijective
    fun r : (classical.obj deformation.obj.right).R => r • generator
  /-- The element `β` of `π₂O⁰_κ`. -/
  beta : Additive
    ((underlyingSpectrum.obj (base.obj deformation.obj.right).unop).homotopyGroup 2)
  isBottClass_beta : IsBottClass deformation.obj.right generator beta
  /-- The ring spectrum `O_κ`. -/
  periodic : CommutativeRingSpectrum
  /-- The map `O⁰_κ → O_κ`. -/
  map : (base.obj deformation.obj.right).unop ⟶ periodic
  isAway_map : IsAway map beta

end AlgebraicGeometry.Spectral
