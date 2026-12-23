import Canon.AlgebraicGeometry.Spectral.EllipticCurve.DeformationRing
import Canon.AlgebraicGeometry.Spectral.EllipticCurve.PreorientedSheaf.Sanity
import Mathlib.RingTheory.AdicCompletion.LocalRing

/-!
# Tests for the deformation ring of an elliptic curve
-/

namespace AlgebraicGeometry.Spectral.EllipticDeformationRing

open CategoryTheory Opposite DirectSum FurtherNotions FurtherTheory ComplementaryLemmas SpectralScheme
  PreorientedCurve EllipticCurve

variable {k : Type} [Field k] {E₀ : EllipticCurve (.of k)}

/-- The ring `π₀A` of a deformation over `A` is local. -/
theorem isLocalRing_of_isDeformation (D : StructuredArrow (Total.mk _ E₀) classical)
    (h : IsDeformation E₀ D) :
    IsLocalRing (FurtherNotions.homotopyRing.obj (base.obj D.right).unop) := by
  obtain ⟨-, hr, h, -⟩ := h
  let r : FurtherNotions.homotopyRing.obj (base.obj D.right).unop →+* k := (Total.Hom.ring D.hom).hom
  have : (RingHom.ker r).IsMaximal := RingHom.ker_isMaximal_of_surjective r hr
  exact isLocalRing_of_isAdicComplete_maximal (RingHom.ker r)

variable {p : ℕ} [Fact p.Prime] [CharP k p] [PerfectField k] (S T : EllipticDeformationRing p E₀)

/-- The universal deformation is unique up to equivalence. -/
theorem nonempty_iso : Nonempty
    ((equivalences ((IsDeformation E₀).ι ⋙ StructuredArrow.proj (Total.mk _ E₀) classical)).Q.obj
      S.deformation ≅ (equivalences ((IsDeformation E₀).ι ⋙
        StructuredArrow.proj (Total.mk _ E₀) classical)).Q.obj T.deformation) :=
  ⟨S.nonempty_isTerminal.some.uniqueUpToIso T.nonempty_isTerminal.some⟩

/-- The image of `β` is a unit of `π_*O_κ`. -/
theorem isUnit_beta :
    IsUnit (of (HomotopyPiece S.periodic.obj) 2
      (homotopyPieceMap S.map 2 (homotopyGroupEquiv _ 2 S.beta))) :=
  isUnit_of_isAway S.isAway_map

end AlgebraicGeometry.Spectral.EllipticDeformationRing
