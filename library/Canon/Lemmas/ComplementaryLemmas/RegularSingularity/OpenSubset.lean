import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Localization.InvSubmonoid

/-!
# Open subsets of affine curves

A nonempty principal open subset of a smooth affine curve, given by a map of algebras that is a
localisation, is again a smooth affine curve.
-/

namespace ComplementaryLemmas.RegularSingularity

variable {k B R : Type*} [CommRing k] [CommRing B] [Algebra k B] [CommRing R] [Algebra k R]
  (φ : B →ₐ[k] R) {g : B}

/-- If `B` is a Dedekind domain and `g` is not zero, then `B[1/g]` is a Dedekind domain. -/
theorem isDedekindDomain_away [IsDedekindDomain B] (hg : g ∈ nonZeroDivisors B)
    (h : @IsLocalization.Away B _ g R _ φ.toRingHom.toAlgebra) : IsDedekindDomain R := by
  let _ := φ.toRingHom.toAlgebra
  have := IsLocalization.isDomain_of_le_nonZeroDivisors (M := Submonoid.powers g) R
    (Submonoid.powers_le.2 hg)
  exact IsLocalization.isDedekindDomain B (Submonoid.powers_le.2 hg) R

/-- If `B` is an algebra of finite type, then so is `B[1/g]`. -/
theorem finiteType_away [Algebra.FiniteType k B]
    (h : @IsLocalization.Away B _ g R _ φ.toRingHom.toAlgebra) : Algebra.FiniteType k R := by
  let _ := φ.toRingHom.toAlgebra
  have : IsScalarTower k B R := .of_algebraMap_eq fun c => (φ.commutes c).symm
  exact .trans ‹_› (IsLocalization.finiteType_of_monoid_fg (Submonoid.powers g) R)

end ComplementaryLemmas.RegularSingularity
