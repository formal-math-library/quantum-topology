import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.DerivedGeometry.PerfectArtinStack
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.SchemeHalf
import Canon.Lemmas.DerivedGeometry.QuasiCompactScheme.Proofs.SeparatedDiagonal
import Canon.Lemmas.DerivedGeometry.SmoothPoints.AffineOpens

/-!
# Quasi-compact derived schemes with affine diagonal are perfect Artin stacks

The points of a finite affine open cover of a quasi-compact derived scheme with affine diagonal
form a smooth atlas, and its quasi-coherent sheaves are compactly generated with the compact
objects the dualisable ones.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.2, 4.1; Ben-Zvi,
Francis and Nadler, *Integral transforms and Drinfeld centers*, Proposition 3.19.

## Main results

* `DerivedGeometry.Prestack.isArtinStack_of_isQuasiCompactScheme`
* `DerivedGeometry.Prestack.isPerfectArtinStack_of_isQuasiCompactScheme`
* `DerivedGeometry.Prestack.IsSchemeAlmostFiniteType.isArtinStack`,
  `DerivedGeometry.Prestack.IsSchemeAlmostFiniteType.isPerfectArtinStack`: the separated case.
-/

universe u

open CategoryTheory Simplicial SSet

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {Z : Prestack k}

attribute [local instance] DivisionRing.toRatAlgebra

/-- **A quasi-compact derived scheme with affine diagonal is an Artin stack.** -/
theorem isArtinStack_of_isQuasiCompactScheme (hZ : IsQuasiCompactScheme Z)
    (hdiag : HasAffineDiagonal Z.proj) : IsArtinStack Z :=
  ⟨hZ.1, hdiag, exists_isSmoothAtlas_of_cover (isEquivalence_toAnimated k) hdiag hZ.2⟩

/-- **A quasi-compact derived scheme with affine diagonal is a perfect Artin stack.** -/
theorem isPerfectArtinStack_of_isQuasiCompactScheme (hZ : IsQuasiCompactScheme Z)
    (hdiag : HasAffineDiagonal Z.proj) : IsPerfectArtinStack Z :=
  have h := PerfectStacks.isPerfectStack_of_hasFiniteAffineOpenCover Z hdiag hZ.2
  ⟨isArtinStack_of_isQuasiCompactScheme hZ hdiag, h.2.1, h.2.2.1⟩

/-- A scheme almost of finite type is an Artin stack: it is separated, so its diagonal is affine. -/
theorem IsSchemeAlmostFiniteType.isArtinStack (hZ : IsSchemeAlmostFiniteType Z) : IsArtinStack Z :=
  isArtinStack_of_isQuasiCompactScheme hZ.1 hZ.hasAffineDiagonal

/-- A scheme almost of finite type is a perfect Artin stack. -/
theorem IsSchemeAlmostFiniteType.isPerfectArtinStack (hZ : IsSchemeAlmostFiniteType Z) :
    IsPerfectArtinStack Z :=
  isPerfectArtinStack_of_isQuasiCompactScheme hZ.1 hZ.hasAffineDiagonal

end DerivedGeometry.Prestack

end
