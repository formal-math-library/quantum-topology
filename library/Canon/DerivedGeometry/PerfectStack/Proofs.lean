import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.DerivedGeometry.PerfectStack.Statements
import Canon.Lemmas.DerivedGeometry.AffineDescent.EffectiveDescent
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.OpenLocus.Proofs.FiniteType
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.AmpleDiagonal
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.AmpleSheafCoordinates
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.QuotientDiagonal
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.QuotientHalf
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.SchemeHalf

/-!
# Schemes and quotient stacks are perfect: proof

Quasi-compact schemes with affine diagonal are perfect by induction over an affine cover.  For a
quotient `X/G` with an ample linearisation, `X` has affine diagonal, the trivial torsor is affine
over `pt/G` because its loops are `G` and affines descend étale locally, so `X/G` has affine
diagonal too, and the line bundle and the representations of `G` give dualisable generators.

See more: Ben-Zvi–Francis–Nadler, Proposition 3.19 and Corollary 3.22.

## Main results

* `DerivedGeometry.Prestack.schemes_and_quotient_stacks_are_perfect_proved`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

namespace DerivedGeometry.Prestack

attribute [local instance] DivisionRing.toRatAlgebra

/-- Quasi-compact derived schemes with affine diagonal, and quotient stacks with an ample
linearisation, are perfect.

Route: Proposition 3.19 and Corollary 3.22 of Ben-Zvi–Francis–Nadler, with departures.
* 3.19, by induction over an affine cover, as in the source:
  `PerfectStacks.isPerfectStack_of_hasFiniteAffineOpenCover`.  The kernels of restriction to
  overlaps have compact generators (`PerfectStacks.exists_kernel_generators`), and a compact object
  plus its shift extends from an open (`CategoryTheory.Triangulated.exists_compact_lift`).  Compact
  modules over an affine are retracts of finite ones (Lemma 3.5,
  `isRetractOfFinite_of_factorsFiniteSums`).  Compactness and dualisability are checked on the
  members of the cover (`CategoryTheory.Triangulated.factorsFiniteSums_of_family`,
  `CategoryTheory.Triangulated.exists_exactPairing_of_family`), in place of Lemma 3.17 and of
  Neeman's finite colimits of generators.
* An ample bundle gives affine diagonal, left tacit there:
  `PerfectStacks.isDiagonalAffine_of_ample`.
* Chevalley's embedding of `G` in `GL_n` serves only to show that the loops of `pt/G` at the trivial
  torsor are `G`, from an affine chart of the cosets (`isInitialOver_torsorArrows_of_finiteType`).
  With effective étale descent of affines (`AffineDescent.exists_isStronglyInitial_of_etale`) this
  makes `pt ⟶ pt/G` affine (`isAffineMorphism_forget_trivialTorsor_of_finiteType`) and gives `X/G`
  affine diagonal (`IsQuotientStack.hasAffineDiagonal`).
* Departure from 3.20–3.22: neither perfectness of `pt/GL_n` nor descent of perfectness along
  `X/G ⟶ pt/G` is used.  The duals of powers of the bundle pull back to generators of `X`
  (`PerfectStacks.exists_detecting_duals_of_lineBundle`, from
  `PerfectStacks.nonempty_ampleCoordinates_pullback`); twisted by finite-dimensional
  representations they generate `X/G`, whose unit is compact as `G` has finite cohomological
  dimension in characteristic zero (`IsQuotientStack.isPerfectStack_of_coordinates`). -/
theorem schemes_and_quotient_stacks_are_perfect_proved (k : Type u) [Field k] [CharZero k] :
    (∀ X : Prestack k, IsQuasiCompactScheme X → IsDiagonalAffine X → IsPerfectStack X) ∧
    ∀ (H : Type u) [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] (X Z : Prestack k),
      IsQuasiCompactScheme X → IsAmpleQuotientStack k H X Z → IsPerfectStack Z := by
  refine ⟨fun X hX hdiag =>
    PerfectStacks.isPerfectStack_of_hasFiniteAffineOpenCover X hdiag hX.2, ?_⟩
  intro H _ _ _ X Z hX ⟨_, q, hq, L, hL⟩
  have hT := isEquivalence_toAnimated k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have := quasicategory_dgAlgebra k
  have hdesc := fun {T L : SSet.{u + 1}} (p : T ⟶ L) r =>
    AffineDescent.exists_isStronglyInitial_of_etale hT p r
  have hXdiag := PerfectStacks.isDiagonalAffine_of_ample hT hX hL.2
  have hBG := isAffineMorphism_forget_trivialTorsor_of_finiteType (k := k) (H := H) hdesc
  exact hq.isPerfectStack_of_coordinates hm hBG (hq.hasAffineDiagonal hBG hdesc hXdiag) hXdiag
    hX.2 hT hL.1 fun φ LX _ hLX => PerfectStacks.nonempty_ampleCoordinates_pullback
      (isSymmetricMonoidal_qcohProj hm X) hT hXdiag φ LX hLX hm hX.2 q hL

end DerivedGeometry.Prestack
