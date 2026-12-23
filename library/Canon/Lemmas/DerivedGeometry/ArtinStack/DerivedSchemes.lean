import Canon.DerivedGeometry.QuasiCompactScheme
import Canon.Lemmas.DerivedGeometry.ArtinStack.AffineOverOpens
import Canon.Lemmas.DerivedGeometry.ArtinStack.OpenPoints
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.SchemePointsSheaf
import Canon.Lemmas.FurtherNotions.DerivedSchemes.DoubledPrestack

/-!
# Derived schemes are Artin stacks

A derived stack covered by a small family of affine Zariski opens is an Artin stack, whatever its
diagonal: the base changes of the diagonal to affines are covered by affine loci of functions, and
the opens are smooth over the stack.  So affine schemes with a closed part doubled are Artin stacks,
though their diagonal need not be affine.

## Main results

* `DerivedGeometry.Prestack.isArtinOfLevel_two_of_affineOpens`,
  `DerivedGeometry.Prestack.isHigherArtinStack_of_affineOpens`: derived schemes.
* `DerivedGeometry.Prestack.IsQuasiCompactScheme.isHigherArtinStack`: quasi-compact ones.
* `DerivedGeometry.Prestack.isHigherArtinStack_doubledPrestack`: doubled closed parts.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}

/-- Derived schemes have level `2`, whatever their diagonal. -/
theorem isArtinOfLevel_two_of_affineOpens (hY : IsDerivedStack Y.obj) {ι : Type (u + 1)}
    [Small.{u} ι] {P : ι → Set (Y.points _⦋0⦌)}
    (hP : ∀ i, IsZariskiOpen (animatedAlgebras.piZero k) Y.proj (P i))
    (haff : ∀ i, IsAffineSubprestack (P i))
    (hcov : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) Y.proj x) → ∃ i, x ∈ P i) :
    IsArtinOfLevel 2 Y.obj := by
  have hT := SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k
  have hd : HasBasicDescent (animatedAlgebras.piZero k) Y.proj := fun s n f hf =>
    restricts_unitArrows_of_isDerivedStack hT hY s n f hf
  cases isEmpty_or_nonempty ι
  · -- without opens all rings of points are zero
    refine IsArtinOfLevel.mono (m := 0) hY.1 (exists_isStronglyInitial_of_subsingleton
      (hasLocalisations_piZero hT) Y.property hd
      ⟨_, animatedAlgebras.isStronglyInitial_ofAlgebra⟩ fun y => ?_) (Nat.zero_le 2)
    by_contra h
    have := not_subsingleton_iff_nontrivial.1 h
    obtain ⟨x, -, hx, -⟩ := exists_edge_field_point y (Classical.arbitrary _)
    exact isEmptyElim (hcov x hx).choose
  · choose v hv using haff
    exact ⟨isArtinOfLevel_one_diagonalFibre hd hP (fun i => ⟨v i, hv i⟩) hcov, ι, ‹_›,
      fun i => (v i).1, fun i => IsAffineOpenPoint.isSmoothOfLevel ⟨P i, hP i, (v i).2, hv i⟩ 1,
      isJointlySurjective_of_opens hv hcov⟩

/-- **Derived schemes are Artin stacks**, whatever their diagonal. -/
theorem isHigherArtinStack_of_affineOpens (hY : IsDerivedStack Y.obj) {ι : Type (u + 1)}
    [Small.{u} ι] {P : ι → Set (Y.points _⦋0⦌)}
    (hP : ∀ i, IsZariskiOpen (animatedAlgebras.piZero k) Y.proj (P i))
    (haff : ∀ i, IsAffineSubprestack (P i))
    (hcov : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) Y.proj x) → ∃ i, x ∈ P i) :
    IsHigherArtinStack Y :=
  ⟨hY, 2, isArtinOfLevel_two_of_affineOpens hY hP haff hcov⟩

/-- **Quasi-compact derived schemes are Artin stacks.** -/
theorem IsQuasiCompactScheme.isHigherArtinStack (h : Y.IsQuasiCompactScheme) :
    IsHigherArtinStack Y := by
  obtain ⟨hY, n, P, hP, hcov⟩ := h
  exact isHigherArtinStack_of_affineOpens hY (P := fun i : ULift.{u + 1} (Fin n) => P i.down)
    (fun i => (hP i.down).1) (fun i => (hP i.down).2) fun x hx => ⟨⟨_⟩, (hcov x hx).choose_spec⟩

/-- **Affine schemes with a closed part doubled are Artin stacks.** -/
theorem isHigherArtinStack_doubledPrestack
    (U : (AlgebraicGeometry.Spec (CommRingCat.of k)).Opens) :
    IsHigherArtinStack (FurtherNotions.doubledPrestack U) :=
  IsQuasiCompactScheme.isHigherArtinStack ⟨isDerivedStack_nerveElements_schemePoints _
    (areNaturallyEquivalent_refl _), FurtherNotions.hasFiniteAffineOpenCover_doubledPrestack U⟩

end DerivedGeometry.Prestack

end
