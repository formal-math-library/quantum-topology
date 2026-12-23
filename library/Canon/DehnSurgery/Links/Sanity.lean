/-
Tests for algebraically split links.
-/
import Canon.DehnSurgery.Links
import Canon.Manifold3.FiniteType.Sanity
import Canon.Knot.LinkingNumber.Sanity

/-!
# Tests for algebraically split links

Links with at most one component, links whose components bound discs off the other components,
the trivial links of `ℝ³`, the Borromean rings and boundary links are algebraically split; so
are sublinks of algebraically split links.  The great circle of the 3-sphere with the parallel of
its tube with `k` twists is algebraically split exactly for `k = 0`, in agreement with the
linking number of the 3-sphere, so the Hopf link is not algebraically split.
-/

namespace DehnSurgery.LinksSanity

open scoped Manifold ContDiff

open Metric Manifold3 Manifold3.FiniteTypeSanity

universe u

/-! ### Algebraically split links -/

section AlgebraicallySplit

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}

/-- In an integral homology sphere the property is the property of `Canon.Manifold3.FiniteType`,
which is defined there only. -/
theorem isAlgebraicallySplitLink_iff (hM : IsIntegralHomologySphere (𝓡 3) M)
    (L : Knot.Link (𝓡 3) M n) : IsAlgebraicallySplitLink L ↔ IsAlgebraicallySplit L :=
  ⟨fun h => ⟨hM, h⟩, fun h => h.2⟩

/-- A link is algebraically split exactly when, for any two different components, every
homomorphism from the fundamental group of the complement of the first one to a commutative
group kills the loop which runs once along the second one: no abelian invariant of the
complement of a component sees another component. -/
theorem isAlgebraicallySplitLink_iff_forall_monoidHom (L : Knot.Link (𝓡 3) M n) :
    IsAlgebraicallySplitLink L ↔ ∀ (i j : Fin n) (h : i ≠ j) (A : Type u) [CommGroup A]
      (φ : FundamentalGroup ↥(Set.range (L i))ᶜ (linkingBase L h) →* A),
      φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (componentLoop L h))) = 1 := by
  constructor
  · intro hL i j h A _ φ
    have h1 := congrArg (Abelianization.lift φ) (hL i j h)
    rw [map_one] at h1
    exact h1
  · intro hL i j h
    exact hL i j h _ Abelianization.of

/-- A link with at most one component has no pair of different components, so it is
algebraically split. -/
theorem isAlgebraicallySplitLink_of_le_one (L : Knot.Link (𝓡 3) M n) (hn : n ≤ 1) :
    IsAlgebraicallySplitLink L :=
  fun _ _ h => absurd (Fin.ext (by omega)) h

/-- A sublink of an algebraically split link is algebraically split. -/
theorem isAlgebraicallySplitLink_sublink {m : ℕ} (L : Knot.Link (𝓡 3) M n) (f : Fin m ↪ Fin n)
    (hL : IsAlgebraicallySplitLink L) : IsAlgebraicallySplitLink (L.sublink f) :=
  fun i j h => hL (f i) (f j) (f.injective.ne h)

/-- A link in which every component bounds a disc that misses the other components is
algebraically split.  The disc of the component `j` is a continuous map `F j` of the closed unit
disc of the plane which restricts to the component on the unit circle. -/
theorem isAlgebraicallySplitLink_of_discs (L : Knot.Link (𝓡 3) M n)
    (F : Fin n → closedBall (0 : ℂ) 1 → M) (hF : ∀ j, Continuous (F j))
    (hL : ∀ (j : Fin n) (t : ℝ) (ht : Complex.exp (t * Complex.I) ∈ closedBall (0 : ℂ) 1),
      F j ⟨Complex.exp (t * Complex.I), ht⟩ = L j t)
    (hi : ∀ i j : Fin n, i ≠ j → ∀ z, F j z ∉ Set.range (L i)) :
    IsAlgebraicallySplitLink L :=
  fun i j h => linkingHomology_eq_one_of_disc L h (F j) (hF j) (hL j) (hi i j h)

end AlgebraicallySplit

/-- Example. The trivial links of `ℝ³` are algebraically split. -/
theorem isAlgebraicallySplitLink_unlink (n : ℕ) : IsAlgebraicallySplitLink (Knot.unlink n) :=
  fun _ _ h => linkingHomology_unlink h

/-- Example. The round circle of `ℝ³`, a link with one component, is algebraically split. -/
theorem isAlgebraicallySplitLink_unlink_one : IsAlgebraicallySplitLink (Knot.unlink 1) :=
  isAlgebraicallySplitLink_unlink 1

/-- Example. The Borromean rings are algebraically split, though they are not a trivial link:
any two of the three curves have linking number zero. -/
theorem isAlgebraicallySplitLink_borromeanRings : IsAlgebraicallySplitLink Knot.borromeanRings :=
  isAlgebraicallySplit_borromeanRings.2

/-- Value. The great circle of the 3-sphere and the parallel of its tube with `k` twists, two
circles with linking number `k`, form an algebraically split link exactly when `k = 0`. -/
theorem isAlgebraicallySplitLink_twistedPair_iff (k : ℤ) :
    IsAlgebraicallySplitLink (twistedPair k) ↔ k = 0 :=
  (isAlgebraicallySplitLink_iff FiniteTypeSanity.isIntegralHomologySphere_sphere _).trans
    (isAlgebraicallySplit_twistedPair_iff k)

/-- Non-example. The Hopf link, the great circle with the parallel of its tube with one twist,
is not algebraically split. -/
theorem not_isAlgebraicallySplitLink_hopf : ¬ IsAlgebraicallySplitLink (twistedPair 1) :=
  fun h => not_isAlgebraicallySplit_hopf ⟨FiniteTypeSanity.isIntegralHomologySphere_sphere, h⟩

/-- Agreement with the linking number of the 3-sphere. On the great circle with the parallel of
its tube with `k` twists, the link is algebraically split exactly when the linking number of
the two components, given by the integral of Gauss, is zero. -/
theorem isAlgebraicallySplitLink_twistedPair_iff_sphereLinkingNumber (k : ℤ) :
    IsAlgebraicallySplitLink (twistedPair k) ↔ (twistedPair k).sphereLinkingNumber 0 1 = 0 :=
  (isAlgebraicallySplitLink_iff FiniteTypeSanity.isIntegralHomologySphere_sphere _).trans
    (isAlgebraicallySplit_twistedPair_iff_sphereLinkingNumber k)

/-- Agreement with the algebraically split links of the 3-sphere of `Canon.Knot.LinkingNumber`,
which are defined by the linking numbers of the 3-sphere, on the great circle with the parallel
of its tube with `k` twists. -/
theorem isAlgebraicallySplitLink_twistedPair_iff_isAlgebraicallySplit (k : ℤ) :
    IsAlgebraicallySplitLink (twistedPair k) ↔ (twistedPair k).IsAlgebraicallySplit := by
  rw [isAlgebraicallySplitLink_twistedPair_iff_sphereLinkingNumber]
  exact (Knot.LinkingNumberSanity.isAlgebraicallySplit_fin_two _).symm

/-! ### Boundary links -/

/-- Property. A boundary link, whose components bound pairwise disjoint Seifert surfaces, is
algebraically split: a component bounds a surface that misses every other component, so it is
null-homologous in the complement of each of them. -/
theorem isAlgebraicallySplitLink_of_isBoundaryLink {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {L : Knot.Link (𝓡 3) M n}
    (h : L.IsBoundaryLink) : IsAlgebraicallySplitLink L :=
  fun _ _ hij => linkingHomology_eq_one_of_isBoundaryLink h hij

/-- Example. The trefoil `T(2, 3)` of the 3-sphere, a link with one component, is algebraically
split. -/
theorem isAlgebraicallySplitLink_trefoil :
    IsAlgebraicallySplitLink (Knot.torusKnot 2 3 (by decide)) :=
  isAlgebraicallySplitLink_of_le_one _ le_rfl

end DehnSurgery.LinksSanity
