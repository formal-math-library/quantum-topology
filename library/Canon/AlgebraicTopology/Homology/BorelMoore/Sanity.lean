import Canon.AlgebraicTopology.Homology.BorelMoore
import Canon.AlgebraicTopology.RelativeHomology
import Canon.Lemmas.SingularHomology.CokernelIso
import Canon.Lemmas.SingularHomology.EuclideanLocal
import Canon.Lemmas.SingularHomology.LocalPair

/-!
# Tests for relative singular homology `H_n(X, A; R)`

The module `TopCat.relativeHomology R X A n` vanishes for `A = X`, is the singular homology of
`X` for `A = ∅` (so it is `R` in degree `0` and zero in the other degrees for a point), does not
change under a homeomorphism of pairs, and agrees with the relative homology
`AlgebraicTopology.relativeHomology` of a pair of subsets of a space.  For the pair
`(ℝⁿ, ℝⁿ − 0)` it is `R` in degree `n` and zero in every other degree; in particular
`H_1(ℝ, ℝ − 0; ℤ)` is not the homology `H_1(ℝ; ℤ)` of the space alone.
-/

namespace BorelMooreSanity

open CategoryTheory Limits AlgebraicTopology

universe u

section General

variable (R : Type u) [CommRing R]

/-- `H_n(X, X; R) = 0`: all chains of `X` are chains of the subspace. -/
theorem relativeHomology_univ (X : TopCat.{u}) (n : ℕ) :
    IsZero (X.relativeHomology R Set.univ n) := by
  have : IsIso (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ :
      C(↥(Set.univ : Set X), X))) :=
    inferInstanceAs (IsIso (TopCat.isoOfHomeo (X := TopCat.of ↥(Set.univ : Set X)) (Y := X)
      (Homeomorph.Set.univ X)).hom)
  exact isZero_homology_cokernel_map_of_isIso _ _ n

/-- `H_n(X, ∅; R)` is the singular homology `H_n(X; R)`. -/
theorem relativeHomology_empty (X : TopCat.{u}) (n : ℕ) :
    Nonempty (X.relativeHomology R ∅ n ≅
      ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj X) :=
  have : IsEmpty (TopCat.of ↥(∅ : Set X)) := ⟨fun x => x.2⟩
  ⟨homologyCokernelIsoOfIsEmpty _ _ n⟩

/-- For a path-connected space, `H_0(X, ∅; R) ≅ R`. -/
theorem relativeHomology_empty_zero (X : Type u) [TopologicalSpace X] [PathConnectedSpace X] :
    Nonempty ((TopCat.of X).relativeHomology R ∅ 0 ≃ₗ[R] R) :=
  have : IsEmpty (TopCat.of ↥(∅ : Set (TopCat.of X))) := ⟨fun x => x.2⟩
  ⟨homologyCokernelZeroLinearEquivOfIsEmpty (ModuleCat.of R R) _⟩

/-- For a contractible space, `H_n(X, ∅; R) = 0` in every degree `n ≠ 0`. -/
theorem relativeHomology_empty_pos (X : Type u) [TopologicalSpace X] [ContractibleSpace X]
    {n : ℕ} (hn : n ≠ 0) : IsZero ((TopCat.of X).relativeHomology R ∅ n) := by
  obtain ⟨e⟩ := relativeHomology_empty R (TopCat.of X) n
  exact (isZero_singularHomologyFunctor_of_contractibleSpace _ hn X).of_iso e

/-- The point: `H_0(pt, ∅; ℤ) ≅ ℤ` and `H_1(pt, ∅; ℤ) = 0`. -/
theorem relativeHomology_point :
    Nonempty ((TopCat.of PUnit.{1}).relativeHomology ℤ ∅ 0 ≃ₗ[ℤ] ℤ) ∧
      IsZero ((TopCat.of PUnit.{1}).relativeHomology ℤ ∅ 1) :=
  ⟨relativeHomology_empty_zero ℤ PUnit, relativeHomology_empty_pos ℤ PUnit one_ne_zero⟩

/-- A homeomorphism `e : X ≃ₜ Y` carries the pair `(X, A)` to the pair `(Y, e(A))`, and the two
pairs have isomorphic relative homology. -/
theorem relativeHomology_homeomorph {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (A : Set X) (n : ℕ) :
    Nonempty ((TopCat.of X).relativeHomology R A n ≅
      (TopCat.of Y).relativeHomology R (e '' A) n) :=
  ⟨homologyCokernelIsoOfIso (Iso.refl (ModuleCat.of R R)) _ _
    (TopCat.isoOfHomeo (X := TopCat.of ↥A) (Y := TopCat.of ↥(e '' A)) (e.image A))
    (TopCat.isoOfHomeo (X := TopCat.of X) (Y := TopCat.of Y) e) rfl n⟩

/-- `TopCat.relativeHomology R X A n` is the relative homology `H_n(X, A; R)` of the pair of
subsets `A ⊆ X` of `X` formed by `AlgebraicTopology.relativeHomology`, which takes the
coefficient module `R` lifted along `ULift`. -/
theorem relativeHomology_iso_pair (X : Type u) [TopologicalSpace X] (A : Set X) (n : ℕ) :
    Nonempty ((TopCat.of X).relativeHomology R A n ≅
      AlgebraicTopology.relativeHomology R Set.univ A (Set.subset_univ A) n) :=
  ⟨homologyCokernelIsoOfIso (ULift.moduleEquiv (R := R) (M := R)).symm.toModuleIso
    (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(↥A, X)))
    (TopCat.ofHom (restrictPair (ContinuousMap.id X) fun _ hx => Set.subset_univ A hx))
    (Iso.refl _) (TopCat.isoOfHomeo (X := TopCat.of X) (Y := TopCat.of ↥(Set.univ : Set X))
      (Homeomorph.Set.univ X).symm) rfl n⟩

end General

section Euclidean

variable (R : Type) [CommRing R]

/-- `H_n(ℝⁿ, ℝⁿ − 0; R) ≅ R`. -/
theorem relativeHomology_pi_compl_zero (n : ℕ) :
    Nonempty (R ≃ₗ[R]
      (TopCat.of (Fin n → ℝ)).relativeHomology R ({0}ᶜ : Set (Fin n → ℝ)) n) := by
  obtain ⟨e⟩ := relativeHomology_iso_pair R (Fin n → ℝ) {0}ᶜ n
  obtain ⟨c⟩ := relativeHomology.nonempty_linearEquiv_pi_compl_zero R n
  exact ⟨c.trans e.symm.toLinearEquiv⟩

/-- Over a nontrivial ring, `H_k(ℝⁿ, ℝⁿ − 0; R) = 0` exactly in the degrees `k ≠ n`. -/
theorem relativeHomology_pi_compl_zero_isZero_iff [Nontrivial R] (n k : ℕ) :
    IsZero ((TopCat.of (Fin n → ℝ)).relativeHomology R ({0}ᶜ : Set (Fin n → ℝ)) k) ↔
      k ≠ n := by
  obtain ⟨e⟩ := relativeHomology_iso_pair R (Fin n → ℝ) {0}ᶜ k
  constructor
  · rintro hz rfl
    exact relativeHomology.not_isZero_pi_compl_zero R k (hz.of_iso e.symm)
  · exact fun hk => (relativeHomology.isZero_pi_compl_zero R hk).of_iso e

/-- Relative homology is not the homology of the space alone: `H_1(ℝ, ℝ − 0; ℤ)` is not
isomorphic to `H_1(ℝ; ℤ)`, which is zero. -/
theorem relativeHomology_line_not_iso_absolute :
    ¬ Nonempty ((TopCat.of (Fin 1 → ℝ)).relativeHomology ℤ ({0}ᶜ : Set (Fin 1 → ℝ)) 1 ≅
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of (Fin 1 → ℝ))) := by
  rintro ⟨e⟩
  exact (relativeHomology_pi_compl_zero_isZero_iff ℤ 1 1).1
    ((isZero_singularHomologyFunctor_of_contractibleSpace _ one_ne_zero (Fin 1 → ℝ)).of_iso e)
    rfl

/-- Relative homology is not the homology of the subspace either: `H_0(ℝ, ℝ − 0; ℤ) = 0`,
while `ℝ − 0` is not empty. -/
theorem relativeHomology_line_zero :
    IsZero ((TopCat.of (Fin 1 → ℝ)).relativeHomology ℤ ({0}ᶜ : Set (Fin 1 → ℝ)) 0) :=
  (relativeHomology_pi_compl_zero_isZero_iff ℤ 1 0).2 zero_ne_one

end Euclidean

end BorelMooreSanity
