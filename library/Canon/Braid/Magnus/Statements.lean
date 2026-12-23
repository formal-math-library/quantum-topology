import Canon.Algebra.AugmentationIdeal
import Canon.Braid.DiagramClass
import Canon.Braid.Magnus
import Canon.Braid.UniversalVassiliev
import Canon.ChordDiagram.OfSingularBraid

/-!
# Universality of the Magnus expansion as a Vassiliev invariant of pure braids

The statement of the theorem of Chmutov, Duzhin and Mostovoy on the Magnus expansion of pure
braids: it is a universal Vassiliev invariant, it is injective, and it is not multiplicative.
-/

namespace Braid

open ChordDiagram

/-- The Magnus expansion `M` of pure braids on `m ≥ 1` strands, with coefficients in a
commutative ring `R` of characteristic zero, such as the integers or the rationals, is a
universal Vassiliev invariant. Write `I` for the augmentation ideal of the group algebra of
the pure braid group over `R`, and `M x` for the linear extension of `M` to the group algebra.
A singular braid with trivial permutation is read in the group algebra as the element `x` that
its desingularization determines.

* The singular pure braids with `n` double points span `I ^ n`.
* `M` is a universal Vassiliev invariant of pure braids: if the singular pure braid `s` has `n`
  double points, then `M x` is the chord diagram of `s` plus terms of degree greater than `n`.
* `M` maps `I ^ n` into the series without terms of degree less than `n`.
* Taking the term of degree `n` of `M x` induces a linear isomorphism from `I ^ n / I ^ (n + 1)`
  onto the diagrams with `n` chords, whose inverse is the canonical map from the diagrams with
  `n` chords to `I ^ n / I ^ (n + 1)`.
* Every Vassiliev invariant `v` of pure braids of order at most `n`, with values in a module
  over `R`, is `w ∘ M` for a linear map `w` on series of chord diagrams that vanishes on the
  series without terms of degree at most `n`.
* `M` is injective, and two distinct pure braids are told apart by a Vassiliev invariant with
  values in `R`.
* For `m ≥ 3` there are pure braids `β`, `γ` with `M (β * γ) ≠ M β * M γ`.

Catalogue: qt-thm-magnus-expansion-as-a-universal-vassiliev-invariant-of-pure
First proved or stated (we believe): Mostovoy, Willerton (2002), Free groups and finite-type invariants of pure braids; Papadima (2002), The universal finite-type invariant for braids, with integer coefficients. -/
theorem magnus_universal_vassiliev (R : Type*) [CommRing R] [CharZero R] (m : ℕ) (hm : 1 ≤ m) :
    (∀ n : ℕ,
      Submodule.span R {x : MonoidAlgebra R ↥(PureBraidGroup m) |
          ∃ s : SingularBraidMonoid m, SingularBraidMonoid.toPerm m s = 1 ∧
            s.doublePoints = n ∧
            MonoidAlgebra.mapDomain Subtype.val x = SingularBraidMonoid.desingularize R m s} =
        (MonoidAlgebra.augmentationIdealB R ↥(PureBraidGroup m) ^ n).restrictScalars R) ∧
    IsUniversalVassiliev (magnus R m) ∧
    (∀ n : ℕ, ∀ x ∈ MonoidAlgebra.augmentationIdealB R ↥(PureBraidGroup m) ^ n, ∀ d < n,
      GradedCompletion.component (HorizontalAlgebra.gradedPart R m) d
        (Finsupp.linearCombination R (magnus R m) x.coeff) = 0) ∧
    (∀ n : ℕ,
      ∃ e : (↥((MonoidAlgebra.augmentationIdealB R ↥(PureBraidGroup m) ^ n).restrictScalars R) ⧸
            ((MonoidAlgebra.augmentationIdealB R ↥(PureBraidGroup m) ^ (n + 1)).restrictScalars
              R).submoduleOf
              ((MonoidAlgebra.augmentationIdealB R ↥(PureBraidGroup m) ^ n).restrictScalars R))
          ≃ₗ[R] ↥(HorizontalAlgebra.gradedPart R m n),
        (∀ x : ↥((MonoidAlgebra.augmentationIdealB R ↥(PureBraidGroup m) ^ n).restrictScalars R),
          (e (Submodule.Quotient.mk x) : HorizontalAlgebra R m) =
            GradedCompletion.component (HorizontalAlgebra.gradedPart R m) n
              (Finsupp.linearCombination R (magnus R m) x.val.coeff)) ∧
        ∀ D : ↥(HorizontalAlgebra.gradedPart R m n), e.symm D = diagramClass R m n D) ∧
    (∀ (n : ℕ) (V : Type*) [AddCommGroup V] [Module R V] (v : BraidGroup m → V),
      IsVassilievOn 1 n v →
      ∃ w : ↥(GradedCompletion (HorizontalAlgebra.gradedPart R m)) →ₗ[R] V,
        (∀ y : ↥(GradedCompletion (HorizontalAlgebra.gradedPart R m)),
          (∀ d ≤ n, GradedCompletion.component (HorizontalAlgebra.gradedPart R m) d y = 0) →
          w y = 0) ∧
        ∀ β : ↥(PureBraidGroup m), v β = w (magnus R m β)) ∧
    Function.Injective (magnus R m) ∧
    (∀ β γ : ↥(PureBraidGroup m), β ≠ γ →
      ∃ (n : ℕ) (v : BraidGroup m → R), IsVassilievOn 1 n v ∧ v β ≠ v γ) ∧
    (3 ≤ m → ∃ β γ : ↥(PureBraidGroup m), magnus R m (β * γ) ≠ magnus R m β * magnus R m γ) :=
  sorry

end Braid
