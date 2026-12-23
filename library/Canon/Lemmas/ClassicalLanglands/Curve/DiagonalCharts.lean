import Canon.Lemmas.ClassicalLanglands.Curve.DiagonalSlice
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# A covering family of local equations of the diagonal

The square of a separated smooth integral curve is covered by opens with functions that are units
off the diagonal, differ by units on overlaps and restrict on each slice `X × a` to a uniformiser
at `a`: the complement of the diagonal with `1`, and neighbourhoods of the diagonal with the
differences of the inverse images of coordinates.

## Main definitions

* `AlgebraicGeometry.diagonalComplement`: the complement of the diagonal.

## Main results

* `AlgebraicGeometry.exists_diagonal_equations`: the family.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- The diagonal of a separated scheme is closed. -/
theorem isClosed_range_lift_id [IsSeparated X.hom] :
    IsClosed (Set.range (lift (𝟙 X) (𝟙 X)).left) := by
  have : IsSeparated (fst X X).left :=
    MorphismProperty.of_isPullback (P := @IsSeparated)
      (IsPullback.of_hasPullback X.hom X.hom).flip inferInstance
  have : IsClosedImmersion ((lift (𝟙 X) (𝟙 X)).left ≫ (fst X X).left) := by
    rw [show (lift (𝟙 X) (𝟙 X)).left ≫ (fst X X).left = 𝟙 X.left from
      congrArg CommaMorphism.left (lift_fst (𝟙 X) (𝟙 X))]
    infer_instance
  have := IsClosedImmersion.of_comp (lift (𝟙 X) (𝟙 X)).left (fst X X).left
  exact (lift (𝟙 X) (𝟙 X)).left.isClosedEmbedding.isClosed_range

variable (X) in
/-- The complement of the diagonal. -/
def diagonalComplement [IsSeparated X.hom] : (X ⊗ X).left.Opens :=
  ⟨(Set.range (lift (𝟙 X) (𝟙 X)).left)ᶜ, isClosed_range_lift_id.isOpen_compl⟩

variable [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom] [IsIntegral (X ⊗ X).left]

/-- **Local equations of the diagonal** covering the square of the curve. -/
theorem exists_diagonal_equations :
    ∃ (W : Option X.left → (X ⊗ X).left.Opens) (t : ∀ c, Γ((X ⊗ X).left, W c)),
      (∀ y, ∃ c, y ∈ W c) ∧
      (∀ c y (hy : y ∈ W c), y ∈ diagonalComplement X →
        IsUnit ((X ⊗ X).left.presheaf.germ _ y hy (t c))) ∧
      (∀ c c' y (hy : y ∈ W c) (hy' : y ∈ W c'),
        Associated ((X ⊗ X).left.presheaf.germ _ y hy (t c))
          ((X ⊗ X).left.presheaf.germ _ y hy' (t c'))) ∧
      ∀ c (a : 𝟙_ _ ⟶ X) (w : (𝟙_ (Over (Spec (CommRingCat.of k)))).left)
        [IsDomain (X.left.presheaf.stalk (a.left w))]
        [IsDiscreteValuationRing (X.left.presheaf.stalk (a.left w))]
        (hy : (slice a).left (a.left w) ∈ W c) {ϖ : X.left.presheaf.stalk (a.left w)},
        Irreducible ϖ → Associated ((slice a).left.stalkMap (a.left w)
          ((X ⊗ X).left.presheaf.germ _ _ hy (t c))) ϖ := by
  choose U hU x W hW hdiag hoff hdiv using exists_diagonal_equation (X := X)
  let W' : Option X.left → (X ⊗ X).left.Opens := fun c => c.elim (diagonalComplement X) W
  let t : ∀ c, Γ((X ⊗ X).left, W' c) := fun
    | none => 1
    | some p => (X ⊗ X).left.presheaf.map (homOfLE (hW p)).op (twoPointDiff (x p))
  have hsome : ∀ p y (hy : y ∈ W p),
      (X ⊗ X).left.presheaf.germ _ y (show y ∈ W' (some p) from hy) (t (some p)) =
        (X ⊗ X).left.presheaf.germ _ y (hW p hy) (twoPointDiff (x p)) := fun p y hy =>
    TopCat.Presheaf.germ_res_apply _ _ _ _ _
  have hnone : ∀ y (hy : y ∈ diagonalComplement X),
      (X ⊗ X).left.presheaf.germ _ y (show y ∈ W' none from hy) (t none) = 1 := fun y hy =>
    map_one ((X ⊗ X).left.presheaf.germ _ y (show y ∈ W' none from hy)).hom
  have hunit : ∀ c y (hy : y ∈ W' c), y ∈ diagonalComplement X →
      IsUnit ((X ⊗ X).left.presheaf.germ _ y hy (t c)) := by
    rintro (_ | p) y hy hyc
    · rw [hnone y hy]
      exact isUnit_one
    · rw [hsome p y hy]
      exact hoff p y hy hyc
  refine ⟨W', t, fun y => ?_, hunit, ?_, ?_⟩
  · by_cases hy : y ∈ diagonalComplement X
    · exact ⟨none, hy⟩
    · obtain ⟨r, rfl⟩ : y ∈ Set.range (lift (𝟙 X) (𝟙 X)).left := not_not.1 hy
      exact ⟨some r, hdiag r r (hU r)⟩
  · intro c c' y hy hy'
    by_cases hyc : y ∈ diagonalComplement X
    · exact (associated_one_iff_isUnit.2 (hunit c y hy hyc)).trans
        (associated_one_iff_isUnit.2 (hunit c' y hy' hyc)).symm
    · rcases c with _ | p
      · exact absurd hy hyc
      rcases c' with _ | p'
      · exact absurd hy' hyc
      rw [hsome p y hy, hsome p' y hy']
      exact associated_of_dvd_dvd (hdiv p y hy (x p') (hW p' hy'))
        (hdiv p' y hy' (x p) (hW p hy))
  · intro c a w _ _ hy ϖ hϖ
    rcases c with _ | p
    · exact absurd (slice_apply a w ▸ Set.mem_range_self (a.left w))
        (show (slice a).left (a.left w) ∉ Set.range (lift (𝟙 X) (𝟙 X)).left from hy)
    rw [hsome p _ hy]
    exact associated_stalkMap_twoPointDiff a w (x p) (hW p hy)
      (fun g hyO => hdiv p _ hy g hyO) hϖ

end AlgebraicGeometry
