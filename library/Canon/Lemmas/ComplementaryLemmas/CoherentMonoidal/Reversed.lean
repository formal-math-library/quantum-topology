import Canon.Lemmas.ComplementaryLemmas.CoherentMonoidal.Prisms

/-!
# The reversed product

Let `T` be a product on a quasicategory `X` with associator `A` and unitors `l`, `r` that satisfy
the pentagon and the triangle.  The product `x ⊗' y = y ⊗ x` with an inverse `I` of the associator
and the exchanged unitors satisfies the pentagon and the triangle as well.

## Main results

* `ComplementaryLemmas.CoherentMonoidal.reversed_pentagon`, `reversed_triangle`: the laws.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory
open InfinityCat

namespace ComplementaryLemmas.CoherentMonoidal

variable {X K : SSet.{u}}

variable (X) in
/-- Three factors in the opposite order. -/
abbrev reverseThree : X ⊗ (X ⊗ X) ⟶ X ⊗ (X ⊗ X) :=
  lift (snd X (X ⊗ X) ≫ snd X X) (lift (snd X (X ⊗ X) ≫ fst X X) (fst X (X ⊗ X)))

variable {T : X ⊗ X ⟶ X}

/-- The reversed product of two families. -/
theorem lift_reversed (a b : K ⟶ X) :
    lift a b ≫ lift (snd X X) (fst X X) ≫ T = lift b a ≫ T := by
  rw [← Category.assoc, comp_lift, lift_snd, lift_fst]

/-- The reversed associator at three families. -/
theorem lift_reverseThree (I : (X ⊗ (X ⊗ X)) ⊗ Δ[1] ⟶ X) (a b c : K ⟶ X) :
    (lift a (lift b c) ▷ Δ[1]) ≫ (reverseThree X ▷ Δ[1]) ≫ I =
      (lift c (lift b a) ▷ Δ[1]) ≫ I := by
  rw [← comp_whiskerRight_assoc]
  simp [comp_lift]

variable {e : X _⦋0⦌} {A I : (X ⊗ (X ⊗ X)) ⊗ Δ[1] ⟶ X} {l r : X ⊗ Δ[1] ⟶ X}
  {f g : X ⊗ (X ⊗ X) ⟶ X}

/-- An inverse of a transformation is an inverse at every family. -/
theorem isComposite_restrict_fst {J J' : (X ⊗ (X ⊗ X)) ⊗ Δ[1] ⟶ X}
    (h : IsCompositeTransformation J J' (fst _ Δ[1] ≫ f)) (s : K ⟶ X ⊗ (X ⊗ X)) :
    IsCompositeTransformation ((s ▷ Δ[1]) ≫ J) ((s ▷ Δ[1]) ≫ J') (fst K Δ[1] ≫ s ≫ f) := by
  simpa only [whiskerRight_fst_assoc] using isComposite_restrict s h

variable [Quasicategory X]

/-- **The pentagon** of the reversed product. -/
theorem reversed_pentagon (hI : IsCompositeTransformation A I (fst _ Δ[1] ≫ f))
    (hA : IsCompositeTransformation I A (fst _ Δ[1] ≫ g)) (a b c d : K ⟶ X)
    (h : ∃ u v : K ⊗ Δ[1] ⟶ X,
      IsCompositeTransformation (lift ((lift d (lift c b) ▷ Δ[1]) ≫ A) (fst K Δ[1] ≫ a) ≫ T)
        ((lift d (lift (lift c b ≫ T) a) ▷ Δ[1]) ≫ A) u ∧
      IsCompositeTransformation u
        (lift (fst K Δ[1] ≫ d) ((lift c (lift b a) ▷ Δ[1]) ≫ A) ≫ T) v ∧
      IsCompositeTransformation ((lift (lift d c ≫ T) (lift b a) ▷ Δ[1]) ≫ A)
        ((lift d (lift c (lift b a ≫ T)) ▷ Δ[1]) ≫ A) v) :
    ∃ u v : K ⊗ Δ[1] ⟶ X,
      IsCompositeTransformation
        (lift ((lift a (lift b c) ▷ Δ[1]) ≫ (reverseThree X ▷ Δ[1]) ≫ I) (fst K Δ[1] ≫ d) ≫
          lift (snd X X) (fst X X) ≫ T)
        ((lift a (lift (lift b c ≫ lift (snd X X) (fst X X) ≫ T) d) ▷ Δ[1]) ≫
          (reverseThree X ▷ Δ[1]) ≫ I) u ∧
      IsCompositeTransformation u
        (lift (fst K Δ[1] ≫ a) ((lift b (lift c d) ▷ Δ[1]) ≫ (reverseThree X ▷ Δ[1]) ≫ I) ≫
          lift (snd X X) (fst X X) ≫ T) v ∧
      IsCompositeTransformation
        ((lift (lift a b ≫ lift (snd X X) (fst X X) ≫ T) (lift c d) ▷ Δ[1]) ≫
          (reverseThree X ▷ Δ[1]) ≫ I)
        ((lift a (lift b (lift c d ≫ lift (snd X X) (fst X X) ≫ T)) ▷ Δ[1]) ≫
          (reverseThree X ▷ Δ[1]) ≫ I) v := by
  obtain ⟨u, v, hu, hv, hq⟩ := h
  have constant (x : K ⟶ X) : IsCompositeTransformation (fst K Δ[1] ≫ x) (fst K Δ[1] ≫ x)
      (fst K Δ[1] ≫ x) := isComposite_fst_left (by simp)
  have h₁ := isComposite_comp T (isComposite_lift
    (isComposite_restrict_fst hA (lift d (lift c b))) (constant a))
  have h₃ := isComposite_comp T (isComposite_lift (constant d)
    (isComposite_restrict_fst hA (lift c (lift b a))))
  rw [← comp_lift, Category.assoc] at h₁ h₃
  simp only [lift_reversed, lift_reverseThree]
  exact exists_inverse_pentagon hu hv hq h₁ (isComposite_restrict_fst hA _) h₃
    (isComposite_restrict_fst hI _) (isComposite_restrict_fst hI _)

/-- **The triangle** of the reversed product. -/
theorem reversed_triangle (hA : IsCompositeTransformation I A (fst _ Δ[1] ≫ g)) (a b : K ⟶ X)
    (h : IsCompositeTransformation ((lift b (lift (SSet.const e) a) ▷ Δ[1]) ≫ A)
      (lift (fst K Δ[1] ≫ b) ((a ▷ Δ[1]) ≫ l) ≫ T)
      (lift ((b ▷ Δ[1]) ≫ r) (fst K Δ[1] ≫ a) ≫ T)) :
    IsCompositeTransformation
      ((lift a (lift (SSet.const e) b) ▷ Δ[1]) ≫ (reverseThree X ▷ Δ[1]) ≫ I)
      (lift (fst K Δ[1] ≫ a) ((b ▷ Δ[1]) ≫ r) ≫ lift (snd X X) (fst X X) ≫ T)
      (lift ((a ▷ Δ[1]) ≫ l) (fst K Δ[1] ≫ b) ≫ lift (snd X X) (fst X X) ≫ T) := by
  simp only [lift_reversed, lift_reverseThree]
  exact isComposite_move_left (isComposite_restrict_fst hA _) h

end ComplementaryLemmas.CoherentMonoidal
