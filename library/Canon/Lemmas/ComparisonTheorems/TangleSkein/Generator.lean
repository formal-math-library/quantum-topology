/-
The generators of the braid group on the powers of an object.
-/
import Canon.Lemmas.BraidRep.Basic

/-!
# The braid generators are braidings beside other factors

## Main results

* `ComparisonTheorems.TangleSkein.exists_gen_eq`: a braid generator on the powers of an object is the
  braiding of two factors, with other factors on both sides.
-/

open CategoryTheory MonoidalCategory BraidRep

universe v' u

namespace ComparisonTheorems.TangleSkein

variable {C : Type u} [Category.{v'} C] [MonoidalCategory C] [BraidedCategory C]

/-- The braid generators are the braiding of two factors, beside others. -/
theorem exists_gen_eq (X : C) : ∀ (n : ℕ) (i : Fin n),
    ∃ (p q : C) (e : tensorPow X (n + 1) ≅ p ⊗ (X ⊗ X) ⊗ q),
      (gen X n i).hom = e.hom ≫ p ◁ (β_ X X).hom ▷ q ≫ e.inv ∧
        (gen X n i).inv = e.hom ≫ p ◁ (β_ X X).inv ▷ q ≫ e.inv
  | 0, i => i.elim0
  | n + 1, i => by
    induction i using Fin.cases with
    | zero =>
      refine ⟨𝟙_ C, tensorPow X n, (α_ X X (tensorPow X n)).symm ≪≫ (λ_ _).symm, ?_, ?_⟩
      · simp [gen_zero, braidFirst]
      · simp [gen_zero, braidFirst]
    | succ j =>
      obtain ⟨p, q, e, h, h'⟩ := exists_gen_eq X n j
      have key (f : X ⊗ X ⟶ X ⊗ X) : X ◁ (e.hom ≫ p ◁ f ▷ q ≫ e.inv) =
          (X ◁ e.hom ≫ (α_ X p _).inv) ≫ (X ⊗ p) ◁ f ▷ q ≫ (α_ X p _).hom ≫ X ◁ e.inv := by
        simp
      exact ⟨X ⊗ p, q, whiskerLeftIso X e ≪≫ (α_ X p ((X ⊗ X) ⊗ q)).symm,
        (congrArg (X ◁ ·) h).trans (key _), (congrArg (X ◁ ·) h').trans (key _)⟩

end ComparisonTheorems.TangleSkein
