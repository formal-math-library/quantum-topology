/-
Lines in the braid group representations of the unit object and of graded lines.
-/
import Canon.Lemmas.BraidRep.Anyon

/-!
# Irreducible lines in the spaces of the unit object and of graded lines

The braid groups act by scalars on the spaces `Hom(Y, X^{⊗n})` of an object `X` whose braiding
with itself is a scalar, so the irreducible subrepresentations of these spaces are lines.  For
the unit object and for the graded lines such lines exist for every number of strands.

* `BraidRep.exists_isIrreducible_homRep_tensorUnit`: when the unit object is simple, the space
  `Hom(𝟙, 𝟙^{⊗n})` has an irreducible subrepresentation, a line.
* `GradedLines.Lines.exists_isIrreducible_homRep`: for a graded line `X`, the space
  `Hom(X^{⊗n}, X^{⊗n})` has an irreducible subrepresentation, a line.
-/

namespace BraidRep

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C]

/-- When the unit object is simple, the space `Hom(𝟙, 𝟙^{⊗n})` has an irreducible
subrepresentation for every number `n` of strands, a line. -/
theorem exists_isIrreducible_homRep_tensorUnit [Simple (𝟙_ C)] (n : ℕ) :
    ∃ W : Subrepresentation (homRep ℂ (𝟙_ C) (𝟙_ C) n),
      W.toRepresentation.IsIrreducible ∧ Module.finrank ℂ W.toSubmodule = 1 := by
  have he : ∀ m : ℕ, Nonempty (𝟙_ C ≅ tensorPow (𝟙_ C) m) := fun m => by
    induction m with
    | zero => exact ⟨Iso.refl _⟩
    | succ m ih => exact ⟨(λ_ (𝟙_ C)).symm ≪≫ whiskerLeftIso (𝟙_ C) ih.some⟩
  obtain ⟨e⟩ := he n
  have hρ : ∀ b, ∃ c : ℂ, homRep ℂ (𝟙_ C) (𝟙_ C) n b = c • LinearMap.id := fun b =>
    (exists_homRep_eq_smul_of_braiding_eq_smul (q := 1) one_ne_zero
      (by rw [one_smul, braiding_tensorUnit_self]) _ _ b).elim fun k hk => ⟨_, hk⟩
  have hf : e.hom ≠ 0 := fun h0 =>
    id_nonzero (𝟙_ C) (by rw [← e.hom_inv_id, h0, Limits.zero_comp])
  exact ⟨JonesRep.lineSubrepresentation hρ e.hom,
    JonesRep.isIrreducible_lineSubrepresentation hρ hf, finrank_span_singleton hf⟩

end BraidRep

namespace GradedLines

open CategoryTheory MonoidalCategory BraidRep

universe w

variable {A : Type w} [AddCommMonoid A] {χ : A →+ A →+ Additive ℂˣ}

/-- On a graded line `X` there are irreducible subrepresentations for every number `n` of
strands, and they are lines: one lies in `Hom(X^{⊗n}, X^{⊗n})`. -/
theorem Lines.exists_isIrreducible_homRep (X : Lines χ) (n : ℕ) :
    ∃ Y : Lines χ, Simple Y ∧ ∃ W : Subrepresentation (homRep ℂ Y X n),
      W.toRepresentation.IsIrreducible ∧ Module.finrank ℂ W.toSubmodule = 1 := by
  have hρ : ∀ b, ∃ c : ℂ, homRep ℂ (tensorPow X n) X n b = c • LinearMap.id := fun b =>
    (exists_homRep_eq_smul_of_braiding_eq_smul (Units.ne_zero _) (Lines.braiding_self_hom X)
      _ _ b).elim fun k hk => ⟨_, hk⟩
  obtain ⟨f, hf⟩ := Lines.exists_hom_ne_zero (X := tensorPow X n) (Y := tensorPow X n) rfl
  exact ⟨tensorPow X n, inferInstance, JonesRep.lineSubrepresentation hρ f,
    JonesRep.isIrreducible_lineSubrepresentation hρ hf, finrank_span_singleton hf⟩

end GradedLines
