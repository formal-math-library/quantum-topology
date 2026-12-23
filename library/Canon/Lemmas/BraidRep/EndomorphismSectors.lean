/-
Braiding universality may be read on the endomorphisms of the tensor powers.
-/
import Canon.BraidRep.UniversalAnyons
import Canon.Lemmas.BraidRep.Anyon
import Canon.Lemmas.TensorCat.SemisimpleDirectSum

/-!
# Braiding universality on the algebras of endomorphisms

Rowell and Wang let the braid group `B_n` act on `End(X^{⊗n})`.  In a semisimple category this
representation has the same irreducible subrepresentations as the spaces `Hom(Y, X^{⊗n})` for simple
objects `Y`, so that the two descriptions of braiding universal anyons agree.

## Main results

* `BraidRep.exists_equiv_end_iff`: the irreducible subrepresentations.
* `BraidRep.isBraidingUniversal_iff_forall_end`: the two descriptions.
-/

open CategoryTheory TensorCat

universe v u

namespace BraidRep

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [IsLocallyFinite ℂ C] [IsSemisimple C] (X : C)

/-- **The irreducible sectors.**  An irreducible representation of the braid group occurs in
`End(X^{⊗n})` exactly when it occurs in `Hom(Y, X^{⊗n})` for some simple object `Y`. -/
theorem exists_equiv_end_iff (n : ℕ) {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (Braid.BraidGroup n) V} (hρ : ρ.IsIrreducible) :
    (∃ W : Subrepresentation (homRep ℂ (tensorPow X n) X n),
        Nonempty (ρ.Equiv W.toRepresentation)) ↔
      ∃ (Y : C) (W : Subrepresentation (homRep ℂ Y X n)), Simple Y ∧
        Nonempty (ρ.Equiv W.toRepresentation) := by
  have : Limits.HasKernels C := by
    obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := ℂ) (C := C)
    infer_instance
  obtain ⟨m, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple ℂ (tensorPow X n)
  have h : ∑ j, (e.hom ≫ b.π j) ≫ b.ι j ≫ e.inv = 𝟙 (tensorPow X n) := by
    simpa [Preadditive.comp_sum, Preadditive.sum_comp] using
      congrArg (e.hom ≫ · ≫ e.inv) (Limits.IsBilimit.total hb)
  constructor
  · rintro ⟨W, ⟨φ⟩⟩
    obtain ⟨j, W', ⟨ψ⟩⟩ := exists_equiv_subrepresentation_homRep_of_sum_comp_eq_id _ _ h W
      (JonesRep.isIrreducible_of_equiv φ hρ)
    exact ⟨S j, W', hS j, ⟨φ.trans ψ⟩⟩
  · rintro ⟨Y, W, hY, ⟨φ⟩⟩
    obtain ⟨W', ⟨ψ⟩⟩ := exists_equiv_subrepresentation_end_of_sum_comp_eq_id hS _ _ h hY W
      (JonesRep.isIrreducible_of_equiv φ hρ)
    exact ⟨W', ⟨φ.trans ψ⟩⟩

/-- **Braiding universal anyons** (Definition 5.3 of Rowell and Wang).  In a semisimple category an
object `X` is braiding universal exactly when, for some `n₀`, the images of the braid groups on the
irreducible subrepresentations `W` of `End(X^{⊗n})` are dense in the sense of
`JonesRep.ClosureContainsSU` for all `n ≥ n₀`, and one such `W` is not a line.  The last clause
excludes abelian anyons. -/
theorem isBraidingUniversal_iff_forall_end : IsBraidingUniversal X ↔ ∃ n₀ : ℕ,
    (∀ n ≥ n₀, ∀ W : Subrepresentation (homRep ℂ (tensorPow X n) X n),
      W.toRepresentation.IsIrreducible → JonesRep.ClosureContainsSU W.toRepresentation) ∧
    ∃ n ≥ n₀, ∃ W : Subrepresentation (homRep ℂ (tensorPow X n) X n),
      W.toRepresentation.IsIrreducible ∧ 1 < Module.finrank ℂ W.toSubmodule := by
  refine exists_congr fun n₀ => and_congr (forall₂_congr fun n _ => ⟨fun h W hW => ?_,
    fun h Y hY W hW => ?_⟩) (exists_congr fun n => and_congr_right fun _ => ⟨?_, ?_⟩)
  · obtain ⟨Y, W', hY, ⟨φ⟩⟩ := (exists_equiv_end_iff X n hW).1 ⟨W, ⟨.refl _⟩⟩
    exact .of_equiv φ.symm (h Y hY W' (JonesRep.isIrreducible_of_equiv φ hW))
  · obtain ⟨W', ⟨φ⟩⟩ := (exists_equiv_end_iff X n hW).2 ⟨Y, W, hY, ⟨.refl _⟩⟩
    exact .of_equiv φ.symm (h W' (JonesRep.isIrreducible_of_equiv φ hW))
  · rintro ⟨Y, hY, W, hW, h⟩
    obtain ⟨W', ⟨φ⟩⟩ := (exists_equiv_end_iff X n hW).2 ⟨Y, W, hY, ⟨.refl _⟩⟩
    exact ⟨W', JonesRep.isIrreducible_of_equiv φ hW, JonesRep.finrank_eq_of_equiv φ ▸ h⟩
  · rintro ⟨W, hW, h⟩
    obtain ⟨Y, W', hY, ⟨φ⟩⟩ := (exists_equiv_end_iff X n hW).1 ⟨W, ⟨.refl _⟩⟩
    exact ⟨Y, hY, W', JonesRep.isIrreducible_of_equiv φ hW, JonesRep.finrank_eq_of_equiv φ ▸ h⟩

end BraidRep
