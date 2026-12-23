import Canon.Other.Proofs.Lemmas.Category.Split.Semisimple

/-!
# Splitting families

A family of objects with scalar endomorphisms, no maps between distinct members and such that every
object is a finite direct sum of members is a splitting family of the older part of the library.
-/

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace Export

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  {ι : Type w} {S : ι → C}

/-- Scalar endomorphisms, orthogonality and finite direct sum decompositions give a splitting
family. -/
theorem isSplittingFamily_of_isBilimit (hne : ∀ i, 𝟙 (S i) ≠ 0)
    (hend : ∀ i (f : S i ⟶ S i), ∃ c : k, f = c • 𝟙 (S i))
    (horth : ∀ i j, i ≠ j → ∀ f : S i ⟶ S j, f = 0)
    (hsum : ∀ X : C, ∃ (n : ℕ) (idx : Fin n → ι) (b : Bicone fun a => S (idx a)),
      Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt)) :
    Canon.IsSplittingFamily k S where
  eq_zero := horth
  exists_smul := hend
  id_ne_zero := hne
  id_mem_span X := by
    obtain ⟨n, idx, b, ⟨hb⟩, ⟨e⟩⟩ := hsum X
    have h : 𝟙 X = ∑ a, (e.hom ≫ b.π a) ≫ b.ι a ≫ e.inv := by
      have := congrArg (fun x => e.hom ≫ x ≫ e.inv) (IsBilimit.total hb)
      simpa [Preadditive.comp_sum, Preadditive.sum_comp] using this.symm
    rw [h]
    exact Submodule.sum_mem _ fun a _ => Submodule.subset_span ⟨idx a, _, _, rfl⟩

/-- The identity of a simple object is not zero, and bijectivity of the scalar map gives scalar
endomorphisms. -/
theorem exists_smul_of_bijective {X : C} (h : Function.Bijective (algebraMap k (End X)))
    (f : X ⟶ X) : ∃ c : k, f = c • 𝟙 X := by
  obtain ⟨c, hc⟩ := h.2 f
  exact ⟨c, by rw [← hc, Algebra.algebraMap_eq_smul_one]; rfl⟩

end Export
