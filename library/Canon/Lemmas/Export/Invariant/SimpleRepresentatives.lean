/-
Representatives of the simple objects of a semisimple category.
-/
import Canon.TensorCat.Basic
import Canon.Lemmas.TensorCat.SemisimpleSpherical

/-!
# Representatives of the simple objects

In a semisimple abelian category an object with scalar endomorphisms is simple, so a family with
one such object for each isomorphism class of simple objects splits the category.

## Main results

* `Export.simple_of_isSimpleObject`: an object with scalar endomorphisms is simple.
* `Export.isSplittingFamily_of_representatives`: the family splits the category.
-/

open CategoryTheory Limits

universe w v u

namespace Export

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [TensorCat.IsSemisimple C]

/-- In a semisimple category an object with scalar endomorphisms is simple. -/
theorem simple_of_isSimpleObject {X : C} (h : CategoryTheory.IsSimpleObject k X) : Simple X := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := TensorCat.IsSemisimple.isSemisimpleObject X
  obtain ⟨i⟩ : Nonempty (Fin n) := by
    by_contra hn
    have : IsEmpty (Fin n) := not_nonempty_iff.1 hn
    apply h.id_ne_zero
    have hz : 𝟙 b.pt = 0 := (IsBilimit.total hb).symm.trans (Finset.sum_of_isEmpty _)
    rw [← e.hom_inv_id, ← Category.id_comp e.inv, hz, zero_comp, comp_zero]
  have hr : (b.ι i ≫ e.inv) ≫ e.hom ≫ b.π i = 𝟙 (S i) := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc, bicone_ι_π_self]
  obtain ⟨c, hc⟩ := h.exists_smul_id_eq ((e.hom ≫ b.π i) ≫ b.ι i ≫ e.inv)
  have := hS i
  have hne : 𝟙 (S i) ≠ 0 := id_nonzero (S i)
  have hidem : c • (b.ι i ≫ e.inv) = b.ι i ≫ e.inv := by
    rw [← Category.comp_id (b.ι i ≫ e.inv), ← Linear.comp_smul, hc]
    simp only [← Category.assoc]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, bicone_ι_π_self_assoc, Category.comp_id]
  have hc1 : c = 1 := by
    by_contra hc1
    have h0 : (c - 1) • (b.ι i ≫ e.inv) = 0 := by rw [sub_smul, one_smul, hidem, sub_self]
    rcases smul_eq_zero.1 h0 with h1 | h1
    · exact hc1 (sub_eq_zero.1 h1)
    · rw [h1, zero_comp] at hr
      exact hne hr.symm
  rw [hc1, one_smul] at hc
  exact Simple.of_iso (Iso.mk (e.hom ≫ b.π i) (b.ι i ≫ e.inv) hc.symm hr)

/-- One object with scalar endomorphisms for each isomorphism class of simple objects gives a
splitting family. -/
theorem isSplittingFamily_of_representatives [HasKernels C] {ι : Type*} {J : ι → C}
    (hsimple : ∀ a, CategoryTheory.IsSimpleObject k (J a))
    (hrep : ∀ X : C, Simple X → ∃! a, Nonempty (X ≅ J a)) :
    CategoryTheory.IsSplittingFamily k J := by
  have hs := fun a => simple_of_isSimpleObject (hsimple a)
  refine isSplittingFamily_iff.2 ⟨hsimple, fun a b hab g => ?_, fun X => ?_⟩
  · have := hs a
    have := hs b
    by_contra hg
    have := isIso_of_hom_simple hg
    exact hab ((hrep (J a) (hs a)).unique ⟨Iso.refl _⟩ ⟨asIso g⟩)
  · obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := TensorCat.IsSemisimple.isSemisimpleObject X
    choose idx hidx using fun i => (hrep (S i) (hS i)).exists
    refine ⟨n, fun i => ⟨idx i, e.hom ≫ b.π i ≫ (hidx i).some.hom,
      (hidx i).some.inv ≫ b.ι i ≫ e.inv⟩, ?_⟩
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Preadditive.comp_sum]
    simp only [← Category.assoc, ← Preadditive.sum_comp]
    rw [IsBilimit.total hb]
    simp

end Export
