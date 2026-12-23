/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.VertexAverage

/-!
# Morphisms beside the simple objects of one degree extend naturally

Morphisms `S i ⊗ A ⟶ S i ⊗ B` at a representative family of one degree are the values of a family
natural in all objects.

## Main results

* `FieldTheoryResults.SurgeryHQFT.exists_natural_family`: the extension.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat CategoryTheory.Semisimple
open DefectTQFT

universe w w' v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {γ : Grading G C} {a : G} {n : ℕ} {s : Fin n → C}

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Every object has maps to and from the members of a representative family of one degree that
resolve all maps to and from them. -/
theorem exists_component_resolution (hs : γ.IsRepresentativeSimples k a s) (U : C) :
    ∃ (κ : Type) (_ : Fintype κ) (i : κ → Fin n) (p : ∀ t, U ⟶ s (i t)) (q : ∀ t, s (i t) ⟶ U),
      (∀ j (h : U ⟶ s j), ∑ t, p t ≫ q t ≫ h = h) ∧
        ∀ j (g : s j ⟶ U), ∑ t, g ≫ p t ≫ q t = g := by
  classical
  obtain ⟨m, d, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition U
  let Dc : ∀ l : {l : Fin m // d l = a}, Decomposition s (Y l) := fun l =>
    (hs.nonempty_decomposition (show γ.component a (Y l.1) by
      have h := hY l.1
      rwa [l.2] at h)).some
  have tot : ∑ l, (e.hom ≫ b.π l) ≫ b.ι l ≫ e.inv = 𝟙 U := by
    calc ∑ l, (e.hom ≫ b.π l) ≫ b.ι l ≫ e.inv = e.hom ≫ (∑ l, b.π l ≫ b.ι l) ≫ e.inv := by
          simp [Preadditive.sum_comp, Preadditive.comp_sum]
      _ = 𝟙 U := by rw [IsBilimit.total hb]; simp
  refine ⟨Σ l : {l : Fin m // d l = a}, Fin (Dc l).n, inferInstance,
    fun t => (Dc t.1).idx t.2, fun t => (e.hom ≫ b.π t.1.1) ≫ (Dc t.1).π t.2,
    fun t => (Dc t.1).ι t.2 ≫ b.ι t.1.1 ≫ e.inv, ?_, ?_⟩
  · intro j h
    have hl : ∀ l, d l ≠ a → (b.ι l ≫ e.inv) ≫ h = 0 := fun l hl =>
      γ.eq_zero_of_ne hl (hY l) (hs.mem j) _
    conv_rhs => rw [← Category.id_comp h, ← tot, Preadditive.sum_comp]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun l => d l = a))
      (fun l _ hl' => by rw [Category.assoc, hl l (by simpa using hl'), comp_zero]),
      Fintype.sum_sigma, Finset.sum_subtype (Finset.univ.filter fun l => d l = a)
        (p := fun l => d l = a) (fun l => by simp)]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Category.assoc, ← Preadditive.comp_sum]
    refine congrArg (e.hom ≫ b.π l.1 ≫ ·) ?_
    conv_rhs => rw [← Category.id_comp (b.ι l.1 ≫ e.inv ≫ h), ← (Dc l).total]
    simp only [Preadditive.sum_comp, Category.assoc]
  · intro j g
    have hl : ∀ l, d l ≠ a → g ≫ e.hom ≫ b.π l = 0 := fun l hl =>
      γ.eq_zero_of_ne (Ne.symm hl) (hs.mem j) (hY l) _
    conv_rhs => rw [← Category.comp_id g, ← tot, Preadditive.comp_sum]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun l => d l = a))
      (fun l _ hl' => by rw [← Category.assoc, hl l (by simpa using hl'), zero_comp]),
      Fintype.sum_sigma, Finset.sum_subtype (Finset.univ.filter fun l => d l = a)
        (p := fun l => d l = a) (fun l => by simp)]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Category.assoc, ← Preadditive.comp_sum]
    refine congrArg (g ≫ e.hom ≫ b.π l.1 ≫ ·) ?_
    conv_rhs => rw [← Category.id_comp (b.ι l.1 ≫ e.inv), ← (Dc l).total]
    simp only [Preadditive.sum_comp, Category.assoc]

/-- **Morphisms at a representative family of one degree extend to a natural family.** -/
theorem exists_natural_family (hs : γ.IsRepresentativeSimples k a s) {A B : C}
    (f : ∀ i, s i ⊗ A ⟶ s i ⊗ B) :
    ∃ M : ∀ U : C, U ⊗ A ⟶ U ⊗ B,
      (∀ {U U' : C} (g : U ⟶ U'), g ▷ A ≫ M U' = M U ≫ g ▷ B) ∧ ∀ i, M (s i) = f i := by
  classical
  choose κ hκ i p q hout hin using exists_component_resolution (γ := γ) hs
  have hnat : ∀ (j j' : Fin n) (g : s j ⟶ s j'), g ▷ A ≫ f j' = f j ≫ g ▷ B := by
    intro j j' g
    by_cases h : j = j'
    · subst h
      obtain ⟨c, rfl⟩ := Grading.GCentre.exists_eq_smul hs j g
      simp
    · simp [hs.eq_zero j j' h g]
  let M : ∀ U : C, U ⊗ A ⟶ U ⊗ B := fun U => ∑ t, p U t ▷ A ≫ f (i U t) ≫ q U t ▷ B
  -- the family against a map from a member
  have key : ∀ {U : C} j (g : s j ⟶ U), g ▷ A ≫ M U = f j ≫ g ▷ B := fun {U} j g => by
    calc g ▷ A ≫ M U = ∑ t, f j ≫ (g ≫ p U t ≫ q U t) ▷ B := by
          simp only [M, Preadditive.comp_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [← comp_whiskerRight_assoc, ← Category.assoc, hnat, Category.assoc,
            ← comp_whiskerRight, Category.assoc]
      _ = f j ≫ g ▷ B := by rw [← Preadditive.comp_sum, ← sum_whiskerRight, hin U j g]
  refine ⟨M, fun {U U'} g => ?_, fun j => by simpa using key j (𝟙 (s j))⟩
  calc g ▷ A ≫ M U'
      = ∑ t', ∑ t, (p U t ≫ q U t ≫ g ≫ p U' t') ▷ A ≫ f (i U' t') ≫ q U' t' ▷ B := by
        simp only [M, Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun t' _ => ?_
        rw [← comp_whiskerRight_assoc]
        conv_lhs => rw [← hout U _ (g ≫ p U' t'), sum_whiskerRight, Preadditive.sum_comp]
    _ = ∑ t, p U t ▷ A ≫ ∑ t', (q U t ≫ g) ▷ A ≫ p U' t' ▷ A ≫ f (i U' t') ≫ q U' t' ▷ B := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun t' _ => ?_
        simp only [comp_whiskerRight, Category.assoc]
    _ = ∑ t, p U t ▷ A ≫ f (i U t) ≫ (q U t ≫ g) ▷ B := by
        refine Finset.sum_congr rfl fun t _ => congrArg (p U t ▷ A ≫ ·) ?_
        exact Eq.trans (by simp only [M, Preadditive.comp_sum]) (key (i U t) (q U t ≫ g))
    _ = M U ≫ g ▷ B := by
        simp only [M, Preadditive.sum_comp, comp_whiskerRight, Category.assoc]

end FieldTheoryResults.SurgeryHQFT

end
