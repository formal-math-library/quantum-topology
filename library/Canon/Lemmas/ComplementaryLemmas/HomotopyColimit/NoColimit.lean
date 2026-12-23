import Canon.CategoryTheory.Triangulated.HomotopyColimit
import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# Sequences with a homotopy colimit and no colimit

In a triangulated category a sequence whose coproduct exists always has a homotopy colimit. It has
a colimit only in special cases: a colimit is a direct summand of the homotopy colimit, on which
the connecting map of the telescope vanishes.
-/

open CategoryTheory Limits Pretriangulated

namespace ComplementaryLemmas.Telescope

section Telescope

variable {C : Type*} [Category* C] [Preadditive C] {X : ℕ → C} (f : ∀ n, X n ⟶ X (n + 1))
  [HasCoproduct X]

/-- The telescope map composed with a map out of the sum, on one summand. -/
lemma ι_sequenceOneSubShift_desc {Y : C} (g : ∀ n, X n ⟶ Y) (n : ℕ) :
    Sigma.ι X n ≫ sequenceOneSubShift f ≫ Sigma.desc g = g n - f n ≫ g (n + 1) := by
  rw [← Category.assoc, ι_sequenceOneSubShift, Preadditive.sub_comp, Category.assoc,
    Sigma.ι_desc, Sigma.ι_desc]

/-- The telescope map followed by a map out of the sum vanishes exactly if the components of the
latter are compatible with the sequence. -/
lemma sequenceOneSubShift_desc_eq_zero_iff {Y : C} (g : ∀ n, X n ⟶ Y) :
    sequenceOneSubShift f ≫ Sigma.desc g = 0 ↔ ∀ n, f n ≫ g (n + 1) = g n := by
  refine ⟨fun h n ↦ ?_, fun h ↦ Sigma.hom_ext _ _ fun n ↦ ?_⟩
  · have h0 := ι_sequenceOneSubShift_desc f g n
    rw [h, comp_zero] at h0
    exact (sub_eq_zero.1 h0.symm).symm
  · rw [ι_sequenceOneSubShift_desc, h, sub_self, comp_zero]

end Telescope

/-- The cocone on a sequence given by a compatible family of maps. -/
def sequenceCocone {C : Type*} [Category* C] {X : ℕ → C} {f : ∀ n, X n ⟶ X (n + 1)} {Y : C}
    (g : ∀ n, X n ⟶ Y) (hg : ∀ n, f n ≫ g (n + 1) = g n) : Cocone (Functor.ofSequence f) where
  pt := Y
  ι := NatTrans.ofSequence (G := (Functor.const ℕ).obj Y) g fun n ↦
    ((congrArg (· ≫ g (n + 1)) (Functor.ofSequence_map_homOfLE_succ f n)).trans (hg n)).trans
      (Category.comp_id _).symm

/-- The maps of a cocone on a sequence. -/
def sequenceι {C : Type*} [Category* C] {X : ℕ → C} {f : ∀ n, X n ⟶ X (n + 1)}
    (c : Cocone (Functor.ofSequence f)) (n : ℕ) : X n ⟶ c.pt :=
  c.ι.app n

/-- The maps of a cocone on a sequence are compatible. -/
lemma sequence_w {C : Type*} [Category* C] {X : ℕ → C} {f : ∀ n, X n ⟶ X (n + 1)}
    (c : Cocone (Functor.ofSequence f)) (n : ℕ) :
    f n ≫ sequenceι c (n + 1) = sequenceι c n := by
  have := c.w (homOfLE (Nat.le_add_right n 1))
  rwa [Functor.ofSequence_map_homOfLE_succ] at this

/-- Let `Z` be a weak colimit of a sequence whose only idempotent endomorphisms are `0` and `1`,
with a nonzero map to `Z`. If some nonzero map out of `Z` vanishes on the sequence, the sequence
has no colimit. -/
theorem not_hasColimit_of_isWeakSequentialColimit {C : Type*} [Category* C] [HasZeroMorphisms C]
    {X : ℕ → C} {f : ∀ n, X n ⟶ X (n + 1)} {Z W : C} {φ : ∀ n, X n ⟶ Z}
    (hw : IsWeakSequentialColimit f φ) (hZ : ∀ e : Z ⟶ Z, e ≫ e = e → e = 0 ∨ e = 𝟙 Z)
    (hφ : ∃ n, φ n ≠ 0) (δ : Z ⟶ W) (hδ : δ ≠ 0) (h0 : ∀ n, φ n ≫ δ = 0) :
    ¬ HasColimit (Functor.ofSequence f) := by
  intro hL
  let L := colimit (Functor.ofSequence f)
  let ι (n : ℕ) : X n ⟶ L := colimit.ι (Functor.ofSequence f) n
  have hι (n : ℕ) : f n ≫ ι (n + 1) = ι n := sequence_w (colimit.cocone _) n
  have hext {Y : C} {a b : L ⟶ Y} (h : ∀ n, ι n ≫ a = ι n ≫ b) : a = b := colimit.hom_ext h
  obtain ⟨u, hu⟩ : ∃ u : L ⟶ Z, ∀ n, ι n ≫ u = φ n :=
    ⟨colimit.desc _ (sequenceCocone φ hw.w), fun n ↦ colimit.ι_desc _ n⟩
  obtain ⟨h, hφh⟩ := hw.exists_desc L ι hι
  have huh : u ≫ h = 𝟙 L := hext fun n ↦ by rw [← Category.assoc, hu, hφh, Category.comp_id]
  have huδ : u ≫ δ = 0 := hext fun n ↦ by rw [← Category.assoc, hu, h0, comp_zero]
  obtain he | he := hZ (h ≫ u) (by rw [Category.assoc, ← Category.assoc u, huh, Category.id_comp])
  · obtain ⟨n, hn⟩ := hφ
    refine hn ?_
    rw [← hu, ← hφh, Category.assoc, he, comp_zero]
  · refine hδ ?_
    rw [← Category.id_comp δ, ← he, Category.assoc, huδ, comp_zero]

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, Functor.Additive (shiftFunctor C n)] [Pretriangulated C]
  {X : ℕ → C} (f : ∀ n, X n ⟶ X (n + 1)) [HasCoproduct X]

/-- A homotopy colimit is a weak colimit. -/
theorem isWeakSequentialColimit_of_isHomotopyColimit {Z : C} {φ : ∀ n, X n ⟶ Z}
    (h : IsHomotopyColimit f φ) : IsWeakSequentialColimit f φ where
  w := by
    obtain ⟨δ, hT⟩ := h
    exact (sequenceOneSubShift_desc_eq_zero_iff f φ).1 (comp_distTriang_mor_zero₁₂ _ hT)
  exists_desc Y g hg := by
    obtain ⟨δ, hT⟩ := h
    obtain ⟨k, hk⟩ : ∃ k : Z ⟶ Y, Sigma.desc g = Sigma.desc φ ≫ k :=
      Triangle.yoneda_exact₂ _ hT (Sigma.desc g) ((sequenceOneSubShift_desc_eq_zero_iff f g).2 hg)
    refine ⟨k, fun n ↦ ?_⟩
    rw [← Sigma.ι_desc (f := X) g n, hk, Sigma.ι_desc_assoc]

/-- Let `Z` be a homotopy colimit of a sequence whose only idempotent endomorphisms are `0` and
`1`, with a nonzero map to `Z`. If the connecting map of the telescope is not zero, the sequence
has no colimit. -/
theorem not_hasColimit_of_isHomotopyColimit {Z : C} (φ : ∀ n, X n ⟶ Z) (δ : Z ⟶ (∐ X)⟦(1 : ℤ)⟧)
    (hT : Triangle.mk (sequenceOneSubShift f) (Sigma.desc φ) δ ∈ distTriang C)
    (hZ : ∀ e : Z ⟶ Z, e ≫ e = e → e = 0 ∨ e = 𝟙 Z) (hφ : ∃ n, φ n ≠ 0) (hδ : δ ≠ 0) :
    ¬ HasColimit (Functor.ofSequence f) := by
  refine not_hasColimit_of_isWeakSequentialColimit
    (isWeakSequentialColimit_of_isHomotopyColimit f ⟨δ, hT⟩) hZ hφ δ hδ fun n ↦ ?_
  rw [← Sigma.ι_desc (f := X) φ n, Category.assoc,
    show Sigma.desc φ ≫ δ = 0 from comp_distTriang_mor_zero₂₃ _ hT, comp_zero]

end ComplementaryLemmas.Telescope
