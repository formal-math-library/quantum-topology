/-
Scalars and negated degrees in the translation closure and the additive completion of a graded
bicategory.
-/
import Canon.Bicategory.GradedAdditive
import Canon.Bicategory.Translated
import Canon.Lemmas.Bicategory.LocalMatGraded
import Canon.Lemmas.Bicategory.LocalMatLinear
import Canon.Lemmas.Bicategory.NegGrading

/-!
# Scalars and negated degrees in graded bicategories

* `Translated.homLinear`: the categories of 1-morphisms of the translation closure of a
  bicategory with `k`-linear categories of 1-morphisms are `k`-linear.
* `LocalMat.smul_mem`: the homogeneous parts of the additive completion of a graded bicategory
  are closed under the scalars when those of the bicategory are.
* `Grading.IsAdditive.neg`, `Grading.IsAdditiveWithTranslation.neg`: negating the degrees of
  a graded additive bicategory, with translation, leaves it so.
-/

namespace CategoryTheory.Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]

/-- The categories of 1-morphisms of the translation closure are linear over `k` when those of
`B` are. -/
instance Translated.homLinear (k : Type*) [Semiring k] [∀ a b : B, Linear k (a ⟶ b)]
    (a b : Translated B) : Linear k (a ⟶ b) where
  homModule f g := inferInstanceAs (Module k (f.1 ⟶ g.1))
  smul_comp f g h r η θ := Linear.smul_comp f.1 g.1 h.1 r η θ
  comp_smul f g h η r θ := Linear.comp_smul f.1 g.1 h.1 η r θ

/-- The homogeneous parts of the additive completion of a graded bicategory are closed under
the scalars when those of the bicategory are. -/
theorem LocalMat.smul_mem {k : Type*} [CommRing k] [∀ a b : B, Linear k (a ⟶ b)] [G : Grading B]
    (hdeg : ∀ {a b : B} {f g : a ⟶ b} {n : ℤ} (r : k) {x : f ⟶ g},
      x ∈ G.deg f g n → r • x ∈ G.deg f g n)
    {a b : LocalMatObj B} {F F' : a ⟶ b} {n : ℤ} (r : k) {x : F ⟶ F'}
    (hx : x ∈ (LocalMat.grading (B := B)).deg F F' n) :
    letI := LocalMat.homLinear (k := k) (B := B)
    r • x ∈ (LocalMat.grading (B := B)).deg F F' n :=
  fun i j => hdeg r (hx i j)

/-- Negating the degrees of a graded additive bicategory leaves it graded additive. -/
theorem Grading.IsAdditive.neg {G : Grading B} (h : G.IsAdditive) : G.neg.IsAdditive where
  hasZeroObject := h.hasZeroObject
  exists_bicone f g := by
    obtain ⟨c, hc, ⟨s₁, h₁⟩, ⟨s₂, h₂⟩, ⟨s₃, h₃⟩, ⟨s₄, h₄⟩⟩ := h.exists_bicone f g
    exact ⟨c, hc, ⟨-s₁, Grading.mem_of_eq (neg_neg s₁).symm h₁⟩,
      ⟨-s₂, Grading.mem_of_eq (neg_neg s₂).symm h₂⟩,
      ⟨-s₃, Grading.mem_of_eq (neg_neg s₃).symm h₃⟩,
      ⟨-s₄, Grading.mem_of_eq (neg_neg s₄).symm h₄⟩⟩

/-- Negating the degrees of a graded additive bicategory with translation leaves it graded
additive with translation: the translate by `m` is the former translate by `-m`. -/
theorem Grading.IsAdditiveWithTranslation.neg {G : Grading B}
    (h : G.IsAdditiveWithTranslation) : G.neg.IsAdditiveWithTranslation where
  toIsAdditive := h.toIsAdditive.neg
  exists_translation f m := h.exists_translation f (-m)

end CategoryTheory.Bicategory
