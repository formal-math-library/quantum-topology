import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT

/-!
# Images in triangulated categories

For a t-structure, a map from an object of the heart to an object in degrees at least zero factors
through its image: a quotient of the source, with cone of the second map in degrees at least one.
-/

open CategoryTheory Limits Pretriangulated Triangulated

namespace CategoryTheory.Triangulated.TStructure

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C] (t : TStructure C)

/-- The image `J` of a map `φ` from an object of the heart to an object in degrees at least zero,
and the kernel `K` of `φ`. -/
theorem exists_image {F G : C} [t.IsLE F 0] [t.IsGE F 0] [t.IsGE G 0] (φ : F ⟶ G) :
    ∃ (K J L : C) (i : K ⟶ F) (q : F ⟶ J) (δ : J ⟶ K⟦(1 : ℤ)⟧) (l : L ⟶ J) (v : J ⟶ G)
      (δ' : G ⟶ L⟦(1 : ℤ)⟧), Triangle.mk i q δ ∈ distTriang C ∧ Triangle.mk l v δ' ∈ distTriang C ∧
        q ≫ v = φ ∧ t.IsLE K 0 ∧ t.IsGE K 0 ∧ t.IsLE J 0 ∧ t.IsGE J 0 ∧ t.IsGE L 1 := by
  obtain ⟨K₁, u, h, hu⟩ := distinguished_cocone_triangle₁ φ
  have h₁ := t.isGE_shift G 0 (-1) 1
  have hK₁ : t.IsGE K₁ 0 := t.isGE₂ _ (inv_rot_of_distTriang _ hu) 0
    (t.isGE_of_ge (G⟦(-1 : ℤ)⟧) 0 1) ‹t.IsGE F 0›
  have hK := t.triangleLEGT_distinguished 0 K₁
  obtain ⟨J, q, δ, hq⟩ := distinguished_cocone_triangle ((t.truncLEι 0).app K₁ ≫ u)
  let o := someOctahedron rfl hK hu hq
  have hL : t.IsGE ((t.truncGT 0).obj K₁) 1 :=
    (inferInstance : t.IsGE ((t.truncGT 0).obj K₁) (0 + 1))
  have h₂ := t.isLE_shift ((t.truncLE 0).obj K₁) 0 1 (-1)
  exact ⟨_, J, _, _, q, δ, o.m₁, o.m₃, _, hq, o.mem, o.comm₃, inferInstance,
    (inferInstance : t.IsGE ((t.truncLT 1).obj K₁) 0),
    t.isLE₂ _ (rot_of_distTriang _ hq) 0 ‹t.IsLE F 0›
      (t.isLE_of_le (((t.truncLE 0).obj K₁)⟦(1 : ℤ)⟧) (-1) 0),
    t.isGE₂ _ o.mem 0 (t.isGE_of_ge ((t.truncGT 0).obj K₁) 0 1) ‹t.IsGE G 0›, hL⟩

end CategoryTheory.Triangulated.TStructure
