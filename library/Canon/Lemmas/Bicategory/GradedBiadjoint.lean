/-
Biadjoint 1-morphisms up to grading shift: first properties.
-/
import Canon.Bicategory.GradedBiadjoint
import Canon.Lemmas.Bicategory.AdjunctionModels
import Canon.Lemmas.Bicategory.Graded
import Canon.Lemmas.Bicategory.Translation

/-!
# Biadjoint 1-morphisms up to grading shift: properties

* `Grading.leftZigzag_mem`: the zigzag composite of homogeneous 2-morphisms of degrees `s` and
  `t` has degree `s + t`.
* `Grading.add_eq_zero_of_adjunction`: the degrees of a homogeneous unit and counit of an
  adjunction add up to zero, unless the left adjoint is zero.
* `Grading.IsBiadjointUpToShift.symm`, `Grading.IsBiadjointUpToShift.id`,
  `Grading.IsBiadjointUpToShift.comp`.
* `Translated.isBiadjointUpToShift`: biadjointness up to grading shift passes to all shifts of
  the two 1-morphisms in the translation closure.
-/

namespace CategoryTheory.Bicategory

universe w v u

open Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]

namespace Grading

/-- The zigzag composite of homogeneous 2-morphisms `η : 𝟙 a ⟶ f ≫ g` of degree `s` and
`ε : g ≫ f ⟶ 𝟙 b` of degree `t` is homogeneous of degree `s + t`. -/
theorem leftZigzag_mem (G : Grading B) {a b : B} {f : a ⟶ b} {g : b ⟶ a} {η : 𝟙 a ⟶ f ≫ g}
    {ε : g ≫ f ⟶ 𝟙 b} {s t : ℤ} (hη : η ∈ G.deg (𝟙 a) (f ≫ g) s)
    (hε : ε ∈ G.deg (g ≫ f) (𝟙 b) t) :
    leftZigzag η ε ∈ G.deg (𝟙 a ≫ f) (f ≫ 𝟙 b) (s + t) := by
  have h1 : (α_ f g f).hom ≫ 𝟙 f ▷ (g ≫ f) ∈ G.deg ((f ≫ g) ≫ f) (f ≫ g ≫ f) (0 + 0) :=
    G.comp_mem (G.associator_hom_mem f g f) (G.whiskerRight_mem (g ≫ f) (G.id_mem f))
  exact mem_of_eq (by ring)
    (G.comp_mem (G.whiskerRight_mem f hη) (G.comp_mem h1 (G.whiskerLeft_mem f hε)))

/-- The degrees of a homogeneous unit and a homogeneous counit of an adjunction add up to
zero, unless the left adjoint is a zero 1-morphism. -/
theorem add_eq_zero_of_adjunction (G : Grading B) {a b : B} {f : a ⟶ b} {g : b ⟶ a}
    (adj : Adjunction f g) {s t : ℤ} (hs : adj.unit ∈ G.deg (𝟙 a) (f ≫ g) s)
    (ht : adj.counit ∈ G.deg (g ≫ f) (𝟙 b) t) (hf : 𝟙 f ≠ 0) : s + t = 0 := by
  by_contra hne
  have h1 := G.leftZigzag_mem hs ht
  rw [adj.left_triangle] at h1
  have h0 : (λ_ f).hom ≫ (ρ_ f).inv ∈ G.deg (𝟙 a ≫ f) (f ≫ 𝟙 b) 0 :=
    mem_of_eq (add_zero 0) (G.comp_mem (G.leftUnitor_hom_mem f)
      (@inv_mem _ _ _ G _ _ _ _ (ρ_ f) (G.rightUnitor_hom_mem f)))
  have h2 : (λ_ f).hom ≫ (ρ_ f).inv = 0 := eq_zero_of_mem_of_mem hne h1 h0
  apply hf
  have h3 : 𝟙 f = (λ_ f).inv ≫ ((λ_ f).hom ≫ (ρ_ f).inv) ≫ (ρ_ f).hom := by
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id]
  rw [h3, h2, Limits.zero_comp, Limits.comp_zero]

/-- The unit of a composite of two adjunctions with homogeneous units of degrees `s` and `t`
is homogeneous of degree `s + t`. -/
theorem comp_unit_mem (G : Grading B) {a b c : B} {f₁ : a ⟶ b} {g₁ : b ⟶ a} {f₂ : b ⟶ c}
    {g₂ : c ⟶ b} (adj₁ : Adjunction f₁ g₁) (adj₂ : Adjunction f₂ g₂) {s t : ℤ}
    (h₁ : adj₁.unit ∈ G.deg (𝟙 a) (f₁ ≫ g₁) s) (h₂ : adj₂.unit ∈ G.deg (𝟙 b) (f₂ ≫ g₂) t) :
    (adj₁.comp adj₂).unit ∈ G.deg (𝟙 a) ((f₁ ≫ f₂) ≫ g₂ ≫ g₁) (s + t) := by
  have e₁ : 𝟙 g₁ ≫ (λ_ g₁).inv ∈ G.deg g₁ (𝟙 b ≫ g₁) (0 + 0) :=
    G.comp_mem (G.id_mem g₁) (@inv_mem _ _ _ G _ _ _ _ (λ_ g₁) (G.leftUnitor_hom_mem g₁))
  have e₂ : (α_ f₂ g₂ g₁).hom ≫ 𝟙 f₂ ▷ (g₂ ≫ g₁) ∈
      G.deg ((f₂ ≫ g₂) ≫ g₁) (f₂ ≫ g₂ ≫ g₁) (0 + 0) :=
    G.comp_mem (G.associator_hom_mem f₂ g₂ g₁) (G.whiskerRight_mem (g₂ ≫ g₁) (G.id_mem f₂))
  have e₃ : f₁ ◁ ((α_ f₂ g₂ g₁).hom ≫ 𝟙 f₂ ▷ (g₂ ≫ g₁)) ≫ (α_ f₁ f₂ (g₂ ≫ g₁)).inv ∈
      G.deg (f₁ ≫ (f₂ ≫ g₂) ≫ g₁) ((f₁ ≫ f₂) ≫ g₂ ≫ g₁) (0 + 0 + 0) :=
    G.comp_mem (G.whiskerLeft_mem f₁ e₂)
      (@inv_mem _ _ _ G _ _ _ _ (α_ f₁ f₂ (g₂ ≫ g₁)) (G.associator_hom_mem f₁ f₂ (g₂ ≫ g₁)))
  exact mem_of_eq (by ring)
    (G.comp_mem h₁ (G.comp_mem (G.whiskerLeft_mem f₁ e₁)
      (G.comp_mem (G.whiskerLeft_mem f₁ (G.whiskerRight_mem g₁ h₂))
        (G.comp_mem e₃ (G.id_mem _)))))

/-- The counit of a composite of two adjunctions with homogeneous counits of degrees `s` and
`t` is homogeneous of degree `s + t`. -/
theorem comp_counit_mem (G : Grading B) {a b c : B} {f₁ : a ⟶ b} {g₁ : b ⟶ a} {f₂ : b ⟶ c}
    {g₂ : c ⟶ b} (adj₁ : Adjunction f₁ g₁) (adj₂ : Adjunction f₂ g₂) {s t : ℤ}
    (h₁ : adj₁.counit ∈ G.deg (g₁ ≫ f₁) (𝟙 b) s) (h₂ : adj₂.counit ∈ G.deg (g₂ ≫ f₂) (𝟙 c) t) :
    (adj₁.comp adj₂).counit ∈ G.deg ((g₂ ≫ g₁) ≫ f₁ ≫ f₂) (𝟙 c) (s + t) := by
  have e₁ : 𝟙 g₁ ▷ (f₁ ≫ f₂) ≫ (α_ g₁ f₁ f₂).inv ∈
      G.deg (g₁ ≫ f₁ ≫ f₂) ((g₁ ≫ f₁) ≫ f₂) (0 + 0) :=
    G.comp_mem (G.whiskerRight_mem (f₁ ≫ f₂) (G.id_mem g₁))
      (@inv_mem _ _ _ G _ _ _ _ (α_ g₁ f₁ f₂) (G.associator_hom_mem g₁ f₁ f₂))
  have e₂ : (α_ g₂ g₁ (f₁ ≫ f₂)).hom ≫ g₂ ◁ (𝟙 g₁ ▷ (f₁ ≫ f₂) ≫ (α_ g₁ f₁ f₂).inv) ∈
      G.deg ((g₂ ≫ g₁) ≫ f₁ ≫ f₂) (g₂ ≫ (g₁ ≫ f₁) ≫ f₂) (0 + (0 + 0)) :=
    G.comp_mem (G.associator_hom_mem g₂ g₁ (f₁ ≫ f₂)) (G.whiskerLeft_mem g₂ e₁)
  have e₃ : (λ_ f₂).hom ≫ 𝟙 f₂ ∈ G.deg (𝟙 b ≫ f₂) f₂ (0 + 0) :=
    G.comp_mem (G.leftUnitor_hom_mem f₂) (G.id_mem f₂)
  exact mem_of_eq (by ring)
    (G.comp_mem (G.id_mem _) (G.comp_mem e₂
      (G.comp_mem (G.whiskerLeft_mem g₂ (G.whiskerRight_mem f₂ h₁))
        (G.comp_mem (G.whiskerLeft_mem g₂ e₃) h₂))))

namespace IsBiadjointUpToShift

/-- Biadjointness up to grading shift is symmetric in the two 1-morphisms. -/
theorem symm {G : Grading B} {a b : B} {f : a ⟶ b} {g : b ⟶ a}
    (h : G.IsBiadjointUpToShift f g) : G.IsBiadjointUpToShift g f :=
  ⟨h.exists_adjunction_symm, h.exists_adjunction⟩

/-- An identity 1-morphism is biadjoint to itself, by units and counits of degree zero. -/
theorem id (G : Grading B) (a : B) : G.IsBiadjointUpToShift (𝟙 a) (𝟙 a) :=
  ⟨⟨Adjunction.id a,
      ⟨0, @inv_mem _ _ _ G _ _ _ _ (ρ_ (𝟙 a)) (G.rightUnitor_hom_mem (𝟙 a))⟩,
      ⟨0, G.rightUnitor_hom_mem (𝟙 a)⟩⟩,
    ⟨Adjunction.id a,
      ⟨0, @inv_mem _ _ _ G _ _ _ _ (ρ_ (𝟙 a)) (G.rightUnitor_hom_mem (𝟙 a))⟩,
      ⟨0, G.rightUnitor_hom_mem (𝟙 a)⟩⟩⟩

/-- Biadjoint pairs compose: if `f₁`, `g₁` and `f₂`, `g₂` are biadjoint up to grading shift,
then so are `f₁ ≫ f₂` and `g₂ ≫ g₁`. -/
theorem comp {G : Grading B} {a b c : B} {f₁ : a ⟶ b} {g₁ : b ⟶ a} {f₂ : b ⟶ c} {g₂ : c ⟶ b}
    (h₁ : G.IsBiadjointUpToShift f₁ g₁) (h₂ : G.IsBiadjointUpToShift f₂ g₂) :
    G.IsBiadjointUpToShift (f₁ ≫ f₂) (g₂ ≫ g₁) := by
  obtain ⟨adj₁, ⟨n₁, hn₁⟩, ⟨m₁, hm₁⟩⟩ := h₁.exists_adjunction
  obtain ⟨adj₁', ⟨n₁', hn₁'⟩, ⟨m₁', hm₁'⟩⟩ := h₁.exists_adjunction_symm
  obtain ⟨adj₂, ⟨n₂, hn₂⟩, ⟨m₂, hm₂⟩⟩ := h₂.exists_adjunction
  obtain ⟨adj₂', ⟨n₂', hn₂'⟩, ⟨m₂', hm₂'⟩⟩ := h₂.exists_adjunction_symm
  exact ⟨⟨adj₁.comp adj₂, ⟨_, G.comp_unit_mem adj₁ adj₂ hn₁ hn₂⟩,
      ⟨_, G.comp_counit_mem adj₁ adj₂ hm₁ hm₂⟩⟩,
    ⟨adj₂'.comp adj₁', ⟨_, G.comp_unit_mem adj₂' adj₁' hn₂' hn₁'⟩,
      ⟨_, G.comp_counit_mem adj₂' adj₁' hm₂' hm₁'⟩⟩⟩

end IsBiadjointUpToShift

end Grading

namespace Translated

variable [G : Grading B]

/-- If the unit of an adjunction between `f` and `g` has degree `n`, then it has degree
`n + (s + t)` as the unit of the adjunction between the shifts `f{s}` and `g{t}`. -/
theorem adjunction_unit_mem {a b : B} {f : a ⟶ b} {g : b ⟶ a} (adj : Adjunction f g) (s t : ℤ)
    {n : ℤ} (h : adj.unit ∈ G.deg (𝟙 a) (f ≫ g) n) :
    (adjunction adj s t).unit ∈
      (grading (B := B)).deg (𝟙 _) (shift f s ≫ shift g t) (n + (s + t)) :=
  Grading.mem_of_eq (show n = n + (s + t) + 0 - (s + t) by ring) h

/-- If the counit of an adjunction between `f` and `g` has degree `n`, then it has degree
`n - (s + t)` as the counit of the adjunction between the shifts `f{s}` and `g{t}`. -/
theorem adjunction_counit_mem {a b : B} {f : a ⟶ b} {g : b ⟶ a} (adj : Adjunction f g)
    (s t : ℤ) {n : ℤ} (h : adj.counit ∈ G.deg (g ≫ f) (𝟙 b) n) :
    (adjunction adj s t).counit ∈
      (grading (B := B)).deg (shift g t ≫ shift f s) (𝟙 _) (n - (s + t)) :=
  Grading.mem_of_eq (show n = n - (s + t) + (t + s) - 0 by ring) h

/-- Biadjointness up to grading shift does not depend on the shifts: if `f` and `g` are
biadjoint up to grading shift, then so are `f{s}` and `g{t}` in the translation closure, for
all integers `s` and `t`. -/
theorem isBiadjointUpToShift {a b : B} {f : a ⟶ b} {g : b ⟶ a}
    (h : G.IsBiadjointUpToShift f g) (s t : ℤ) :
    (grading (B := B)).IsBiadjointUpToShift (shift f s) (shift g t) := by
  obtain ⟨adj, ⟨n, hn⟩, ⟨m, hm⟩⟩ := h.exists_adjunction
  obtain ⟨adj', ⟨n', hn'⟩, ⟨m', hm'⟩⟩ := h.exists_adjunction_symm
  exact ⟨⟨adjunction adj s t, ⟨_, adjunction_unit_mem adj s t hn⟩,
      ⟨_, adjunction_counit_mem adj s t hm⟩⟩,
    ⟨adjunction adj' t s, ⟨_, adjunction_unit_mem adj' t s hn'⟩,
      ⟨_, adjunction_counit_mem adj' t s hm'⟩⟩⟩

end Translated

end CategoryTheory.Bicategory
