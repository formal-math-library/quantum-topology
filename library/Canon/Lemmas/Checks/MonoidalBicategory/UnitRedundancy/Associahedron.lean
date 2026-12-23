/-
The associahedron over an object of a bicategory.
-/
import Canon.Lemmas.Checks.MonoidalBicategory.UnitRedundancy.Triangles

/-!
# The associahedron over an object

Nine 2-cells with the shape of the faces of the associahedron, whose two pastings agree
(`Pasting`), and for each edge a triangle over an object `t`.  If eight of the faces respect these
triangles, then so does the ninth: `Pasting.respects_inner` for the face `1 ⊗ π` and
`Pasting.respects_outer` for the face `π ⊗ 1`.
-/

universe w v u

open CategoryTheory Bicategory

namespace Checks.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] {t : B}

section Associahedron

variable {v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉ v₁₀ v₁₁ v₁₂ v₁₃ v₁₄ : B}
  {e₁ : v₁ ⟶ v₂} {e₂ : v₂ ⟶ v₃} {e₃ : v₃ ⟶ v₄} {e₄ : v₄ ⟶ v₁₀} {e₅ : v₁₀ ⟶ v₁₁} {e₆ : v₁₁ ⟶ v₁₂}
  {e₇ : v₁ ⟶ v₅} {e₈ : v₅ ⟶ v₄} {e₉ : v₅ ⟶ v₁₃} {e₁₀ : v₁₃ ⟶ v₁₁} {e₁₁ : v₁₃ ⟶ v₁₄}
  {e₁₂ : v₁₄ ⟶ v₁₂} {e₁₃ : v₁ ⟶ v₆} {e₁₄ : v₆ ⟶ v₁₄} {e₁₅ : v₃ ⟶ v₉} {e₁₆ : v₉ ⟶ v₁₀}
  {e₁₇ : v₉ ⟶ v₈} {e₁₈ : v₈ ⟶ v₁₂} {e₁₉ : v₂ ⟶ v₇} {e₂₀ : v₇ ⟶ v₈} {e₂₁ : v₆ ⟶ v₇}
  (F₁ : e₁ ≫ e₂ ≫ e₃ ≅ e₇ ≫ e₈) (F₂ : e₈ ≫ e₄ ≫ e₅ ≅ e₉ ≫ e₁₀) (S₃ : e₁₀ ≫ e₆ ≅ e₁₁ ≫ e₁₂)
  (F₃ : e₇ ≫ e₉ ≫ e₁₁ ≅ e₁₃ ≫ e₁₄) (S₁ : e₃ ≫ e₄ ≅ e₁₅ ≫ e₁₆) (F₅ : e₁₆ ≫ e₅ ≫ e₆ ≅ e₁₇ ≫ e₁₈)
  (F₄ : e₂ ≫ e₁₅ ≫ e₁₇ ≅ e₁₉ ≫ e₂₀) (S₂ : e₁ ≫ e₁₉ ≅ e₁₃ ≫ e₂₁) (F₆ : e₂₁ ≫ e₂₀ ≫ e₁₈ ≅ e₁₄ ≫ e₁₂)

/-- The two pastings of the nine faces of an associahedron agree. -/
def Pasting : Prop :=
  F₁.hom ▷ (e₄ ≫ e₅ ≫ e₆) ⊗≫ e₇ ◁ F₂.hom ▷ e₆ ⊗≫ e₇ ◁ e₉ ◁ S₃.hom ⊗≫ F₃.hom ▷ e₁₂ =
    𝟙 _ ⊗≫ (e₁ ≫ e₂) ◁ S₁.hom ▷ (e₅ ≫ e₆) ⊗≫ (e₁ ≫ e₂ ≫ e₁₅) ◁ F₅.hom ⊗≫
      e₁ ◁ F₄.hom ▷ e₁₈ ⊗≫ S₂.hom ▷ (e₂₀ ≫ e₁₈) ⊗≫ e₁₃ ◁ F₆.hom ⊗≫ 𝟙 _

variable {p₁ : v₁ ⟶ t} {p₂ : v₂ ⟶ t} {p₃ : v₃ ⟶ t} {p₄ : v₄ ⟶ t} {p₅ : v₅ ⟶ t} {p₆ : v₆ ⟶ t}
  {p₇ : v₇ ⟶ t} {p₈ : v₈ ⟶ t} {p₉ : v₉ ⟶ t} {p₁₀ : v₁₀ ⟶ t} {p₁₁ : v₁₁ ⟶ t} {p₁₂ : v₁₂ ⟶ t}
  {p₁₃ : v₁₃ ⟶ t} {p₁₄ : v₁₄ ⟶ t}
  {φ₁ : e₁ ≫ p₂ ≅ p₁} {φ₂ : e₂ ≫ p₃ ≅ p₂} {φ₃ : e₃ ≫ p₄ ≅ p₃} {φ₄ : e₄ ≫ p₁₀ ≅ p₄}
  {φ₅ : e₅ ≫ p₁₁ ≅ p₁₀} {φ₆ : e₆ ≫ p₁₂ ≅ p₁₁} {φ₇ : e₇ ≫ p₅ ≅ p₁} {φ₈ : e₈ ≫ p₄ ≅ p₅}
  {φ₉ : e₉ ≫ p₁₃ ≅ p₅} {φ₁₀ : e₁₀ ≫ p₁₁ ≅ p₁₃} {φ₁₁ : e₁₁ ≫ p₁₄ ≅ p₁₃} {φ₁₂ : e₁₂ ≫ p₁₂ ≅ p₁₄}
  {φ₁₃ : e₁₃ ≫ p₆ ≅ p₁} {φ₁₄ : e₁₄ ≫ p₁₄ ≅ p₆} {φ₁₅ : e₁₅ ≫ p₉ ≅ p₃} {φ₁₆ : e₁₆ ≫ p₁₀ ≅ p₉}
  {φ₁₇ : e₁₇ ≫ p₈ ≅ p₉} {φ₁₈ : e₁₈ ≫ p₁₂ ≅ p₈} {φ₁₉ : e₁₉ ≫ p₇ ≅ p₂} {φ₂₀ : e₂₀ ≫ p₈ ≅ p₇}
  {φ₂₁ : e₂₁ ≫ p₇ ≅ p₆}
  {F₁ F₂ S₃ F₃ S₁ F₅ F₄ S₂ F₆}

/-- If all faces but `F₅` respect the triangles, then so does `F₅`, provided that whiskering with
the path to its first vertex is injective. -/
theorem Pasting.respects_inner (h : Pasting F₁ F₂ S₃ F₃ S₁ F₅ F₄ S₂ F₆)
    (he : ∀ {x y : v₉ ⟶ t} (θ θ' : x ⟶ y), (e₁ ≫ e₂ ≫ e₁₅) ◁ θ = (e₁ ≫ e₂ ≫ e₁₅) ◁ θ' → θ = θ')
    (hF₁ : Respects (triComp φ₁ (triComp φ₂ φ₃)) (triComp φ₇ φ₈) F₁.hom)
    (hF₂ : Respects (triComp φ₈ (triComp φ₄ φ₅)) (triComp φ₉ φ₁₀) F₂.hom)
    (hS₃ : Respects (triComp φ₁₀ φ₆) (triComp φ₁₁ φ₁₂) S₃.hom)
    (hF₃ : Respects (triComp φ₇ (triComp φ₉ φ₁₁)) (triComp φ₁₃ φ₁₄) F₃.hom)
    (hS₁ : Respects (triComp φ₃ φ₄) (triComp φ₁₅ φ₁₆) S₁.hom)
    (hF₄ : Respects (triComp φ₂ (triComp φ₁₅ φ₁₇)) (triComp φ₁₉ φ₂₀) F₄.hom)
    (hS₂ : Respects (triComp φ₁ φ₁₉) (triComp φ₁₃ φ₂₁) S₂.hom)
    (hF₆ : Respects (triComp φ₂₁ (triComp φ₂₀ φ₁₈)) (triComp φ₁₄ φ₁₂) F₆.hom) :
    Respects (triComp φ₁₆ (triComp φ₅ φ₆)) (triComp φ₁₇ φ₁₈) F₅.hom := by
  have hl := (hF₁.whiskerRight (triComp φ₄ (triComp φ₅ φ₆))).seq
    (((hF₂.whiskerRight φ₆).whiskerLeft φ₇).seq
      (((hS₃.whiskerLeft φ₉).whiskerLeft φ₇).seq (hF₃.whiskerRight φ₁₂) ?_) ?_) ?_
  rotate_left
  iterate 3
    simp only [Respects, triComp, Iso.trans_hom, whiskerLeftIso_hom]
    bicategory
  rw [h] at hl
  refine Respects.whiskerLeft_cancel (triComp φ₁ (triComp φ₂ φ₁₅)) he
    (Respects.of_seq_right (((hF₄.whiskerRight φ₁₈).whiskerLeft φ₁).seq
      ((hS₂.whiskerRight (triComp φ₂₀ φ₁₈)).seq
        ((hF₆.whiskerLeft φ₁₃).seq (Respects.refl (triComp (triComp φ₁₃ φ₁₄) φ₁₂)) ?_) ?_) ?_) ?_
      (Respects.of_seq_left ((hS₁.whiskerRight (triComp φ₅ φ₆)).whiskerLeft (triComp φ₁ φ₂)) ?_
        (Respects.of_seq_left (Respects.refl _) ?_ hl)))
  all_goals
    simp only [Respects, triComp, Iso.trans_hom, whiskerLeftIso_hom]
    bicategory

/-- If all faces but `F₁` respect the triangles, then so does `F₁`. -/
theorem Pasting.respects_outer (h : Pasting F₁ F₂ S₃ F₃ S₁ F₅ F₄ S₂ F₆)
    (hF₂ : Respects (triComp φ₈ (triComp φ₄ φ₅)) (triComp φ₉ φ₁₀) F₂.hom)
    (hS₃ : Respects (triComp φ₁₀ φ₆) (triComp φ₁₁ φ₁₂) S₃.hom)
    (hF₃ : Respects (triComp φ₇ (triComp φ₉ φ₁₁)) (triComp φ₁₃ φ₁₄) F₃.hom)
    (hS₁ : Respects (triComp φ₃ φ₄) (triComp φ₁₅ φ₁₆) S₁.hom)
    (hF₅ : Respects (triComp φ₁₆ (triComp φ₅ φ₆)) (triComp φ₁₇ φ₁₈) F₅.hom)
    (hF₄ : Respects (triComp φ₂ (triComp φ₁₅ φ₁₇)) (triComp φ₁₉ φ₂₀) F₄.hom)
    (hS₂ : Respects (triComp φ₁ φ₁₉) (triComp φ₁₃ φ₂₁) S₂.hom)
    (hF₆ : Respects (triComp φ₂₁ (triComp φ₂₀ φ₁₈)) (triComp φ₁₄ φ₁₂) F₆.hom) :
    Respects (triComp φ₁ (triComp φ₂ φ₃)) (triComp φ₇ φ₈) F₁.hom := by
  have hr := (Respects.refl (triComp (triComp φ₁ (triComp φ₂ φ₃)) (triComp φ₄ (triComp φ₅ φ₆)))).seq
    (((hS₁.whiskerRight (triComp φ₅ φ₆)).whiskerLeft (triComp φ₁ φ₂)).seq
      ((hF₅.whiskerLeft (triComp φ₁ (triComp φ₂ φ₁₅))).seq
        (((hF₄.whiskerRight φ₁₈).whiskerLeft φ₁).seq
          ((hS₂.whiskerRight (triComp φ₂₀ φ₁₈)).seq
            ((hF₆.whiskerLeft φ₁₃).seq (Respects.refl (triComp (triComp φ₁₃ φ₁₄) φ₁₂))
              ?_) ?_) ?_) ?_) ?_) ?_
  rotate_left
  iterate 6
    simp only [Respects, triComp, Iso.trans_hom, whiskerLeftIso_hom]
    bicategory
  rw [← h] at hr
  refine Respects.whiskerRight_cancel (triComp φ₄ (triComp φ₅ φ₆)) (Respects.of_seq_right
    (((hF₂.whiskerRight φ₆).whiskerLeft φ₇).seq
      (((hS₃.whiskerLeft φ₉).whiskerLeft φ₇).seq (hF₃.whiskerRight φ₁₂) ?_) ?_) ?_ hr)
  all_goals
    simp only [Respects, triComp, Iso.trans_hom, whiskerLeftIso_hom]
    bicategory

end Associahedron

end Checks.MonoidalBicategory
