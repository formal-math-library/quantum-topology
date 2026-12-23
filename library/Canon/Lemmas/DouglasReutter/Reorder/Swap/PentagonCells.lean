/-
The pentagonator endomorphisms as cycles of squares on first factors.
-/
import Canon.Lemmas.DouglasReutter.Reorder.Swap.Padded

/-!
# Pentagonators as cycles of squares

Each node of the pentagon is a composite of three 1-morphisms: first factors, factors tensored on
the left and the three triangles at the last edge.  In this form the pentagonator endomorphisms are
cycles of three squares, two sides and one interchanger.

## Main results

* `DouglasReutter.Reorder.pentagonPos_heq_squares`, `pentagonNeg_heq_squares`: the cycles.
-/

namespace DouglasReutter.Reorder

open CategoryTheory Bicategory SemistrictMonoidal

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]

/-- Six 2-morphisms composed along equalities, on both sides of a comparison. -/
theorem six_cells_heq {x y x' y' : B} (hx : x = x') (hy : y = y')
    {p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ p₅ q₅ p₆ q₆ p₇ : x ⟶ y}
    {n₀ n₁ m₁ n₂ m₂ n₃ m₃ n₄ m₄ n₅ m₅ n₆ m₆ : x' ⟶ y'}
    (e₁ : q₁ = p₂) (e₂ : q₂ = p₃) (e₃ : q₃ = p₄) (e₄ : q₄ = p₅) (e₅ : q₅ = p₆) (e₆ : q₆ = p₇)
    (d₀ : n₀ = n₁) (d₁ : m₁ = n₂) (d₂ : m₂ = n₃) (d₃ : m₃ = n₄) (d₄ : m₄ = n₅) (d₅ : m₅ = n₆)
    {F₁ : p₁ ⟶ q₁} {F₂ : p₂ ⟶ q₂} {F₃ : p₃ ⟶ q₃} {F₄ : p₄ ⟶ q₄} {F₅ : p₅ ⟶ q₅} {F₆ : p₆ ⟶ q₆}
    {G₁ : n₁ ⟶ m₁} {G₂ : n₂ ⟶ m₂} {G₃ : n₃ ⟶ m₃} {G₄ : n₄ ⟶ m₄} {G₅ : n₅ ⟶ m₅} {G₆ : n₆ ⟶ m₆}
    (h₁ : HEq p₁ n₁) (h₂ : HEq q₁ m₁) (h₃ : HEq q₂ m₂) (h₄ : HEq q₃ m₃) (h₅ : HEq q₄ m₄)
    (h₆ : HEq q₅ m₅) (h₇ : HEq q₆ m₆) (k₁ : HEq F₁ G₁) (k₂ : HEq F₂ G₂) (k₃ : HEq F₃ G₃)
    (k₄ : HEq F₄ G₄) (k₅ : HEq F₅ G₅) (k₆ : HEq F₆ G₆) :
    HEq (F₁ ≫ eqToHom e₁ ≫ F₂ ≫ eqToHom e₂ ≫ F₃ ≫ eqToHom e₃ ≫ F₄ ≫ eqToHom e₄ ≫ F₅ ≫
        eqToHom e₅ ≫ F₆ ≫ eqToHom e₆)
      (eqToHom d₀ ≫ G₁ ≫ eqToHom d₁ ≫ G₂ ≫ eqToHom d₂ ≫ G₃ ≫ eqToHom d₃ ≫ G₄ ≫
        eqToHom d₄ ≫ G₅ ≫ eqToHom d₅ ≫ G₆) := by
  subst hx hy e₁ e₂ e₃ e₄ e₅ e₆ d₀ d₁ d₂ d₃ d₄ d₅
  obtain rfl := eq_of_heq h₁
  obtain rfl := eq_of_heq h₂
  obtain rfl := eq_of_heq h₃
  obtain rfl := eq_of_heq h₄
  obtain rfl := eq_of_heq h₅
  obtain rfl := eq_of_heq h₆
  obtain rfl := eq_of_heq h₇
  simp [eq_of_heq k₁, eq_of_heq k₂, eq_of_heq k₃, eq_of_heq k₄, eq_of_heq k₅, eq_of_heq k₆]

/-- Six 2-morphisms composed along equalities after a first one, on both sides of a
comparison. -/
theorem six_cells_heq_neg {x y x' y' : B} (hx : x = x') (hy : y = y')
    {p₀ p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ p₅ q₅ p₆ q₆ : x ⟶ y}
    {n₁ m₁ n₂ m₂ n₃ m₃ n₄ m₄ n₅ m₅ n₆ m₆ n₇ : x' ⟶ y'}
    (e₀ : p₀ = p₁) (e₁ : q₁ = p₂) (e₂ : q₂ = p₃) (e₃ : q₃ = p₄) (e₄ : q₄ = p₅) (e₅ : q₅ = p₆)
    (d₁ : m₁ = n₂) (d₂ : m₂ = n₃) (d₃ : m₃ = n₄) (d₄ : m₄ = n₅) (d₅ : m₅ = n₆) (d₆ : m₆ = n₇)
    {F₁ : p₁ ⟶ q₁} {F₂ : p₂ ⟶ q₂} {F₃ : p₃ ⟶ q₃} {F₄ : p₄ ⟶ q₄} {F₅ : p₅ ⟶ q₅} {F₆ : p₆ ⟶ q₆}
    {G₁ : n₁ ⟶ m₁} {G₂ : n₂ ⟶ m₂} {G₃ : n₃ ⟶ m₃} {G₄ : n₄ ⟶ m₄} {G₅ : n₅ ⟶ m₅} {G₆ : n₆ ⟶ m₆}
    (h₁ : HEq p₁ n₁) (h₂ : HEq q₁ m₁) (h₃ : HEq q₂ m₂) (h₄ : HEq q₃ m₃) (h₅ : HEq q₄ m₄)
    (h₆ : HEq q₅ m₅) (h₇ : HEq q₆ m₆) (k₁ : HEq F₁ G₁) (k₂ : HEq F₂ G₂) (k₃ : HEq F₃ G₃)
    (k₄ : HEq F₄ G₄) (k₅ : HEq F₅ G₅) (k₆ : HEq F₆ G₆) :
    HEq (eqToHom e₀ ≫ F₁ ≫ eqToHom e₁ ≫ F₂ ≫ eqToHom e₂ ≫ F₃ ≫ eqToHom e₃ ≫ F₄ ≫
        eqToHom e₄ ≫ F₅ ≫ eqToHom e₅ ≫ F₆)
      (G₁ ≫ eqToHom d₁ ≫ G₂ ≫ eqToHom d₂ ≫ G₃ ≫ eqToHom d₃ ≫ G₄ ≫ eqToHom d₄ ≫ G₅ ≫
        eqToHom d₅ ≫ G₆ ≫ eqToHom d₆) := by
  subst hx hy e₀ e₁ e₂ e₃ e₄ e₅ d₁ d₂ d₃ d₄ d₅ d₆
  obtain rfl := eq_of_heq h₁
  obtain rfl := eq_of_heq h₂
  obtain rfl := eq_of_heq h₃
  obtain rfl := eq_of_heq h₄
  obtain rfl := eq_of_heq h₅
  obtain rfl := eq_of_heq h₆
  obtain rfl := eq_of_heq h₇
  simp [eq_of_heq k₁, eq_of_heq k₂, eq_of_heq k₃, eq_of_heq k₄, eq_of_heq k₅, eq_of_heq k₆]

variable [Bicategory.Strict B] {M : SemistrictMonoidal B}
  {a b c d e₀₂ e₁₃ e₂₄ e₀₃ e₁₄ e₀₄ : B}
  (t₀₁₂ : M.tensorObj a b ⟶ e₀₂) (t₁₂₃ : M.tensorObj b c ⟶ e₁₃)
  (t₂₃₄ : M.tensorObj c d ⟶ e₂₄) (t₀₁₃ : M.tensorObj a e₁₃ ⟶ e₀₃)
  (t₀₂₃ : M.tensorObj e₀₂ c ⟶ e₀₃) (t₁₂₄ : M.tensorObj b e₂₄ ⟶ e₁₄)
  (t₁₃₄ : M.tensorObj e₁₃ d ⟶ e₁₄) (t₀₁₄ : M.tensorObj a e₁₄ ⟶ e₀₄)
  (t₀₂₄ : M.tensorObj e₀₂ e₂₄ ⟶ e₀₄) (t₀₃₄ : M.tensorObj e₀₃ d ⟶ e₀₄)

/-- The long first factor at the source. -/
theorem sideN_heq : HEq ((M.tensorRight (M.tensorObj c d)).obj t₀₁₂)
    (frontFace t₀₁₂ (M.tensorObj c d)) :=
  (frontFace_heq t₀₁₂ _).symm

/-- The first side tensored on the left. -/
theorem sideZ_heq : HEq ((M.tensorRight d).obj ((M.tensorLeft a).obj t₁₂₃))
    ((M.tensorLeft a).obj (frontFace t₁₂₃ d)) :=
  ((M.tensorLeft_obj_congr rfl (M.tensorObj_assoc b c d).symm rfl
    (frontFace_heq t₁₂₃ d)).trans (M.tensorLeft_tensorRight_obj _ _ _)).symm

/-- The first association at the first vertex, on first factors. -/
theorem assocLeft₀₁₂_heq : HEq (assocLeft M t₀₁₂ t₀₂₄) (frontFace t₀₁₂ e₂₄ ≫ t₀₂₄) :=
  heq_of_eq (assocLeft_eq _ _)

/-- The two sides of the slide on first factors. -/
theorem slideSides_heq :
    HEq ((M.tensorLeft (M.tensorObj a b)).obj t₂₃₄ ≫ (M.tensorRight e₂₄).obj t₀₁₂)
        ((M.tensorLeft a).obj ((M.tensorLeft b).obj t₂₃₄) ≫ frontFace t₀₁₂ e₂₄) ∧
      HEq ((M.tensorRight (M.tensorObj c d)).obj t₀₁₂ ≫ (M.tensorLeft e₀₂).obj t₂₃₄)
        (frontFace t₀₁₂ (M.tensorObj c d) ≫ (M.tensorLeft e₀₂).obj t₂₃₄) :=
  ⟨comp_heq_comp (M.tensorObj_assoc _ _ _) (M.tensorObj_assoc _ _ _) rfl
      (M.tensorLeft_tensorLeft_obj a b t₂₃₄).symm (frontFace_heq t₀₁₂ _).symm,
    comp_heq_comp (M.tensorObj_assoc _ _ _) rfl rfl (frontFace_heq t₀₁₂ _).symm HEq.rfl⟩

/-- The pentagonator endomorphism of a positive 4-simplex as a cycle of squares. -/
theorem pentagonPos_heq_squares
    {a₄ : assocLeft M t₀₁₂ t₀₂₃ ⟶ assocRight M t₁₂₃ t₀₁₃}
    {a₂ : assocLeft M t₀₁₃ t₀₃₄ ⟶ assocRight M t₁₃₄ t₀₁₄}
    {a₀ : assocLeft M t₁₂₃ t₁₃₄ ⟶ assocRight M t₂₃₄ t₁₂₄}
    {b₃ : assocRight M t₁₂₄ t₀₁₄ ⟶ assocLeft M t₀₁₂ t₀₂₄}
    {b₁ : assocRight M t₂₃₄ t₀₂₄ ⟶ assocLeft M t₀₂₃ t₀₃₄}
    {x₄ : frontFace t₀₁₂ (M.tensorObj c d) ≫ frontFace t₀₂₃ d ⟶
      (M.tensorLeft a).obj (frontFace t₁₂₃ d) ≫ frontFace t₀₁₃ d}
    {x₂ : frontFace t₀₁₃ d ≫ t₀₃₄ ⟶ (M.tensorLeft a).obj t₁₃₄ ≫ t₀₁₄}
    {x₀ : (M.tensorLeft a).obj (frontFace t₁₂₃ d) ≫ (M.tensorLeft a).obj t₁₃₄ ⟶
      (M.tensorLeft a).obj ((M.tensorLeft b).obj t₂₃₄) ≫ (M.tensorLeft a).obj t₁₂₄}
    {y₃ : (M.tensorLeft a).obj t₁₂₄ ≫ t₀₁₄ ⟶ frontFace t₀₁₂ e₂₄ ≫ t₀₂₄}
    {σ : (M.tensorLeft a).obj ((M.tensorLeft b).obj t₂₃₄) ≫ frontFace t₀₁₂ e₂₄ ⟶
      frontFace t₀₁₂ (M.tensorObj c d) ≫ (M.tensorLeft e₀₂).obj t₂₃₄}
    {y₁ : (M.tensorLeft e₀₂).obj t₂₃₄ ≫ t₀₂₄ ⟶ frontFace t₀₂₃ d ≫ t₀₃₄}
    (h₄ : HEq x₄ ((M.tensorRight d).map a₄)) (h₂ : HEq x₂ a₂)
    (h₀ : HEq x₀ ((M.tensorLeft a).map a₀)) (h₃ : HEq y₃ b₃)
    (hσ : HEq σ (M.interchange t₀₁₂ t₂₃₄).hom) (h₁ : HEq y₁ b₁) :
    HEq (pentagonPos M t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₂₄ t₀₃₄
        (M.interchange t₀₁₂ t₂₃₄).hom a₄ a₂ a₀ b₃ b₁)
      (𝟙 (frontFace t₀₁₂ (M.tensorObj c d) ≫ frontFace t₀₂₃ d ≫ t₀₃₄) ⊗≫ x₄ ▷ t₀₃₄ ⊗≫
        (M.tensorLeft a).obj (frontFace t₁₂₃ d) ◁ x₂ ⊗≫ x₀ ▷ t₀₁₄ ⊗≫
        (M.tensorLeft a).obj ((M.tensorLeft b).obj t₂₃₄) ◁ y₃ ⊗≫ σ ▷ t₀₂₄ ⊗≫
        frontFace t₀₁₂ (M.tensorObj c d) ◁ y₁ ⊗≫
        𝟙 (frontFace t₀₁₂ (M.tensorObj c d) ≫ frontFace t₀₂₃ d ≫ t₀₃₄)) := by
  simp only [pentagonPos, bicategoricalComp, BicategoricalCoherence.iso,
    Strict.associator_eqToIso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerRightIso_hom,
    eqToIso.hom, eqToIso.inv, id_whiskerRight, Category.id_comp, Category.comp_id]
  have hA := pentagon_assoc M a b c d
  have hA' := M.tensorObj_assoc a b (M.tensorObj c d)
  have hB := M.tensorObj_assoc a e₁₃ d
  have hC := M.tensorObj_assoc a b e₂₄
  have hp := M.tensorRight_obj_congr (A := d) rfl rfl rfl (heq_of_eq (assocLeft_eq t₀₁₂ t₀₂₃))
  have hpad := padded_sides_heq d t₀₂₃ t₁₂₃ t₀₁₂ t₀₁₃
  refine six_cells_heq hA rfl _ _ _ _ _ _ _ _ _ _ _ _
    (comp_heq_comp hA rfl rfl (hp.trans hpad.2.symm) HEq.rfl)
    (comp_heq_comp hA rfl rfl hpad.1.symm HEq.rfl)
    (comp_heq_comp hA hB rfl (sideZ_heq t₁₂₃) (eqToHom_comp_heq _ _))
    ((eqToHom_comp_heq _ _).trans (comp_heq_comp rfl rfl rfl
      (heq_of_eq (M.tensorLeft_comp _ _ _)) HEq.rfl))
    ((eqToHom_comp_heq _ _).trans (comp_heq_comp rfl rfl rfl HEq.rfl
      (assocLeft₀₁₂_heq t₀₁₂ t₀₂₄)))
    ((eqToHom_comp_heq _ _).trans (comp_heq_comp hA' rfl rfl
      (slideSides_heq t₀₁₂ t₂₃₄).2 HEq.rfl))
    ((eqToHom_comp_heq _ _).trans (comp_heq_comp hA' rfl rfl
      (sideN_heq t₀₁₂) (heq_of_eq (assocLeft_eq _ _)))) ?_ ?_ ?_ ?_ ?_ ?_
  · exact whiskerRight_cell_heq hA rfl rfl (hp.trans hpad.2.symm) hpad.1.symm h₄.symm HEq.rfl
  · exact whiskerLeft_cell_heq hA hB rfl (sideZ_heq t₁₂₃)
      ((eqToHom_comp_heq _ _).trans (heq_of_eq (assocLeft_eq _ _))) (eqToHom_comp_heq _ _)
      ((eqToHom_whiskerLeft_heq _ _).trans h₂.symm)
  · exact (eqToHom_whiskerLeft_heq _ _).trans (whiskerRight_cell_heq rfl rfl rfl
      ((M.tensorLeft_obj_congr rfl rfl rfl (heq_of_eq (assocLeft_eq t₁₂₃ t₁₃₄))).trans
        (heq_of_eq (M.tensorLeft_comp _ _ _)))
      (heq_of_eq (M.tensorLeft_comp _ _ _)) h₀.symm HEq.rfl)
  · exact (eqToHom_whiskerLeft_heq _ _).trans (whiskerLeft_cell_heq rfl rfl rfl HEq.rfl HEq.rfl
      (assocLeft₀₁₂_heq t₀₁₂ t₀₂₄) h₃.symm)
  · exact (eqToHom_whiskerLeft_heq _ _).trans (whiskerRight_cell_heq hA' rfl rfl
      (slideSides_heq t₀₁₂ t₂₃₄).1 (slideSides_heq t₀₁₂ t₂₃₄).2 hσ.symm HEq.rfl)
  · exact (eqToHom_whiskerLeft_heq _ _).trans (whiskerLeft_cell_heq hA' rfl rfl
      (sideN_heq t₀₁₂) HEq.rfl (heq_of_eq (assocLeft_eq _ _)) h₁.symm)

/-- The pentagonator endomorphism of a negative 4-simplex as a cycle of squares. -/
theorem pentagonNeg_heq_squares
    {a₁ : assocLeft M t₀₂₃ t₀₃₄ ⟶ assocRight M t₂₃₄ t₀₂₄}
    {a₃ : assocLeft M t₀₁₂ t₀₂₄ ⟶ assocRight M t₁₂₄ t₀₁₄}
    {b₀ : assocRight M t₂₃₄ t₁₂₄ ⟶ assocLeft M t₁₂₃ t₁₃₄}
    {b₂ : assocRight M t₁₃₄ t₀₁₄ ⟶ assocLeft M t₀₁₃ t₀₃₄}
    {b₄ : assocRight M t₁₂₃ t₀₁₃ ⟶ assocLeft M t₀₁₂ t₀₂₃}
    {y₁ : frontFace t₀₂₃ d ≫ t₀₃₄ ⟶ (M.tensorLeft e₀₂).obj t₂₃₄ ≫ t₀₂₄}
    {σ : frontFace t₀₁₂ (M.tensorObj c d) ≫ (M.tensorLeft e₀₂).obj t₂₃₄ ⟶
      (M.tensorLeft a).obj ((M.tensorLeft b).obj t₂₃₄) ≫ frontFace t₀₁₂ e₂₄}
    {y₃ : frontFace t₀₁₂ e₂₄ ≫ t₀₂₄ ⟶ (M.tensorLeft a).obj t₁₂₄ ≫ t₀₁₄}
    {x₀ : (M.tensorLeft a).obj ((M.tensorLeft b).obj t₂₃₄) ≫ (M.tensorLeft a).obj t₁₂₄ ⟶
      (M.tensorLeft a).obj (frontFace t₁₂₃ d) ≫ (M.tensorLeft a).obj t₁₃₄}
    {x₂ : (M.tensorLeft a).obj t₁₃₄ ≫ t₀₁₄ ⟶ frontFace t₀₁₃ d ≫ t₀₃₄}
    {x₄ : (M.tensorLeft a).obj (frontFace t₁₂₃ d) ≫ frontFace t₀₁₃ d ⟶
      frontFace t₀₁₂ (M.tensorObj c d) ≫ frontFace t₀₂₃ d}
    (h₁ : HEq y₁ a₁) (hσ : HEq σ (M.interchange t₀₁₂ t₂₃₄).inv) (h₃ : HEq y₃ a₃)
    (h₀ : HEq x₀ ((M.tensorLeft a).map b₀)) (h₂ : HEq x₂ b₂)
    (h₄ : HEq x₄ ((M.tensorRight d).map b₄)) :
    HEq (pentagonNeg M t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₂₄ t₀₃₄
        (M.interchange t₀₁₂ t₂₃₄).inv a₁ a₃ b₀ b₂ b₄)
      (𝟙 (frontFace t₀₁₂ (M.tensorObj c d) ≫ frontFace t₀₂₃ d ≫ t₀₃₄) ⊗≫
        frontFace t₀₁₂ (M.tensorObj c d) ◁ y₁ ⊗≫ σ ▷ t₀₂₄ ⊗≫
        (M.tensorLeft a).obj ((M.tensorLeft b).obj t₂₃₄) ◁ y₃ ⊗≫ x₀ ▷ t₀₁₄ ⊗≫
        (M.tensorLeft a).obj (frontFace t₁₂₃ d) ◁ x₂ ⊗≫ x₄ ▷ t₀₃₄ ⊗≫
        𝟙 (frontFace t₀₁₂ (M.tensorObj c d) ≫ frontFace t₀₂₃ d ≫ t₀₃₄)) := by
  simp only [pentagonNeg, bicategoricalComp, BicategoricalCoherence.iso,
    Strict.associator_eqToIso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerRightIso_hom,
    eqToIso.hom, eqToIso.inv, id_whiskerRight, Category.id_comp, Category.comp_id]
  have hA := pentagon_assoc M a b c d
  have hA' := M.tensorObj_assoc a b (M.tensorObj c d)
  have hB := M.tensorObj_assoc a e₁₃ d
  have hp := M.tensorRight_obj_congr (A := d) rfl rfl rfl (heq_of_eq (assocLeft_eq t₀₁₂ t₀₂₃))
  have hpad := padded_sides_heq d t₀₂₃ t₁₂₃ t₀₁₂ t₀₁₃
  refine (six_cells_heq_neg hA rfl _ _ _ _ _ _ _ _ _ _ _ _
    ((eqToHom_comp_heq _ _).trans (comp_heq_comp hA' rfl rfl
      (sideN_heq t₀₁₂) (heq_of_eq (assocLeft_eq _ _))))
    ((eqToHom_comp_heq _ _).trans (comp_heq_comp hA' rfl rfl (sideN_heq t₀₁₂) HEq.rfl))
    ((eqToHom_comp_heq _ _).trans (comp_heq_comp hA' rfl rfl
      (slideSides_heq t₀₁₂ t₂₃₄).1 HEq.rfl))
    (eqToHom_comp_heq _ _)
    ((eqToHom_comp_heq _ _).trans (comp_heq_comp rfl rfl rfl
      ((M.tensorLeft_obj_congr rfl rfl rfl (heq_of_eq (assocLeft_eq t₁₂₃ t₁₃₄))).trans
        (heq_of_eq (M.tensorLeft_comp _ _ _))) HEq.rfl))
    (comp_heq_comp hA hB rfl (sideZ_heq t₁₂₃)
      ((eqToHom_comp_heq _ _).trans (heq_of_eq (assocLeft_eq _ _))))
    (comp_heq_comp hA rfl rfl (hp.trans hpad.2.symm) HEq.rfl) ?_ ?_ ?_ ?_ ?_ ?_)
  · exact (eqToHom_whiskerLeft_heq _ _).trans (whiskerLeft_cell_heq hA' rfl rfl
      (sideN_heq t₀₁₂) (heq_of_eq (assocLeft_eq _ _)) HEq.rfl h₁.symm)
  · exact (eqToHom_whiskerLeft_heq _ _).trans (whiskerRight_cell_heq hA' rfl rfl
      (slideSides_heq t₀₁₂ t₂₃₄).2 (slideSides_heq t₀₁₂ t₂₃₄).1 hσ.symm HEq.rfl)
  · exact (eqToHom_whiskerLeft_heq _ _).trans (whiskerLeft_cell_heq rfl rfl rfl HEq.rfl
      (assocLeft₀₁₂_heq t₀₁₂ t₀₂₄) HEq.rfl h₃.symm)
  · exact (eqToHom_whiskerLeft_heq _ _).trans (whiskerRight_cell_heq rfl rfl rfl
      (heq_of_eq (M.tensorLeft_comp _ _ _))
      ((M.tensorLeft_obj_congr rfl rfl rfl (heq_of_eq (assocLeft_eq t₁₂₃ t₁₃₄))).trans
        (heq_of_eq (M.tensorLeft_comp _ _ _))) h₀.symm HEq.rfl)
  · exact whiskerLeft_cell_heq hA hB rfl (sideZ_heq t₁₂₃) (eqToHom_comp_heq _ _)
      ((eqToHom_comp_heq _ _).trans (heq_of_eq (assocLeft_eq _ _)))
      ((eqToHom_whiskerLeft_heq _ _).trans h₂.symm)
  · exact whiskerRight_cell_heq hA rfl rfl hpad.1.symm (hp.trans hpad.2.symm) h₄.symm HEq.rfl

end DouglasReutter.Reorder
