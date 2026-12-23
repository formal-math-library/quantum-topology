import Canon.DouglasReutter.State
import Canon.Lemmas.Bicategory.Semistrict.Basic

/-!
# The pentagonator endomorphisms of a semistrict monoidal 2-category

Ten 1-morphisms `t_{ijk} : O_{ij} □ O_{jk} ⟶ O_{ik}` of a semistrict monoidal 2-category, one
for each triangle of a 4-simplex with vertices `0 < 1 < 2 < 3 < 4`, and five 2-morphisms, one
between the two composites of each of the five tetrahedra, compose with a 2-morphism that
slides `t₀₁₂` past `t₂₃₄` to a 2-endomorphism of the 1-morphism
`t₀₃₄ ∘ (t₀₂₃ □ O₃₄) ∘ (t₀₁₂ □ O₂₃ □ O₃₄)`.  For the interchanger, or its inverse, this is the
pentagonator endomorphism, of which the 10j symbol is the trace.

## Main definitions

* `DouglasReutter.pentagonPos`, `DouglasReutter.pentagonNeg`: the pentagonator endomorphisms
  of ten 1-morphisms, for the two orientations of the 4-simplex.
-/

namespace DouglasReutter

open CategoryTheory Bicategory SemistrictMonoidal

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]

section Pentagon

variable (M : SemistrictMonoidal B) {O₀₁ O₁₂ O₂₃ O₃₄ O₀₂ O₁₃ O₂₄ O₀₃ O₁₄ O₀₄ : B}
  (t₀₁₂ : M.tensorObj O₀₁ O₁₂ ⟶ O₀₂) (t₁₂₃ : M.tensorObj O₁₂ O₂₃ ⟶ O₁₃)
  (t₂₃₄ : M.tensorObj O₂₃ O₃₄ ⟶ O₂₄) (t₀₁₃ : M.tensorObj O₀₁ O₁₃ ⟶ O₀₃)
  (t₀₂₃ : M.tensorObj O₀₂ O₂₃ ⟶ O₀₃) (t₁₂₄ : M.tensorObj O₁₂ O₂₄ ⟶ O₁₄)
  (t₁₃₄ : M.tensorObj O₁₃ O₃₄ ⟶ O₁₄) (t₀₁₄ : M.tensorObj O₀₁ O₁₄ ⟶ O₀₄)
  (t₀₂₄ : M.tensorObj O₀₂ O₂₄ ⟶ O₀₄) (t₀₃₄ : M.tensorObj O₀₃ O₃₄ ⟶ O₀₄)

/-- The 1-morphism `t₀₃₄ ∘ (t₀₂₃ □ O₃₄) ∘ (t₀₁₂ □ O₂₃ □ O₃₄)`, from
`(O₀₁ □ (O₁₂ □ O₂₃)) □ O₃₄` to `O₀₄`. -/
abbrev pentagonSource :
    M.tensorObj (M.tensorObj O₀₁ (M.tensorObj O₁₂ O₂₃)) O₃₄ ⟶ O₀₄ :=
  (M.tensorRight O₃₄).obj (assocLeft M t₀₁₂ t₀₂₃) ≫ t₀₃₄

variable (O₀₁ O₁₂ O₂₃ O₃₄) in
/-- The equality `(O₀₁ □ (O₁₂ □ O₂₃)) □ O₃₄ = O₀₁ □ (O₁₂ □ (O₂₃ □ O₃₄))`. -/
theorem pentagon_assoc :
    M.tensorObj (M.tensorObj O₀₁ (M.tensorObj O₁₂ O₂₃)) O₃₄ =
      M.tensorObj O₀₁ (M.tensorObj O₁₂ (M.tensorObj O₂₃ O₃₄)) := by
  simp only [M.tensorObj_assoc]

variable (O₀₁ O₁₂ O₂₃ O₃₄) in
/-- The equality `(O₀₁ □ (O₁₂ □ O₂₃)) □ O₃₄ = (O₀₁ □ O₁₂) □ (O₂₃ □ O₃₄)`. -/
theorem pentagon_assoc' :
    M.tensorObj (M.tensorObj O₀₁ (M.tensorObj O₁₂ O₂₃)) O₃₄ =
      M.tensorObj (M.tensorObj O₀₁ O₁₂) (M.tensorObj O₂₃ O₃₄) := by
  simp only [M.tensorObj_assoc]

theorem pentagon_eq₁ :
    (M.tensorRight O₃₄).obj (assocRight M t₁₂₃ t₀₁₃) ≫ t₀₃₄ =
      (M.tensorRight O₃₄).obj ((M.tensorLeft O₀₁).obj t₁₂₃) ≫
        eqToHom (M.tensorObj_assoc O₀₁ O₁₃ O₃₄) ≫ assocLeft M t₀₁₃ t₀₃₄ := by
  simp only [assocLeft, assocRight, M.tensorRight_comp, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

theorem pentagon_eq₂ :
    (M.tensorRight O₃₄).obj ((M.tensorLeft O₀₁).obj t₁₂₃) ≫
        eqToHom (M.tensorObj_assoc O₀₁ O₁₃ O₃₄) ≫ assocRight M t₁₃₄ t₀₁₄ =
      eqToHom (pentagon_assoc M O₀₁ O₁₂ O₂₃ O₃₄) ≫
        (M.tensorLeft O₀₁).obj (assocLeft M t₁₂₃ t₁₃₄) ≫ t₀₁₄ := by
  simp only [assocLeft, assocRight, M.tensorLeft_comp, Category.assoc,
    M.tensorLeft_eqToHom, M.tensorLeft_tensorRight_obj_eq, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]

theorem pentagon_eq₃ :
    eqToHom (pentagon_assoc M O₀₁ O₁₂ O₂₃ O₃₄) ≫
        (M.tensorLeft O₀₁).obj (assocRight M t₂₃₄ t₁₂₄) ≫ t₀₁₄ =
      eqToHom (pentagon_assoc M O₀₁ O₁₂ O₂₃ O₃₄) ≫
        (M.tensorLeft O₀₁).obj ((M.tensorLeft O₁₂).obj t₂₃₄) ≫ assocRight M t₁₂₄ t₀₁₄ := by
  simp only [assocRight, M.tensorLeft_comp, Category.assoc]

theorem pentagon_eq₄ :
    eqToHom (pentagon_assoc M O₀₁ O₁₂ O₂₃ O₃₄) ≫
        (M.tensorLeft O₀₁).obj ((M.tensorLeft O₁₂).obj t₂₃₄) ≫ assocLeft M t₀₁₂ t₀₂₄ =
      eqToHom (pentagon_assoc' M O₀₁ O₁₂ O₂₃ O₃₄) ≫
        ((M.tensorLeft (M.tensorObj O₀₁ O₁₂)).obj t₂₃₄ ≫ (M.tensorRight O₂₄).obj t₀₁₂) ≫
        t₀₂₄ := by
  simp only [assocLeft, Category.assoc, M.tensorLeft_tensorLeft_obj_eq,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

theorem pentagon_eq₅ :
    eqToHom (pentagon_assoc' M O₀₁ O₁₂ O₂₃ O₃₄) ≫
        ((M.tensorRight (M.tensorObj O₂₃ O₃₄)).obj t₀₁₂ ≫ (M.tensorLeft O₀₂).obj t₂₃₄) ≫
        t₀₂₄ =
      eqToHom (pentagon_assoc' M O₀₁ O₁₂ O₂₃ O₃₄) ≫
        (M.tensorRight (M.tensorObj O₂₃ O₃₄)).obj t₀₁₂ ≫ assocRight M t₂₃₄ t₀₂₄ := by
  simp only [assocRight, Category.assoc]

theorem pentagon_eq₆ :
    eqToHom (pentagon_assoc' M O₀₁ O₁₂ O₂₃ O₃₄) ≫
        (M.tensorRight (M.tensorObj O₂₃ O₃₄)).obj t₀₁₂ ≫ assocLeft M t₀₂₃ t₀₃₄ =
      pentagonSource M t₀₁₂ t₀₂₃ t₀₃₄ := by
  simp only [pentagonSource, assocLeft, M.tensorRight_comp, Category.assoc,
    M.tensorRight_eqToHom, M.tensorRight_tensorRight_obj_eq, eqToHom_trans_assoc]

/-- The *pentagonator endomorphism* of a positive 4-simplex: the 2-endomorphism of
`t₀₃₄ ∘ (t₀₂₃ □ O₃₄) ∘ (t₀₁₂ □ O₂₃ □ O₃₄)` composed of `a₄ □ O₃₄`, of `a₂`, of `O₀₁ □ a₀`, of
`b₃`, of a 2-morphism `φ` that slides `t₀₁₂` past `t₂₃₄` (the interchanger `φ_{t₀₁₂, t₂₃₄}`
in the 10j symbol) and of `b₁`, each whiskered with 1-morphisms.  Here
`a₄`, `a₂`, `a₀` are 2-morphisms from `[(ijk)l]` to `[i(jkl)]` for the vertices `0123`, `0134`,
`1234`, and `b₃`, `b₁` are 2-morphisms from `[i(jkl)]` to `[(ijk)l]` for the vertices `0124`,
`0234`. -/
def pentagonPos
    (φ : (M.tensorLeft (M.tensorObj O₀₁ O₁₂)).obj t₂₃₄ ≫ (M.tensorRight O₂₄).obj t₀₁₂ ⟶
      (M.tensorRight (M.tensorObj O₂₃ O₃₄)).obj t₀₁₂ ≫ (M.tensorLeft O₀₂).obj t₂₃₄)
    (a₄ : assocLeft M t₀₁₂ t₀₂₃ ⟶ assocRight M t₁₂₃ t₀₁₃)
    (a₂ : assocLeft M t₀₁₃ t₀₃₄ ⟶ assocRight M t₁₃₄ t₀₁₄)
    (a₀ : assocLeft M t₁₂₃ t₁₃₄ ⟶ assocRight M t₂₃₄ t₁₂₄)
    (b₃ : assocRight M t₁₂₄ t₀₁₄ ⟶ assocLeft M t₀₁₂ t₀₂₄)
    (b₁ : assocRight M t₂₃₄ t₀₂₄ ⟶ assocLeft M t₀₂₃ t₀₃₄) :
    pentagonSource M t₀₁₂ t₀₂₃ t₀₃₄ ⟶ pentagonSource M t₀₁₂ t₀₂₃ t₀₃₄ :=
  ((M.tensorRight O₃₄).map a₄ ▷ t₀₃₄) ≫ eqToHom (pentagon_eq₁ M t₁₂₃ t₀₁₃ t₀₃₄) ≫
    ((M.tensorRight O₃₄).obj ((M.tensorLeft O₀₁).obj t₁₂₃) ◁
      (eqToHom (M.tensorObj_assoc O₀₁ O₁₃ O₃₄) ◁ a₂)) ≫
    eqToHom (pentagon_eq₂ M t₁₂₃ t₁₃₄ t₀₁₄) ≫
    (eqToHom (pentagon_assoc M O₀₁ O₁₂ O₂₃ O₃₄) ◁ ((M.tensorLeft O₀₁).map a₀ ▷ t₀₁₄)) ≫
    eqToHom (pentagon_eq₃ M t₂₃₄ t₁₂₄ t₀₁₄) ≫
    (eqToHom (pentagon_assoc M O₀₁ O₁₂ O₂₃ O₃₄) ◁
      ((M.tensorLeft O₀₁).obj ((M.tensorLeft O₁₂).obj t₂₃₄) ◁ b₃)) ≫
    eqToHom (pentagon_eq₄ M t₀₁₂ t₂₃₄ t₀₂₄) ≫
    (eqToHom (pentagon_assoc' M O₀₁ O₁₂ O₂₃ O₃₄) ◁
      (φ ▷ t₀₂₄)) ≫
    eqToHom (pentagon_eq₅ M t₀₁₂ t₂₃₄ t₀₂₄) ≫
    (eqToHom (pentagon_assoc' M O₀₁ O₁₂ O₂₃ O₃₄) ◁
      ((M.tensorRight (M.tensorObj O₂₃ O₃₄)).obj t₀₁₂ ◁ b₁)) ≫
    eqToHom (pentagon_eq₆ M t₀₁₂ t₀₂₃ t₀₃₄)

/-- The *pentagonator endomorphism* of a negative 4-simplex: the 2-endomorphism of
`t₀₃₄ ∘ (t₀₂₃ □ O₃₄) ∘ (t₀₁₂ □ O₂₃ □ O₃₄)` composed of `a₁`, of a 2-morphism `φ` that slides
`t₀₁₂` back past `t₂₃₄` (the inverse of the interchanger `φ_{t₀₁₂, t₂₃₄}` in the 10j symbol),
of `a₃`, of `O₀₁ □ b₀`, of `b₂` and of `b₄ □ O₃₄`, each whiskered with 1-morphisms.  Here `a₁`, `a₃` are 2-morphisms from `[(ijk)l]` to `[i(jkl)]` for the vertices
`0234`, `0124`, and `b₀`, `b₂`, `b₄` are 2-morphisms from `[i(jkl)]` to `[(ijk)l]` for the
vertices `1234`, `0134`, `0123`. -/
def pentagonNeg
    (φ : (M.tensorRight (M.tensorObj O₂₃ O₃₄)).obj t₀₁₂ ≫ (M.tensorLeft O₀₂).obj t₂₃₄ ⟶
      (M.tensorLeft (M.tensorObj O₀₁ O₁₂)).obj t₂₃₄ ≫ (M.tensorRight O₂₄).obj t₀₁₂)
    (a₁ : assocLeft M t₀₂₃ t₀₃₄ ⟶ assocRight M t₂₃₄ t₀₂₄)
    (a₃ : assocLeft M t₀₁₂ t₀₂₄ ⟶ assocRight M t₁₂₄ t₀₁₄)
    (b₀ : assocRight M t₂₃₄ t₁₂₄ ⟶ assocLeft M t₁₂₃ t₁₃₄)
    (b₂ : assocRight M t₁₃₄ t₀₁₄ ⟶ assocLeft M t₀₁₃ t₀₃₄)
    (b₄ : assocRight M t₁₂₃ t₀₁₃ ⟶ assocLeft M t₀₁₂ t₀₂₃) :
    pentagonSource M t₀₁₂ t₀₂₃ t₀₃₄ ⟶ pentagonSource M t₀₁₂ t₀₂₃ t₀₃₄ :=
  eqToHom (pentagon_eq₆ M t₀₁₂ t₀₂₃ t₀₃₄).symm ≫
    (eqToHom (pentagon_assoc' M O₀₁ O₁₂ O₂₃ O₃₄) ◁
      ((M.tensorRight (M.tensorObj O₂₃ O₃₄)).obj t₀₁₂ ◁ a₁)) ≫
    eqToHom (pentagon_eq₅ M t₀₁₂ t₂₃₄ t₀₂₄).symm ≫
    (eqToHom (pentagon_assoc' M O₀₁ O₁₂ O₂₃ O₃₄) ◁
      (φ ▷ t₀₂₄)) ≫
    eqToHom (pentagon_eq₄ M t₀₁₂ t₂₃₄ t₀₂₄).symm ≫
    (eqToHom (pentagon_assoc M O₀₁ O₁₂ O₂₃ O₃₄) ◁
      ((M.tensorLeft O₀₁).obj ((M.tensorLeft O₁₂).obj t₂₃₄) ◁ a₃)) ≫
    eqToHom (pentagon_eq₃ M t₂₃₄ t₁₂₄ t₀₁₄).symm ≫
    (eqToHom (pentagon_assoc M O₀₁ O₁₂ O₂₃ O₃₄) ◁ ((M.tensorLeft O₀₁).map b₀ ▷ t₀₁₄)) ≫
    eqToHom (pentagon_eq₂ M t₁₂₃ t₁₃₄ t₀₁₄).symm ≫
    ((M.tensorRight O₃₄).obj ((M.tensorLeft O₀₁).obj t₁₂₃) ◁
      (eqToHom (M.tensorObj_assoc O₀₁ O₁₃ O₃₄) ◁ b₂)) ≫
    eqToHom (pentagon_eq₁ M t₁₂₃ t₀₁₃ t₀₃₄).symm ≫ ((M.tensorRight O₃₄).map b₄ ▷ t₀₃₄)

end Pentagon

end DouglasReutter
