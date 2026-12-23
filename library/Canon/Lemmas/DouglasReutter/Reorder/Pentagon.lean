/-
The pentagonator endomorphisms as composites of cells between the six words of a 4-simplex.
-/
import Canon.Lemmas.DouglasReutter.Reorder.Rotation.Tetrahedron
import Canon.DouglasReutter.Pentagon
import Canon.Lemmas.DouglasReutter.Moves.Basic

/-!
# The six words of a 4-simplex

The ten 1-morphisms of a 4-simplex give six composites from `O₀₁ □ O₁₂ □ O₂₃ □ O₃₄` to `O₀₄`, the
nodes of the pentagon with the slide of `t₀₁₂` past `t₂₃₄`.  The pentagonator endomorphisms are
composites of cells between these words.

## Main definitions

* `DouglasReutter.Reorder.node₁`, ..., `node₆`: the six words.
* `DouglasReutter.Reorder.posCells`, `negCells`: the composites around the six words.
-/

namespace DouglasReutter.Reorder

open CategoryTheory Bicategory SemistrictMonoidal Word

universe w' w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {M : SemistrictMonoidal B}
  {a b c d e₀₂ e₁₃ e₂₄ e₀₃ e₁₄ e₀₄ : B}
  (t₀₁₂ : M.tensorObj a b ⟶ e₀₂) (t₁₂₃ : M.tensorObj b c ⟶ e₁₃)
  (t₂₃₄ : M.tensorObj c d ⟶ e₂₄) (t₀₁₃ : M.tensorObj a e₁₃ ⟶ e₀₃)
  (t₀₂₃ : M.tensorObj e₀₂ c ⟶ e₀₃) (t₁₂₄ : M.tensorObj b e₂₄ ⟶ e₁₄)
  (t₁₃₄ : M.tensorObj e₁₃ d ⟶ e₁₄) (t₀₁₄ : M.tensorObj a e₁₄ ⟶ e₀₄)
  (t₀₂₄ : M.tensorObj e₀₂ e₂₄ ⟶ e₀₄) (t₀₃₄ : M.tensorObj e₀₃ d ⟶ e₀₄)

/-- The word of `t₀₃₄ ∘ (t₀₂₃ □ d) ∘ (t₀₁₂ □ c □ d)`. -/
noncomputable abbrev node₁ : M.Word [a, b, c, d] [e₀₄] :=
  ((leftWord t₀₁₂ t₀₂₃).tensR [d]).append (tri t₀₃₄)

/-- The word of `t₀₃₄ ∘ (t₀₁₃ □ d) ∘ (a □ t₁₂₃ □ d)`. -/
noncomputable abbrev node₂ : M.Word [a, b, c, d] [e₀₄] :=
  ((rightWord t₁₂₃ t₀₁₃).tensR [d]).append (tri t₀₃₄)

/-- The word of `t₀₁₄ ∘ (a □ t₁₃₄) ∘ (a □ t₁₂₃ □ d)`. -/
noncomputable abbrev node₃ : M.Word [a, b, c, d] [e₀₄] :=
  ((leftWord t₁₂₃ t₁₃₄).tensL [a]).append (tri t₀₁₄)

/-- The word of `t₀₁₄ ∘ (a □ t₁₂₄) ∘ (a □ b □ t₂₃₄)`. -/
noncomputable abbrev node₄ : M.Word [a, b, c, d] [e₀₄] :=
  ((rightWord t₂₃₄ t₁₂₄).tensL [a]).append (tri t₀₁₄)

/-- The word of `t₀₂₄ ∘ (t₀₁₂ □ e₂₄) ∘ (a □ b □ t₂₃₄)`. -/
noncomputable abbrev node₅ : M.Word [a, b, c, d] [e₀₄] :=
  (slideSource (tri t₀₁₂) (tri t₂₃₄)).append (tri t₀₂₄)

/-- The word of `t₀₂₄ ∘ (e₀₂ □ t₂₃₄) ∘ (t₀₁₂ □ c □ d)`. -/
noncomputable abbrev node₆ : M.Word [a, b, c, d] [e₀₄] :=
  (slideTarget (tri t₀₁₂) (tri t₂₃₄)).append (tri t₀₂₄)

/-- Whiskering with the 1-morphism of an equality of objects does nothing. -/
theorem eqToHom_whiskerLeft_heq {x y z : B} (e : x = y) {p q : y ⟶ z} (α : p ⟶ q) :
    HEq (eqToHom e ◁ α) α := by
  subst e
  exact id_whiskerLeft_heq α

/-- Composing with the 1-morphism of an equality of objects does nothing. -/
theorem eqToHom_comp_heq {x y z : B} (e : x = y) (p : y ⟶ z) : HEq (eqToHom e ≫ p) p := by
  subst e
  rw [eqToHom_refl, Strict.id_comp]

omit [Bicategory.Strict B] in
/-- A composite of six 2-morphisms along equalities, compared with six equal 2-morphisms. -/
theorem comp₆_cell_heq {x y x' y' : B} (hx : x = x') (hy : y = y')
    {p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ p₅ q₅ p₆ q₆ p₀ : x ⟶ y}
    {n₁ n₂ n₃ n₄ n₅ n₆ : x' ⟶ y'} (e₁ : q₁ = p₂) (e₂ : q₂ = p₃) (e₃ : q₃ = p₄) (e₄ : q₄ = p₅)
    (e₅ : q₅ = p₆) (e₆ : q₆ = p₀) (h₁ : HEq p₁ n₁) (h₂ : HEq q₁ n₂) (h₃ : HEq q₂ n₃)
    (h₄ : HEq q₃ n₄) (h₅ : HEq q₄ n₅) (h₆ : HEq q₅ n₆) (h₀ : HEq q₆ n₁)
    {F₁ : p₁ ⟶ q₁} {F₂ : p₂ ⟶ q₂} {F₃ : p₃ ⟶ q₃} {F₄ : p₄ ⟶ q₄} {F₅ : p₅ ⟶ q₅} {F₆ : p₆ ⟶ q₆}
    {G₁ : n₁ ⟶ n₂} {G₂ : n₂ ⟶ n₃} {G₃ : n₃ ⟶ n₄} {G₄ : n₄ ⟶ n₅} {G₅ : n₅ ⟶ n₆} {G₆ : n₆ ⟶ n₁}
    (k₁ : HEq F₁ G₁) (k₂ : HEq F₂ G₂) (k₃ : HEq F₃ G₃) (k₄ : HEq F₄ G₄) (k₅ : HEq F₅ G₅)
    (k₆ : HEq F₆ G₆) :
    HEq (F₁ ≫ eqToHom e₁ ≫ F₂ ≫ eqToHom e₂ ≫ F₃ ≫ eqToHom e₃ ≫ F₄ ≫ eqToHom e₄ ≫ F₅ ≫
        eqToHom e₅ ≫ F₆ ≫ eqToHom e₆)
      (G₁ ≫ G₂ ≫ G₃ ≫ G₄ ≫ G₅ ≫ G₆) := by
  subst e₁ e₂ e₃ e₄ e₅ e₆ hx hy
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact comp_cell_heq rfl rfl h₁ h₂ h₀ k₁ (comp_cell_heq rfl rfl h₂ h₃ h₀ k₂
    (comp_cell_heq rfl rfl h₃ h₄ h₀ k₃ (comp_cell_heq rfl rfl h₄ h₅ h₀ k₄
      (comp_cell_heq rfl rfl h₅ h₆ h₀ k₅ k₆))))

omit [Bicategory.Strict B] in
/-- A composite of six 2-morphisms after an equality, compared with six equal 2-morphisms. -/
theorem eqToHom_comp₆_cell_heq {x y x' y' : B} (hx : x = x') (hy : y = y')
    {p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ p₅ q₅ p₆ q₆ p₀ : x ⟶ y}
    {n₁ n₂ n₃ n₄ n₅ n₆ : x' ⟶ y'} (e₀ : p₀ = p₁) (e₁ : q₁ = p₂) (e₂ : q₂ = p₃) (e₃ : q₃ = p₄)
    (e₄ : q₄ = p₅) (e₅ : q₅ = p₆) (h₀ : HEq p₀ n₁) (h₂ : HEq q₁ n₂) (h₃ : HEq q₂ n₃)
    (h₄ : HEq q₃ n₄) (h₅ : HEq q₄ n₅) (h₆ : HEq q₅ n₆) (h₁ : HEq q₆ n₁)
    {F₁ : p₁ ⟶ q₁} {F₂ : p₂ ⟶ q₂} {F₃ : p₃ ⟶ q₃} {F₄ : p₄ ⟶ q₄} {F₅ : p₅ ⟶ q₅} {F₆ : p₆ ⟶ q₆}
    {G₁ : n₁ ⟶ n₂} {G₂ : n₂ ⟶ n₃} {G₃ : n₃ ⟶ n₄} {G₄ : n₄ ⟶ n₅} {G₅ : n₅ ⟶ n₆} {G₆ : n₆ ⟶ n₁}
    (k₁ : HEq F₁ G₁) (k₂ : HEq F₂ G₂) (k₃ : HEq F₃ G₃) (k₄ : HEq F₄ G₄) (k₅ : HEq F₅ G₅)
    (k₆ : HEq F₆ G₆) :
    HEq (eqToHom e₀ ≫ F₁ ≫ eqToHom e₁ ≫ F₂ ≫ eqToHom e₂ ≫ F₃ ≫ eqToHom e₃ ≫ F₄ ≫
        eqToHom e₄ ≫ F₅ ≫ eqToHom e₅ ≫ F₆)
      (G₁ ≫ G₂ ≫ G₃ ≫ G₄ ≫ G₅ ≫ G₆) := by
  subst e₀ e₁ e₂ e₃ e₄ e₅ hx hy
  simp only [eqToHom_refl, Category.id_comp]
  exact comp_cell_heq rfl rfl h₀ h₂ h₁ k₁ (comp_cell_heq rfl rfl h₂ h₃ h₁ k₂
    (comp_cell_heq rfl rfl h₃ h₄ h₁ k₃ (comp_cell_heq rfl rfl h₄ h₅ h₁ k₄
      (comp_cell_heq rfl rfl h₅ h₆ h₁ k₅ k₆))))

section Nodes

/-- The 1-morphism of the first node. -/
theorem eval_node₁_heq : HEq (node₁ t₀₁₂ t₀₂₃ t₀₃₄ (c := c) (d := d)).eval
    (pentagonSource M t₀₁₂ t₀₂₃ t₀₃₄) :=
  (heq_of_eq (eval_append _ _)).trans (comp_heq_comp (M.tensorList_append [a, b, c] [d]) rfl rfl
    ((eval_tensR_heq _ [d]).trans (M.tensorRight_obj_congr rfl rfl rfl
      (heq_of_eq (eval_leftWord t₀₁₂ t₀₂₃)))) (eval_tri_heq t₀₃₄))

/-- The 1-morphism of the second node. -/
theorem eval_node₂_heq : HEq (node₂ t₁₂₃ t₀₁₃ t₀₃₄ (b := b) (c := c) (d := d)).eval
    ((M.tensorRight d).obj (assocRight M t₁₂₃ t₀₁₃) ≫ t₀₃₄) :=
  (heq_of_eq (eval_append _ _)).trans (comp_heq_comp (M.tensorList_append [a, b, c] [d]) rfl rfl
    ((eval_tensR_heq _ [d]).trans (M.tensorRight_obj_congr rfl rfl rfl
      (heq_of_eq (eval_rightWord t₁₂₃ t₀₁₃)))) (eval_tri_heq t₀₃₄))

/-- The 1-morphism of the third node. -/
theorem eval_node₃_heq : HEq (node₃ t₁₂₃ t₁₃₄ t₀₁₄ (a := a)).eval
    (eqToHom (pentagon_assoc M a b c d) ≫
      (M.tensorLeft a).obj (assocLeft M t₁₂₃ t₁₃₄) ≫ t₀₁₄) :=
  ((heq_of_eq (eval_append _ _)).trans (comp_heq_comp rfl rfl rfl
    ((eval_tensL_heq [a] _).trans (M.tensorLeft_obj_congr rfl rfl rfl
      (heq_of_eq (eval_leftWord t₁₂₃ t₁₃₄)))) (eval_tri_heq t₀₁₄))).trans
    (eqToHom_comp_heq _ _).symm

/-- The 1-morphism of the fourth node. -/
theorem eval_node₄_heq : HEq (node₄ t₂₃₄ t₁₂₄ t₀₁₄ (a := a)).eval
    (eqToHom (pentagon_assoc M a b c d) ≫
      (M.tensorLeft a).obj (assocRight M t₂₃₄ t₁₂₄) ≫ t₀₁₄) :=
  ((heq_of_eq (eval_append _ _)).trans (comp_heq_comp rfl rfl rfl
    ((eval_tensL_heq [a] _).trans (M.tensorLeft_obj_congr rfl rfl rfl
      (heq_of_eq (eval_rightWord t₂₃₄ t₁₂₄)))) (eval_tri_heq t₀₁₄))).trans
    (eqToHom_comp_heq _ _).symm

/-- The 1-morphism of the fifth node. -/
theorem eval_node₅_heq : HEq (node₅ t₀₁₂ t₂₃₄ t₀₂₄ (a := a) (b := b)).eval
    (eqToHom (pentagon_assoc' M a b c d) ≫
      ((M.tensorLeft (M.tensorObj a b)).obj t₂₃₄ ≫ (M.tensorRight e₂₄).obj t₀₁₂) ≫ t₀₂₄) :=
  ((heq_of_eq (eval_append _ _)).trans (comp_heq_comp (M.tensorList_append [a, b] [c, d]) rfl rfl
    ((eval_slideSource_heq _ _).trans (comp_heq_comp rfl rfl rfl
      (M.tensorLeft_obj_congr rfl rfl rfl (eval_tri_heq t₂₃₄))
      (M.tensorRight_obj_congr rfl rfl rfl (eval_tri_heq t₀₁₂)))) (eval_tri_heq t₀₂₄))).trans
    (eqToHom_comp_heq _ _).symm

/-- The 1-morphism of the sixth node. -/
theorem eval_node₆_heq : HEq (node₆ t₀₁₂ t₂₃₄ t₀₂₄ (a := a) (b := b)).eval
    (eqToHom (pentagon_assoc' M a b c d) ≫
      ((M.tensorRight (M.tensorObj c d)).obj t₀₁₂ ≫ (M.tensorLeft e₀₂).obj t₂₃₄) ≫ t₀₂₄) :=
  ((heq_of_eq (eval_append _ _)).trans (comp_heq_comp (M.tensorList_append [a, b] [c, d]) rfl rfl
    ((eval_slideTarget_heq _ _).trans (comp_heq_comp rfl rfl rfl
      (M.tensorRight_obj_congr rfl rfl rfl (eval_tri_heq t₀₁₂))
      (M.tensorLeft_obj_congr rfl rfl rfl (eval_tri_heq t₂₃₄)))) (eval_tri_heq t₀₂₄))).trans
    (eqToHom_comp_heq _ _).symm

end Nodes

/-- The composite around the six words of a positive 4-simplex. -/
noncomputable abbrev posCells (a₄ : Cell (leftWord t₀₁₂ t₀₂₃) (rightWord t₁₂₃ t₀₁₃))
    (a₂ : Cell (leftWord t₀₁₃ t₀₃₄) (rightWord t₁₃₄ t₀₁₄))
    (a₀ : Cell (leftWord t₁₂₃ t₁₃₄) (rightWord t₂₃₄ t₁₂₄))
    (b₃ : Cell (rightWord t₁₂₄ t₀₁₄) (leftWord t₀₁₂ t₀₂₄))
    (b₁ : Cell (rightWord t₂₃₄ t₀₂₄) (leftWord t₀₂₃ t₀₃₄)) :
    Cell (node₁ t₀₁₂ t₀₂₃ t₀₃₄ (c := c)) (node₁ t₀₁₂ t₀₂₃ t₀₃₄ (c := c)) :=
  ((a₄.tensR [d]).post (tri t₀₃₄) : Cell _ (node₂ t₁₂₃ t₀₁₃ t₀₃₄)) ≫
    (a₂.pre (((tri t₁₂₃).tensL [a]).tensR [d]) :
      Cell (node₂ t₁₂₃ t₀₁₃ t₀₃₄) (node₃ t₁₂₃ t₁₃₄ t₀₁₄)) ≫
    ((a₀.tensL [a]).post (tri t₀₁₄) :
      Cell (node₃ t₁₂₃ t₁₃₄ t₀₁₄) (node₄ t₂₃₄ t₁₂₄ t₀₁₄)) ≫
    (b₃.pre ((tri t₂₃₄).tensL [a, b]) :
      Cell (node₄ t₂₃₄ t₁₂₄ t₀₁₄) (node₅ t₀₁₂ t₂₃₄ t₀₂₄)) ≫
    ((slide (tri t₀₁₂) (tri t₂₃₄)).post (tri t₀₂₄) :
      Cell (node₅ t₀₁₂ t₂₃₄ t₀₂₄) (node₆ t₀₁₂ t₂₃₄ t₀₂₄)) ≫
    (b₁.pre ((tri t₀₁₂).tensR [c, d]) :
      Cell (node₆ t₀₁₂ t₂₃₄ t₀₂₄) (node₁ t₀₁₂ t₀₂₃ t₀₃₄))

/-- The composite around the six words of a negative 4-simplex. -/
noncomputable abbrev negCells (a₁ : Cell (leftWord t₀₂₃ t₀₃₄) (rightWord t₂₃₄ t₀₂₄))
    (a₃ : Cell (leftWord t₀₁₂ t₀₂₄) (rightWord t₁₂₄ t₀₁₄))
    (b₀ : Cell (rightWord t₂₃₄ t₁₂₄) (leftWord t₁₂₃ t₁₃₄))
    (b₂ : Cell (rightWord t₁₃₄ t₀₁₄) (leftWord t₀₁₃ t₀₃₄))
    (b₄ : Cell (rightWord t₁₂₃ t₀₁₃) (leftWord t₀₁₂ t₀₂₃)) :
    Cell (node₁ t₀₁₂ t₀₂₃ t₀₃₄ (c := c)) (node₁ t₀₁₂ t₀₂₃ t₀₃₄ (c := c)) :=
  (a₁.pre ((tri t₀₁₂).tensR [c, d]) :
      Cell (node₁ t₀₁₂ t₀₂₃ t₀₃₄) (node₆ t₀₁₂ t₂₃₄ t₀₂₄)) ≫
    ((unslide (tri t₀₁₂) (tri t₂₃₄)).post (tri t₀₂₄) :
      Cell (node₆ t₀₁₂ t₂₃₄ t₀₂₄) (node₅ t₀₁₂ t₂₃₄ t₀₂₄)) ≫
    (a₃.pre ((tri t₂₃₄).tensL [a, b]) :
      Cell (node₅ t₀₁₂ t₂₃₄ t₀₂₄) (node₄ t₂₃₄ t₁₂₄ t₀₁₄)) ≫
    ((b₀.tensL [a]).post (tri t₀₁₄) :
      Cell (node₄ t₂₃₄ t₁₂₄ t₀₁₄) (node₃ t₁₂₃ t₁₃₄ t₀₁₄)) ≫
    (b₂.pre (((tri t₁₂₃).tensL [a]).tensR [d]) :
      Cell (node₃ t₁₂₃ t₁₃₄ t₀₁₄) (node₂ t₁₂₃ t₀₁₃ t₀₃₄)) ≫
    ((b₄.tensR [d]).post (tri t₀₃₄) : Cell (node₂ t₁₂₃ t₀₁₃ t₀₃₄) (node₁ t₀₁₂ t₀₂₃ t₀₃₄))

/-- The pentagonator endomorphism of a positive 4-simplex is the composite of cells. -/
theorem pentagonPos_heq_posCells
    {a₄ : assocLeft M t₀₁₂ t₀₂₃ ⟶ assocRight M t₁₂₃ t₀₁₃}
    {a₂ : assocLeft M t₀₁₃ t₀₃₄ ⟶ assocRight M t₁₃₄ t₀₁₄}
    {a₀ : assocLeft M t₁₂₃ t₁₃₄ ⟶ assocRight M t₂₃₄ t₁₂₄}
    {b₃ : assocRight M t₁₂₄ t₀₁₄ ⟶ assocLeft M t₀₁₂ t₀₂₄}
    {b₁ : assocRight M t₂₃₄ t₀₂₄ ⟶ assocLeft M t₀₂₃ t₀₃₄}
    {A₄ : Cell (leftWord t₀₁₂ t₀₂₃) (rightWord t₁₂₃ t₀₁₃)}
    {A₂ : Cell (leftWord t₀₁₃ t₀₃₄) (rightWord t₁₃₄ t₀₁₄)}
    {A₀ : Cell (leftWord t₁₂₃ t₁₃₄) (rightWord t₂₃₄ t₁₂₄)}
    {B₃ : Cell (rightWord t₁₂₄ t₀₁₄) (leftWord t₀₁₂ t₀₂₄)}
    {B₁ : Cell (rightWord t₂₃₄ t₀₂₄) (leftWord t₀₂₃ t₀₃₄)}
    (h₄ : HEq A₄ a₄) (h₂ : HEq A₂ a₂) (h₀ : HEq A₀ a₀) (h₃ : HEq B₃ b₃) (h₁ : HEq B₁ b₁) :
    HEq (pentagonPos M t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₂₄ t₀₃₄
        (M.interchange t₀₁₂ t₂₃₄).hom a₄ a₂ a₀ b₃ b₁)
      (posCells t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₂₄ t₀₃₄ A₄ A₂ A₀ B₃ B₁) := by
  have habc := (M.tensorList_append [a, b, c] [d]).symm
  have e₁ := (eval_node₁_heq t₀₁₂ t₀₂₃ t₀₃₄).symm
  have e₂ := (eval_node₂_heq t₁₂₃ t₀₁₃ t₀₃₄).symm
  have e₃ := (eval_node₃_heq (a := a) t₁₂₃ t₁₃₄ t₀₁₄).symm
  have e₄ := (eval_node₄_heq (a := a) t₂₃₄ t₁₂₄ t₀₁₄).symm
  have e₅ := (eval_node₅_heq (a := a) (b := b) t₀₁₂ t₂₃₄ t₀₂₄).symm
  have e₆ := (eval_node₆_heq (a := a) (b := b) t₀₁₂ t₂₃₄ t₀₂₄).symm
  refine comp₆_cell_heq habc rfl _ _ _ _ _ _ e₁ e₂
    ((heq_of_eq (pentagon_eq₂ M t₁₂₃ t₁₃₄ t₀₁₄)).trans e₃) e₄
    ((heq_of_eq (pentagon_eq₄ M t₀₁₂ t₂₃₄ t₀₂₄)).trans e₅) e₆
    ((heq_of_eq (pentagon_eq₆ M t₀₁₂ t₀₂₃ t₀₃₄)).trans e₁) ?_ ?_ ?_ ?_ ?_ ?_
  · exact ((Cell.post_heq _ _).trans (whiskerRight_cell_heq (M.tensorList_append [a, b, c] [d])
      rfl rfl
      ((eval_tensR_heq _ [d]).trans (M.tensorRight_obj_congr rfl rfl rfl
        (heq_of_eq (eval_leftWord t₀₁₂ t₀₂₃))))
      ((eval_tensR_heq _ [d]).trans (M.tensorRight_obj_congr rfl rfl rfl
        (heq_of_eq (eval_rightWord t₁₂₃ t₀₁₃))))
      ((A₄.tensR_heq [d]).trans (M.tensorRight_map_congr rfl rfl rfl
        (heq_of_eq (eval_leftWord _ _)) (heq_of_eq (eval_rightWord _ _)) h₄))
      (eval_tri_heq t₀₃₄))).symm
  · exact ((Cell.pre_heq _ _).trans (whiskerLeft_cell_heq (M.tensorList_append [a, b, c] [d])
      (M.tensorList_append [a, e₁₃] [d]) rfl
      ((eval_tensR_heq _ [d]).trans (M.tensorRight_obj_congr rfl rfl rfl
        ((eval_tensL_heq [a] _).trans (M.tensorLeft_obj_congr rfl rfl rfl (eval_tri_heq t₁₂₃)))))
      ((heq_of_eq (eval_leftWord t₀₁₃ t₀₃₄)).trans (eqToHom_comp_heq _ _).symm)
      ((heq_of_eq (eval_rightWord t₁₃₄ t₀₁₄)).trans (eqToHom_comp_heq _ _).symm)
      (h₂.trans (eqToHom_whiskerLeft_heq _ _).symm))).symm
  · exact ((Cell.post_heq _ _).trans ((whiskerRight_cell_heq rfl rfl rfl
      ((eval_tensL_heq [a] _).trans (M.tensorLeft_obj_congr rfl rfl rfl
        (heq_of_eq (eval_leftWord t₁₂₃ t₁₃₄))))
      ((eval_tensL_heq [a] _).trans (M.tensorLeft_obj_congr rfl rfl rfl
        (heq_of_eq (eval_rightWord t₂₃₄ t₁₂₄))))
      ((A₀.tensL_heq [a]).trans (M.tensorLeft_map_congr rfl rfl rfl
        (heq_of_eq (eval_leftWord _ _)) (heq_of_eq (eval_rightWord _ _)) h₀))
      (eval_tri_heq t₀₁₄)).trans (eqToHom_whiskerLeft_heq _ _).symm)).symm
  · exact ((Cell.pre_heq _ _).trans ((whiskerLeft_cell_heq rfl rfl rfl
      ((eval_tensL_heq [a, b] _).trans ((M.tensorLeft_obj_congr rfl rfl rfl
        (eval_tri_heq t₂₃₄)).trans (M.tensorLeft_tensorLeft_obj a b t₂₃₄).symm))
      (heq_of_eq (eval_rightWord t₁₂₄ t₀₁₄))
      (heq_of_eq (eval_leftWord t₀₁₂ t₀₂₄)) h₃).trans (eqToHom_whiskerLeft_heq _ _).symm)).symm
  · exact ((Cell.post_heq _ _).trans ((whiskerRight_cell_heq (M.tensorList_append [a, b] [c, d])
      rfl rfl (eval_slideSource_heq _ _ |>.trans (comp_heq_comp rfl rfl rfl
        (M.tensorLeft_obj_congr rfl rfl rfl (eval_tri_heq t₂₃₄))
        (M.tensorRight_obj_congr rfl rfl rfl (eval_tri_heq t₀₁₂))))
      (eval_slideTarget_heq _ _ |>.trans (comp_heq_comp rfl rfl rfl
        (M.tensorRight_obj_congr rfl rfl rfl (eval_tri_heq t₀₁₂))
        (M.tensorLeft_obj_congr rfl rfl rfl (eval_tri_heq t₂₃₄))))
      ((slide_heq _ _).trans (interchange_heq_congr rfl rfl rfl rfl (eval_tri_heq t₀₁₂)
        (eval_tri_heq t₂₃₄)))
      (eval_tri_heq t₀₂₄)).trans (eqToHom_whiskerLeft_heq _ _).symm)).symm
  · exact ((Cell.pre_heq _ _).trans ((whiskerLeft_cell_heq (M.tensorList_append [a, b] [c, d])
      rfl rfl
      ((eval_tensR_heq _ [c, d]).trans (M.tensorRight_obj_congr rfl rfl rfl
        (eval_tri_heq t₀₁₂)))
      (heq_of_eq (eval_rightWord t₂₃₄ t₀₂₄))
      (heq_of_eq (eval_leftWord t₀₂₃ t₀₃₄)) h₁).trans (eqToHom_whiskerLeft_heq _ _).symm)).symm

/-- The slide back is the inverse interchanger. -/
theorem unslide_heq {l l' r r' : List B} (p : M.Word l l') (q : M.Word r r') :
    HEq (unslide p q) (M.interchange p.eval q.eval).inv := by
  simp only [unslide, slideIso, Iso.trans_inv, eqToIso.inv, Functor.mapIso_inv, Category.assoc]
  exact (eqToHom_conj_cell_heq _ _ _).trans (homCast_map _ _ _)

/-- Inverse interchangers of equal 1-morphisms are equal. -/
theorem interchange_inv_heq_congr {A A' X X' : B} {f f' : A ⟶ A'} {g g' : X ⟶ X'}
    (hf : HEq f f') (hg : HEq g g') :
    HEq (M.interchange f g).inv (M.interchange f' g').inv := by
  rw [eq_of_heq hf, eq_of_heq hg]

/-- The pentagonator endomorphism of a negative 4-simplex is the composite of cells. -/
theorem pentagonNeg_heq_negCells
    {a₁ : assocLeft M t₀₂₃ t₀₃₄ ⟶ assocRight M t₂₃₄ t₀₂₄}
    {a₃ : assocLeft M t₀₁₂ t₀₂₄ ⟶ assocRight M t₁₂₄ t₀₁₄}
    {b₀ : assocRight M t₂₃₄ t₁₂₄ ⟶ assocLeft M t₁₂₃ t₁₃₄}
    {b₂ : assocRight M t₁₃₄ t₀₁₄ ⟶ assocLeft M t₀₁₃ t₀₃₄}
    {b₄ : assocRight M t₁₂₃ t₀₁₃ ⟶ assocLeft M t₀₁₂ t₀₂₃}
    {A₁ : Cell (leftWord t₀₂₃ t₀₃₄) (rightWord t₂₃₄ t₀₂₄)}
    {A₃ : Cell (leftWord t₀₁₂ t₀₂₄) (rightWord t₁₂₄ t₀₁₄)}
    {B₀ : Cell (rightWord t₂₃₄ t₁₂₄) (leftWord t₁₂₃ t₁₃₄)}
    {B₂ : Cell (rightWord t₁₃₄ t₀₁₄) (leftWord t₀₁₃ t₀₃₄)}
    {B₄ : Cell (rightWord t₁₂₃ t₀₁₃) (leftWord t₀₁₂ t₀₂₃)}
    (h₁ : HEq A₁ a₁) (h₃ : HEq A₃ a₃) (h₀ : HEq B₀ b₀) (h₂ : HEq B₂ b₂) (h₄ : HEq B₄ b₄) :
    HEq (pentagonNeg M t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₂₄ t₀₃₄
        (M.interchange t₀₁₂ t₂₃₄).inv a₁ a₃ b₀ b₂ b₄)
      (negCells t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₂₄ t₀₃₄ A₁ A₃ B₀ B₂ B₄) := by
  have habc := (M.tensorList_append [a, b, c] [d]).symm
  have e₁ := (eval_node₁_heq t₀₁₂ t₀₂₃ t₀₃₄).symm
  have e₂ := (eval_node₂_heq t₁₂₃ t₀₁₃ t₀₃₄).symm
  have e₃ := (eval_node₃_heq (a := a) t₁₂₃ t₁₃₄ t₀₁₄).symm
  have e₄ := (eval_node₄_heq (a := a) t₂₃₄ t₁₂₄ t₀₁₄).symm
  have e₅ := (eval_node₅_heq (a := a) (b := b) t₀₁₂ t₂₃₄ t₀₂₄).symm
  have e₆ := (eval_node₆_heq (a := a) (b := b) t₀₁₂ t₂₃₄ t₀₂₄).symm
  refine eqToHom_comp₆_cell_heq habc rfl _ _ _ _ _ _ e₁
    ((heq_of_eq (pentagon_eq₅ M t₀₁₂ t₂₃₄ t₀₂₄).symm).trans e₆) e₅
    ((heq_of_eq (pentagon_eq₃ M t₂₃₄ t₁₂₄ t₀₁₄).symm).trans e₄) e₃
    ((heq_of_eq (pentagon_eq₁ M t₁₂₃ t₀₁₃ t₀₃₄).symm).trans e₂) e₁ ?_ ?_ ?_ ?_ ?_ ?_
  · exact ((Cell.pre_heq _ _).trans ((whiskerLeft_cell_heq (M.tensorList_append [a, b] [c, d])
      rfl rfl
      ((eval_tensR_heq _ [c, d]).trans (M.tensorRight_obj_congr rfl rfl rfl
        (eval_tri_heq t₀₁₂)))
      (heq_of_eq (eval_leftWord t₀₂₃ t₀₃₄))
      (heq_of_eq (eval_rightWord t₂₃₄ t₀₂₄)) h₁).trans (eqToHom_whiskerLeft_heq _ _).symm)).symm
  · exact ((Cell.post_heq _ _).trans ((whiskerRight_cell_heq (M.tensorList_append [a, b] [c, d])
      rfl rfl (eval_slideTarget_heq _ _ |>.trans (comp_heq_comp rfl rfl rfl
        (M.tensorRight_obj_congr rfl rfl rfl (eval_tri_heq t₀₁₂))
        (M.tensorLeft_obj_congr rfl rfl rfl (eval_tri_heq t₂₃₄))))
      (eval_slideSource_heq _ _ |>.trans (comp_heq_comp rfl rfl rfl
        (M.tensorLeft_obj_congr rfl rfl rfl (eval_tri_heq t₂₃₄))
        (M.tensorRight_obj_congr rfl rfl rfl (eval_tri_heq t₀₁₂))))
      ((unslide_heq _ _).trans (interchange_inv_heq_congr (eval_tri_heq t₀₁₂)
        (eval_tri_heq t₂₃₄)))
      (eval_tri_heq t₀₂₄)).trans (eqToHom_whiskerLeft_heq _ _).symm)).symm
  · exact ((Cell.pre_heq _ _).trans ((whiskerLeft_cell_heq rfl rfl rfl
      ((eval_tensL_heq [a, b] _).trans ((M.tensorLeft_obj_congr rfl rfl rfl
        (eval_tri_heq t₂₃₄)).trans (M.tensorLeft_tensorLeft_obj a b t₂₃₄).symm))
      (heq_of_eq (eval_leftWord t₀₁₂ t₀₂₄))
      (heq_of_eq (eval_rightWord t₁₂₄ t₀₁₄)) h₃).trans (eqToHom_whiskerLeft_heq _ _).symm)).symm
  · exact ((Cell.post_heq _ _).trans ((whiskerRight_cell_heq rfl rfl rfl
      ((eval_tensL_heq [a] _).trans (M.tensorLeft_obj_congr rfl rfl rfl
        (heq_of_eq (eval_rightWord t₂₃₄ t₁₂₄))))
      ((eval_tensL_heq [a] _).trans (M.tensorLeft_obj_congr rfl rfl rfl
        (heq_of_eq (eval_leftWord t₁₂₃ t₁₃₄))))
      ((B₀.tensL_heq [a]).trans (M.tensorLeft_map_congr rfl rfl rfl
        (heq_of_eq (eval_rightWord _ _)) (heq_of_eq (eval_leftWord _ _)) h₀))
      (eval_tri_heq t₀₁₄)).trans (eqToHom_whiskerLeft_heq _ _).symm)).symm
  · exact ((Cell.pre_heq _ _).trans (whiskerLeft_cell_heq (M.tensorList_append [a, b, c] [d])
      (M.tensorList_append [a, e₁₃] [d]) rfl
      ((eval_tensR_heq _ [d]).trans (M.tensorRight_obj_congr rfl rfl rfl
        ((eval_tensL_heq [a] _).trans (M.tensorLeft_obj_congr rfl rfl rfl (eval_tri_heq t₁₂₃)))))
      ((heq_of_eq (eval_rightWord t₁₃₄ t₀₁₄)).trans (eqToHom_comp_heq _ _).symm)
      ((heq_of_eq (eval_leftWord t₀₁₃ t₀₃₄)).trans (eqToHom_comp_heq _ _).symm)
      (h₂.trans (eqToHom_whiskerLeft_heq _ _).symm))).symm
  · exact ((Cell.post_heq _ _).trans (whiskerRight_cell_heq (M.tensorList_append [a, b, c] [d])
      rfl rfl
      ((eval_tensR_heq _ [d]).trans (M.tensorRight_obj_congr rfl rfl rfl
        (heq_of_eq (eval_rightWord t₁₂₃ t₀₁₃))))
      ((eval_tensR_heq _ [d]).trans (M.tensorRight_obj_congr rfl rfl rfl
        (heq_of_eq (eval_leftWord t₀₁₂ t₀₂₃))))
      ((B₄.tensR_heq [d]).trans (M.tensorRight_map_congr rfl rfl rfl
        (heq_of_eq (eval_rightWord _ _)) (heq_of_eq (eval_leftWord _ _)) h₄))
      (eval_tri_heq t₀₃₄))).symm

/-- The back trace of equal 2-endomorphisms. -/
theorem backTrace_congr {P : M.PlanarPivotal} (S : Pivotal P) {x x' y y' : B} (hx : x = x')
    (hy : y = y') {f : x ⟶ y} {f' : x' ⟶ y'} (hf : HEq f f') {α : f ⟶ f} {α' : f' ⟶ f'}
    (hα : HEq α α') : S.backTrace α = S.backTrace α' := by
  subst hx hy
  obtain rfl := eq_of_heq hf
  rw [eq_of_heq hα]

variable [∀ a b : B, Preadditive (a ⟶ b)] {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)]
  [IsAlgClosed k] (h : M.IsPrefusion k) {P : M.PlanarPivotal} (S : Pivotal P)

/-- The 10j symbol of a positive 4-simplex as the trace of a composite of cells. -/
theorem posValue_eq_backTrace_posCells
    (A₄ : Cell (leftWord t₀₁₂ t₀₂₃) (rightWord t₁₂₃ t₀₁₃))
    (A₂ : Cell (leftWord t₀₁₃ t₀₃₄) (rightWord t₁₃₄ t₀₁₄))
    (A₀ : Cell (leftWord t₁₂₃ t₁₃₄) (rightWord t₂₃₄ t₁₂₄))
    (B₃ : Cell (rightWord t₁₂₄ t₀₁₄) (leftWord t₀₁₂ t₀₂₄))
    (B₁ : Cell (rightWord t₂₃₄ t₀₂₄) (leftWord t₀₂₃ t₀₃₄)) :
    Moves.posValue h S t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₂₄ t₀₃₄
        (posCellEquiv k _ _ _ _ A₄) (posCellEquiv k _ _ _ _ A₂) (posCellEquiv k _ _ _ _ A₀)
        (negCellEquiv k _ _ _ _ B₃) (negCellEquiv k _ _ _ _ B₁) =
      h.endUnitEquiv (S.backTrace
        (posCells t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₂₄ t₀₃₄ A₄ A₂ A₀ B₃ B₁)) :=
  congrArg h.endUnitEquiv <| backTrace_congr S (M.tensorList_append [a, b, c] [d]).symm rfl
    (eval_node₁_heq t₀₁₂ t₀₂₃ t₀₃₄).symm <| pentagonPos_heq_posCells t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃
      t₁₂₄ t₁₃₄ t₀₁₄ t₀₂₄ t₀₃₄ (cellEquiv_heq k _ _ _ _ _).symm (cellEquiv_heq k _ _ _ _ _).symm
      (cellEquiv_heq k _ _ _ _ _).symm (cellEquiv_heq k _ _ _ _ _).symm
      (cellEquiv_heq k _ _ _ _ _).symm

/-- The 10j symbol of a negative 4-simplex as the trace of a composite of cells. -/
theorem negValue_eq_backTrace_negCells
    (A₁ : Cell (leftWord t₀₂₃ t₀₃₄) (rightWord t₂₃₄ t₀₂₄))
    (A₃ : Cell (leftWord t₀₁₂ t₀₂₄) (rightWord t₁₂₄ t₀₁₄))
    (B₀ : Cell (rightWord t₂₃₄ t₁₂₄) (leftWord t₁₂₃ t₁₃₄))
    (B₂ : Cell (rightWord t₁₃₄ t₀₁₄) (leftWord t₀₁₃ t₀₃₄))
    (B₄ : Cell (rightWord t₁₂₃ t₀₁₃) (leftWord t₀₁₂ t₀₂₃)) :
    Moves.negValue h S t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₂₄ t₀₃₄
        (posCellEquiv k _ _ _ _ A₁) (posCellEquiv k _ _ _ _ A₃) (negCellEquiv k _ _ _ _ B₀)
        (negCellEquiv k _ _ _ _ B₂) (negCellEquiv k _ _ _ _ B₄) =
      h.endUnitEquiv (S.backTrace
        (negCells t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₂₄ t₀₃₄ A₁ A₃ B₀ B₂ B₄)) :=
  congrArg h.endUnitEquiv <| backTrace_congr S (M.tensorList_append [a, b, c] [d]).symm rfl
    (eval_node₁_heq t₀₁₂ t₀₂₃ t₀₃₄).symm <| pentagonNeg_heq_negCells t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃
      t₁₂₄ t₁₃₄ t₀₁₄ t₀₂₄ t₀₃₄ (cellEquiv_heq k _ _ _ _ _).symm (cellEquiv_heq k _ _ _ _ _).symm
      (cellEquiv_heq k _ _ _ _ _).symm (cellEquiv_heq k _ _ _ _ _).symm
      (cellEquiv_heq k _ _ _ _ _).symm

end DouglasReutter.Reorder
