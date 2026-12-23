/-
The fold of a dual object tensored with a second object, and the slide past it.
-/
import Canon.Lemmas.DouglasReutter.Reorder.Bend

/-!
# The fold `e_{A#} □ X`

The fold of `A#` on `A# □ A`, tensored with `X`, is a 1-morphism from `A# □ A □ X` to `X`.  The
interchanger slides a 1-morphism on `X` through it, naturally and compatibly with composites and
with tensoring on the right.

## Main definitions

* `DouglasReutter.Reorder.isoCast`: an isomorphism along equalities of 1-morphisms.
* `DouglasReutter.Reorder.swapFold`: the fold tensored with an object.
* `DouglasReutter.Reorder.foldSlide`: the slide through it.
-/

namespace DouglasReutter.Reorder

open CategoryTheory Bicategory SemistrictMonoidal Word

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]

/-- An isomorphism of 1-morphisms along equalities of objects and of 1-morphisms. -/
def isoCast {a b a' b' : B} (ha : a = a') (hb : b = b') {f g : a ⟶ b} {f' g' : a' ⟶ b'}
    (hf : HEq f f') (hg : HEq g g') (φ : f ≅ g) : f' ≅ g' := by
  subst ha hb
  exact eqToIso (eq_of_heq hf).symm ≪≫ φ ≪≫ eqToIso (eq_of_heq hg)

/-- The 2-morphism of a transported isomorphism. -/
theorem isoCast_hom_heq {a b a' b' : B} (ha : a = a') (hb : b = b') {f g : a ⟶ b}
    {f' g' : a' ⟶ b'} (hf : HEq f f') (hg : HEq g g') (φ : f ≅ g) :
    HEq (isoCast ha hb hf hg φ).hom φ.hom := by
  subst ha hb
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  simp [isoCast]

/-- Two 2-morphisms composed along equalities, on both sides of a comparison. -/
theorem two_cells_heq {x y x' y' : B} (hx : x = x') (hy : y = y') {p₀ p₁ q₁ p₂ q₂ p₃ : x ⟶ y}
    {n₁ n₂ n₂' n₃ n₄ : x' ⟶ y'} (e₀ : p₀ = p₁) (e₁ : q₁ = p₂) (e₂ : q₂ = p₃) (e₁' : n₂ = n₂')
    (e₂' : n₃ = n₄) {F₁ : p₁ ⟶ q₁} {F₂ : p₂ ⟶ q₂} {G₁ : n₁ ⟶ n₂} {G₂ : n₂' ⟶ n₃}
    (h₁ : HEq p₁ n₁) (h₂ : HEq q₁ n₂) (h₃ : HEq q₂ n₃) (k₁ : HEq F₁ G₁) (k₂ : HEq F₂ G₂) :
    HEq (eqToHom e₀ ≫ F₁ ≫ eqToHom e₁ ≫ F₂ ≫ eqToHom e₂)
      (G₁ ≫ eqToHom e₁' ≫ G₂ ≫ eqToHom e₂') := by
  subst hx hy e₀ e₁ e₂ e₁' e₂'
  obtain rfl := eq_of_heq h₁
  obtain rfl := eq_of_heq h₂
  obtain rfl := eq_of_heq h₃
  simp [eq_of_heq k₁, eq_of_heq k₂]

variable [Bicategory.Strict B] {M : SemistrictMonoidal B}

/-- A 1-morphism conjugated by equalities of objects. -/
theorem eqToHom_conj_hom_heq {a a' b b' : B} (ha : a' = a) (hb : b = b') (f : a ⟶ b) :
    HEq (eqToHom ha ≫ f ≫ eqToHom hb) f :=
  (eqToHom_comp_hom_heq ha _).trans (hom_comp_eqToHom_heq f hb)

variable {P : M.PlanarPivotal} (S : Pivotal P)

/-- The fold of `A#` tensored with `X`. -/
def swapFold (A X : B) : M.tensorObj (S.dualObj A) (M.tensorObj A X) ⟶ X :=
  eqToHom (M.tensorObj_assoc _ _ _).symm ≫ (M.tensorRight X).obj (S.evDual A) ≫
    eqToHom (M.tensorObj_unit_left X)

/-- The 1-morphism of the tensored fold. -/
theorem swapFold_heq (A X : B) : HEq (swapFold S A X) ((M.tensorRight X).obj (S.evDual A)) :=
  eqToHom_conj_hom_heq _ _ _

/-- The tensored fold with the unit object is the fold. -/
theorem swapFold_unit_heq (A : B) : HEq (swapFold S A M.tensorUnit) (S.evDual A) :=
  (swapFold_heq S A _).trans (M.tensorRight_unit_obj _)

/-- Tensoring the fold on the right. -/
theorem tensorRight_swapFold_heq (A X D : B) :
    HEq ((M.tensorRight D).obj (swapFold S A X)) (swapFold S A (M.tensorObj X D)) :=
  ((M.tensorRight_obj_congr rfl (M.tensorObj_assoc _ _ _).symm (M.tensorObj_unit_left X).symm
    (swapFold_heq S A X)).trans (M.tensorRight_tensorRight_obj X D _)).trans
      (swapFold_heq S A _).symm

/-- The source of the slide through the fold. -/
theorem foldSlide_source_heq (A : B) {X X' : B} (g : X ⟶ X') :
    HEq ((M.tensorLeft (M.tensorObj (S.dualObj A) A)).obj g ≫
        (M.tensorRight X').obj (S.evDual A))
      ((M.tensorLeft (S.dualObj A)).obj ((M.tensorLeft A).obj g) ≫ swapFold S A X') :=
  comp_heq_comp (M.tensorObj_assoc _ _ _) (M.tensorObj_assoc _ _ _) (M.tensorObj_unit_left _)
    (M.tensorLeft_tensorLeft_obj _ _ g).symm (swapFold_heq S A X').symm

/-- The target of the slide through the fold. -/
theorem foldSlide_target_heq (A : B) {X X' : B} (g : X ⟶ X') :
    HEq ((M.tensorRight X).obj (S.evDual A) ≫ (M.tensorLeft M.tensorUnit).obj g)
      (swapFold S A X ≫ g) :=
  comp_heq_comp (M.tensorObj_assoc _ _ _) (M.tensorObj_unit_left _) (M.tensorObj_unit_left _)
    (swapFold_heq S A X).symm (M.tensorLeft_unit_obj g)

/-- A 1-morphism slides through the tensored fold. -/
def foldSlide (A : B) {X X' : B} (g : X ⟶ X') :
    (M.tensorLeft (S.dualObj A)).obj ((M.tensorLeft A).obj g) ≫ swapFold S A X' ≅
      swapFold S A X ≫ g :=
  isoCast (M.tensorObj_assoc _ _ _) (M.tensorObj_unit_left _) (foldSlide_source_heq S A g)
    (foldSlide_target_heq S A g) (M.interchange (S.evDual A) g)

/-- The slide through the fold is the interchanger. -/
theorem foldSlide_hom_heq (A : B) {X X' : B} (g : X ⟶ X') :
    HEq (foldSlide S A g).hom (M.interchange (S.evDual A) g).hom :=
  isoCast_hom_heq _ _ _ _ _

/-- The slide through the fold is natural. -/
theorem foldSlide_natural (A : B) {X X' : B} {g g' : X ⟶ X'} (β : g ⟶ g') :
    (M.tensorLeft (S.dualObj A)).map ((M.tensorLeft A).map β) ▷ swapFold S A X' ≫
        (foldSlide S A g').hom =
      (foldSlide S A g).hom ≫ swapFold S A X ◁ β := by
  have ha := (M.tensorObj_assoc (S.dualObj A) A X).symm
  have hb := (M.tensorObj_unit_left X').symm
  have hs := fun k : X ⟶ X' => (foldSlide_source_heq S A k).symm
  have ht := fun k : X ⟶ X' => (foldSlide_target_heq S A k).symm
  refine eq_of_heq ((comp_cell_heq ha hb (hs g) (hs g') (ht g') (whiskerRight_cell_heq ha
    (M.tensorObj_assoc _ _ _).symm hb (M.tensorLeft_tensorLeft_obj _ _ g)
    (M.tensorLeft_tensorLeft_obj _ _ g') (M.tensorLeft_tensorLeft_map _ _ β)
    (swapFold_heq S A X')) (foldSlide_hom_heq S A g')).trans ?_)
  rw [M.interchange_naturality_right]
  exact (comp_cell_heq ha hb (hs g) (ht g) (ht g') (foldSlide_hom_heq S A g)
    (whiskerLeft_cell_heq ha (M.tensorObj_unit_left X).symm hb (swapFold_heq S A X)
      (M.tensorLeft_unit_obj g).symm (M.tensorLeft_unit_obj g').symm
      (M.tensorLeft_unit_map β).symm)).symm

/-- A composite slides through the fold one factor after the other. -/
theorem foldSlide_comp (A : B) {X X' X'' : B} (g : X ⟶ X') (g' : X' ⟶ X'') :
    HEq (foldSlide S A (g ≫ g')).hom
      (𝟙 _ ⊗≫ (M.tensorLeft (S.dualObj A)).obj ((M.tensorLeft A).obj g) ◁
          (foldSlide S A g').hom ⊗≫ (foldSlide S A g).hom ▷ g' ⊗≫ 𝟙 _ :
        (M.tensorLeft (S.dualObj A)).obj ((M.tensorLeft A).obj g) ≫
            (M.tensorLeft (S.dualObj A)).obj ((M.tensorLeft A).obj g') ≫ swapFold S A X'' ⟶
          swapFold S A X ≫ g ≫ g') := by
  refine (foldSlide_hom_heq S A _).trans ?_
  rw [M.interchange_comp_right]
  simp only [bicategoricalComp, BicategoricalCoherence.iso, Strict.associator_eqToIso,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerRightIso_hom, eqToIso.hom, eqToIso.inv,
    id_whiskerRight, Category.id_comp, Category.comp_id, eqToHom_trans,
    eqToHom_trans_assoc]
  have ha := M.tensorObj_assoc (S.dualObj A) A X
  have hb := M.tensorObj_unit_left X''
  refine two_cells_heq ha hb _ _ _ _ _ ?_ ?_ ?_ ?_ ?_
  · exact comp_heq_comp ha (M.tensorObj_assoc _ _ _) hb
      (M.tensorLeft_tensorLeft_obj _ _ g).symm (foldSlide_source_heq S A g')
  · exact comp_heq_comp ha (M.tensorObj_assoc _ _ _) hb
      (M.tensorLeft_tensorLeft_obj _ _ g).symm (foldSlide_target_heq S A g')
  · exact comp_heq_comp ha (M.tensorObj_unit_left _) hb
      (foldSlide_target_heq S A g) (M.tensorLeft_unit_obj g')
  · exact whiskerLeft_cell_heq ha (M.tensorObj_assoc _ _ _) hb
      (M.tensorLeft_tensorLeft_obj _ _ g).symm (foldSlide_source_heq S A g')
      (foldSlide_target_heq S A g') (foldSlide_hom_heq S A g').symm
  · exact whiskerRight_cell_heq ha (M.tensorObj_unit_left _) hb (foldSlide_source_heq S A g)
      (foldSlide_target_heq S A g) (foldSlide_hom_heq S A g).symm (M.tensorLeft_unit_obj g')

/-- The slide through the fold of a 1-morphism tensored on the right. -/
theorem foldSlide_tensorRight (A D : B) {X X' : B} (g : X ⟶ X') :
    HEq (foldSlide S A ((M.tensorRight D).obj g)).hom
      ((M.tensorRight D).map (foldSlide S A g).hom) :=
  (foldSlide_hom_heq S A _).trans ((M.interchange_tensorRight D (S.evDual A) g).trans
    (M.tensorRight_map_congr rfl (M.tensorObj_assoc _ _ _) (M.tensorObj_unit_left _)
      (foldSlide_source_heq S A g) (foldSlide_target_heq S A g) (foldSlide_hom_heq S A g).symm))

end DouglasReutter.Reorder
