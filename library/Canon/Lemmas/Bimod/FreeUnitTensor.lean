/-
The free bimodule on the underlying object of a bimodule.
-/
import Canon.Lemmas.Bimod.FreeTensor

/-!
# Tensoring with the free bimodule on the unit object

For algebras `R`, `S`, `T` of a monoidal category, the free bimodule `R ⊗ (𝟙 ⊗ S)` on the unit
object tensored over `S` with an `S`-`T`-bimodule `N` is `R ⊗ N`, with `R` multiplying on the
left factor (`Bimod.nonempty_free_unit_tensorBimod_iso`), and an `R`-`S`-bimodule `M` tensored
over `S` with the free bimodule `S ⊗ (𝟙 ⊗ T)` is `M ⊗ T`
(`Bimod.nonempty_tensorBimod_free_unit_iso`).  Both together: for a bimodule `N` over an algebra
`𝔅`, the free bimodule on the underlying object of `N` is the tensor product of `N`, on both
sides, with the free bimodule on the unit object
(`TensorCat.BimodCatB.nonempty_free_unit_tensor_tensor_iso`).

* `Bimod.inducedLeft R N`, `Bimod.inducedRight M T`: the bimodules `R ⊗ N` and `M ⊗ T`.
* `Bimod.nonempty_tensorBimod_iso_of_section_right`: the mirror image of the criterion
  `TensorCat.Bimod.nonempty_tensorBimod_iso` for a tensor product of bimodules.

All the identities are checked in the ambient category.
-/

universe v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

namespace Bimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The bimodule `R ⊗ N` induced on the left from a bimodule `N`: the algebra `R` acts by
multiplication on the left factor, and the right action is that of `N`. -/
def inducedLeft (R : Mon C) {S T : Mon C} (N : Bimod S T) : Bimod R T where
  X := R.X ⊗ N.X
  actLeft := (α_ R.X R.X N.X).inv ≫ μ[R.X] ▷ N.X
  actRight := (α_ R.X N.X T.X).hom ≫ R.X ◁ N.actRight
  one_actLeft := by
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, MonObj.one_mul]
    monoidal
  left_assoc := by
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, MonObj.mul_assoc]
    monoidal
  actRight_one := by
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp, N.actRight_one]
    monoidal
  right_assoc := by
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp, N.right_assoc]
    monoidal
  middle_assoc := by
    rw [comp_whiskerRight, Category.assoc, associator_naturality_left_assoc, ← whisker_exchange]
    monoidal

/-- The bimodule `M ⊗ T` induced on the right from a bimodule `M`: the left action is that of
`M`, and the algebra `T` acts by multiplication on the right factor. -/
def inducedRight {R S : Mon C} (M : Bimod R S) (T : Mon C) : Bimod R T where
  X := M.X ⊗ T.X
  actLeft := (α_ R.X M.X T.X).inv ≫ M.actLeft ▷ T.X
  actRight := (α_ M.X T.X T.X).hom ≫ M.X ◁ μ[T.X]
  one_actLeft := by
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, M.one_actLeft]
    monoidal
  left_assoc := by
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, M.left_assoc]
    monoidal
  actRight_one := by
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp, MonObj.mul_one]
    monoidal
  right_assoc := by
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp, MonObj.mul_assoc_flip]
    monoidal
  middle_assoc := by
    rw [comp_whiskerRight, Category.assoc, associator_naturality_left_assoc, ← whisker_exchange]
    monoidal

section Criterion

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- A bimodule `F` is the tensor product over `S` of the bimodules `M` and `N` when a balanced
morphism `c : M ⊗ N ⟶ F`, linear on both sides, is split by a morphism `e`, linear on both
sides, in the following sense: `e ≫ c = 𝟙` and `c ≫ e` is the left action of `S` on `N` after
a section `s` of the right action of `S` on `M`.  (The mirror image of
`TensorCat.Bimod.nonempty_tensorBimod_iso`.) -/
theorem nonempty_tensorBimod_iso_of_section_right {R S T : Mon C} (M : Bimod R S)
    (N : Bimod S T) (F : Bimod R T) (c : M.X ⊗ N.X ⟶ F.X) (e : F.X ⟶ M.X ⊗ N.X)
    (s : M.X ⊗ N.X ⟶ (M.X ⊗ S.X) ⊗ N.X)
    (hbal : M.actRight ▷ N.X ≫ c = (α_ M.X S.X N.X).hom ≫ M.X ◁ N.actLeft ≫ c)
    (hcl : (α_ R.X M.X N.X).inv ≫ M.actLeft ▷ N.X ≫ c = R.X ◁ c ≫ F.actLeft)
    (hcr : (α_ M.X N.X T.X).hom ≫ M.X ◁ N.actRight ≫ c = c ▷ T.X ≫ F.actRight)
    (hel : F.actLeft ≫ e = R.X ◁ e ≫ (α_ R.X M.X N.X).inv ≫ M.actLeft ▷ N.X)
    (her : F.actRight ≫ e = e ▷ T.X ≫ (α_ M.X N.X T.X).hom ≫ M.X ◁ N.actRight)
    (hec : e ≫ c = 𝟙 F.X) (hce : c ≫ e = s ≫ (α_ M.X S.X N.X).hom ≫ M.X ◁ N.actLeft)
    (hs : s ≫ M.actRight ▷ N.X = 𝟙 (M.X ⊗ N.X)) :
    Nonempty (M.tensorBimod N ≅ F) := by
  let f : M.tensorBimod N ⟶ F :=
    { hom := Bimod.tensorDesc M N c hbal
      left_act_hom := by
        rw [← cancel_epi (R.X ◁ Bimod.tensorπ M N), Bimod.whiskerLeft_tensorπ_actLeft_assoc,
          Bimod.tensorπ_tensorDesc, ← whiskerLeft_comp_assoc, Bimod.tensorπ_tensorDesc, hcl]
      right_act_hom := by
        rw [← cancel_epi (Bimod.tensorπ M N ▷ T.X), Bimod.tensorπ_whiskerRight_actRight_assoc,
          Bimod.tensorπ_tensorDesc, ← comp_whiskerRight_assoc, Bimod.tensorπ_tensorDesc, hcr] }
  let g : F ⟶ M.tensorBimod N :=
    { hom := e ≫ Bimod.tensorπ M N
      left_act_hom := by
        rw [whiskerLeft_comp, Category.assoc, Bimod.whiskerLeft_tensorπ_actLeft, reassoc_of% hel]
      right_act_hom := by
        rw [comp_whiskerRight, Category.assoc, Bimod.tensorπ_whiskerRight_actRight,
          reassoc_of% her] }
  refine ⟨{ hom := f, inv := g, hom_inv_id := ?_, inv_hom_id := ?_ }⟩
  · apply Bimod.hom_ext
    rw [← cancel_epi (Bimod.tensorπ M N)]
    change Bimod.tensorπ M N ≫ Bimod.tensorDesc M N c hbal ≫ e ≫ Bimod.tensorπ M N =
      Bimod.tensorπ M N ≫ 𝟙 _
    rw [Bimod.tensorπ_tensorDesc_assoc, Category.comp_id, reassoc_of% hce,
      ← Bimod.tensorπ_condition, reassoc_of% hs]
  · apply Bimod.hom_ext
    change (e ≫ Bimod.tensorπ M N) ≫ Bimod.tensorDesc M N c hbal = 𝟙 _
    rw [Category.assoc, Bimod.tensorπ_tensorDesc, hec]

end Criterion


section Left

variable {R S T : Mon C} (N : Bimod S T)

/-- The action of the right factor of the free bimodule `R ⊗ (𝟙 ⊗ S)` on a bimodule `N`:
`(r ⊗ (1 ⊗ a)) ⊗ n ↦ r ⊗ a n`. -/
def freeUnitAct (R : Mon C) : (R.X ⊗ (𝟙_ C ⊗ S.X)) ⊗ N.X ⟶ R.X ⊗ N.X :=
  (α_ R.X (𝟙_ C ⊗ S.X) N.X).hom ≫ R.X ◁ ((λ_ S.X).hom ▷ N.X ≫ N.actLeft)

/-- The insertion of a unit: `r ⊗ n ↦ (r ⊗ (1 ⊗ 1)) ⊗ n`. -/
def freeUnitIns (R : Mon C) : R.X ⊗ N.X ⟶ (R.X ⊗ (𝟙_ C ⊗ S.X)) ⊗ N.X :=
  R.X ◁ ((λ_ N.X).inv ≫ ((λ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ η[S.X]) ▷ N.X) ≫
    (α_ R.X (𝟙_ C ⊗ S.X) N.X).inv

/-- The section `(r ⊗ (1 ⊗ a)) ⊗ n ↦ ((r ⊗ (1 ⊗ 1)) ⊗ a) ⊗ n` of the right action of `S` on the
free bimodule. -/
def freeUnitSec (R : Mon C) :
    (R.X ⊗ (𝟙_ C ⊗ S.X)) ⊗ N.X ⟶ ((R.X ⊗ (𝟙_ C ⊗ S.X)) ⊗ S.X) ⊗ N.X :=
  (R.X ◁ (((λ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ η[S.X]) ▷ S.X) ≫ (α_ R.X (𝟙_ C ⊗ S.X) S.X).inv) ▷ N.X

/-- The action on `N` is balanced over `S`. -/
theorem freeUnitAct_balanced (R : Mon C) :
    ((α_ R.X (𝟙_ C ⊗ S.X) S.X).hom ≫ R.X ◁ ((α_ (𝟙_ C) S.X S.X).hom ≫ 𝟙_ C ◁ μ[S.X])) ▷ N.X ≫
        freeUnitAct N R =
      (α_ (R.X ⊗ (𝟙_ C ⊗ S.X)) S.X N.X).hom ≫ (R.X ⊗ (𝟙_ C ⊗ S.X)) ◁ N.actLeft ≫
        freeUnitAct N R := by
  calc ((α_ R.X (𝟙_ C ⊗ S.X) S.X).hom ≫ R.X ◁ ((α_ (𝟙_ C) S.X S.X).hom ≫ 𝟙_ C ◁ μ[S.X])) ▷ N.X ≫
        freeUnitAct N R
      = 𝟙 _ ⊗≫ R.X ◁ (μ[S.X] ▷ N.X ≫ N.actLeft) := by
        simp only [freeUnitAct]; monoidal
    _ = 𝟙 _ ⊗≫ R.X ◁ ((α_ S.X S.X N.X).hom ≫ S.X ◁ N.actLeft ≫ N.actLeft) := by
        rw [N.left_assoc]
    _ = (α_ (R.X ⊗ (𝟙_ C ⊗ S.X)) S.X N.X).hom ≫ (R.X ⊗ (𝟙_ C ⊗ S.X)) ◁ N.actLeft ≫
        freeUnitAct N R := by
        simp only [freeUnitAct]; monoidal

/-- The action on `N` is linear on the left. -/
theorem freeUnitAct_actLeft (R : Mon C) :
    (α_ R.X (R.X ⊗ (𝟙_ C ⊗ S.X)) N.X).inv ≫
        ((α_ R.X R.X (𝟙_ C ⊗ S.X)).inv ≫ μ[R.X] ▷ (𝟙_ C ⊗ S.X)) ▷ N.X ≫ freeUnitAct N R =
      R.X ◁ freeUnitAct N R ≫ (α_ R.X R.X N.X).inv ≫ μ[R.X] ▷ N.X := by
  calc (α_ R.X (R.X ⊗ (𝟙_ C ⊗ S.X)) N.X).inv ≫
        ((α_ R.X R.X (𝟙_ C ⊗ S.X)).inv ≫ μ[R.X] ▷ (𝟙_ C ⊗ S.X)) ▷ N.X ≫ freeUnitAct N R
      = 𝟙 _ ⊗≫ (μ[R.X] ▷ (S.X ⊗ N.X) ≫ R.X ◁ N.actLeft) := by
        simp only [freeUnitAct]; monoidal
    _ = 𝟙 _ ⊗≫ ((R.X ⊗ R.X) ◁ N.actLeft ≫ μ[R.X] ▷ N.X) := by
        rw [whisker_exchange]
    _ = R.X ◁ freeUnitAct N R ≫ (α_ R.X R.X N.X).inv ≫ μ[R.X] ▷ N.X := by
        simp only [freeUnitAct]; monoidal

/-- The action on `N` is linear on the right. -/
theorem freeUnitAct_actRight (R : Mon C) :
    (α_ (R.X ⊗ (𝟙_ C ⊗ S.X)) N.X T.X).hom ≫ (R.X ⊗ (𝟙_ C ⊗ S.X)) ◁ N.actRight ≫
        freeUnitAct N R =
      freeUnitAct N R ▷ T.X ≫ (α_ R.X N.X T.X).hom ≫ R.X ◁ N.actRight := by
  calc (α_ (R.X ⊗ (𝟙_ C ⊗ S.X)) N.X T.X).hom ≫ (R.X ⊗ (𝟙_ C ⊗ S.X)) ◁ N.actRight ≫
        freeUnitAct N R
      = 𝟙 _ ⊗≫ R.X ◁ ((α_ S.X N.X T.X).hom ≫ S.X ◁ N.actRight ≫ N.actLeft) := by
        simp only [freeUnitAct]; monoidal
    _ = 𝟙 _ ⊗≫ R.X ◁ (N.actLeft ▷ T.X ≫ N.actRight) := by
        rw [N.middle_assoc]
    _ = freeUnitAct N R ▷ T.X ≫ (α_ R.X N.X T.X).hom ≫ R.X ◁ N.actRight := by
        simp only [freeUnitAct]; monoidal

/-- The unit insertion is linear on the left. -/
theorem freeUnitIns_actLeft (R : Mon C) :
    ((α_ R.X R.X N.X).inv ≫ μ[R.X] ▷ N.X) ≫ freeUnitIns N R =
      R.X ◁ freeUnitIns N R ≫ (α_ R.X (R.X ⊗ (𝟙_ C ⊗ S.X)) N.X).inv ≫
        ((α_ R.X R.X (𝟙_ C ⊗ S.X)).inv ≫ μ[R.X] ▷ (𝟙_ C ⊗ S.X)) ▷ N.X := by
  calc ((α_ R.X R.X N.X).inv ≫ μ[R.X] ▷ N.X) ≫ freeUnitIns N R
      = 𝟙 _ ⊗≫ (μ[R.X] ▷ (𝟙_ C ⊗ N.X) ≫ R.X ◁ η[S.X] ▷ N.X) ⊗≫ 𝟙 _ := by
        simp only [freeUnitIns]; monoidal
    _ = 𝟙 _ ⊗≫ ((R.X ⊗ R.X) ◁ η[S.X] ▷ N.X ≫ μ[R.X] ▷ (S.X ⊗ N.X)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = R.X ◁ freeUnitIns N R ≫ (α_ R.X (R.X ⊗ (𝟙_ C ⊗ S.X)) N.X).inv ≫
        ((α_ R.X R.X (𝟙_ C ⊗ S.X)).inv ≫ μ[R.X] ▷ (𝟙_ C ⊗ S.X)) ▷ N.X := by
        simp only [freeUnitIns]; monoidal

/-- The unit insertion is linear on the right. -/
theorem freeUnitIns_actRight (R : Mon C) :
    ((α_ R.X N.X T.X).hom ≫ R.X ◁ N.actRight) ≫ freeUnitIns N R =
      freeUnitIns N R ▷ T.X ≫ (α_ (R.X ⊗ (𝟙_ C ⊗ S.X)) N.X T.X).hom ≫
        (R.X ⊗ (𝟙_ C ⊗ S.X)) ◁ N.actRight := by
  calc ((α_ R.X N.X T.X).hom ≫ R.X ◁ N.actRight) ≫ freeUnitIns N R
      = 𝟙 _ ⊗≫ R.X ◁ (𝟙_ C ◁ N.actRight ≫ η[S.X] ▷ N.X) ⊗≫ 𝟙 _ := by
        simp only [freeUnitIns]; monoidal
    _ = 𝟙 _ ⊗≫ R.X ◁ (η[S.X] ▷ (N.X ⊗ T.X) ≫ S.X ◁ N.actRight) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = freeUnitIns N R ▷ T.X ≫ (α_ (R.X ⊗ (𝟙_ C ⊗ S.X)) N.X T.X).hom ≫
        (R.X ⊗ (𝟙_ C ⊗ S.X)) ◁ N.actRight := by
        simp only [freeUnitIns]; monoidal

/-- Inserting a unit and letting it act is the identity. -/
theorem freeUnitIns_freeUnitAct (R : Mon C) :
    freeUnitIns N R ≫ freeUnitAct N R = 𝟙 (R.X ⊗ N.X) := by
  calc freeUnitIns N R ≫ freeUnitAct N R
      = 𝟙 _ ⊗≫ R.X ◁ (η[S.X] ▷ N.X ≫ N.actLeft) := by
        simp only [freeUnitIns, freeUnitAct]; monoidal
    _ = 𝟙 _ ⊗≫ R.X ◁ (λ_ N.X).hom := by rw [N.one_actLeft]
    _ = 𝟙 (R.X ⊗ N.X) := by monoidal

/-- Acting on `N` and inserting a unit moves the right factor of the free bimodule to `N`:
`(r ⊗ (1 ⊗ a)) ⊗ n` goes to `(r ⊗ (1 ⊗ 1)) ⊗ a n`. -/
theorem freeUnitAct_freeUnitIns (R : Mon C) :
    freeUnitAct N R ≫ freeUnitIns N R =
      freeUnitSec N R ≫ (α_ (R.X ⊗ (𝟙_ C ⊗ S.X)) S.X N.X).hom ≫
        (R.X ⊗ (𝟙_ C ⊗ S.X)) ◁ N.actLeft := by
  calc freeUnitAct N R ≫ freeUnitIns N R
      = 𝟙 _ ⊗≫ R.X ◁ (𝟙_ C ◁ N.actLeft ≫ η[S.X] ▷ N.X) ⊗≫ 𝟙 _ := by
        simp only [freeUnitIns, freeUnitAct]; monoidal
    _ = 𝟙 _ ⊗≫ R.X ◁ (η[S.X] ▷ (S.X ⊗ N.X) ≫ S.X ◁ N.actLeft) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = freeUnitSec N R ≫ (α_ (R.X ⊗ (𝟙_ C ⊗ S.X)) S.X N.X).hom ≫
        (R.X ⊗ (𝟙_ C ⊗ S.X)) ◁ N.actLeft := by
        simp only [freeUnitSec]; monoidal

/-- The section is a section of the right action of `S` on the free bimodule. -/
theorem freeUnitSec_actRight (R : Mon C) :
    freeUnitSec N R ≫
        ((α_ R.X (𝟙_ C ⊗ S.X) S.X).hom ≫ R.X ◁ ((α_ (𝟙_ C) S.X S.X).hom ≫ 𝟙_ C ◁ μ[S.X])) ▷ N.X =
      𝟙 ((R.X ⊗ (𝟙_ C ⊗ S.X)) ⊗ N.X) := by
  calc freeUnitSec N R ≫
        ((α_ R.X (𝟙_ C ⊗ S.X) S.X).hom ≫ R.X ◁ ((α_ (𝟙_ C) S.X S.X).hom ≫ 𝟙_ C ◁ μ[S.X])) ▷ N.X
      = 𝟙 _ ⊗≫ (R.X ◁ (η[S.X] ▷ S.X ≫ μ[S.X])) ▷ N.X ⊗≫ 𝟙 _ := by
        simp only [freeUnitSec]; monoidal
    _ = 𝟙 _ ⊗≫ (R.X ◁ (λ_ S.X).hom) ▷ N.X ⊗≫ 𝟙 _ := by rw [MonObj.one_mul]
    _ = 𝟙 ((R.X ⊗ (𝟙_ C ⊗ S.X)) ⊗ N.X) := by monoidal

end Left

section Right

variable {R S T : Mon C} (M : Bimod R S)

/-- The action of a bimodule `M` on the left factor of the free bimodule `S ⊗ (𝟙 ⊗ T)`:
`m ⊗ (a ⊗ (1 ⊗ t)) ↦ m a ⊗ t`. -/
def actFreeUnit (T : Mon C) : M.X ⊗ (S.X ⊗ (𝟙_ C ⊗ T.X)) ⟶ M.X ⊗ T.X :=
  (α_ M.X S.X (𝟙_ C ⊗ T.X)).inv ≫ M.actRight ▷ (𝟙_ C ⊗ T.X) ≫ M.X ◁ (λ_ T.X).hom

/-- The insertion of a unit: `m ⊗ t ↦ m ⊗ (1 ⊗ (1 ⊗ t))`. -/
def insFreeUnit (T : Mon C) : M.X ⊗ T.X ⟶ M.X ⊗ (S.X ⊗ (𝟙_ C ⊗ T.X)) :=
  M.X ◁ ((λ_ T.X).inv ≫ (λ_ (𝟙_ C ⊗ T.X)).inv ≫ η[S.X] ▷ (𝟙_ C ⊗ T.X))

/-- The section `m ⊗ (a ⊗ (1 ⊗ t)) ↦ (m ⊗ a) ⊗ (1 ⊗ (1 ⊗ t))` of the left action of `S` on the
free bimodule. -/
def secFreeUnit (T : Mon C) :
    M.X ⊗ (S.X ⊗ (𝟙_ C ⊗ T.X)) ⟶ (M.X ⊗ S.X) ⊗ (S.X ⊗ (𝟙_ C ⊗ T.X)) :=
  M.X ◁ (S.X ◁ ((λ_ (𝟙_ C ⊗ T.X)).inv ≫ η[S.X] ▷ (𝟙_ C ⊗ T.X))) ≫
    (α_ M.X S.X (S.X ⊗ (𝟙_ C ⊗ T.X))).inv

/-- The action of `M` is balanced over `S`. -/
theorem actFreeUnit_balanced (T : Mon C) :
    M.actRight ▷ (S.X ⊗ (𝟙_ C ⊗ T.X)) ≫ actFreeUnit M T =
      (α_ M.X S.X (S.X ⊗ (𝟙_ C ⊗ T.X))).hom ≫
        M.X ◁ ((α_ S.X S.X (𝟙_ C ⊗ T.X)).inv ≫ μ[S.X] ▷ (𝟙_ C ⊗ T.X)) ≫ actFreeUnit M T := by
  calc M.actRight ▷ (S.X ⊗ (𝟙_ C ⊗ T.X)) ≫ actFreeUnit M T
      = 𝟙 _ ⊗≫ ((α_ M.X S.X S.X).inv ≫ M.actRight ▷ S.X ≫ M.actRight) ▷ T.X := by
        simp only [actFreeUnit]; monoidal
    _ = 𝟙 _ ⊗≫ (M.X ◁ μ[S.X] ≫ M.actRight) ▷ T.X := by
        rw [M.right_assoc]
    _ = (α_ M.X S.X (S.X ⊗ (𝟙_ C ⊗ T.X))).hom ≫
        M.X ◁ ((α_ S.X S.X (𝟙_ C ⊗ T.X)).inv ≫ μ[S.X] ▷ (𝟙_ C ⊗ T.X)) ≫ actFreeUnit M T := by
        simp only [actFreeUnit]; monoidal

/-- The action of `M` is linear on the left. -/
theorem actFreeUnit_actLeft (T : Mon C) :
    (α_ R.X M.X (S.X ⊗ (𝟙_ C ⊗ T.X))).inv ≫ M.actLeft ▷ (S.X ⊗ (𝟙_ C ⊗ T.X)) ≫
        actFreeUnit M T =
      R.X ◁ actFreeUnit M T ≫ (α_ R.X M.X T.X).inv ≫ M.actLeft ▷ T.X := by
  calc (α_ R.X M.X (S.X ⊗ (𝟙_ C ⊗ T.X))).inv ≫ M.actLeft ▷ (S.X ⊗ (𝟙_ C ⊗ T.X)) ≫
        actFreeUnit M T
      = 𝟙 _ ⊗≫ (M.actLeft ▷ S.X ≫ M.actRight) ▷ T.X := by
        simp only [actFreeUnit]; monoidal
    _ = 𝟙 _ ⊗≫ ((α_ R.X M.X S.X).hom ≫ R.X ◁ M.actRight ≫ M.actLeft) ▷ T.X := by
        rw [M.middle_assoc]
    _ = R.X ◁ actFreeUnit M T ≫ (α_ R.X M.X T.X).inv ≫ M.actLeft ▷ T.X := by
        simp only [actFreeUnit]; monoidal

/-- The action of `M` is linear on the right. -/
theorem actFreeUnit_actRight (T : Mon C) :
    (α_ M.X (S.X ⊗ (𝟙_ C ⊗ T.X)) T.X).hom ≫
        M.X ◁ ((α_ S.X (𝟙_ C ⊗ T.X) T.X).hom ≫ S.X ◁ ((α_ (𝟙_ C) T.X T.X).hom ≫ 𝟙_ C ◁ μ[T.X])) ≫
          actFreeUnit M T =
      actFreeUnit M T ▷ T.X ≫ (α_ M.X T.X T.X).hom ≫ M.X ◁ μ[T.X] := by
  calc (α_ M.X (S.X ⊗ (𝟙_ C ⊗ T.X)) T.X).hom ≫
        M.X ◁ ((α_ S.X (𝟙_ C ⊗ T.X) T.X).hom ≫ S.X ◁ ((α_ (𝟙_ C) T.X T.X).hom ≫ 𝟙_ C ◁ μ[T.X])) ≫
          actFreeUnit M T
      = 𝟙 _ ⊗≫ ((M.X ⊗ S.X) ◁ μ[T.X] ≫ M.actRight ▷ T.X) := by
        simp only [actFreeUnit]; monoidal
    _ = 𝟙 _ ⊗≫ (M.actRight ▷ (T.X ⊗ T.X) ≫ M.X ◁ μ[T.X]) := by
        rw [whisker_exchange]
    _ = actFreeUnit M T ▷ T.X ≫ (α_ M.X T.X T.X).hom ≫ M.X ◁ μ[T.X] := by
        simp only [actFreeUnit]; monoidal

/-- The unit insertion is linear on the left. -/
theorem insFreeUnit_actLeft (T : Mon C) :
    ((α_ R.X M.X T.X).inv ≫ M.actLeft ▷ T.X) ≫ insFreeUnit M T =
      R.X ◁ insFreeUnit M T ≫ (α_ R.X M.X (S.X ⊗ (𝟙_ C ⊗ T.X))).inv ≫
        M.actLeft ▷ (S.X ⊗ (𝟙_ C ⊗ T.X)) := by
  calc ((α_ R.X M.X T.X).inv ≫ M.actLeft ▷ T.X) ≫ insFreeUnit M T
      = 𝟙 _ ⊗≫ (M.actLeft ▷ (𝟙_ C ⊗ T.X) ≫ M.X ◁ η[S.X] ▷ T.X) ⊗≫ 𝟙 _ := by
        simp only [insFreeUnit]; monoidal
    _ = 𝟙 _ ⊗≫ ((R.X ⊗ M.X) ◁ η[S.X] ▷ T.X ≫ M.actLeft ▷ (S.X ⊗ T.X)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = R.X ◁ insFreeUnit M T ≫ (α_ R.X M.X (S.X ⊗ (𝟙_ C ⊗ T.X))).inv ≫
        M.actLeft ▷ (S.X ⊗ (𝟙_ C ⊗ T.X)) := by
        simp only [insFreeUnit]; monoidal

/-- The unit insertion is linear on the right. -/
theorem insFreeUnit_actRight (T : Mon C) :
    ((α_ M.X T.X T.X).hom ≫ M.X ◁ μ[T.X]) ≫ insFreeUnit M T =
      insFreeUnit M T ▷ T.X ≫ (α_ M.X (S.X ⊗ (𝟙_ C ⊗ T.X)) T.X).hom ≫
        M.X ◁ ((α_ S.X (𝟙_ C ⊗ T.X) T.X).hom ≫
          S.X ◁ ((α_ (𝟙_ C) T.X T.X).hom ≫ 𝟙_ C ◁ μ[T.X])) := by
  calc ((α_ M.X T.X T.X).hom ≫ M.X ◁ μ[T.X]) ≫ insFreeUnit M T
      = 𝟙 _ ⊗≫ M.X ◁ (𝟙_ C ◁ μ[T.X] ≫ η[S.X] ▷ T.X) ⊗≫ 𝟙 _ := by
        simp only [insFreeUnit]; monoidal
    _ = 𝟙 _ ⊗≫ M.X ◁ (η[S.X] ▷ (T.X ⊗ T.X) ≫ S.X ◁ μ[T.X]) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = insFreeUnit M T ▷ T.X ≫ (α_ M.X (S.X ⊗ (𝟙_ C ⊗ T.X)) T.X).hom ≫
        M.X ◁ ((α_ S.X (𝟙_ C ⊗ T.X) T.X).hom ≫
          S.X ◁ ((α_ (𝟙_ C) T.X T.X).hom ≫ 𝟙_ C ◁ μ[T.X])) := by
        simp only [insFreeUnit]; monoidal

/-- Inserting a unit and letting `M` act on it is the identity. -/
theorem insFreeUnit_actFreeUnit (T : Mon C) :
    insFreeUnit M T ≫ actFreeUnit M T = 𝟙 (M.X ⊗ T.X) := by
  calc insFreeUnit M T ≫ actFreeUnit M T
      = 𝟙 _ ⊗≫ (M.X ◁ η[S.X] ≫ M.actRight) ▷ T.X := by
        simp only [insFreeUnit, actFreeUnit]; monoidal
    _ = 𝟙 _ ⊗≫ (ρ_ M.X).hom ▷ T.X := by rw [M.actRight_one]
    _ = 𝟙 (M.X ⊗ T.X) := by monoidal

/-- Letting `M` act and inserting a unit moves the left factor of the free bimodule to `M`:
`m ⊗ (a ⊗ (1 ⊗ t))` goes to `m a ⊗ (1 ⊗ (1 ⊗ t))`. -/
theorem actFreeUnit_insFreeUnit (T : Mon C) :
    actFreeUnit M T ≫ insFreeUnit M T =
      secFreeUnit M T ≫ M.actRight ▷ (S.X ⊗ (𝟙_ C ⊗ T.X)) := by
  calc actFreeUnit M T ≫ insFreeUnit M T
      = 𝟙 _ ⊗≫ (M.actRight ▷ (𝟙_ C ⊗ T.X) ≫ M.X ◁ η[S.X] ▷ T.X) ⊗≫ 𝟙 _ := by
        simp only [insFreeUnit, actFreeUnit]; monoidal
    _ = 𝟙 _ ⊗≫ ((M.X ⊗ S.X) ◁ η[S.X] ▷ T.X ≫ M.actRight ▷ (S.X ⊗ T.X)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = secFreeUnit M T ≫ M.actRight ▷ (S.X ⊗ (𝟙_ C ⊗ T.X)) := by
        simp only [secFreeUnit]; monoidal

/-- The section is a section of the left action of `S` on the free bimodule. -/
theorem secFreeUnit_actLeft (T : Mon C) :
    secFreeUnit M T ≫ (α_ M.X S.X (S.X ⊗ (𝟙_ C ⊗ T.X))).hom ≫
        M.X ◁ ((α_ S.X S.X (𝟙_ C ⊗ T.X)).inv ≫ μ[S.X] ▷ (𝟙_ C ⊗ T.X)) =
      𝟙 (M.X ⊗ (S.X ⊗ (𝟙_ C ⊗ T.X))) := by
  calc secFreeUnit M T ≫ (α_ M.X S.X (S.X ⊗ (𝟙_ C ⊗ T.X))).hom ≫
        M.X ◁ ((α_ S.X S.X (𝟙_ C ⊗ T.X)).inv ≫ μ[S.X] ▷ (𝟙_ C ⊗ T.X))
      = 𝟙 _ ⊗≫ M.X ◁ ((S.X ◁ η[S.X] ≫ μ[S.X]) ▷ (𝟙_ C ⊗ T.X)) ⊗≫ 𝟙 _ := by
        simp only [secFreeUnit]; monoidal
    _ = 𝟙 _ ⊗≫ M.X ◁ ((ρ_ S.X).hom ▷ (𝟙_ C ⊗ T.X)) ⊗≫ 𝟙 _ := by rw [MonObj.mul_one]
    _ = 𝟙 (M.X ⊗ (S.X ⊗ (𝟙_ C ⊗ T.X))) := by monoidal

end Right

section Main

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The tensor product of the free bimodule on the unit object with a bimodule `N` is the
bimodule induced from `N` on the left: `(R ⊗ S) ⊗_S N ≅ R ⊗ N`. -/
theorem nonempty_free_unit_tensorBimod_iso (R : Mon C) {S T : Mon C} (N : Bimod S T) :
    Nonempty ((free R S (𝟙_ C)).tensorBimod N ≅ inducedLeft R N) :=
  nonempty_tensorBimod_iso_of_section_right (free R S (𝟙_ C)) N (inducedLeft R N)
    (freeUnitAct N R) (freeUnitIns N R) (freeUnitSec N R)
    (freeUnitAct_balanced N R) (freeUnitAct_actLeft N R) (freeUnitAct_actRight N R)
    (freeUnitIns_actLeft N R) (freeUnitIns_actRight N R) (freeUnitIns_freeUnitAct N R)
    (freeUnitAct_freeUnitIns N R) (freeUnitSec_actRight N R)

/-- The tensor product of a bimodule `M` with the free bimodule on the unit object is the
bimodule induced from `M` on the right: `M ⊗_S (S ⊗ T) ≅ M ⊗ T`. -/
theorem nonempty_tensorBimod_free_unit_iso {R S : Mon C} (M : Bimod R S) (T : Mon C) :
    Nonempty (M.tensorBimod (free S T (𝟙_ C)) ≅ inducedRight M T) :=
  TensorCat.Bimod.nonempty_tensorBimod_iso M (free S T (𝟙_ C)) (inducedRight M T)
    (actFreeUnit M T) (insFreeUnit M T) (secFreeUnit M T)
    (actFreeUnit_balanced M T) (actFreeUnit_actLeft M T) (actFreeUnit_actRight M T)
    (insFreeUnit_actLeft M T) (insFreeUnit_actRight M T) (insFreeUnit_actFreeUnit M T)
    (actFreeUnit_insFreeUnit M T) (secFreeUnit_actLeft M T)

end Main

end Bimod

namespace TensorCat

variable {𝔇 : Type u} [Category.{v} 𝔇] [MonoidalCategory 𝔇] [HasCoequalizers 𝔇]
  [∀ X : 𝔇, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : 𝔇, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The free bimodule on the underlying object of a bimodule `N` is the tensor product of `N`,
on both sides, with the free bimodule on the unit object:
`𝔅 ⊗ N ⊗ 𝔅 ≅ (𝔅 ⊗ 𝔅) ⊗_𝔅 N ⊗_𝔅 (𝔅 ⊗ 𝔅)`. -/
theorem BimodCatB.nonempty_free_unit_tensor_tensor_iso (𝔅 : Mon 𝔇) (N : BimodCatB 𝔅) :
    Nonempty ((show BimodCatB 𝔅 from Bimod.free 𝔅 𝔅 (𝟙_ 𝔇)) ⊗ N ⊗
        (show BimodCatB 𝔅 from Bimod.free 𝔅 𝔅 (𝟙_ 𝔇)) ≅
      (show BimodCatB 𝔅 from Bimod.free 𝔅 𝔅 N.X)) := by
  obtain ⟨e₁⟩ : Nonempty (N ⊗ (show BimodCatB 𝔅 from Bimod.free 𝔅 𝔅 (𝟙_ 𝔇)) ≅
      (show BimodCatB 𝔅 from Bimod.inducedRight (show Bimod 𝔅 𝔅 from N) 𝔅)) :=
    Bimod.nonempty_tensorBimod_free_unit_iso (show Bimod 𝔅 𝔅 from N) 𝔅
  obtain ⟨e₂⟩ : Nonempty ((show BimodCatB 𝔅 from Bimod.free 𝔅 𝔅 (𝟙_ 𝔇)) ⊗
      (show BimodCatB 𝔅 from Bimod.inducedRight (show Bimod 𝔅 𝔅 from N) 𝔅) ≅
      (show BimodCatB 𝔅 from Bimod.free 𝔅 𝔅 N.X)) :=
    Bimod.nonempty_free_unit_tensorBimod_iso 𝔅 (Bimod.inducedRight (show Bimod 𝔅 𝔅 from N) 𝔅)
  exact ⟨whiskerLeftIso _ e₁ ≪≫ e₂⟩

end TensorCat
