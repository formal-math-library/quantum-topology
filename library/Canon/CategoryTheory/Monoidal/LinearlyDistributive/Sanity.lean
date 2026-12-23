import Canon.CategoryTheory.Monoidal.LinearlyDistributive
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Category.FGModuleCat.Basic

universe v u

open CategoryTheory MonoidalCategory

namespace LinearlyDistributiveSanity

/-- The par of a monoidal category equal to its tensor. -/
abbrev parSelf (C : Type u) [Category.{v} C] [MonoidalCategory C] : HasPar C :=
  ⟨inferInstance⟩

/-- The degenerate linearly distributive structure of a monoidal category, with the par
equal to the tensor and the linear distributions the associators. -/
abbrev ofMonoidal (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    letI := parSelf C; LinearlyDistributiveCategory C :=
  letI := parSelf C; {
  distL X Y Z := (α_ X Y Z).inv
  distR X Y Z := (α_ X Y Z).hom
  distL_natural := by intros; dsimp only [par, parHom]; monoidal
  distR_natural := by intros; dsimp only [par, parHom]; monoidal
  distL_leftUnitor := by intros; dsimp only [par, parHom]; monoidal
  distL_parRightUnitor := by intros; dsimp only [par, parHom, parUnit, parRightUnitor]; monoidal
  distR_rightUnitor := by intros; dsimp only [par, parHom]; monoidal
  distR_parLeftUnitor := by intros; dsimp only [par, parHom, parUnit, parLeftUnitor]; monoidal
  distL_associator := by intros; dsimp only [par, parHom]; monoidal
  distL_parAssociator := by intros; dsimp only [par, parHom, parAssociator]; monoidal
  distR_associator := by intros; dsimp only [par, parHom]; monoidal
  distR_parAssociator := by intros; dsimp only [par, parHom, parAssociator]; monoidal
  distL_distR := by intros; dsimp only [par, parHom]; monoidal
  distR_distL := by intros; dsimp only [par, parHom, parAssociator]; monoidal }

/-- Agreement: every monoidal category is linearly distributive, with par equal to tensor and
the linear distributions given by the associator. -/
theorem nonempty_of_monoidal (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    letI := parSelf C; Nonempty (LinearlyDistributiveCategory C) :=
  ⟨ofMonoidal C⟩

/-- In the degenerate model on the non-commutative monoid `FreeMonoid Bool`, the par `X ⅋ Y` is
the tensor `X ⊗ Y` in the same order (it is not the reversed product). -/
theorem discrete_par_eq :
    letI := parSelf (Discrete (FreeMonoid Bool))
    (Discrete.mk (FreeMonoid.of true) ⅋ Discrete.mk (FreeMonoid.of false)) =
      Discrete.mk (FreeMonoid.of true * FreeMonoid.of false) :=
  rfl

/-- The thin monoidal structure on the poset `Bool` given by a monotone associative
operation with a two-sided unit. -/
abbrev boolMonoidal (op : Bool → Bool → Bool) (e : Bool)
    (mono : ∀ a a' b b', a ≤ a' → b ≤ b' → op a b ≤ op a' b')
    (assoc : ∀ a b c, op (op a b) c = op a (op b c)) (lu : ∀ a, op e a = a)
    (ru : ∀ a, op a e = a) : MonoidalCategory Bool where
  tensorObj := op
  whiskerLeft a _ _ f := homOfLE (mono _ _ _ _ le_rfl (leOfHom f))
  whiskerRight f b := homOfLE (mono _ _ _ _ (leOfHom f) le_rfl)
  tensorHom f g := homOfLE (mono _ _ _ _ (leOfHom f) (leOfHom g))
  tensorUnit := e
  associator a b c := eqToIso (assoc a b c)
  leftUnitor a := eqToIso (lu a)
  rightUnitor a := eqToIso (ru a)
  tensorHom_def := by intros; exact Subsingleton.elim _ _
  id_tensorHom_id := by intros; exact Subsingleton.elim _ _
  tensorHom_comp_tensorHom := by intros; exact Subsingleton.elim _ _
  whiskerLeft_id := by intros; exact Subsingleton.elim _ _
  id_whiskerRight := by intros; exact Subsingleton.elim _ _
  associator_naturality := by intros; exact Subsingleton.elim _ _
  leftUnitor_naturality := by intros; exact Subsingleton.elim _ _
  rightUnitor_naturality := by intros; exact Subsingleton.elim _ _
  pentagon := by intros; exact Subsingleton.elim _ _
  triangle := by intros; exact Subsingleton.elim _ _

/-- Conjunction as the tensor on `Bool`. -/
abbrev boolAnd : MonoidalCategory Bool :=
  boolMonoidal (· && ·) true (by decide) (by decide) (by decide) (by decide)

/-- Disjunction as the par on `Bool`. -/
abbrev boolOr : MonoidalCategory Bool :=
  boolMonoidal (· || ·) false (by decide) (by decide) (by decide) (by decide)

attribute [local instance] boolAnd

/-- Disjunction as the par on `Bool`, given separately from the structure. -/
abbrev boolPar : HasPar Bool := ⟨boolOr⟩

attribute [local instance] boolPar

/-- The lattice `Bool` with `⊗ = ∧` and `⅋ = ∨` is linearly distributive. -/
abbrev boolLDC : LinearlyDistributiveCategory Bool where
  distL X Y Z := homOfLE (by revert X Y Z; decide)
  distR X Y Z := homOfLE (by revert X Y Z; decide)
  distL_natural := by intros; exact Subsingleton.elim _ _
  distR_natural := by intros; exact Subsingleton.elim _ _
  distL_leftUnitor := by intros; exact Subsingleton.elim _ _
  distL_parRightUnitor := by intros; exact Subsingleton.elim _ _
  distR_rightUnitor := by intros; exact Subsingleton.elim _ _
  distR_parLeftUnitor := by intros; exact Subsingleton.elim _ _
  distL_associator := by intros; exact Subsingleton.elim _ _
  distL_parAssociator := by intros; exact Subsingleton.elim _ _
  distR_associator := by intros; exact Subsingleton.elim _ _
  distR_parAssociator := by intros; exact Subsingleton.elim _ _
  distL_distR := by intros; exact Subsingleton.elim _ _
  distR_distL := by intros; exact Subsingleton.elim _ _

attribute [local instance] boolLDC

/-- In the lattice model the par is a different operation from the tensor: `true ⅋ false` is
`true` while `true ⊗ false` is `false`, and the par unit is `false`. -/
theorem bool_par_ne_tensor :
    (true ⅋ false : Bool) ≠ true ⊗ false ∧ parUnit Bool = false := by
  decide

/-- Characterisation: in the lattice model `δL` has the type
`X ⊗ (Y ⅋ Z) ⟶ (X ⊗ Y) ⅋ Z` with `⊗` the ambient tensor `∧` (the instance
`boolAnd`), not the par: the ascription is checked for variables `X Y Z`, where
`X ∧ (Y ∨ Z)` and `X ∨ (Y ∨ Z)` are not definitionally equal. -/
theorem bool_distL_type (X Y Z : Bool) :
    (LinearlyDistributiveCategory.distL X Y Z : X ⊗ (Y ⅋ Z) ⟶ (X ⊗ Y) ⅋ Z) =
      homOfLE (by revert X Y Z; decide) :=
  Subsingleton.elim _ _

/-- Non-instance: with the roles swapped (tensor `∨`, par `∧`) `Bool` carries no linearly
distributive structure, since `δL` would give
`true ∨ (false ∧ false) ≤ (true ∨ false) ∧ false`, that is `true ≤ false`. -/
theorem bool_swapped_not_ldc :
    ¬ Nonempty (@LinearlyDistributiveCategory Bool _ boolOr ⟨boolAnd⟩) := by
  rintro ⟨L⟩
  exact absurd (leOfHom (@LinearlyDistributiveCategory.distL Bool _ boolOr ⟨boolAnd⟩ L
    true false false)) (by decide)

/-- Non-instance: the converse distribution `(X ⊗ Y) ⅋ Z ⟶ X ⊗ (Y ⅋ Z)` is not present in
every linearly distributive category: the lattice `Bool` with `⊗ = ∧`, `⅋ = ∨` carries a
linearly distributive structure (built here in place), and
`(false ∧ true) ∨ true = true ≰ false`. The
structure enters through its existence for this tensor and par; the missing converse is then a
property of the lattice, not of the structure's fields. -/
theorem bool_no_converse_distL : ∃ _ : LinearlyDistributiveCategory Bool,
    ¬ ∀ X Y Z : Bool, Nonempty ((X ⊗ Y) ⅋ Z ⟶ X ⊗ (Y ⅋ Z)) := by
  refine ⟨{ distL := fun X Y Z => homOfLE (by revert X Y Z; decide)
            distR := fun X Y Z => homOfLE (by revert X Y Z; decide)
            distL_natural := by intros; exact Subsingleton.elim _ _
            distR_natural := by intros; exact Subsingleton.elim _ _
            distL_leftUnitor := by intros; exact Subsingleton.elim _ _
            distL_parRightUnitor := by intros; exact Subsingleton.elim _ _
            distR_rightUnitor := by intros; exact Subsingleton.elim _ _
            distR_parLeftUnitor := by intros; exact Subsingleton.elim _ _
            distL_associator := by intros; exact Subsingleton.elim _ _
            distL_parAssociator := by intros; exact Subsingleton.elim _ _
            distR_associator := by intros; exact Subsingleton.elim _ _
            distR_parAssociator := by intros; exact Subsingleton.elim _ _
            distL_distR := by intros; exact Subsingleton.elim _ _
            distR_distL := by intros; exact Subsingleton.elim _ _
          }, fun h => ?_⟩
  obtain ⟨f⟩ := h false true true
  exact absurd (leOfHom f) (by decide)

/-- Model: the par of `FdVect_ℚ = FGModuleCat ℚ` (finite-dimensional rational vector spaces),
taken equal to its tensor product `⊗_ℚ`. The carrier is not thin (`fdVect_not_thin`). The
limitation is that the par coincides with the tensor (`fdVect_par_eq_tensor`). This is the
compact case of a linearly distributive category, so the converse distribution is also present
here. The lattice model `boolPar`/`boolLDC` is the one where it is absent
(`bool_no_converse_distL`).
Selinger, A survey of graphical languages for monoidal categories, §9, p.58. -/
abbrev fdVectPar : HasPar (FGModuleCat.{0, 0} ℚ) := parSelf (FGModuleCat.{0, 0} ℚ)

/-- Model: `FdVect_ℚ` with par equal to tensor and both linear distributions given by the
associator (`ofMonoidal`). It is not thin, and its tensors coincide (see `fdVectPar`).
Selinger, A survey of graphical languages for monoidal categories, §9, p.58. -/
abbrev fdVectLDC : @LinearlyDistributiveCategory (FGModuleCat.{0, 0} ℚ) _ _ fdVectPar :=
  ofMonoidal (FGModuleCat.{0, 0} ℚ)

/-- Limitation of the model `fdVectPar`: its par is the tensor. -/
theorem fdVect_par_eq_tensor (X Y : FGModuleCat.{0, 0} ℚ) :
    @par (FGModuleCat.{0, 0} ℚ) _ fdVectPar X Y = X ⊗ Y :=
  rfl

/-- Test (non-thinness of the carrier of `fdVectPar`): the two coordinate projections
`ℚ² → ℚ` are distinct morphisms of `FdVect_ℚ`, so its hom-sets are not subsingletons
(unlike those of the lattice model `Bool`). -/
theorem fdVect_not_thin :
    FGModuleCat.ofHom (LinearMap.proj (0 : Fin 2) : (Fin 2 → ℚ) →ₗ[ℚ] ℚ) ≠
      FGModuleCat.ofHom (LinearMap.proj 1) := fun h => by
  have h1 := congrArg (fun f => f.hom.hom ![(1 : ℚ), 0]) h
  change ![(1 : ℚ), 0] 0 = ![(1 : ℚ), 0] 1 at h1
  simp at h1

open Opposite LinearlyDistributiveCategory in
/-- Duality: for every linearly distributive `C`, `Cᵒᵖ` with the tensor and the par exchanged
(its tensor is the par of `C`, its par the tensor of `C`) is linearly distributive, the left
distribution of `Cᵒᵖ` being the right distribution of `C` and conversely; each of the twelve
laws of `Cᵒᵖ` is proved from its mirror law of `C`. What this shows: THE LIST OF TWELVE LAWS IS
CLOSED UNDER THE MIRROR SYMMETRY. It is NOT evidence that each law is the paper's: it speaks
against a single slip, not for the transcription. At the models of this file the row reads thin
(`Bool`) or with the par equal to the tensor (`ofMonoidal`). -/
theorem op_linearlyDistributive (C : Type u) [Category.{v} C] [MonoidalCategory C] [HasPar C]
    [LinearlyDistributiveCategory C] :
    ∃ L : @LinearlyDistributiveCategory Cᵒᵖ _ (@monoidalCategoryOp C _ HasPar.parMonoidal)
        ⟨monoidalCategoryOp⟩,
      (∀ X Y Z : C, L.distL (op X) (op Y) (op Z) = (distR X Y Z).op) ∧
        ∀ X Y Z : C, L.distR (op X) (op Y) (op Z) = (distL X Y Z).op := by
  have parHom_comp_parHom : ∀ (X₁ Y₁ Z₁ X₂ Y₂ Z₂ : C)
      (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (g₁ : Y₁ ⟶ Z₁) (g₂ : Y₂ ⟶ Z₂),
      (f₁ ⅋ₘ f₂) ≫ (g₁ ⅋ₘ g₂) = (f₁ ≫ g₁) ⅋ₘ (f₂ ≫ g₂) :=
    fun _ _ _ _ _ _ f₁ f₂ g₁ g₂ =>
      (HasPar.parMonoidal (C := C)).tensorHom_comp_tensorHom f₁ f₂ g₁ g₂
  have id_parHom_id : ∀ (X Y : C), (𝟙 X ⅋ₘ 𝟙 Y) = 𝟙 (X ⅋ Y) :=
    fun X Y => (HasPar.parMonoidal (C := C)).id_tensorHom_id X Y
  let parWhiskerLeft : ∀ (X : C) {Y Z : C} (_ : Y ⟶ Z), (X ⅋ Y ⟶ X ⅋ Z) :=
    fun X {_ _} f => (HasPar.parMonoidal (C := C)).whiskerLeft X f
  let parWhiskerRight : ∀ {X Y : C} (_ : X ⟶ Y) (Z : C), (X ⅋ Z ⟶ Y ⅋ Z) :=
    fun {_ _} f Z => (HasPar.parMonoidal (C := C)).whiskerRight f Z
  have parWhiskerLeft_eq : ∀ (X Y Z : C) (f : Y ⟶ Z),
      parWhiskerLeft X f = (𝟙 X ⅋ₘ f) :=
    fun X _ _ f => (@MonoidalCategory.id_tensorHom C _ HasPar.parMonoidal X _ _ f).symm
  have parWhiskerRight_eq : ∀ (X Y : C) (f : X ⟶ Y) (Z : C),
      parWhiskerRight f Z = (f ⅋ₘ 𝟙 Z) :=
    fun _ _ f Z => (@MonoidalCategory.tensorHom_id C _ HasPar.parMonoidal _ _ f Z).symm
  let T : MonoidalCategory Cᵒᵖ := @monoidalCategoryOp C _ HasPar.parMonoidal
  let P : HasPar Cᵒᵖ := ⟨monoidalCategoryOp⟩
  refine ⟨{ distL := fun X Y Z => (distR X.unop Y.unop Z.unop).op
            distR := fun X Y Z => (distL X.unop Y.unop Z.unop).op
            distL_natural := fun f g h =>
              Quiver.Hom.unop_inj (distR_natural f.unop g.unop h.unop).symm
            distR_natural := fun f g h =>
              Quiver.Hom.unop_inj (distL_natural f.unop g.unop h.unop).symm
            distL_leftUnitor := fun Y Z => Quiver.Hom.unop_inj ?_
            distL_parRightUnitor := fun X Y => Quiver.Hom.unop_inj ?_
            distR_rightUnitor := fun X Y => Quiver.Hom.unop_inj ?_
            distR_parLeftUnitor := fun Y Z => Quiver.Hom.unop_inj ?_
            distL_associator := fun W X Y Z => Quiver.Hom.unop_inj ?_
            distL_parAssociator := fun W X Y Z => Quiver.Hom.unop_inj ?_
            distR_associator := fun W X Y Z => Quiver.Hom.unop_inj ?_
            distR_parAssociator := fun W X Y Z => Quiver.Hom.unop_inj ?_
            distL_distR := fun W X Y Z => Quiver.Hom.unop_inj ?_
            distR_distL := fun W X Y Z => Quiver.Hom.unop_inj ?_ },
    fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  ·
    change ((parLeftUnitor Y.unop).inv ⊗ₘ 𝟙 Z.unop) ≫ distR (parUnit C) Y.unop Z.unop =
      (parLeftUnitor (Y.unop ⊗ Z.unop)).inv
    rw [tensorHom_id, ← cancel_mono (parLeftUnitor (Y.unop ⊗ Z.unop)).hom, Category.assoc,
      distR_parLeftUnitor, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, Iso.inv_hom_id]
  ·
    change (ρ_ (X.unop ⅋ Y.unop)).inv ≫ distR X.unop Y.unop (𝟙_ C) =
      parWhiskerLeft X.unop (ρ_ Y.unop).inv
    rw [parWhiskerLeft_eq, Iso.inv_comp_eq, ← distR_rightUnitor, Category.assoc,
      parHom_comp_parHom, Category.comp_id, Iso.hom_inv_id, id_parHom_id, Category.comp_id]
  ·
    change (𝟙 X.unop ⊗ₘ (parRightUnitor Y.unop).inv) ≫ distL X.unop Y.unop (parUnit C) =
      (parRightUnitor (X.unop ⊗ Y.unop)).inv
    rw [id_tensorHom, ← cancel_mono (parRightUnitor (X.unop ⊗ Y.unop)).hom, Category.assoc,
      distL_parRightUnitor, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, Iso.inv_hom_id]
  ·
    change (λ_ (Y.unop ⅋ Z.unop)).inv ≫ distL (𝟙_ C) Y.unop Z.unop =
      parWhiskerRight (λ_ Y.unop).inv Z.unop
    rw [parWhiskerRight_eq, Iso.inv_comp_eq, ← distL_leftUnitor, Category.assoc,
      parHom_comp_parHom, Category.comp_id, Iso.hom_inv_id, id_parHom_id, Category.comp_id]
  ·
    change ((parAssociator W.unop X.unop Y.unop).inv ⊗ₘ 𝟙 Z.unop) ≫
        distR (W.unop ⅋ X.unop) Y.unop Z.unop =
      (distR W.unop (X.unop ⅋ Y.unop) Z.unop ≫
        parWhiskerLeft W.unop (distR X.unop Y.unop Z.unop)) ≫
        (parAssociator W.unop X.unop (Y.unop ⊗ Z.unop)).inv
    rw [tensorHom_id, parWhiskerLeft_eq, Category.assoc]
    exact distR_parAssociator W.unop X.unop Y.unop Z.unop
  ·
    change distR W.unop X.unop (Y.unop ⊗ Z.unop) ≫
        parWhiskerLeft W.unop (α_ X.unop Y.unop Z.unop).inv =
      ((α_ (W.unop ⅋ X.unop) Y.unop Z.unop).inv ≫ (distR W.unop X.unop Y.unop ⊗ₘ 𝟙 Z.unop)) ≫
        distR W.unop (X.unop ⊗ Y.unop) Z.unop
    rw [tensorHom_id, parWhiskerLeft_eq, Category.assoc, Iso.eq_inv_comp, ← Category.assoc,
      ← distR_associator]
    simp only [Category.assoc, parHom_comp_parHom, Category.comp_id, Iso.hom_inv_id,
      id_parHom_id]
  ·
    change ((𝟙 W.unop ⊗ₘ (parAssociator X.unop Y.unop Z.unop).inv) ≫
        distL W.unop (X.unop ⅋ Y.unop) Z.unop) ≫
        parWhiskerRight (distL W.unop X.unop Y.unop) Z.unop =
      distL W.unop X.unop (Y.unop ⅋ Z.unop) ≫ (parAssociator (W.unop ⊗ X.unop) Y.unop Z.unop).inv
    rw [id_tensorHom, parWhiskerRight_eq, Iso.eq_comp_inv]
    simp only [Category.assoc]
    rw [← distL_parAssociator, ← Category.assoc, ← whiskerLeft_comp, Iso.inv_hom_id,
      whiskerLeft_id, Category.id_comp]
  ·
    change distL (W.unop ⊗ X.unop) Y.unop Z.unop ≫
        parWhiskerRight (α_ W.unop X.unop Y.unop).hom Z.unop =
      ((α_ W.unop X.unop (Y.unop ⅋ Z.unop)).hom ≫ (𝟙 W.unop ⊗ₘ distL X.unop Y.unop Z.unop)) ≫
        distL W.unop (X.unop ⊗ Y.unop) Z.unop
    rw [id_tensorHom, parWhiskerRight_eq, Category.assoc]
    exact distL_associator W.unop X.unop Y.unop Z.unop
  ·
    change (distR W.unop X.unop (Y.unop ⅋ Z.unop) ≫
        parWhiskerLeft W.unop (distL X.unop Y.unop Z.unop)) ≫
        (parAssociator W.unop (X.unop ⊗ Y.unop) Z.unop).inv =
      distL (W.unop ⅋ X.unop) Y.unop Z.unop ≫
        parWhiskerRight (distR W.unop X.unop Y.unop) Z.unop
    rw [parWhiskerLeft_eq, parWhiskerRight_eq, Iso.comp_inv_eq, Category.assoc]
    exact (distR_distL W.unop X.unop Y.unop Z.unop).symm
  ·
    change ((α_ W.unop (X.unop ⅋ Y.unop) Z.unop).inv ≫ (distL W.unop X.unop Y.unop ⊗ₘ 𝟙 Z.unop)) ≫
        distR (W.unop ⊗ X.unop) Y.unop Z.unop =
      (𝟙 W.unop ⊗ₘ distR X.unop Y.unop Z.unop) ≫ distL W.unop X.unop (Y.unop ⊗ Z.unop)
    rw [tensorHom_id, id_tensorHom, Category.assoc, Iso.inv_comp_eq]
    exact (distL_distR W.unop X.unop Y.unop Z.unop).symm

/-- No boxes. -/
abbrev σ₀ : Empty → List (TwoTensorFormula Bool) × List (TwoTensorFormula Bool) :=
  fun e => e.elim

/-- The atom `A`. -/
abbrev fA : TwoTensorFormula Bool := .atom false

/-- The atom `B`. -/
abbrev fB : TwoTensorFormula Bool := .atom true

/-- Selinger's well-formed diagram, a tensor elimination followed by a tensor
introduction, `A ⊗ B → A, B → A ⊗ B`. -/
abbrev eta : TwoTensorCircuit σ₀ where
  Node := Fin 2
  Wire := Fin 4
  kind := ![.tensorElim fA fB, .tensorIntro fA fB]
  label := ![.tensor fA fB, fA, fB, .tensor fA fB]
  src := ![none, some (0, 0), some (0, 1), some (1, 0)]
  tgt := ![some (0, 0), some (1, 0), some (1, 1), none]
  src_injective := by decide
  tgt_injective := by decide
  src_label := by decide
  tgt_label := by decide
  src_full := by decide
  tgt_full := by decide

/-- Selinger's ill-formed diagram, a par elimination followed by a tensor introduction,
`A ⅋ B → A, B → A ⊗ B`. -/
abbrev parTensor : TwoTensorCircuit σ₀ where
  Node := Fin 2
  Wire := Fin 4
  kind := ![.parElim fA fB, .tensorIntro fA fB]
  label := ![.par fA fB, fA, fB, .tensor fA fB]
  src := ![none, some (0, 0), some (0, 1), some (1, 0)]
  tgt := ![some (0, 0), some (1, 0), some (1, 1), none]
  src_injective := by decide
  tgt_injective := by decide
  src_label := by decide
  tgt_label := by decide
  src_full := by decide
  tgt_full := by decide

/-- A tensor cut followed by a tensor introduction,
`A, B → A ⊗ B → A, B → A ⊗ B`. -/
abbrev cutRedex : TwoTensorCircuit σ₀ where
  Node := Fin 3
  Wire := Fin 6
  kind := ![.tensorIntro fA fB, .tensorElim fA fB, .tensorIntro fA fB]
  label := ![fA, fB, .tensor fA fB, fA, fB, .tensor fA fB]
  src := ![none, none, some (0, 0), some (1, 0), some (1, 1), some (2, 0)]
  tgt := ![some (0, 0), some (0, 1), some (1, 0), some (2, 0), some (2, 1), none]
  src_injective := by decide
  tgt_injective := by decide
  src_label := by decide
  tgt_label := by decide
  src_full := by decide
  tgt_full := by decide

/-- A single tensor introduction `A, B → A ⊗ B`. -/
abbrev tensorIntroOnly : TwoTensorCircuit σ₀ where
  Node := Fin 1
  Wire := Fin 3
  kind := ![.tensorIntro fA fB]
  label := ![fA, fB, .tensor fA fB]
  src := ![none, none, some (0, 0)]
  tgt := ![some (0, 0), some (0, 1), none]
  src_injective := by decide
  tgt_injective := by decide
  src_label := by decide
  tgt_label := by decide
  src_full := by decide
  tgt_full := by decide

/-- Selinger's cut elimination: removing the tensor introduction / elimination pair joins `A` to
port 0 and `B` to port 1 of the remaining tensor introduction. -/
theorem cutRedex_cutStep : cutRedex.CutStep tensorIntroOnly := by
  refine ⟨0, 1, 2, fA, fB, .inl ⟨rfl, rfl⟩, rfl, rfl,
    ⟨fun _ => ⟨2, by decide⟩, fun _ => 0, by decide, by decide⟩,
    ⟨![⟨0, by decide⟩, ⟨1, by decide⟩, ⟨5, by decide⟩],
      fun v => if v.1 = 0 then 0 else if v.1 = 1 then 1 else 2, by decide, by decide⟩,
    by decide, by decide, by decide, by decide, by decide⟩

/-- Non-instance: the well-formed diagram `A ⊗ B → A, B → A ⊗ B` contains no cut (an
elimination followed by an introduction is not a redex). -/
theorem eta_no_cutStep (D' : TwoTensorCircuit σ₀) : ¬ eta.CutStep D' := by
  rintro ⟨n, m, w, A, B, hk, hs, ht, -⟩
  fin_cases w <;> fin_cases n <;> fin_cases m <;> simp_all

/-- A concrete signature with two generators, `f : A → B` (`false`) and `g : B → A`
(`true`). -/
abbrev σ₁ : Bool → List (TwoTensorFormula Bool) × List (TwoTensorFormula Bool)
  | false => ([fA], [fB])
  | true => ([fB], [fA])

/-- Model: a two-sided circuit over the signature `σ₁` with two tensor nodes, one par node and
one box. The wires go `A, B → A ⊗ B → A, B`, then `f : A → B` on the first wire, then
`B, B → B ⅋ B`. Four links and seven wires (rank 2 by node count).
Selinger, A survey of graphical languages for monoidal categories, §9, pp.58-59. -/
abbrev tensorParBox : TwoTensorCircuit σ₁ where
  Node := Fin 4
  Wire := Fin 7
  kind := ![.tensorIntro fA fB, .tensorElim fA fB, .box false, .parIntro fB fB]
  label := ![fA, fB, .tensor fA fB, fA, fB, fB, .par fB fB]
  src := ![none, none, some (0, 0), some (1, 0), some (1, 1), some (2, 0), some (3, 0)]
  tgt := ![some (0, 0), some (0, 1), some (1, 0), some (2, 0), some (3, 1), some (3, 0), none]
  src_injective := by decide
  tgt_injective := by decide
  src_label := by decide
  tgt_label := by decide
  src_full := by decide
  tgt_full := by decide

/-- Test (rank 2): `tensorParBox` has four links and seven wires, among them a par
introduction and a box. -/
theorem tensorParBox_card :
    Fintype.card tensorParBox.Node = 4 ∧ Fintype.card tensorParBox.Wire = 7 ∧
      tensorParBox.kind 3 = .parIntro fB fB ∧ tensorParBox.kind 2 = .box false := by
  decide

universe w

/-- Adjacency in a switching graph of a circuit with finite decidable links and wires is
decidable. -/
instance (D : TwoTensorCircuit σ₀) [Fintype D.Node] [Fintype D.Wire] [DecidableEq D.Node]
    [DecidableEq D.Wire] (s : D.Node → Fin 2) : DecidableRel (D.switchingGraph s).Adj :=
  fun x y => by dsimp only [TwoTensorCircuit.switchingGraph]; infer_instance

private theorem connected_of_parent {V : Type*} (G : SimpleGraph V) (r : V) (f : V → V) (k : ℕ)
    (hf : ∀ v, f v = v ∨ G.Adj v (f v)) (hk : ∀ v, f^[k] v = r) : G.Connected := by
  have step : ∀ n v, G.Reachable v (f^[n] v) := by
    intro n
    induction n with
    | zero => intro v; exact SimpleGraph.Reachable.refl v
    | succ n ih =>
      intro v
      rw [Function.iterate_succ_apply']
      refine (ih v).trans ?_
      rcases hf (f^[n] v) with h | h
      · rw [h]
      · exact h.reachable
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  exact ⟨r, fun v => by rw [← hk v]; exact (step k v).symm⟩

/-- A spanning tree of each switching graph of `eta`, as a parent map towards the
tensor introduction. -/
def etaParent (s : Fin 2 → Fin 2) : Fin 2 ⊕ Bool × Fin 4 → Fin 2 ⊕ Bool × Fin 4
  | .inl 0 => if s 0 = 0 then .inr (false, 2) else .inr (false, 1)
  | .inl _ => .inl 1
  | .inr (false, 0) => .inr (true, 0)
  | .inr (true, 0) => .inl 0
  | .inr (false, 3) => .inl 1
  | .inr (true, 3) => .inr (false, 3)
  | .inr (false, v) => .inr (true, v)
  | .inr (true, _) => .inl 1

/-- Selinger's well-formed diagram `A ⊗ B → A, B → A ⊗ B` is a proof net. -/
theorem eta_isProofNet : eta.IsProofNet := by
  refine ⟨fun n => ?_, fun s => ?_⟩
  · fin_cases n <;> exact ⟨fA, fB, by simp⟩
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨connected_of_parent _ (.inl 1) (etaParent s) 6 ?_ ?_, ?_⟩
  · revert s; decide
  · revert s; decide
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
    revert s; decide

/-- Selinger's ill-formed diagram `A ⅋ B → A, B → A ⊗ B` is not a proof net (its switching
graph has the cycle through both wires `A` and `B`). -/
theorem parTensor_not_isProofNet : ¬ parTensor.IsProofNet := by
  rintro ⟨-, h⟩
  have hc := ((h fun _ => 0).card_edgeFinset)
  revert hc
  decide

/-- The empty circuit. -/
abbrev emptyCircuit : TwoTensorCircuit σ₀ where
  Node := Empty
  Wire := Empty
  kind := fun e => e.elim
  label := fun e => e.elim
  src := fun e => e.elim
  tgt := fun e => e.elim
  src_injective := fun e => e.elim
  tgt_injective := fun e => e.elim
  src_label := fun e => e.elim
  tgt_label := fun e => e.elim
  src_full := fun e => e.elim
  tgt_full := fun e => e.elim

/-- Degenerate case: the empty circuit (the empty sequent, unprovable without units) is not a
proof net, its switching graph being empty hence not connected. -/
theorem empty_not_isProofNet : ¬ emptyCircuit.IsProofNet := by
  rintro ⟨-, h⟩
  obtain ⟨x⟩ := (h fun e => e.elim).connected.nonempty
  rcases x with e | ⟨-, e⟩ <;> exact e.elim

section NearMisses

/-- Adjacency in a switching graph of a circuit over `σ₁` with finite decidable links and
wires is decidable. -/
local instance switchingGraphDecidableAdj (D : TwoTensorCircuit σ₁) [Fintype D.Node]
    [Fintype D.Wire] [DecidableEq D.Node] [DecidableEq D.Wire] (s : D.Node → Fin 2) :
    DecidableRel (D.switchingGraph s).Adj :=
  fun x y => by dsimp only [TwoTensorCircuit.switchingGraph]; infer_instance

/-- The identity of `A ⅋ B` expanded, a par elimination followed by a par introduction,
`A ⅋ B → A, B → A ⅋ B`. -/
abbrev parEta : TwoTensorCircuit σ₁ where
  Node := Fin 2
  Wire := Fin 4
  kind := ![.parElim fA fB, .parIntro fA fB]
  label := ![.par fA fB, fA, fB, .par fA fB]
  src := ![none, some (0, 0), some (0, 1), some (1, 0)]
  tgt := ![some (0, 0), some (1, 0), some (1, 1), none]
  src_injective := by decide
  tgt_injective := by decide
  src_label := by decide
  tgt_label := by decide
  src_full := by decide
  tgt_full := by decide

/-- The binary mix diagram, a tensor elimination followed by a par introduction,
`A ⊗ B → A, B → A ⅋ B`. -/
abbrev mixDiagram : TwoTensorCircuit σ₁ where
  Node := Fin 2
  Wire := Fin 4
  kind := ![.tensorElim fA fB, .parIntro fA fB]
  label := ![.tensor fA fB, fA, fB, .par fA fB]
  src := ![none, some (0, 0), some (0, 1), some (1, 0)]
  tgt := ![some (0, 0), some (1, 0), some (1, 1), none]
  src_injective := by decide
  tgt_injective := by decide
  src_label := by decide
  tgt_label := by decide
  src_full := by decide
  tgt_full := by decide

/-- A single box, the generator `f : A → B` on its own. -/
abbrev boxOnly : TwoTensorCircuit σ₁ where
  Node := Fin 1
  Wire := Fin 2
  kind := ![.box false]
  label := ![fA, fB]
  src := ![none, some (0, 0)]
  tgt := ![some (0, 0), none]
  src_injective := by decide
  tgt_injective := by decide
  src_label := by decide
  tgt_label := by decide
  src_full := by decide
  tgt_full := by decide

/-- A wire `A → A` through the four unit links: `1` is introduced and absorbed into the
wire, then `⊥` is split off the wire and eliminated. -/
abbrev unitLine : TwoTensorCircuit σ₁ where
  Node := Fin 4
  Wire := Fin 5
  kind := ![.oneIntro, .oneElim fA, .botIntro fA, .botElim]
  label := ![fA, .one, fA, fA, .bot]
  src := ![none, some (0, 0), some (1, 0), some (2, 0), some (2, 1)]
  tgt := ![some (1, 0), some (1, 1), some (2, 0), none, some (3, 0)]
  src_injective := by decide
  tgt_injective := by decide
  src_label := by decide
  tgt_label := by decide
  src_full := by decide
  tgt_full := by decide

/-- A spanning tree of each switching graph of `parEta`, as a parent map towards the
par elimination. -/
def parEtaParent (s : Fin 2 → Fin 2) : Fin 2 ⊕ Bool × Fin 4 → Fin 2 ⊕ Bool × Fin 4
  | .inl 0 => .inl 0
  | .inl _ => if s 1 = 0 then .inr (true, 2) else .inr (true, 1)
  | .inr (false, 0) => .inr (true, 0)
  | .inr (true, 0) => .inl 0
  | .inr (false, 3) => .inl 1
  | .inr (true, 3) => .inr (false, 3)
  | .inr (false, _) => .inl 0
  | .inr (true, v) => .inr (false, v)

/-- The switching graph of `boxOnly` as a path towards the box. -/
def boxParent : Fin 1 ⊕ Bool × Fin 2 → Fin 1 ⊕ Bool × Fin 2
  | .inr (false, 0) => .inr (true, 0)
  | .inr (true, 1) => .inr (false, 1)
  | _ => .inl 0

/-- A spanning tree of the switching graph of `unitLine`, as a parent map towards the
`1`-elimination. -/
def unitParent : Fin 4 ⊕ Bool × Fin 5 → Fin 4 ⊕ Bool × Fin 5
  | .inl 0 => .inr (false, 1)
  | .inl 1 => .inl 1
  | .inl 2 => .inr (true, 2)
  | .inl _ => .inr (true, 4)
  | .inr (false, 0) => .inr (true, 0)
  | .inr (true, 0) => .inl 1
  | .inr (false, 1) => .inr (true, 1)
  | .inr (true, 1) => .inl 1
  | .inr (false, 2) => .inl 1
  | .inr (true, 2) => .inr (false, 2)
  | .inr (false, _) => .inl 2
  | .inr (true, v) => .inr (false, v)

/-- The par identity `A ⅋ B → A, B → A ⅋ B` is a proof net, its par introduction being a switch:
a proof net with a par link, both of its switchings checked. -/
theorem parEta_isProofNet : parEta.IsProofNet := by
  refine ⟨fun n => ?_, fun s => ?_⟩
  · fin_cases n <;> exact ⟨fA, fB, by simp⟩
  · rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨connected_of_parent _ (.inl 0) (parEtaParent s) 6 ?_ ?_, ?_⟩
    · revert s; decide
    · revert s; decide
    · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
      revert s; decide

/-- Near miss: the mix diagram `A ⊗ B → A, B → A ⅋ B` is not a proof net: a non-empty circuit
with two links, both of them switches, which fails the switching criterion (the proof reads the
number of edges of one of its four switching graphs, which is not that of a tree). -/
theorem mixDiagram_not_isProofNet : ¬ mixDiagram.IsProofNet := by
  rintro ⟨-, h⟩
  have hc := (h fun _ => 0).card_edgeFinset
  revert hc
  decide

/-- Borderline witness of the declared exclusion of boxes: no switch link, one switching graph
only; tests the first conjunct of `IsProofNet`. The single box `f : A → B` meets the switching
criterion (its switching graph is a tree) and is not a proof net, because it is not box-free. -/
theorem boxOnly_isTree_not_isProofNet :
    (∀ s, (boxOnly.switchingGraph s).IsTree) ∧ ¬ boxOnly.IsProofNet := by
  have hsw : ∀ (D : TwoTensorCircuit σ₁)
      (_ : ∀ n, (D.kind n).switchesOutputs = false ∧ (D.kind n).switchesInputs = false)
      (s s' : D.Node → Fin 2), D.switchingGraph s = D.switchingGraph s' := by
    intro D h s s'
    have h1 : D.tailLink s = D.tailLink s' := by
      funext v; simp [TwoTensorCircuit.tailLink, h]
    have h2 : D.headLink s = D.headLink s' := by
      funext v; simp [TwoTensorCircuit.headLink, h]
    simp only [TwoTensorCircuit.switchingGraph, h1, h2]
  refine ⟨fun s => ?_, ?_⟩
  · rw [hsw boxOnly (by decide) s (fun _ => 0),
      SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨connected_of_parent _ (.inl 0) boxParent 2 (by decide) (by decide), ?_⟩
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
    decide
  · rintro ⟨h, -⟩
    obtain ⟨A, B, hAB⟩ := h 0
    simp at hAB

/-- Borderline witness of the declared exclusion of units: no switch link, one switching graph
only; tests the first conjunct of `IsProofNet`. The unit wire `A → A` through the four unit links
meets the switching criterion (its switching graph is a tree) and is not a proof net, because it
is not unit-free. -/
theorem unitLine_isTree_not_isProofNet :
    (∀ s, (unitLine.switchingGraph s).IsTree) ∧ ¬ unitLine.IsProofNet := by
  have hsw : ∀ (D : TwoTensorCircuit σ₁)
      (_ : ∀ n, (D.kind n).switchesOutputs = false ∧ (D.kind n).switchesInputs = false)
      (s s' : D.Node → Fin 2), D.switchingGraph s = D.switchingGraph s' := by
    intro D h s s'
    have h1 : D.tailLink s = D.tailLink s' := by
      funext v; simp [TwoTensorCircuit.tailLink, h]
    have h2 : D.headLink s = D.headLink s' := by
      funext v; simp [TwoTensorCircuit.headLink, h]
    simp only [TwoTensorCircuit.switchingGraph, h1, h2]
  refine ⟨fun s => ?_, ?_⟩
  · rw [hsw unitLine (by decide) s (fun _ => 0),
      SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨connected_of_parent _ (.inl 1) unitParent 6 (by decide) (by decide), ?_⟩
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
    decide
  · rintro ⟨h, -⟩
    obtain ⟨A, B, hAB⟩ := h 0
    simp at hAB

end NearMisses

end LinearlyDistributiveSanity
