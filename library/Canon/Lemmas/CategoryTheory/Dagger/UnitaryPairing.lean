/-
Unitary pairings in a dagger pivotal category.
-/
import Canon.CategoryTheory.Dagger.Pivotal
import Canon.Lemmas.CategoryTheory.Dagger.DualUnitary
import Canon.Lemmas.CategoryTheory.PivotalFunctor
import Canon.Lemmas.CategoryTheory.RightDualMap
import Canon.Lemmas.DouglasReutter.Strictification.Pairings
import Canon.Lemmas.Pivotal.DaggerTortile
import Canon.Lemmas.Tangle.Ribbon.Uniqueness

/-!
# Unitary pairings in a dagger pivotal category

In a dagger pivotal category the adjoint of the duality between `ᘁX` and `X` pairs `X` with `ᘁX`.
A pairing of `X` with some object `Y` is unitary if the isomorphism between `Y` and `ᘁX` that
compares it with this one is unitary.  Unitary pairings are closed under tensor products and
adjoints.  The mates of a morphism for two of them and for their adjoints agree, so a choice of
unitary pairings behaves like duals that are compatible with the adjoints.

## Main definitions

* `CategoryTheory.ExactPairing.IsUnitary`: the pairing is unitary.
* `CategoryTheory.Functor.IsUnitaryMonoidal`: the comparison isomorphisms of the monoidal functor
  are unitary.

## Main results

* `CategoryTheory.ExactPairing.IsUnitary.exists_areMates`: the mates of a morphism for two unitary
  pairings and for their adjoints agree.
* `CategoryTheory.ExactPairing.IsUnitary.tensor`, `CategoryTheory.ExactPairing.IsUnitary.dagger`:
  tensor products and adjoints of unitary pairings are unitary.
* `CategoryTheory.ExactPairing.IsUnitary.curl_dagger_coevaluation`: in a dagger tortile category the
  right curl of a unitary pairing is the twist.
* `CategoryTheory.Functor.isPivotal_iff_isUnitary`: such a functor that respects adjoints is pivotal
  if and only if its comparison isomorphisms with duals are unitary.
-/

universe v u

open CategoryTheory MonoidalCategory ExactPairing PivotalCategory ComplementaryLemmas.DaggerDuals
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory

/-- The identification of two equal objects is unitary. -/
theorem IsUnitary.eqToHom {C : Type u} [Category.{v} C] [DaggerCategory C] {X Y : C} (h : X = Y) :
    IsUnitary (eqToHom h) := by
  subst h
  exact IsUnitary.id X

namespace ExactPairing

section Mates

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- Morphisms whose images under a faithful monoidal functor are mates are mates. -/
theorem AreMates.of_map {D : Type*} [Category D] [MonoidalCategory D] {F : C ⥤ D} [F.Monoidal]
    [F.Faithful] {X₁ Y₁ X₂ Y₂ : C} [ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂] {f : X₁ ⟶ X₂}
    {g : Y₂ ⟶ Y₁}
    (h : @AreMates D _ _ (F.obj X₁) (F.obj Y₁) (F.obj X₂) (F.obj Y₂)
      (Functor.Monoidal.mapExactPairing F X₁ Y₁) (Functor.Monoidal.mapExactPairing F X₂ Y₂)
      (F.map f) (F.map g)) : AreMates f g := by
  refine F.map_injective ?_
  change F.obj Y₂ ◁ F.map f ≫ μ F Y₂ X₂ ≫ F.map (ε_ X₂ Y₂) ≫ η F =
    F.map g ▷ F.obj X₁ ≫ μ F Y₁ X₁ ≫ F.map (ε_ X₁ Y₁) ≫ η F at h
  rw [μ_natural_right_assoc, μ_natural_left_assoc, cancel_epi] at h
  rw [← cancel_mono (η F)]
  simpa using h

/-- A morphism from the right partner of a pairing is determined by its composite with the
coevaluation. -/
theorem eq_of_coevaluation_comp {X Y Z : C} [ExactPairing X Y] {u v : Y ⟶ Z}
    (h : η_ X Y ≫ X ◁ u = η_ X Y ≫ X ◁ v) : u = v := by
  have e := congrArg (tensorLeftHomEquiv _ X Y _).symm h
  rwa [tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft,
    tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft, cancel_epi] at e

/-- Two morphisms are mates if they can be exchanged next to the coevaluations. -/
theorem areMates_of_coevaluation_comp {X₁ Y₁ X₂ Y₂ : C} [ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂]
    {f : X₁ ⟶ X₂} {g : Y₂ ⟶ Y₁} (h : η_ X₁ Y₁ ≫ f ▷ Y₁ = η_ X₂ Y₂ ≫ X₂ ◁ g) : AreMates f g := by
  let g' : Y₂ ⟶ Y₁ := @rightAdjointMate C _ _ X₁ X₂ ⟨Y₁⟩ ⟨Y₂⟩ f
  have h' : AreMates f g' := @areMates_rightAdjointMate C _ _ X₁ X₂ ⟨Y₁⟩ ⟨Y₂⟩ f
  rwa [← eq_of_coevaluation_comp ((coevaluation_comp_of_areMates h').symm.trans h)]

variable [DaggerCategory C] [IsDaggerMonoidal C]

/-- The adjoint of the adjoint of a pairing is the pairing. -/
theorem dagger_dagger {X Y : C} (p : ExactPairing X Y) :
    @ExactPairing.dagger C _ _ _ _ Y X (@ExactPairing.dagger C _ _ _ _ X Y p) = p :=
  Pivotal.pairing_ext _ _ (DaggerCategory.dagger_dagger _)

/-- The adjoint of the tensor product of two pairings is the tensor product of their adjoints. -/
theorem dagger_tensor {X Y X' Y' : C} (p : ExactPairing X X') (q : ExactPairing Y Y') :
    @ExactPairing.dagger C _ _ _ _ (X ⊗ Y) (Y' ⊗ X') (@ExactPairing.tensor C _ _ X Y X' Y' p q) =
      @ExactPairing.tensor C _ _ Y' X' Y X (@ExactPairing.dagger C _ _ _ _ Y Y' q)
        (@ExactPairing.dagger C _ _ _ _ X X' p) := by
  apply Pivotal.pairing_ext
  have h := areMates_dagger_tensor X X' Y Y'
  refine Eq.trans ?_ (h.trans ?_)
  · rw [MonoidalCategory.whiskerLeft_id, Category.id_comp]
  · rw [id_whiskerRight, Category.id_comp]

end Mates

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [DaggerCategory C]
  [LeftRigidCategory C]

section Monoidal

variable [IsDaggerMonoidal C]

/-- A pairing of an object `X` is unitary if its comparison with the adjoint of the pairing of `ᘁX`
and `X` is. -/
def IsUnitary {X Y : C} (p : ExactPairing X Y) : Prop :=
  CategoryTheory.IsUnitary (rightDualIso p (adjointPairing X)).hom

/-- A pairing of `X` and `Y` is unitary if and only if the mate `Y ⟶ ᘁX` of the identity of `X`
is. -/
theorem isUnitary_iff {X Y : C} {p : ExactPairing X Y} {u : Y ⟶ (ᘁX : C)}
    (h : @AreMates C _ _ X (ᘁX : C) X Y (adjointPairing X) p (𝟙 X) u) :
    p.IsUnitary ↔ CategoryTheory.IsUnitary u := by
  have h' := @AreMates.ext_right C _ _ X (ᘁX : C) X Y (adjointPairing X) p _ _ _ _ h
    (areMates_rightDualIso_hom p (adjointPairing X)) rfl
  rw [IsUnitary, h']

end Monoidal

variable [PivotalCategory C] [IsDaggerPivotal C]

variable {X Y X' Y' : C} {p : ExactPairing X Y} {p' : ExactPairing X' Y'}

/-- The comparison of a pairing of an object `X` with the adjoint of the pairing of `ᘁX` and `X` is
natural. -/
theorem comp_rightDualIso_adjointPairing (p : ExactPairing X Y) (p' : ExactPairing X' Y')
    {f : X ⟶ X'} {g : Y' ⟶ Y} (h : AreMates f g) :
    g ≫ (rightDualIso p (adjointPairing X)).hom =
      (rightDualIso p' (adjointPairing X')).hom ≫ (ᘁf) := by
  let _ := adjointPairing X
  let _ := adjointPairing X'
  have h₁ := areMates_dagger_leftAdjointMate_dagger f
  rw [dagger_leftAdjointMate IsDaggerPivotal.dagger_coevaluation,
    DaggerCategory.dagger_dagger] at h₁
  exact ((areMates_rightDualIso_hom p (adjointPairing X)).comp h).ext_right
    (h₁.comp (areMates_rightDualIso_hom p' (adjointPairing X')))
    ((Category.id_comp f).trans (Category.comp_id f).symm)

/-- The mates of a morphism for two unitary pairings and for their adjoints agree. -/
theorem IsUnitary.exists_areMates (hp : p.IsUnitary) (hp' : p'.IsUnitary) (f : X ⟶ X') :
    ∃ g : Y' ⟶ Y, AreMates f g ∧
      @AreMates C _ _ Y' X' Y X (ExactPairing.dagger X' Y') (ExactPairing.dagger X Y) g f := by
  have h : AreMates f (@rightAdjointMate C _ _ X X' ⟨Y⟩ ⟨Y'⟩ f) :=
    @areMates_rightAdjointMate C _ _ X X' ⟨Y⟩ ⟨Y'⟩ f
  have h' : AreMates f† (@rightAdjointMate C _ _ X' X ⟨Y'⟩ ⟨Y⟩ f†) :=
    @areMates_rightAdjointMate C _ _ X' X ⟨Y'⟩ ⟨Y⟩ f†
  refine ⟨_, h, ?_⟩
  have e := congrArg (·†) (comp_rightDualIso_adjointPairing p' p h')
  simp only [DaggerCategory.dagger_comp, dagger_leftAdjointMate
    IsDaggerPivotal.dagger_coevaluation, DaggerCategory.dagger_dagger, hp.dagger_hom,
    hp'.dagger_hom] at e
  have e' : (@rightAdjointMate C _ _ X' X ⟨Y'⟩ ⟨Y⟩ f†)† =
      @rightAdjointMate C _ _ X X' ⟨Y⟩ ⟨Y'⟩ f := by
    rw [← cancel_mono (rightDualIso p (adjointPairing X)).hom,
      comp_rightDualIso_adjointPairing p p' h, ← Iso.inv_comp_eq, ← Category.assoc, e,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have h'' := areMates_dagger h'
  rwa [e', DaggerCategory.dagger_dagger] at h''

/-- The dual of a unitary morphism is unitary. -/
theorem isUnitary_leftAdjointMate {f : X ⟶ Y} (h : CategoryTheory.IsUnitary f) :
    CategoryTheory.IsUnitary (ᘁf) := by
  have e := dagger_leftAdjointMate IsDaggerPivotal.dagger_coevaluation f
  constructor
  · rw [e, ← comp_leftAdjointMate, h.dagger_hom_id, leftAdjointMate_id]
  · rw [e, ← comp_leftAdjointMate, h.hom_dagger_id, leftAdjointMate_id]

/-- A pairing that unitary isomorphisms identify with a unitary pairing is unitary. -/
theorem IsUnitary.congr (hp : p.IsUnitary) {f : X ⟶ X'} {g : Y' ⟶ Y}
    (hf : CategoryTheory.IsUnitary f) (hg : CategoryTheory.IsUnitary g)
    (h : AreMates f g) : p'.IsUnitary := by
  have e := comp_rightDualIso_adjointPairing p p' h
  have h' := isUnitary_leftAdjointMate hf
  have e' : (rightDualIso p' (adjointPairing X')).hom =
      g ≫ (rightDualIso p (adjointPairing X)).hom ≫ (ᘁf)† := by
    rw [← Category.assoc, e, Category.assoc, h'.hom_dagger_id, Category.comp_id]
  rw [IsUnitary, e']
  exact hg.comp (hp.comp ⟨by rw [DaggerCategory.dagger_dagger, h'.dagger_hom_id],
    by rw [DaggerCategory.dagger_dagger, h'.hom_dagger_id]⟩)

/-- The adjoint of the pairing of `ᘁX` and `X` is unitary. -/
theorem isUnitary_adjointPairing (X : C) : (adjointPairing X).IsUnitary := by
  have h : @AreMates C _ _ X (ᘁX : C) X (ᘁX : C) (adjointPairing X) (adjointPairing X) (𝟙 X)
      (𝟙 (ᘁX : C)) := by
    unfold AreMates
    rw [MonoidalCategory.whiskerLeft_id, id_whiskerRight]
  exact (isUnitary_iff h).2 (.id _)

/-- The tensor product of two unitary pairings is unitary. -/
theorem IsUnitary.tensor (hp : p.IsUnitary) (hp' : p'.IsUnitary) :
    (@ExactPairing.tensor C _ _ X X' Y Y' p p').IsUnitary := by
  let s := adjointPairing X
  let s' := adjointPairing X'
  let t := adjointPairing (X ⊗ X')
  have hu := isUnitary_leftDualTensorIso (C := C) IsDaggerPivotal.dagger_coevaluation X X'
  have h := @AreMates.inv C _ _ (X ⊗ X') _ (X ⊗ X') _ (@ExactPairing.tensor C _ _ X X' _ _ s s') t
    (Iso.refl _) (leftDualTensorIso X X') ((areMates_id_iff X X').2 hu.dagger_hom)
  refine ((isUnitary_adjointPairing (X ⊗ X')).congr (.id _) hu.inv h).congr
    (f := 𝟙 X ▷ X' ≫ X ◁ 𝟙 X')
    (g := (rightDualIso p' s').hom ▷ Y ≫ (ᘁX' : C) ◁ (rightDualIso p s).hom) ?_ ?_
    ((areMates_rightDualIso_hom p s).whiskerRight.comp
      (areMates_rightDualIso_hom p' s').whiskerLeft)
  · rw [id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.comp_id]
    exact .id _
  · rw [← MonoidalCategory.tensorHom_def]
    exact CategoryTheory.IsUnitary.tensorHom hp' hp

/-- The pairing of the unit object with itself is unitary. -/
theorem isUnitary_exactPairingUnit : (exactPairingUnit (C := C)).IsUnitary := by
  let _ := LeftRigidCategory.leftDual (𝟙_ C)
  have hu := isUnitary_leftDualUnitIso (C := C) IsDaggerPivotal.dagger_coevaluation
  have h := @areMates_dagger C _ _ _ _ _ _ _ _ _ exactPairingUnit _ _
    (areMates_leftDualUnitIso_hom (C := C))
  have e : @ExactPairing.dagger C _ _ _ _ (𝟙_ C) (𝟙_ C) exactPairingUnit = exactPairingUnit :=
    Pivotal.pairing_ext _ _ (IsDaggerMonoidal.isUnitary_rightUnitor (𝟙_ C)).dagger_inv
  rw [e, DaggerCategory.dagger_id] at h
  refine (isUnitary_adjointPairing (𝟙_ C)).congr (.id _) ?_ h
  rw [hu.dagger_hom]
  exact hu.inv

open PivotalUnit in
/-- The isomorphism of an object with its double dual is unitary. -/
theorem _root_.CategoryTheory.PivotalCategory.isUnitary_pivot (X : C) :
    CategoryTheory.IsUnitary (pivot X).hom := by
  let _ (X : C) := PivotalCategory.pairing X
  have h1 := congrArg (·†) (dagger_evaluation X)
  have h2 : η_ X (ᘁX : C) = η_ (ᘁ(ᘁX) : C) (ᘁX : C) ≫ (pivot X).inv ▷ (ᘁX : C) := rfl
  simp only [DaggerCategory.dagger_dagger, h2, DaggerCategory.dagger_comp,
    IsDaggerMonoidal.dagger_whiskerRight, IsDaggerPivotal.dagger_coevaluation] at h1
  have h3 := pivot_whiskerRight_pe X
  rw [pivotUnit_and_unitScalar.2, Category.comp_id, h1] at h3
  have h4 := Pivotal.eq_of_whiskerRight_comp_evaluation_eq h3
  exact .of_hom_dagger_id (by rw [h4, DaggerCategory.dagger_dagger, ← h4, Iso.hom_inv_id])

/-- The adjoint of a unitary pairing is unitary. -/
theorem IsUnitary.dagger (hp : p.IsUnitary) :
    (@ExactPairing.dagger C _ _ _ _ X Y p).IsUnitary := by
  let s := adjointPairing X
  let s' := adjointPairing (ᘁX : C)
  let t := ExactPairing.dagger X (ᘁX : C)
  have h := areMates_dagger (areMates_pivot IsDaggerPivotal.dagger_coevaluation X)
  have hu := isUnitary_pivot X
  rw [DaggerCategory.dagger_id, hu.dagger_hom] at h
  have ht : t.IsUnitary := (isUnitary_adjointPairing (ᘁX : C)).congr (.id _) hu
    (@AreMates.inv C _ _ (ᘁX : C) X (ᘁX : C) (ᘁ(ᘁX) : C) t s' (Iso.refl _) (pivot X).symm h)
  have h' := areMates_dagger (areMates_rightDualIso_hom p s)
  rw [DaggerCategory.dagger_id, hp.dagger_hom] at h'
  exact ht.congr (CategoryTheory.IsUnitary.inv hp) (.id _) h'

/-- In a dagger tortile category the right curl of a unitary pairing is the twist. -/
theorem IsUnitary.curl_dagger_coevaluation {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [DaggerCategory C] [LeftRigidCategory C] [PivotalCategory C] [BraidedCategory C]
    [IsDaggerTortile C] {X Y : C} {p : ExactPairing X Y} (hp : p.IsUnitary) :
    ExactPairing.curl (η_ X Y)† = braidedTwist X := by
  let s := adjointPairing X
  have hη : η_ X Y ≫ (𝟙 X ⊗ₘ (rightDualIso p s).hom) = η_ X (ᘁX : C) := by
    have h := coevaluation_comp_of_areMates (areMates_rightDualIso_hom p s)
    rw [id_whiskerRight, Category.comp_id] at h
    rw [id_tensorHom, h]
  have he : (𝟙 X ⊗ₘ (rightDualIso p s).hom) ≫ (η_ X (ᘁX : C))† = (η_ X Y)† := by
    rw [← hη, DaggerCategory.dagger_comp,
      reassoc_of% ((CategoryTheory.IsUnitary.id X).tensorHom hp).hom_dagger_id]
  have h := ExactPairing.curl_naturality (𝟙 X) (rightDualIso p s).hom hη (η_ X (ᘁX : C))†
  rw [he, Category.comp_id, Category.id_comp] at h
  have hs : (η_ X (ᘁX : C))† = ε_ (ᘁX : C) X := DaggerCategory.dagger_dagger _
  have ht := braidedTwist_eq_rightPartialTrace X
  rw [pairing_eq_dagger] at ht
  rw [h, hs, ht]
  rfl

end ExactPairing

namespace Functor

variable {C : Type*} [Category C] [MonoidalCategory C] {D : Type*} [Category D] [MonoidalCategory D]
  [DaggerCategory D]

/-- The comparison isomorphisms of the monoidal functor with unit and tensor product are unitary. -/
class IsUnitaryMonoidal (F : C ⥤ D) [F.Monoidal] : Prop where
  isUnitary_ε : CategoryTheory.IsUnitary (ε F)
  isUnitary_μ (X Y : C) : CategoryTheory.IsUnitary (μ F X Y)

namespace IsUnitaryMonoidal

variable (F : C ⥤ D) [F.Monoidal] [F.IsUnitaryMonoidal]

theorem dagger_ε : (ε F)† = η F :=
  isUnitary_ε.dagger_hom (e := Functor.Monoidal.εIso F)

theorem dagger_δ (X Y : C) : (δ F X Y)† = μ F X Y :=
  (isUnitary_μ X Y).dagger_inv (e := Functor.Monoidal.μIso F X Y)

end IsUnitaryMonoidal

open IsUnitaryMonoidal

variable [DaggerCategory C] (F : C ⥤ D) [F.Monoidal] [F.IsUnitaryMonoidal]
  (hF : ∀ {X Y : C} (f : X ⟶ Y), F.map f† = (F.map f)†)

include hF

/-- The adjoint of the image of a pairing is the image of the adjoint. -/
theorem dagger_mapExactPairing [IsDaggerMonoidal C] [IsDaggerMonoidal D] {X Y : C}
    (p : ExactPairing X Y) :
    @ExactPairing.dagger D _ _ _ _ _ _ (Functor.Monoidal.mapExactPairing F X Y) =
      @Functor.Monoidal.mapExactPairing _ _ _ _ _ _ F _ Y X (ExactPairing.dagger X Y) := by
  apply Pivotal.pairing_ext
  change (ε F ≫ F.map (η_ X Y) ≫ δ F X Y)† = μ F X Y ≫ F.map (η_ X Y)† ≫ η F
  rw [DaggerCategory.dagger_comp, DaggerCategory.dagger_comp, dagger_ε, dagger_δ, hF,
    Category.assoc]

/-- A monoidal functor that respects adjoints and has unitary comparison isomorphisms is pivotal if
and only if its comparison isomorphisms with duals are unitary. -/
theorem isPivotal_iff_isUnitary [LeftRigidCategory C] [PivotalCategory C] [IsDaggerPivotal C]
    [LeftRigidCategory D] [PivotalCategory D] [IsDaggerPivotal D] :
    F.IsPivotal ↔ ∀ X, CategoryTheory.IsUnitary (F.mapLeftDualIso X).hom := by
  rw [Functor.isPivotal_iff_evaluation]
  refine forall_congr' fun A => ?_
  rw [← IsDaggerPivotal.dagger_coevaluation, ← IsDaggerPivotal.dagger_coevaluation, hF]
  let _ := F.mapExactPairing (ᘁA : C) A
  have h := coevaluation_comp_of_areMates (areMates_leftDualIso_hom
    (F.mapExactPairing (ᘁA : C) A) (HasLeftDual.exact (Y := F.obj A)))
  rw [MonoidalCategory.whiskerLeft_id, Category.comp_id] at h
  have e : μ F (ᘁA : C) A ≫ (F.map (η_ (ᘁA : C) A))† ≫ η F = (η_ (F.obj (ᘁA : C)) (F.obj A))† := by
    change _ = (ε F ≫ F.map (η_ (ᘁA : C) A) ≫ δ F (ᘁA : C) A)†
    rw [DaggerCategory.dagger_comp, DaggerCategory.dagger_comp, dagger_ε, dagger_δ, Category.assoc]
  rw [e, ← h, DaggerCategory.dagger_comp, IsDaggerMonoidal.dagger_whiskerRight,
    ← comp_whiskerRight_assoc]
  refine ⟨fun h' => .of_hom_dagger_id ?_, fun h' => ?_⟩
  · let _ := ExactPairing.dagger (F.obj (ᘁA : C)) (F.obj A)
    refine Pivotal.eq_of_whiskerRight_comp_evaluation_eq (X := F.obj A) (X' := F.obj (ᘁA : C)) ?_
    rw [id_whiskerRight, Category.id_comp]
    exact h'
  · change ((F.mapLeftDualIso A).hom ≫ (F.mapLeftDualIso A).hom†) ▷ _ ≫ _ = _
    rw [h'.hom_dagger_id, id_whiskerRight, Category.id_comp]

end Functor

end CategoryTheory
