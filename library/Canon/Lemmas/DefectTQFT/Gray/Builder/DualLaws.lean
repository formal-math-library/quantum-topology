import Canon.Lemmas.DefectTQFT.Gray.Builder.GrayDataOfOperations
import Canon.Lemmas.DefectTQFT.Gray.BuilderFolds
import Canon.Lemmas.DefectTQFT.Gray.StrictPivotalOfUnit
import Canon.DefectTQFT.Gray.DualOperations

/-!
# The equations of duals of linear Gray operations

`DefectTQFT.GrayDualOperations.HasDualLaws` lists equations between the dual operations of a
linear Gray category: the dagger is strict and involutive, evaluations and coevaluations satisfy
the zigzag equations and nest on composites, every 3-morphism slides through the coevaluations,
and the folds are compatible with products.  They suffice for strictly pivotal structures and
folds on the whiskering data of the operations.

## Main definitions

* `DefectTQFT.GrayDualOperations.HasDualLaws`: the equations.
* `DefectTQFT.GrayDualOperations.HasDualLaws.foldData`: the pivotal structures and folds.
-/

universe w v u u₀ uk

open CategoryTheory Bicategory

namespace DefectTQFT.GrayDualOperations

open GrayOperations.IsCoherent
open scoped GrayOperations.IsCoherent

variable {k : Type uk} [Field k] (O : GrayDualOperations.{w, v, u, u₀} k False)
  [hO : Fact O.toGrayOperations.IsCoherent]

/-- The dagger of a 2-morphism, as a 1-cell of the 2-category of morphisms. -/
abbrev daggerHom {a b : O.Obj} {f g : O.Hom₁ a b} (X : f ⟶ g) : g ⟶ f := O.dagger X

/-- The coevaluation, as a 2-cell of the 2-category of morphisms. -/
abbrev coevHom {a b : O.Obj} {f g : O.Hom₁ a b} (X : f ⟶ g) : 𝟙 g ⟶ O.daggerHom X ≫ X :=
  O.coev X

/-- The evaluation, as a 2-cell of the 2-category of morphisms. -/
abbrev evHom {a b : O.Obj} {f g : O.Hom₁ a b} (X : f ⟶ g) : X ≫ O.daggerHom X ⟶ 𝟙 f := O.ev X

/-- The fold, as a 1-cell of the 2-category of morphisms. -/
abbrev foldHom {a b : O.Obj} (f : O.Hom₁ a b) : O.id₁ b ⟶ O.comp₁ (O.sharp f) f := O.fold f

/-- The Gray product with an identity in front, as a 1-cell of the 2-category of morphisms. -/
abbrev lmapHom {a b c : O.Obj} (f : O.Hom₁ a b) {g g' : O.Hom₁ b c} (Y : g ⟶ g') :
    O.comp₁ f g ⟶ O.comp₁ f g' :=
  O.box₂ (O.id₂ f) Y

/-- The Gray product with an identity behind, as a 1-cell of the 2-category of morphisms. -/
abbrev rmapHom {a b c : O.Obj} {f f' : O.Hom₁ a b} (X : f ⟶ f') (g : O.Hom₁ b c) :
    O.comp₁ f g ⟶ O.comp₁ f' g :=
  O.box₂ X (O.id₂ g)

/-- The equations of the dagger, evaluations, coevaluations and folds. -/
structure HasDualLaws : Prop where
  dagger_id : ∀ {a b : O.Obj} (f : O.Hom₁ a b), O.dagger (O.id₂ f) = O.id₂ f
  dagger_comp : ∀ {a b : O.Obj} {f g h : O.Hom₁ a b} (X : f ⟶ g) (Y : g ⟶ h),
    O.daggerHom (X ≫ Y) = O.daggerHom Y ≫ O.daggerHom X
  dagger_dagger : ∀ {a b : O.Obj} {f g : O.Hom₁ a b} (X : f ⟶ g),
    O.daggerHom (O.daggerHom X) = X
  dagger_rmapHom : ∀ {a b c : O.Obj} {f f' : O.Hom₁ a b} (X : f ⟶ f') (g : O.Hom₁ b c),
    O.daggerHom (O.rmapHom X g) = O.rmapHom (O.daggerHom X) g
  dagger_lmapHom : ∀ {a b c : O.Obj} (f : O.Hom₁ a b) {g g' : O.Hom₁ b c} (Y : g ⟶ g'),
    O.daggerHom (O.lmapHom f Y) = O.lmapHom f (O.daggerHom Y)
  zigzag_dagger : ∀ {a b : O.Obj} {f g : O.Hom₁ a b} (X : f ⟶ g),
    O.coevHom X ▷ O.daggerHom X ≫ eqToHom (Strict.assoc _ _ _) ≫
      O.daggerHom X ◁ O.evHom X = eqToHom (by simp)
  zigzag : ∀ {a b : O.Obj} {f g : O.Hom₁ a b} (X : f ⟶ g),
    X ◁ O.coevHom X ≫ eqToHom (Strict.assoc _ _ _).symm ≫ O.evHom X ▷ X = eqToHom (by simp)
  coev_id : ∀ {a b : O.Obj} (f : O.Hom₁ a b), HEq (O.coev (O.id₂ f)) (O.id₃ (O.id₂ f))
  coev_comp : ∀ {a b : O.Obj} {f g h : O.Hom₁ a b} (X : f ⟶ g) (Y : g ⟶ h),
    HEq (O.coevHom (X ≫ Y))
      (O.coevHom Y ≫ eqToHom (by simp) ≫ O.daggerHom Y ◁ O.coevHom X ▷ Y)
  slide : ∀ {a b : O.Obj} {f g : O.Hom₁ a b} {X Y : f ⟶ g} (φ : X ⟶ Y),
    ∃ ψ : O.daggerHom Y ⟶ O.daggerHom X,
      O.coevHom X ≫ O.daggerHom X ◁ φ = O.coevHom Y ≫ ψ ▷ Y ∧
      O.coevHom (O.daggerHom Y) ≫ O.daggerHom (O.daggerHom Y) ◁ ψ =
        O.coevHom (O.daggerHom X) ≫
          (eqToHom (dagger_dagger X) ≫ φ ≫ eqToHom (dagger_dagger Y).symm) ▷ O.daggerHom X
  sharp_sharp : ∀ {a b : O.Obj} (f : O.Hom₁ a b), O.sharp (O.sharp f) = f
  sharp_id : ∀ a : O.Obj, O.sharp (O.id₁ a) = O.id₁ a
  fold_id : ∀ a : O.Obj, HEq (O.fold (O.id₁ a)) (O.id₂ (O.id₁ a))
  sharp_comp : ∀ {a b c : O.Obj} (f : O.Hom₁ a b) (g : O.Hom₁ b c),
    O.sharp (O.comp₁ f g) = O.comp₁ (O.sharp g) (O.sharp f)
  fold_comp : ∀ {a b c : O.Obj} (f : O.Hom₁ a b) (g : O.Hom₁ b c),
    HEq (O.foldHom (O.comp₁ f g))
      (O.foldHom g ≫ eqToHom (congrArg (O.comp₁ (O.sharp g)) (hO.out.id_comp₁ g).symm) ≫
        O.lmapHom (O.sharp g) (O.rmapHom (O.foldHom f) g))

namespace HasDualLaws

/-- In a strict 2-category the unit of a composite adjunction is the nested unit. -/
theorem comp_unit_heq {B : Type*} [Bicategory B] [Bicategory.Strict B] {x y z : B} {l₁ : x ⟶ y}
    {r₁ : y ⟶ x} {l₂ : y ⟶ z} {r₂ : z ⟶ y} (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) :
    HEq (adj₁.comp adj₂).unit
      (adj₁.unit ≫ eqToHom (by simp) ≫ l₁ ◁ adj₂.unit ▷ r₁) := by
  simp [Bicategory.Adjunction.comp, bicategoricalComp, Strict.associator_eqToIso,
    Strict.leftUnitor_eqToIso]
  exact Pasting.vcomp_heq rfl rfl HEq.rfl HEq.rfl (by simp) HEq.rfl
    (Pasting.vcomp_heq rfl rfl HEq.rfl HEq.rfl (by simp) HEq.rfl (comp_eqToHom_heq _ _))

variable {O} (h : O.HasDualLaws) {a b : O.Obj}

/-- The adjunction of a 2-morphism and its dagger. -/
def adjunction {f g : O.Hom₁ a b} (X : f ⟶ g) : (O.dagger X : g ⟶ f) ⊣ X where
  unit := O.coev X
  counit := O.ev X
  left_triangle := by
    simp [leftZigzag, bicategoricalComp, Strict.associator_eqToIso, Strict.leftUnitor_eqToIso,
      Strict.rightUnitor_eqToIso]
    exact h.zigzag_dagger X
  right_triangle := by
    simp [rightZigzag, bicategoricalComp, Strict.associator_eqToIso, Strict.leftUnitor_eqToIso,
      Strict.rightUnitor_eqToIso]
    exact h.zigzag X

/-- The dagger as a choice of right duals. -/
def rightDuals (a b : O.Obj) : RightDuals (O.Hom₁ a b) where
  dual X := O.dagger X
  adj X := h.adjunction X

/-- The coevaluation of an identity is the identity. -/
theorem unit_id (f : O.Hom₁ a b) :
    ((h.rightDuals a b).adj (𝟙 f)).unit =
      (ρ_ (𝟙 f)).inv ≫ eqToHom (congrArg (· ≫ 𝟙 f) (h.dagger_id f).symm) := by
  refine eq_of_heq ((h.coev_id f).trans ?_)
  simp [Strict.rightUnitor_eqToIso]
  exact (eqToHom_heq_id₃ _).symm

/-- The coevaluation of a composite is nested. -/
theorem unit_comp {f g i : O.Hom₁ a b} (X : f ⟶ g) (Y : g ⟶ i) :
    ((h.rightDuals a b).adj (X ≫ Y)).unit =
      (((h.rightDuals a b).adj Y).comp ((h.rightDuals a b).adj X)).unit ≫
        eqToHom (congrArg (· ≫ X ≫ Y) (h.dagger_comp X Y).symm) := by
  refine eq_of_heq ((h.coev_comp X Y).trans ?_)
  exact (comp_unit_heq ((h.rightDuals a b).adj Y) ((h.rightDuals a b).adj X)).symm.trans
    (comp_eqToHom_heq _ _).symm

/-- Every 3-morphism slides through the coevaluations as its mate. -/
theorem unit_mate {f g : O.Hom₁ a b} {X Y : f ⟶ g} (φ : X ⟶ Y) :
    ((h.rightDuals a b).adj ((h.rightDuals a b).dual Y)).unit ≫
        (h.rightDuals a b).dual ((h.rightDuals a b).dual Y) ◁ (h.rightDuals a b).mate φ =
      ((h.rightDuals a b).adj ((h.rightDuals a b).dual X)).unit ≫
        (eqToHom (h.dagger_dagger X) ≫ φ ≫ eqToHom (h.dagger_dagger Y).symm) ▷
          (h.rightDuals a b).dual X := by
  obtain ⟨ψ, h₁, h₂⟩ := h.slide φ
  have e : (h.rightDuals a b).mate φ = ψ :=
    (unit_comp_eq_iff (h.adjunction X) (h.adjunction Y) ψ φ).1 h₁
  rw [e]
  exact h₂

/-- The dagger is strictly pivotal. -/
@[implicit_reducible]
def pivotal (a b : O.Obj) : StrictPivotal (O.Hom₁ a b) :=
  strictPivotalOfUnit (h.rightDuals a b) (fun f => h.dagger_id f) (fun X Y => h.dagger_comp X Y)
    (fun X => h.dagger_dagger X) (fun f => h.unit_id f) (fun X Y => h.unit_comp X Y)
    (fun {_ _ _ _} φ => h.unit_mate φ)

/-- The pivotal structures and folds on the whiskering data of the operations. -/
noncomputable def foldData : (grayData O.toGrayOperations).FoldData where
  pivotal := h.pivotal
  rmap_dual X g := (h.dagger_rmapHom X g).symm
  lmap_dual f _ _ Y := (h.dagger_lmapHom f Y).symm
  sharp := O.sharp
  fold := O.fold
  sharp_sharp := h.sharp_sharp
  sharp_id := h.sharp_id
  fold_id := h.fold_id
  sharp_obj := h.sharp_comp
  fold_obj := h.fold_comp

end HasDualLaws

end DefectTQFT.GrayDualOperations
