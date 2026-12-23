/-
Passing between a 2-cell and its mate along an adjoint equivalence, there and back.
-/
import Canon.Lemmas.Bicategory.FreeSymmetric.Laws
import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Eval

/-!
# Mates along adjoint equivalences, there and back

The cells `μ`, `ρ` and `σ` of a symmetric monoidal bicategory are written in two forms: with the
right unitor `A ⊗ 1 → A` and the inverse braiding, or with their adjoint inverses `A → A ⊗ 1`
and the braiding itself. The two forms are mates of each other. This file proves that passing
to the mate and back gives the cell one started with.

* `isoOfLeftInverse_whiskerLeftIso`, `whiskerLeftIso_isoOfLeftInverse`, and the same for
  `isoOfRightInverse`: the two round trips for a single mate.
* `isoOfLeftInverse_doubleMate`, `doubleMate_isoOfLeftInverse`: the round trips for a mate
  along two adjoint equivalences.
* `TensorAssociator.whiskerTensorRight_leftZigzag` and its companions: tensoring an adjoint
  equivalence with an identity gives an adjoint equivalence.
* `SymMonBicat.isoOfLeftInverse_middleUnitorIso`, `SymMonBicat.isoOfLeftInverse_rightUnitorIso₂`,
  `SymMonBicat.isoOfRightInverse_fullTwistIso`: the cells `μ`, `ρ`, `σ` of a symmetric monoidal
  bicategory are recovered from their mates.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace CategoryTheory.Bicategory

section Generic

variable {B : Type u} [Bicategory.{w, v} B] {a b : B}

/-- Inverting the unit and counit of an adjoint equivalence exchanges the zigzags: the left
zigzag of the inverses is trivial if the right zigzag is. -/
theorem leftZigzag_inv_of_rightZigzag {f : a ⟶ b} {g : b ⟶ a} (η : 𝟙 a ≅ f ≫ g)
    (ε : g ≫ f ≅ 𝟙 b) (hr : rightZigzag η.hom ε.hom = (ρ_ g).hom ≫ (λ_ g).inv) :
    leftZigzag ε.inv η.inv = (λ_ g).hom ≫ (ρ_ g).inv := by
  rw [← rightZigzagIso_inv]
  exact Iso.inv_ext (by
    rw [rightZigzagIso_hom, hr]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id])

/-- Inverting the unit and counit of an adjoint equivalence exchanges the zigzags: the right
zigzag of the inverses is trivial if the left zigzag is. -/
theorem rightZigzag_inv_of_leftZigzag {f : a ⟶ b} {g : b ⟶ a} (η : 𝟙 a ≅ f ≫ g)
    (ε : g ≫ f ≅ 𝟙 b) (hl : leftZigzag η.hom ε.hom = (λ_ f).hom ≫ (ρ_ f).inv) :
    rightZigzag ε.inv η.inv = (ρ_ f).hom ≫ (λ_ f).inv := by
  rw [← leftZigzagIso_inv]
  exact Iso.inv_ext (by
    rw [leftZigzagIso_hom, hl]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id])

/-- The mate of `r ◁ z ≫ c` along the unit `e` is `z`, when `e` and `c` are the unit and counit
of an adjunction `y ⊣ r`. -/
theorem isoOfLeftInverse_whiskerLeftIso {r : a ⟶ b} {x y : b ⟶ a} (z : x ≅ y)
    (e : 𝟙 b ≅ y ≫ r) (c : r ≫ y ≅ 𝟙 a)
    (tri : leftZigzag e.hom c.hom = (λ_ y).hom ≫ (ρ_ y).inv) :
    isoOfLeftInverse (whiskerLeftIso r z ≪≫ c) e = z := by
  apply Iso.ext
  simp only [isoOfLeftInverse, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, whiskerLeft_comp, Category.assoc]
  have tri' : e.hom ▷ y ≫ (α_ y r y).hom ≫ y ◁ c.hom = (λ_ y).hom ≫ (ρ_ y).inv := by
    rw [← tri]; simp [leftZigzag, bicategoricalComp]
  rw [← associator_naturality_right_assoc, ← whisker_exchange_assoc, reassoc_of% tri']
  simp

/-- Whiskering the mate of `m` along the unit `e` and composing with the counit `c` gives `m`
back, when `e` and `c` are the unit and counit of an adjunction `y ⊣ r`. -/
theorem whiskerLeftIso_isoOfLeftInverse {r : a ⟶ b} {x y : b ⟶ a} (m : r ≫ x ≅ 𝟙 a)
    (e : 𝟙 b ≅ y ≫ r) (c : r ≫ y ≅ 𝟙 a)
    (tri : rightZigzag e.hom c.hom = (ρ_ r).hom ≫ (λ_ r).inv) :
    whiskerLeftIso r (isoOfLeftInverse m e) ≪≫ c = m := by
  apply Iso.ext
  simp only [isoOfLeftInverse, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, whiskerLeft_comp, Category.assoc]
  have tri' : r ◁ e.hom ≫ (α_ r y r).inv ≫ c.hom ▷ r = (ρ_ r).hom ≫ (λ_ r).inv := by
    rw [← tri]; simp [rightZigzag, bicategoricalComp]
  calc r ◁ (λ_ x).inv ≫ r ◁ e.hom ▷ x ≫ r ◁ (α_ y r x).hom ≫ r ◁ y ◁ m.hom ≫ r ◁ (ρ_ y).hom ≫
        c.hom
      = 𝟙 _ ⊗≫ r ◁ e.hom ▷ x ⊗≫ ((r ≫ y) ◁ m.hom ≫ c.hom ▷ 𝟙 a) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ r ◁ e.hom ▷ x ⊗≫ (c.hom ▷ (r ≫ x) ≫ 𝟙 a ◁ m.hom) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (r ◁ e.hom ≫ (α_ r y r).inv ≫ c.hom ▷ r) ▷ x ⊗≫ m.hom := by
        bicategory
    _ = m.hom := by
        rw [tri']
        bicategory

/-- The mate of `z ▷ r ≫ c` along the unit `e` is `z`, when `e` and `c` are the unit and counit
of an adjunction `r ⊣ y`. -/
theorem isoOfRightInverse_whiskerRightIso {r : b ⟶ a} {x y : a ⟶ b} (z : x ≅ y)
    (e : 𝟙 b ≅ r ≫ y) (c : y ≫ r ≅ 𝟙 a)
    (tri : rightZigzag e.hom c.hom = (ρ_ y).hom ≫ (λ_ y).inv) :
    isoOfRightInverse (whiskerRightIso z r ≪≫ c) e = z := by
  apply Iso.ext
  simp only [isoOfRightInverse, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, comp_whiskerRight, Category.assoc]
  have tri' : y ◁ e.hom ≫ (α_ y r y).inv ≫ c.hom ▷ y = (ρ_ y).hom ≫ (λ_ y).inv := by
    rw [← tri]; simp [rightZigzag, bicategoricalComp]
  rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc, reassoc_of% tri']
  simp

/-- Whiskering the mate of `m` along the unit `e` and composing with the counit `c` gives `m`
back, when `e` and `c` are the unit and counit of an adjunction `r ⊣ y`. -/
theorem whiskerRightIso_isoOfRightInverse {r : b ⟶ a} {x y : a ⟶ b} (m : x ≫ r ≅ 𝟙 a)
    (e : 𝟙 b ≅ r ≫ y) (c : y ≫ r ≅ 𝟙 a)
    (tri : leftZigzag e.hom c.hom = (λ_ r).hom ≫ (ρ_ r).inv) :
    whiskerRightIso (isoOfRightInverse m e) r ≪≫ c = m := by
  apply Iso.ext
  simp only [isoOfRightInverse, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, comp_whiskerRight, Category.assoc]
  have tri' : e.hom ▷ r ≫ (α_ r y r).hom ≫ r ◁ c.hom = (λ_ r).hom ≫ (ρ_ r).inv := by
    rw [← tri]; simp [leftZigzag, bicategoricalComp]
  calc (ρ_ x).inv ▷ r ≫ (x ◁ e.hom) ▷ r ≫ (α_ x r y).inv ▷ r ≫ m.hom ▷ y ▷ r ≫ (λ_ y).hom ▷ r ≫
        c.hom
      = 𝟙 _ ⊗≫ x ◁ e.hom ▷ r ⊗≫ (m.hom ▷ (y ≫ r) ≫ 𝟙 a ◁ c.hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ x ◁ e.hom ▷ r ⊗≫ ((x ≫ r) ◁ c.hom ≫ m.hom ▷ 𝟙 a) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ x ◁ (e.hom ▷ r ≫ (α_ r y r).hom ≫ r ◁ c.hom) ⊗≫ m.hom := by
        bicategory
    _ = m.hom := by
        rw [tri']
        bicategory

variable {c d e : B} {u : c ⟶ d} {u' : d ⟶ c} {p : d ⟶ e} {v : c ⟶ e} {v' : e ⟶ c}

/-- The inner step of a mate along two adjoint equivalences is a mate along the second. -/
theorem doubleMate_aux (w : u ≫ p ≫ v' ≅ 𝟙 c) (κ : v' ≫ v ≅ 𝟙 e) :
    ((λ_ v).symm ≪≫ whiskerRightIso w.symm v ≪≫ α_ u (p ≫ v') v ≪≫
        whiskerLeftIso u (α_ p v' v ≪≫ whiskerLeftIso p κ ≪≫ ρ_ p)).symm =
      isoOfRightInverse (α_ u p v' ≪≫ w) κ.symm := by
  apply Iso.ext
  simp only [isoOfRightInverse, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv,
    Iso.trans_symm, Iso.symm_symm_eq]
  bicategory

/-- A cell `z : p ≫ v' ≅ u'` is recovered from its mate `v ≅ u ≫ p` along the adjoint
equivalences `u' ⊣ u` (unit `e₀`, counit `c₁`) and `v ⊣ v'` (unit `ω`, counit `κ`). -/
theorem isoOfLeftInverse_doubleMate (z : p ≫ v' ≅ u') (e₀ : 𝟙 d ≅ u' ≫ u) (c₁ : u ≫ u' ≅ 𝟙 c)
    (ω : 𝟙 c ≅ v ≫ v') (κ : v' ≫ v ≅ 𝟙 e)
    (h₁ : leftZigzag e₀.hom c₁.hom = (λ_ u').hom ≫ (ρ_ u').inv)
    (h₂ : leftZigzag κ.inv ω.inv = (λ_ v').hom ≫ (ρ_ v').inv) :
    isoOfLeftInverse ((α_ u p v').symm ≪≫ whiskerRightIso ((λ_ v).symm ≪≫
        whiskerRightIso c₁.symm v ≪≫ whiskerRightIso (whiskerLeftIso u z.symm) v ≪≫
        α_ u (p ≫ v') v ≪≫ whiskerLeftIso u (α_ p v' v ≪≫ whiskerLeftIso p κ ≪≫ ρ_ p)).symm v' ≪≫
        ω.symm) e₀ = z := by
  have h := doubleMate_aux (whiskerLeftIso u z ≪≫ c₁) κ
  have h' : ((λ_ v).symm ≪≫ whiskerRightIso c₁.symm v ≪≫
      whiskerRightIso (whiskerLeftIso u z.symm) v ≪≫ α_ u (p ≫ v') v ≪≫
      whiskerLeftIso u (α_ p v' v ≪≫ whiskerLeftIso p κ ≪≫ ρ_ p)).symm =
      isoOfRightInverse (α_ u p v' ≪≫ whiskerLeftIso u z ≪≫ c₁) κ.symm := by
    rw [← h]
    apply Iso.ext
    simp
  rw [h', whiskerRightIso_isoOfRightInverse _ _ _ h₂]
  rw [Iso.symm_self_id_assoc]
  exact isoOfLeftInverse_whiskerLeftIso z e₀ c₁ h₁

/-- A cell `s : v ≅ u ≫ p` is recovered from its mate `p ≫ v' ≅ u'` along the adjoint
equivalences `u' ⊣ u` (unit `e₀`, counit `c₁`) and `v ⊣ v'` (unit `ω`, counit `κ`). -/
theorem doubleMate_isoOfLeftInverse (s : v ≅ u ≫ p) (e₀ : 𝟙 d ≅ u' ≫ u) (c₁ : u ≫ u' ≅ 𝟙 c)
    (ω : 𝟙 c ≅ v ≫ v') (κ : v' ≫ v ≅ 𝟙 e)
    (h₁ : rightZigzag e₀.hom c₁.hom = (ρ_ u).hom ≫ (λ_ u).inv)
    (h₂ : rightZigzag κ.inv ω.inv = (ρ_ v).hom ≫ (λ_ v).inv) :
    (λ_ v).symm ≪≫ whiskerRightIso c₁.symm v ≪≫ whiskerRightIso (whiskerLeftIso u
        (isoOfLeftInverse ((α_ u p v').symm ≪≫ whiskerRightIso s.symm v' ≪≫ ω.symm) e₀).symm) v ≪≫
        α_ u (p ≫ v') v ≪≫ whiskerLeftIso u (α_ p v' v ≪≫ whiskerLeftIso p κ ≪≫ ρ_ p) = s := by
  have h₀ := whiskerLeftIso_isoOfLeftInverse
    ((α_ u p v').symm ≪≫ whiskerRightIso s.symm v' ≪≫ ω.symm) e₀ c₁ h₁
  have h := doubleMate_aux ((α_ u p v').symm ≪≫ whiskerRightIso s.symm v' ≪≫ ω.symm) κ
  rw [Iso.self_symm_id_assoc, isoOfRightInverse_whiskerRightIso _ _ _ h₂] at h
  have key : ∀ z : p ≫ v' ≅ u', (λ_ v).symm ≪≫ whiskerRightIso c₁.symm v ≪≫
      whiskerRightIso (whiskerLeftIso u z.symm) v ≪≫ α_ u (p ≫ v') v ≪≫
      whiskerLeftIso u (α_ p v' v ≪≫ whiskerLeftIso p κ ≪≫ ρ_ p) =
      (λ_ v).symm ≪≫ whiskerRightIso (whiskerLeftIso u z ≪≫ c₁).symm v ≪≫ α_ u (p ≫ v') v ≪≫
        whiskerLeftIso u (α_ p v' v ≪≫ whiskerLeftIso p κ ≪≫ ρ_ p) := by
    intro z
    apply Iso.ext
    simp
  rw [key, h₀]
  exact Iso.symm_eq_iff.1 h

end Generic

variable {M : Type u} [Bicategory.{w, v} M]

/-- The adjunction `𝟙 Z ⊣ 𝟙 Z` whose unit and counit are the left unitor of the identity. -/
def Adjunction.idLeftUnitor (Z : M) : 𝟙 Z ⊣ 𝟙 Z where
  unit := (λ_ (𝟙 Z)).inv
  counit := (λ_ (𝟙 Z)).hom
  left_triangle := by
    simp [leftZigzag, bicategoricalComp]
  right_triangle := by
    simp [rightZigzag, bicategoricalComp]

namespace TensorAssociator

variable (S : TensorAssociator M) {Y Y' : M} {f : Y ⟶ Y'} {g : Y' ⟶ Y}

/-- Tensoring an adjoint equivalence with an identity on the right gives an adjoint
equivalence: the left zigzag. -/
theorem whiskerTensorRight_leftZigzag (η : 𝟙 Y ≅ f ≫ g) (ε : g ≫ f ≅ 𝟙 Y')
    (hl : leftZigzag η.hom ε.hom = (λ_ f).hom ≫ (ρ_ f).inv)
    (hr : rightZigzag η.hom ε.hom = (ρ_ g).hom ≫ (λ_ g).inv) (Z : M) :
    leftZigzag (S.whiskerTensorRight η Z).hom
        (tensorator S.tensor g f (𝟙 Z) (𝟙 Z) ≪≫ S.tensorHomIso ε (λ_ (𝟙 Z)) ≪≫
          S.tensorIdIso Y' Z).hom =
      (λ_ (S.tensorHom f (𝟙 Z))).hom ≫ (ρ_ (S.tensorHom f (𝟙 Z))).inv :=
  (S.tensorAdjunction ⟨η.hom, ε.hom, hl, hr⟩ (Adjunction.idLeftUnitor Z)).left_triangle

/-- Tensoring an adjoint equivalence with an identity on the right gives an adjoint
equivalence: the right zigzag. -/
theorem whiskerTensorRight_rightZigzag (η : 𝟙 Y ≅ f ≫ g) (ε : g ≫ f ≅ 𝟙 Y')
    (hl : leftZigzag η.hom ε.hom = (λ_ f).hom ≫ (ρ_ f).inv)
    (hr : rightZigzag η.hom ε.hom = (ρ_ g).hom ≫ (λ_ g).inv) (Z : M) :
    rightZigzag (S.whiskerTensorRight η Z).hom
        (tensorator S.tensor g f (𝟙 Z) (𝟙 Z) ≪≫ S.tensorHomIso ε (λ_ (𝟙 Z)) ≪≫
          S.tensorIdIso Y' Z).hom =
      (ρ_ (S.tensorHom g (𝟙 Z))).hom ≫ (λ_ (S.tensorHom g (𝟙 Z))).inv :=
  (S.tensorAdjunction ⟨η.hom, ε.hom, hl, hr⟩ (Adjunction.idLeftUnitor Z)).right_triangle

/-- Tensoring an adjoint equivalence with an identity on the left gives an adjoint
equivalence: the left zigzag. -/
theorem whiskerTensorLeft_leftZigzag (X : M) (η : 𝟙 Y ≅ f ≫ g) (ε : g ≫ f ≅ 𝟙 Y')
    (hl : leftZigzag η.hom ε.hom = (λ_ f).hom ≫ (ρ_ f).inv)
    (hr : rightZigzag η.hom ε.hom = (ρ_ g).hom ≫ (λ_ g).inv) :
    leftZigzag (S.whiskerTensorLeft X η).hom
        (tensorator S.tensor (𝟙 X) (𝟙 X) g f ≪≫ S.tensorHomIso (λ_ (𝟙 X)) ε ≪≫
          S.tensorIdIso X Y').hom =
      (λ_ (S.tensorHom (𝟙 X) f)).hom ≫ (ρ_ (S.tensorHom (𝟙 X) f)).inv :=
  (S.tensorAdjunction (Adjunction.idLeftUnitor X) ⟨η.hom, ε.hom, hl, hr⟩).left_triangle

/-- Tensoring an adjoint equivalence with an identity on the left gives an adjoint
equivalence: the right zigzag. -/
theorem whiskerTensorLeft_rightZigzag (X : M) (η : 𝟙 Y ≅ f ≫ g) (ε : g ≫ f ≅ 𝟙 Y')
    (hl : leftZigzag η.hom ε.hom = (λ_ f).hom ≫ (ρ_ f).inv)
    (hr : rightZigzag η.hom ε.hom = (ρ_ g).hom ≫ (λ_ g).inv) :
    rightZigzag (S.whiskerTensorLeft X η).hom
        (tensorator S.tensor (𝟙 X) (𝟙 X) g f ≪≫ S.tensorHomIso (λ_ (𝟙 X)) ε ≪≫
          S.tensorIdIso X Y').hom =
      (ρ_ (S.tensorHom (𝟙 X) g)).hom ≫ (λ_ (S.tensorHom (𝟙 X) g)).inv :=
  (S.tensorAdjunction (Adjunction.idLeftUnitor X) ⟨η.hom, ε.hom, hl, hr⟩).right_triangle

end TensorAssociator

namespace SymMonBicat

variable (N : SymMonBicat.{w, v, u})

/-- The 2-unitor `μ` of a symmetric monoidal bicategory is the mate of its form in
Schommer-Pries's Table 2.5. -/
theorem isoOfLeftInverse_middleUnitorIso (A B : N.carrier) :
    isoOfLeftInverse (N.middleUnitorIso A B)
        (N.monoidal.whiskerTensorRight (N.monoidal.tensorUnit.rightUnitor.unitAppIso A) B) =
      N.monoidal.twoUnitors.middleApp A B :=
  isoOfLeftInverse_whiskerLeftIso _ _ _
    (N.monoidal.whiskerTensorRight_leftZigzag _ _
      (N.monoidal.tensorUnit.rightUnitor.appAdjunction A).left_triangle
      (N.monoidal.tensorUnit.rightUnitor.appAdjunction A).right_triangle B)

/-- The 2-unitor `ρ` of a symmetric monoidal bicategory is the mate of its form in
Schommer-Pries's Table 2.5. -/
theorem isoOfLeftInverse_rightUnitorIso₂ (A B : N.carrier) :
    isoOfLeftInverse ((α_ _ _ _).symm ≪≫ whiskerRightIso (N.rightUnitorIso₂ A B).symm _ ≪≫
        (N.monoidal.whiskerTensorLeft A
          (N.monoidal.tensorUnit.rightUnitor.counitAppIso B).symm).symm)
        (N.monoidal.tensorUnit.rightUnitor.unitAppIso (N.monoidal.tensorObj A B)) =
      N.monoidal.twoUnitors.rightApp A B :=
  isoOfLeftInverse_doubleMate _ _ _ _ _
    (N.monoidal.tensorUnit.rightUnitor.appAdjunction (N.monoidal.tensorObj A B)).left_triangle
    (leftZigzag_inv_of_rightZigzag _ _
      (N.monoidal.whiskerTensorLeft_rightZigzag A
        (N.monoidal.tensorUnit.rightUnitor.counitAppIso B).symm
        (N.monoidal.tensorUnit.rightUnitor.unitAppIso B).symm
        (leftZigzag_inv_of_rightZigzag _ _
          (N.monoidal.tensorUnit.rightUnitor.appAdjunction B).right_triangle)
        (rightZigzag_inv_of_leftZigzag _ _
          (N.monoidal.tensorUnit.rightUnitor.appAdjunction B).left_triangle)))

/-- The syllepsis `σ` of a symmetric monoidal bicategory is the mate of the full twist. -/
theorem isoOfRightInverse_fullTwistIso (A B : N.carrier) :
    isoOfRightInverse (N.symmetric.syllepsis.fullTwistIso A B)
        (N.symmetric.braiding.unitAppIso (B, A)) =
      N.symmetric.syllepsis.app A B :=
  isoOfRightInverse_whiskerRightIso _ _ _ (N.symmetric.braiding.bAdjunction B A).right_triangle

end SymMonBicat

end CategoryTheory.Bicategory
