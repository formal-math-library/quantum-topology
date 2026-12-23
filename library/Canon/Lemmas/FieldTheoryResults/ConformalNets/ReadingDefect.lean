/-
Defects, sectors and their fusions read in a bicategory.
-/
import Canon.FieldTheoryResults.ConformalNets.Units
import Canon.Lemmas.ConformalNet.Dual.IdentitySectorInvertible
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Defects, sectors and their fusions read in a bicategory

A reading of nets, defects and sectors in a bicategory sends vacuum sectors to identities,
vertical fusions to composites and fusions of defects to composites of 1-morphisms, compatibly
with horizontal fusion of sectors, the associators and the identity sectors. Under a reading the
triangle identities of two defects become those of an adjunction in the bicategory, and an
invertible sector becomes an isomorphism.

## Main definitions

* `FieldTheoryResults.ConformalNets.DefectReading`: readings.
* `FieldTheoryResults.ConformalNets.DefectReading.unitCell`,
  `FieldTheoryResults.ConformalNets.DefectReading.counitCell`: the unit and the counit read in it.

## Main results

* `FieldTheoryResults.ConformalNets.DefectReading.isIso_two`: an invertible sector becomes an isomorphism.
* `FieldTheoryResults.ConformalNets.DefectReading.exists_adjunction`: the adjunction.
-/

open CategoryTheory Bicategory VonNeumannAlgebra ConformalNet

universe w v u

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

namespace DefectSector

variable {A B : FiniteNet} {D E F : Defect A B}

/-- A separable sector pulled back along an isomorphism of the upper defects. -/
def congrUpper (α : DefectIso D.net E.net) (H : DefectSector E F) : DefectSector D F :=
  ⟨H.sector.congrUpper α, H.separable⟩

/-- A separable sector pulled back along an isomorphism of the lower defects. -/
def congrLower (α : DefectIso E.net F.net) (H : DefectSector D F) : DefectSector D E :=
  ⟨H.sector.congrLower α, H.separable⟩

end DefectSector

/-- A reading of finite nets, defects and separable sectors in a bicategory: nets become objects,
defects 1-morphisms and sectors 2-morphisms, and the two fusions become the two compositions. -/
structure DefectReading (W : Type u) [Bicategory.{w, v} W] where
  /-- The object of a net. -/
  obj : FiniteNet → W
  /-- The 1-morphism of a defect. -/
  one : ∀ {A B : FiniteNet}, Defect A B → (obj A ⟶ obj B)
  /-- The 2-morphism of a sector. -/
  two : ∀ {A B : FiniteNet} {D E : Defect A B}, DefectSector D E → (one D ⟶ one E)
  /-- A vacuum sector becomes the identity. -/
  two_vacuum : ∀ {A B : FiniteNet} {D : Defect A B} (H : DefectSector D D),
    H.sector.IsVacuum → two H = 𝟙 (one D)
  /-- A vertical fusion becomes the composite. -/
  two_vertical : ∀ {A B : FiniteNet} {D E F : Defect A B} (H : DefectSector D E)
    (K : DefectSector E F) (L : DefectSector D F),
    Sector.IsVerticalFusion H.sector K.sector L.sector → two H ≫ two K = two L
  /-- The identity of a net is its identity defect. -/
  unit : ∀ A : FiniteNet, 𝟙 (obj A) ≅ one (Defect.identity A)
  /-- A fusion of defects is a composite. -/
  comp : ∀ {A B C : FiniteNet} {D : Defect A B} {E : Defect B C} {F : Defect A C},
    BicolouredNet.Fusion D.net E.net F.net → (one D ≫ one E ≅ one F)
  /-- The comparisons are natural in sectors. -/
  comp_natural : ∀ {A B C : FiniteNet} {D₁ E₁ : Defect A B} {D₂ E₂ : Defect B C}
    {F₁ F₂ : Defect A C} (φ : BicolouredNet.Fusion D₁.net D₂.net F₁.net)
    (ψ : BicolouredNet.Fusion E₁.net E₂.net F₂.net) (H : DefectSector D₁ E₁)
    (K : DefectSector D₂ E₂) (L : DefectSector F₁ F₂),
    Sector.IsHorizontalFusion φ ψ H.sector K.sector L.sector →
      (two H ▷ one D₂ ≫ one E₁ ◁ two K) ≫ (comp ψ).hom = (comp φ).hom ≫ two L
  /-- The associator is the associator of fusion. -/
  comp_assoc : ∀ {A B C N : FiniteNet} {D : Defect A B} {E : Defect B C} {G : Defect C N}
    {F : Defect A C} {F' : Defect B N} {P Q : Defect A N}
    (φ : BicolouredNet.Fusion D.net E.net F.net) (a : BicolouredNet.Fusion F.net G.net P.net)
    (ψ : BicolouredNet.Fusion E.net G.net F'.net) (b : BicolouredNet.Fusion D.net F'.net Q.net)
    (α : DefectIso P.net Q.net) (V : DefectSector Q Q),
    BicolouredNet.IsAssociator φ a ψ b α → V.sector.IsVacuum →
      (comp φ).hom ▷ one G ≫ (comp a).hom ≫ two (V.congrUpper α) =
        (α_ (one D) (one E) (one G)).hom ≫ one D ◁ (comp ψ).hom ≫ (comp b).hom
  /-- The left unitor is the left identity sector. -/
  comp_left : ∀ {A B : FiniteNet} {D F : Defect A B}
    (φ : BicolouredNet.Fusion (Defect.identity A).net D.net F.net) (L : DefectSector F D),
    L.sector.IsLeftIdentity φ →
      (λ_ (one D)).hom = (unit A).hom ▷ one D ≫ (comp φ).hom ≫ two L
  /-- The right unitor is the right identity sector. -/
  comp_right : ∀ {A B : FiniteNet} {D F : Defect A B}
    (φ : BicolouredNet.Fusion D.net (Defect.identity B).net F.net) (L : DefectSector F D),
    L.sector.IsRightIdentity φ →
      (ρ_ (one D)).hom = one D ◁ (unit B).hom ≫ (comp φ).hom ≫ two L

namespace DefectReading

variable {W : Type u} [Bicategory.{w, v} W] (R : DefectReading W) {A B : FiniteNet}

/-- An invertible sector becomes an isomorphism, a second one being its inverse. -/
theorem isIso_two {D E : Defect A B} (H : DefectSector D E) (K : DefectSector E D)
    (V : DefectSector D D) (V' : DefectSector E E)
    (h : Sector.IsVerticalFusion H.sector K.sector V.sector) (hV : V.sector.IsVacuum)
    (h' : Sector.IsVerticalFusion K.sector H.sector V'.sector) (hV' : V'.sector.IsVacuum) :
    IsIso (R.two H) :=
  ⟨R.two K, (R.two_vertical H K V h).trans (R.two_vacuum V hV),
    (R.two_vertical K H V' h').trans (R.two_vacuum V' hV')⟩

variable {F : Defect A B} {G : Defect B A} {FG : Defect A A} {GF : Defect B B}

/-- A unit sector as a 2-morphism from the identity to the composite. -/
def unitCell (ψ : BicolouredNet.Fusion G.net F.net GF.net)
    (η : DefectSector (Defect.identity B) GF) : 𝟙 (R.obj B) ⟶ R.one G ≫ R.one F :=
  (R.unit B).hom ≫ R.two η ≫ (R.comp ψ).inv

/-- A counit sector as a 2-morphism from the composite to the identity. -/
def counitCell (φ : BicolouredNet.Fusion F.net G.net FG.net)
    (ε : DefectSector FG (Defect.identity A)) : R.one F ≫ R.one G ⟶ 𝟙 (R.obj A) :=
  (R.comp φ).hom ≫ R.two ε ≫ (R.unit A).inv

variable (φ : BicolouredNet.Fusion F.net G.net FG.net) (ψ : BicolouredNet.Fusion G.net F.net GF.net)
  (η : DefectSector (Defect.identity B) GF) (ε : DefectSector FG (Defect.identity A))

/-- The triangle identity on the first defect becomes the right triangle identity. -/
theorem rightZigzag_eq {X P Q Y : Defect A B}
    (a : BicolouredNet.Fusion F.net (Defect.identity B).net X.net)
    (b : BicolouredNet.Fusion FG.net F.net P.net) (c : BicolouredNet.Fusion F.net GF.net Q.net)
    (d : BicolouredNet.Fusion (Defect.identity A).net F.net Y.net)
    (α : DefectIso P.net Q.net) (H : DefectSector F F) (J : DefectSector Q Q)
    (U₁ : DefectSector X Q) (U₂ : DefectSector P Y) (V : DefectSector X Y)
    (l : DefectSector Y F) (r : DefectSector X F)
    (hα : BicolouredNet.IsAssociator φ b ψ c α) (hH : H.sector.IsVacuum)
    (hJ : J.sector.IsVacuum)
    (h₁ : Sector.IsHorizontalFusion a c H.sector η.sector U₁.sector)
    (h₂ : Sector.IsHorizontalFusion b d ε.sector H.sector U₂.sector)
    (hV : Sector.IsVerticalFusion (U₁.congrLower α).sector U₂.sector V.sector)
    (hl : l.sector.IsLeftIdentity d) (hr : r.sector.IsRightIdentity a)
    (hlr : Sector.IsVerticalFusion V.sector l.sector r.sector) :
    rightZigzag (R.unitCell ψ η) (R.counitCell φ ε) =
      (ρ_ (R.one F)).hom ≫ (λ_ (R.one F)).inv := by
  have n₁ := R.comp_natural a c H η U₁ h₁
  rw [R.two_vacuum H hH, id_whiskerRight, Category.id_comp] at n₁
  have n₂ := R.comp_natural b d ε H U₂ h₂
  rw [R.two_vacuum H hH, whiskerLeft_id, Category.comp_id] at n₂
  have hA := R.comp_assoc φ b ψ c α J hα hJ
  have hU : R.two (U₁.congrLower α) ≫ R.two (J.congrUpper α) = R.two U₁ :=
    R.two_vertical _ _ _ (Sector.isVerticalFusion_congr_vacuum α U₁.sector hJ)
  have hτ : R.two (J.congrUpper α) = (R.comp b).inv ≫ (R.comp φ).inv ▷ R.one F ≫
      (α_ (R.one F) (R.one G) (R.one F)).hom ≫ R.one F ◁ (R.comp ψ).hom ≫ (R.comp c).hom := by
    rw [← hA]
    simp
  have : IsIso (R.two (J.congrUpper α)) := by rw [hτ]; infer_instance
  have key : R.one F ◁ R.two η ≫ R.one F ◁ (R.comp ψ).inv ≫
      (α_ (R.one F) (R.one G) (R.one F)).inv ≫ (R.comp φ).hom ▷ R.one F =
        (R.comp a).hom ≫ R.two (U₁.congrLower α) ≫ (R.comp b).inv := by
    rw [← cancel_mono ((R.comp b).hom ≫ R.two (J.congrUpper α))]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, hA, whiskerLeft_inv_hom_assoc, n₁, hU]
  rw [← cancel_mono (λ_ (R.one F)).hom]
  calc rightZigzag (R.unitCell ψ η) (R.counitCell φ ε) ≫ (λ_ (R.one F)).hom
      = R.one F ◁ (R.unit B).hom ≫ R.one F ◁ R.two η ≫ R.one F ◁ (R.comp ψ).inv ≫
          (α_ (R.one F) (R.one G) (R.one F)).inv ≫ (R.comp φ).hom ▷ R.one F ≫
            R.two ε ▷ R.one F ≫ (R.unit A).inv ▷ R.one F ≫ (λ_ (R.one F)).hom := by
        simp [rightZigzag, unitCell, counitCell, bicategoricalComp]
    _ = R.one F ◁ (R.unit B).hom ≫ (R.comp a).hom ≫ R.two V ≫ R.two l := by
        rw [reassoc_of% key, R.comp_left d l hl, inv_hom_whiskerRight_assoc, reassoc_of% n₂,
          Iso.inv_hom_id_assoc, ← R.two_vertical _ U₂ V hV, Category.assoc]
    _ = _ := by
        rw [R.two_vertical V l r hlr, ← R.comp_right a r hr, Category.assoc, Iso.inv_hom_id,
          Category.comp_id]

/-- The triangle identity on the second defect becomes the left triangle identity. -/
theorem leftZigzag_eq {X P Q Y : Defect B A}
    (a : BicolouredNet.Fusion (Defect.identity B).net G.net X.net)
    (b : BicolouredNet.Fusion GF.net G.net P.net) (c : BicolouredNet.Fusion G.net FG.net Q.net)
    (d : BicolouredNet.Fusion G.net (Defect.identity A).net Y.net)
    (α : DefectIso P.net Q.net) (H : DefectSector G G) (J : DefectSector Q Q)
    (U₁ : DefectSector X P) (U₂ : DefectSector Q Y) (V : DefectSector X Y)
    (l : DefectSector X G) (r : DefectSector Y G)
    (hα : BicolouredNet.IsAssociator ψ b φ c α) (hH : H.sector.IsVacuum)
    (hJ : J.sector.IsVacuum)
    (h₁ : Sector.IsHorizontalFusion a b η.sector H.sector U₁.sector)
    (h₂ : Sector.IsHorizontalFusion c d H.sector ε.sector U₂.sector)
    (hV : Sector.IsVerticalFusion U₁.sector (U₂.congrUpper α).sector V.sector)
    (hl : l.sector.IsLeftIdentity a) (hr : r.sector.IsRightIdentity d)
    (hlr : Sector.IsVerticalFusion V.sector r.sector l.sector) :
    leftZigzag (R.unitCell ψ η) (R.counitCell φ ε) =
      (λ_ (R.one G)).hom ≫ (ρ_ (R.one G)).inv := by
  have n₁ := R.comp_natural a b η H U₁ h₁
  rw [R.two_vacuum H hH, whiskerLeft_id, Category.comp_id] at n₁
  have n₂ := R.comp_natural c d H ε U₂ h₂
  rw [R.two_vacuum H hH, id_whiskerRight, Category.id_comp] at n₂
  have hA := R.comp_assoc ψ b φ c α J hα hJ
  have hU : R.two (J.congrUpper α) ≫ R.two U₂ = R.two (U₂.congrUpper α) :=
    R.two_vertical _ _ _ (Sector.isVerticalFusion_vacuum_congrUpper α U₂.sector hJ)
  have hA' : (α_ (R.one G) (R.one F) (R.one G)).hom ≫ R.one G ◁ (R.comp φ).hom =
      (R.comp ψ).hom ▷ R.one G ≫ (R.comp b).hom ≫ R.two (J.congrUpper α) ≫ (R.comp c).inv := by
    rw [reassoc_of% hA, Iso.hom_inv_id, Category.comp_id]
  rw [← cancel_mono (ρ_ (R.one G)).hom]
  calc leftZigzag (R.unitCell ψ η) (R.counitCell φ ε) ≫ (ρ_ (R.one G)).hom
      = (R.unit B).hom ▷ R.one G ≫ R.two η ▷ R.one G ≫ (R.comp ψ).inv ▷ R.one G ≫
          ((α_ (R.one G) (R.one F) (R.one G)).hom ≫ R.one G ◁ (R.comp φ).hom) ≫
            R.one G ◁ R.two ε ≫ R.one G ◁ (R.unit A).inv ≫ (ρ_ (R.one G)).hom := by
        simp [leftZigzag, unitCell, counitCell, bicategoricalComp]
    _ = (R.unit B).hom ▷ R.one G ≫ (R.comp a).hom ≫ R.two V ≫ R.two r := by
        rw [hA', R.comp_right d r hr, whiskerLeft_inv_hom_assoc]
        simp only [Category.assoc, inv_hom_whiskerRight_assoc]
        rw [reassoc_of% n₁, reassoc_of% n₂, Iso.inv_hom_id_assoc, reassoc_of% hU,
          ← R.two_vertical U₁ _ V hV, Category.assoc]
    _ = _ := by
        rw [R.two_vertical V r l hlr, ← R.comp_left a l hl, Category.assoc, Iso.inv_hom_id,
          Category.comp_id]

/-- **Adjunctions of defects read in a bicategory.** The two triangle identities make the unit
and the counit read in the bicategory those of an adjunction. -/
theorem exists_adjunction
    (h : rightZigzag (R.unitCell ψ η) (R.counitCell φ ε) =
      (ρ_ (R.one F)).hom ≫ (λ_ (R.one F)).inv)
    (h' : leftZigzag (R.unitCell ψ η) (R.counitCell φ ε) =
      (λ_ (R.one G)).hom ≫ (ρ_ (R.one G)).inv) :
    ∃ adj : Bicategory.Adjunction (R.one G) (R.one F),
      adj.unit = R.unitCell ψ η ∧ adj.counit = R.counitCell φ ε :=
  ⟨⟨_, _, h', h⟩, rfl, rfl⟩

end DefectReading

end FieldTheoryResults.ConformalNets
