import Canon.AlgebraicTopology.ComplexOriented.QuillenFormalGroup
import Canon.AlgebraicTopology.EilenbergMacLane.KG1
import Canon.RingTheory.FormalGroup.Height.Field
import Canon.RingTheory.FormalGroup.LubinTate
import Mathlib.Algebra.Module.ULift
import Mathlib.FieldTheory.Finite.GaloisField

noncomputable section

universe u v

open CategoryTheory IsLocalRing TopCat

namespace FormalGroup

/-- An object `(R, G)` of Hopkins–Lurie's `FG`: a commutative ring `R`, a formal group law over `R`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 2.1.7.
Catalogue: ht-def-category-of-formal-groups-fg-and-its-subcategory-fg-pf-of-fi. -/
structure FGPair where
  R : Type u
  [commRing : CommRing R]
  G : FGL R

attribute [instance] FGPair.commRing

/-- A morphism `(φ, α) : (R, G) → (R', G')` of `FG`: a ring map `φ : R → R'` and `α : φ^*G ≅ G'`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 2.1.7.
Catalogue: ht-def-category-of-formal-groups-fg-and-its-subcategory-fg-pf-of-fi. -/
@[ext]
structure FGPair.Hom (X Y : FGPair.{u}) where
  ringHom : X.R →+* Y.R
  iso : (FGL.baseChange ringHom).obj X.G ⟶ Y.G

/-- The category `FG`: `𝟙 = (id, id)` and `(φ, α) ≫ (ψ, β) = (ψ ∘ φ, β ∘ ψ^*α)`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 2.1.7.
Catalogue: ht-def-category-of-formal-groups-fg-and-its-subcategory-fg-pf-of-fi. -/
instance FGPair.instCategory : Category FGPair.{u} where
  Hom := FGPair.Hom
  id X := ⟨RingHom.id X.R, 𝟙 X.G⟩
  comp f g := ⟨g.ringHom.comp f.ringHom, (FGL.baseChange g.ringHom).map f.iso ≫ g.iso⟩
  id_comp := fun (f : FGPair.Hom _ _) ↦ FGPair.Hom.ext rfl <| heq_of_eq <| by
    change (FGL.baseChange f.ringHom).map (𝟙 _) ≫ f.iso = f.iso
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
  comp_id := fun (f : FGPair.Hom _ _) ↦ FGPair.Hom.ext rfl <| heq_of_eq <|
    (Category.comp_id _).trans <|
      FormalGroup.Iso.ext (congrFun PowerSeries.map_id _) (congrFun PowerSeries.map_id _)
  assoc := fun (f : FGPair.Hom _ _) (g : FGPair.Hom _ _) (h : FGPair.Hom _ _) ↦
    FGPair.Hom.ext rfl <| heq_of_eq <| by
      change (FGL.baseChange h.ringHom).map ((FGL.baseChange g.ringHom).map f.iso ≫ g.iso) ≫
          h.iso = (FGL.baseChange h.ringHom).map ((FGL.baseChange g.ringHom).map f.iso) ≫
            ((FGL.baseChange h.ringHom).map g.iso ≫ h.iso)
      rw [CategoryTheory.Functor.map_comp, Category.assoc]

/-- The objects of `FG^pf`: `R` a perfect field of characteristic `p > 0`, `G` of finite height.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 2.1.7.
Catalogue: ht-def-category-of-formal-groups-fg-and-its-subcategory-fg-pf-of-fi. -/
def FGPair.perfectFiniteHeight : ObjectProperty FGPair.{u} := fun X ↦
  IsField X.R ∧ ∃ (p : ℕ) (_ : Fact p.Prime) (_ : CharP X.R p),
    PerfectRing X.R p ∧ ∃ n : ℕ, X.G.toFormalGroup.HasHeight p n

/-- `FG^pf`, the full subcategory of `FG` on the finite-height formal groups over perfect fields.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 2.1.7.
Catalogue: ht-def-category-of-formal-groups-fg-and-its-subcategory-fg-pf-of-fi. -/
abbrev FGPerfect : Type (u + 1) := FGPair.perfectFiniteHeight.{u}.FullSubcategory

variable {p n : ℕ} [Fact p.Prime]

/-- Rezk's `FG p n` in `FG^pf`, contravariantly: `(k, Γ) ↦ (k, Γ)`, and `(i, f) : (k₁, Γ₁) →
(k₂, Γ₂)` (`i : k₂ → k₁`, `f : Γ₁ ≅ i^*Γ₂`) goes to `(i, f⁻¹) : (k₂, Γ₂) → (k₁, Γ₁)`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 2.1.7.
Catalogue: ht-def-category-of-formal-groups-fg-and-its-subcategory-fg-pf-of-fi. -/
def FG.toFGPerfect : (FG.{u} p n)ᵒᵖ ⥤ FGPerfect.{u} where
  obj X := ⟨⟨X.unop.k, X.unop.Γ⟩, Field.toIsField X.unop.k, p, ‹_›, X.unop.charP,
    (PerfectField.toPerfectRing (K := X.unop.k) p :), n, X.unop.hasHeight⟩
  map α := ObjectProperty.homMk ⟨α.unop.ringHom, Groupoid.inv α.unop.iso⟩
  map_id X := ObjectProperty.hom_ext _ <| FGPair.Hom.ext rfl <| heq_of_eq <| by
    change Groupoid.inv (𝟙 X.unop.Γ) = 𝟙 X.unop.Γ
    rw [Groupoid.inv_eq_inv, IsIso.inv_id]
  map_comp α β := ObjectProperty.hom_ext _ <| FGPair.Hom.ext rfl <| heq_of_eq <| by
    change Groupoid.inv (β.unop.iso ≫ (FGL.baseChange β.unop.ringHom).map α.unop.iso) =
      (FGL.baseChange β.unop.ringHom).map (Groupoid.inv α.unop.iso) ≫ Groupoid.inv β.unop.iso
    simp only [Groupoid.inv_eq_inv, IsIso.inv_comp, CategoryTheory.Functor.map_inv]

end FormalGroup

open FormalGroup MultiplicativeCohomologyTheory
