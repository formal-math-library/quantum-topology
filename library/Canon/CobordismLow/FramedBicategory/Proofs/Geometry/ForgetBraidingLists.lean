import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ForgetBraiding
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Generation.ListValue

/-!
# The braiding under a relation of cells, from the members of lists

Under a relation of cells of two symmetric monoidal bicategories, the pairs of endomorphisms of
the unit whose braiding lies over the braiding are closed under isomorphisms, exchange and
composition and contain the unit. So the braiding of any two endomorphisms isomorphic to lists
lies over the braiding as soon as this holds for the members.

## Main definitions

* `CobordismLow.CellShadow.BraidsOver`: the pairs whose braiding lies over the braiding.

## Main results

* `CobordismLow.CellShadow.braidsOver_of_lists`: the braiding of lists lies over the braiding.
-/

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategory
open Canon.SymmetricMonoidalBicategoryData (unit)

universe w₁ v₁ u₁ w₂ v₂ u₂

noncomputable section

namespace CobordismLow.CellShadow

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] [Canon.SymmetricMonoidalBicategory B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C] [Canon.SymmetricMonoidalBicategory C]
  (U : CellShadow B C)

/-- The braiding of two endomorphisms of the unit lies over the braiding of any two under them. -/
def BraidsOver (a b : (unit : B) ⟶ unit) : Prop :=
  ∀ a' b' : (unit : C) ⟶ unit, U.Hom a a' → U.Hom b b' →
    U.Cell (endUnitBraiding a b).hom (endUnitBraiding a' b').hom

variable {U} {a b c : (unit : B) ⟶ unit}

/-- Exchanging the two endomorphisms changes nothing. -/
theorem BraidsOver.symm (h : U.BraidsOver a b) : U.BraidsOver b a := fun b' a' hb ha => by
  rw [endUnitBraiding_symmetry b a, endUnitBraiding_symmetry b' a', Iso.symm_hom, Iso.symm_hom]
  exact U.inv (U.hom_comp ha hb) (U.hom_comp hb ha) (h a' b' ha hb)

/-- The braiding with the unit lies over the braiding with the unit. -/
theorem braidsOver_id (hid : ∀ a' : (unit : C) ⟶ unit, U.Hom (𝟙 (unit : B)) a' → a' = 𝟙 _) :
    U.BraidsOver (𝟙 unit) b := fun a' b' ha hb => by
  obtain rfl := hid a' ha
  have e₁ : (endUnitBraiding (𝟙 (unit : B)) b).hom = (λ_ b).hom ≫ (ρ_ b).inv :=
    braiding_tensorUnit_left (C := ((unit : B) ⟶ unit)) b
  have e₂ : (endUnitBraiding (𝟙 (unit : C)) b').hom = (λ_ b').hom ≫ (ρ_ b').inv :=
    braiding_tensorUnit_left (C := ((unit : C) ⟶ unit)) b'
  rw [e₁, e₂]
  exact U.comp (U.leftUnitor U.hom_id_unit hb)
    (U.inv (U.hom_comp hb U.hom_id_unit) hb (U.rightUnitor hb U.hom_id_unit))

/-- The braiding with a composite lies over the braiding with a composite. -/
theorem BraidsOver.comp (hex : ∀ f : (unit : B) ⟶ unit, ∃ f' : (unit : C) ⟶ unit, U.Hom f f')
    (heq : ∀ {f : (unit : B) ⟶ unit} {f' f'' : (unit : C) ⟶ unit},
      U.Hom f f' → U.Hom f f'' → f' = f'')
    (ha : U.BraidsOver a c) (hb : U.BraidsOver b c) :
    U.BraidsOver (a ≫ b) c := fun v c' hv hc => by
  obtain ⟨a', ha'⟩ := hex a
  obtain ⟨b', hb'⟩ := hex b
  obtain rfl := heq hv (U.hom_comp ha' hb')
  rw [endUnitBraiding_comp_left, endUnitBraiding_comp_left]
  refine U.comp (U.associator ha' hb' hc) (U.comp (U.whiskerLeft ha' (hb b' c' hb' hc)) ?_)
  exact U.comp (U.inv (U.hom_comp (U.hom_comp ha' hc) hb') (U.hom_comp ha' (U.hom_comp hc hb'))
      (U.associator ha' hc hb'))
    (U.comp (U.whiskerRight (ha a' c' ha' hc) hb') (U.associator hc ha' hb'))

/-- The pairs are closed under isomorphisms of the first endomorphism. -/
theorem BraidsOver.of_iso (hex : ∀ f : (unit : B) ⟶ unit, ∃ f' : (unit : C) ⟶ unit, U.Hom f f')
    (i : a ≅ b) (h : U.BraidsOver b c) : U.BraidsOver a c := fun a' c' ha hc => by
  obtain ⟨b', hb⟩ := hex b
  obtain ⟨i', hi⟩ := U.exists_iso ha hb i
  have e : (endUnitBraiding a c).hom = i.hom ▷ c ≫ (endUnitBraiding b c).hom ≫ c ◁ i.inv := by
    rw [reassoc_of% (endUnitBraiding_naturality_left i.hom c), ← Bicategory.whiskerLeft_comp]
    simp
  have e' : (endUnitBraiding a' c').hom =
      i'.hom ▷ c' ≫ (endUnitBraiding b' c').hom ≫ c' ◁ i'.inv := by
    rw [reassoc_of% (endUnitBraiding_naturality_left i'.hom c'), ← Bicategory.whiskerLeft_comp]
    simp
  rw [e, e']
  exact U.comp (U.whiskerRight hi hc) (U.comp (h b' c' hb hc) (U.whiskerLeft hc (U.inv ha hb hi)))

/-- If the braidings of members lie over the braidings, so do the braidings of endomorphisms
isomorphic to lists of members. -/
theorem braidsOver_of_lists (hex : ∀ f : (unit : B) ⟶ unit, ∃ f' : (unit : C) ⟶ unit, U.Hom f f')
    (heq : ∀ {f : (unit : B) ⟶ unit} {f' f'' : (unit : C) ⟶ unit},
      U.Hom f f' → U.Hom f f'' → f' = f'')
    {ι : Type*} {σ : ι → ((unit : B) ⟶ unit)} (hσ : ∀ x y, U.BraidsOver (σ x) (σ y))
    {l l' : List ι} (i : a ≅ Generation.listHom σ l) (j : b ≅ Generation.listHom σ l') :
    U.BraidsOver a b := by
  have hid : ∀ a' : (unit : C) ⟶ unit, U.Hom (𝟙 (unit : B)) a' → a' = 𝟙 _ := fun a' ha =>
    heq ha U.hom_id_unit
  have h₁ : ∀ (l : List ι) (y : ι), U.BraidsOver (Generation.listHom σ l) (σ y) := by
    intro l
    induction l with
    | nil => exact fun y => braidsOver_id hid
    | cons x l ih => exact fun y => BraidsOver.comp hex heq (hσ x y) (ih y)
  have h₂ : ∀ l l' : List ι,
      U.BraidsOver (Generation.listHom σ l') (Generation.listHom σ l) := by
    intro l l'
    induction l' with
    | nil => exact braidsOver_id hid
    | cons x l' ih => exact BraidsOver.comp hex heq (h₁ l x).symm ih
  exact ((h₂ l' l).of_iso hex i).symm.of_iso hex j |>.symm

end CobordismLow.CellShadow
