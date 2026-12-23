/-
Adjunctions over adjunctions conjugated by equivalences.
-/
import Canon.Lemmas.CobordismGeneral.Values.AdjunctionReflect
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.TensorAdjunction

/-!
# Adjunctions over conjugated adjunctions

Let a pseudofunctor be full and faithful on the categories of 1-morphisms among `a` and `b`, and
let the images of `f : a ⟶ b` and `g : b ⟶ a` be conjugates of adjoint 1-morphisms `c` and `d` by
equivalences of the images of `a` and `b`. Then `f` is left adjoint to `g` with a unit over the
conjugate of the unit of `c`.

* `FusionFieldTheory.exists_adjunction_of_conjugate`: the statement.
* `FusionFieldTheory.isIso_unit_comp_of_conjugate`: invertible composites with such units.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory

noncomputable section

namespace FusionFieldTheory

variable {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- The 1-morphism of an equivalence is left adjoint to the inverse. -/
def equivalenceAdjunction {x y : C} (e : Bicategory.Equivalence x y) : e.hom ⊣ e.inv :=
  ⟨e.unit.hom, e.counit.hom, e.left_triangle_hom, e.right_triangle_hom⟩

/-- The inverse of an equivalence is left adjoint to the 1-morphism. -/
def equivalenceInvAdjunction {x y : C} (e : Bicategory.Equivalence x y) : e.inv ⊣ e.hom :=
  ⟨e.counit.inv, e.unit.inv,
    (rightZigzagIso_inv e.unit e.counit).symm.trans (congrArg Iso.inv e.right_triangle),
    (leftZigzagIso_inv e.unit e.counit).symm.trans (congrArg Iso.inv e.left_triangle)⟩

variable {x y p q : C} (e₀ : Bicategory.Equivalence x p) (e₁ : Bicategory.Equivalence y q)
  {c : p ⟶ q} {d : q ⟶ p}

/-- Composites of conjugates are conjugates of composites. -/
def conjugateCompIso (c : p ⟶ q) (d : q ⟶ p) :
    ((e₀.hom ≫ c) ≫ e₁.inv) ≫ e₁.hom ≫ d ≫ e₀.inv ≅ e₀.hom ≫ (c ≫ d) ≫ e₀.inv :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso e₁.counit _ ≪≫ λ_ _) ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _).symm

/-- The adjunction between the conjugates of adjoint 1-morphisms. -/
def conjugateAdjunction (adj : c ⊣ d) : (e₀.hom ≫ c) ≫ e₁.inv ⊣ e₁.hom ≫ d ≫ e₀.inv :=
  ((equivalenceAdjunction e₀).comp adj).comp (equivalenceInvAdjunction e₁)

/-- The unit of the conjugated adjunction is the conjugate of the unit. -/
theorem conjugateAdjunction_unit (adj : c ⊣ d) :
    (conjugateAdjunction e₀ e₁ adj).unit ≫ (conjugateCompIso e₀ e₁ c d).hom =
      e₀.unit.hom ≫ e₀.hom ◁ ((λ_ e₀.inv).inv ≫ adj.unit ▷ e₀.inv) := by
  calc
    _ = e₀.unit.hom ⊗≫ e₀.hom ◁ adj.unit ▷ e₀.inv ⊗≫
        (e₀.hom ≫ c) ◁ (e₁.counit.inv ≫ e₁.counit.hom) ▷ (d ≫ e₀.inv) ⊗≫ 𝟙 _ := by
      simp only [conjugateAdjunction, conjugateCompIso, equivalenceAdjunction,
        equivalenceInvAdjunction, Adjunction.comp, Adjunction.compUnit, Iso.trans_hom,
        whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
      bicategory
    _ = _ := by
      rw [Iso.inv_hom_id]
      bicategory

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] (F : B ⥤ᵖ C) {a b : B} {f : a ⟶ b} {g : b ⟶ a}

/-- The image of a composite of 1-morphisms over conjugates is a conjugate of the composite. -/
def conjugateMapCompIso {p q : C} (e₀ : Bicategory.Equivalence (F.obj a) p)
    (e₁ : Bicategory.Equivalence (F.obj b) q) {c : p ⟶ q} {d : q ⟶ p}
    (i : F.map f ≅ (e₀.hom ≫ c) ≫ e₁.inv) (j : F.map g ≅ e₁.hom ≫ d ≫ e₀.inv) :
    F.map (f ≫ g) ≅ e₀.hom ≫ (c ≫ d) ≫ e₀.inv :=
  F.mapComp f g ≪≫ whiskerRightIso i _ ≪≫ whiskerLeftIso _ j ≪≫ conjugateCompIso e₀ e₁ c d

/-- **Adjunctions over conjugated adjunctions.** If a pseudofunctor is full and faithful on the
1-morphisms among `a` and `b` and takes `f`, `g` to conjugates of `c ⊣ d` by equivalences, then
`f ⊣ g`, with a unit over the conjugate of that of `c ⊣ d`. -/
theorem exists_adjunction_of_conjugate [(F.mapFunctor a a).Full] [(F.mapFunctor b b).Full]
    [(F.mapFunctor a b).Faithful] [(F.mapFunctor b a).Faithful]
    {p q : C} (e₀ : Bicategory.Equivalence (F.obj a) p)
    (e₁ : Bicategory.Equivalence (F.obj b) q) {c : p ⟶ q} {d : q ⟶ p}
    (i : F.map f ≅ (e₀.hom ≫ c) ≫ e₁.inv) (j : F.map g ≅ e₁.hom ≫ d ≫ e₀.inv) (adj : c ⊣ d) :
    ∃ adj' : f ⊣ g,
      F.map₂ adj'.unit ≫ (conjugateMapCompIso F e₀ e₁ i j).hom =
        (F.mapId a).hom ≫ e₀.unit.hom ≫ e₀.hom ◁ ((λ_ e₀.inv).inv ≫ adj.unit ▷ e₀.inv) := by
  obtain ⟨adj', hη, -⟩ := CobordismGeneral.Values.exists_adjunction_of_map F
    (Canon.BicatAdjunction.ofIsoRight
      (Canon.BicatAdjunction.ofIsoLeft (conjugateAdjunction e₀ e₁ adj) i.symm) j.symm)
  refine ⟨adj', ?_⟩
  rw [← conjugateAdjunction_unit e₀ e₁ adj, hη]
  simp only [conjugateMapCompIso, Canon.BicatAdjunction.ofIsoRight,
    Canon.BicatAdjunction.ofIsoLeft, Iso.trans_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id_assoc]
  congr 1
  congr 1
  rw [← whisker_exchange_assoc, inv_hom_whiskerRight_assoc, whiskerLeft_inv_hom_assoc]

/-- **A composite with the reflected unit is invertible.** When a 2-morphism out of the composite
of the adjoints is over the conjugate of one out of `c ≫ d` whose composite with the unit of
`c ⊣ d` is invertible, its composite with a unit over the conjugated one is invertible. -/
theorem isIso_unit_comp_of_conjugate [(F.mapFunctor a a).Full] [(F.mapFunctor a a).Faithful]
    {p q : C} (e₀ : Bicategory.Equivalence (F.obj a) p)
    (e₁ : Bicategory.Equivalence (F.obj b) q) {c : p ⟶ q} {d : q ⟶ p}
    (i : F.map f ≅ (e₀.hom ≫ c) ≫ e₁.inv) (j : F.map g ≅ e₁.hom ≫ d ≫ e₀.inv) {adj : c ⊣ d}
    {η : 𝟙 a ⟶ f ≫ g}
    (hη : F.map₂ η ≫ (conjugateMapCompIso F e₀ e₁ i j).hom =
      (F.mapId a).hom ≫ e₀.unit.hom ≫ e₀.hom ◁ ((λ_ e₀.inv).inv ≫ adj.unit ▷ e₀.inv))
    {g' : a ⟶ a} (ψ : f ≫ g ⟶ g') {h : p ⟶ p} (κ : c ≫ d ⟶ h) [IsIso (adj.unit ≫ κ)]
    (t : F.map g' ≅ e₀.hom ≫ h ≫ e₀.inv)
    (hψ : F.map₂ ψ ≫ t.hom = (conjugateMapCompIso F e₀ e₁ i j).hom ≫ e₀.hom ◁ (κ ▷ e₀.inv)) :
    IsIso (η ≫ ψ) := by
  have key : F.map₂ (η ≫ ψ) = (F.mapId a).hom ≫ e₀.unit.hom ≫
      e₀.hom ◁ ((λ_ e₀.inv).inv ≫ (adj.unit ≫ κ) ▷ e₀.inv) ≫ t.inv := by
    rw [← cancel_mono t.hom, PrelaxFunctor.map₂_comp, Category.assoc, hψ, reassoc_of% hη]
    simp
  have : IsIso ((F.mapFunctor a a).map (η ≫ ψ)) := by
    change IsIso (F.map₂ (η ≫ ψ))
    rw [key]
    infer_instance
  exact isIso_of_fully_faithful (F.mapFunctor a a) _

end FusionFieldTheory
