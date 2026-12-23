import Canon.CategoryTheory.Bicategory.Bicolimit
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Data.Finset.Lattice.Basic

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory

namespace CategoryTheory.BicolimitSanity

open Bicategory Lax
open scoped Lax.StrongTrans

/-- The empty bicategory, shape of the empty diagram. -/
abbrev Emp : Type := LocallyDiscrete (Discrete PEmpty)

/-- The point bicategory `X`: one object, one 1-morphism, one 2-morphism. -/
abbrev Pt : Type := LocallyDiscrete (Discrete PUnit)

/-- The strong transformation between lax functors out of the empty shape. -/
def emptyTrans {C : Type u₂} [Bicategory.{w₂, v₂} C] (F G : Emp ⥤ᴸ C) : StrongTrans F G where
  app a := a.as.as.elim
  naturality {a} _ := a.as.as.elim
  naturality_naturality := by intro a; exact a.as.as.elim
  naturality_id a := a.as.as.elim
  naturality_comp := by intro a; exact a.as.as.elim

/-- The modification between lax transformations out of the empty shape. -/
def emptyMod {C : Type u₂} [Bicategory.{w₂, v₂} C] {F G : Emp ⥤ᴸ C} (η θ : LaxTrans F G) :
    LaxTrans.Modification η θ where
  app a := a.as.as.elim
  naturality := by intro a; exact a.as.as.elim

section Diag

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- `Diag_B(C)` is a (2,1)-category when `C` is locally a groupoid: every modification between
strong transformations is invertible. -/
theorem diag_isIso_of_locallyGroupoid
    (hC : ∀ (x y : C) (f g : x ⟶ y) (α : f ⟶ g), IsIso α) {F G : B ⥤ᴸ C}
    {η θ : StrongTrans F G} (Γ : η ⟶ θ) : IsIso Γ := by
  have hΓ : ∀ a, IsIso (LaxTrans.Modification.app Γ a) := fun a => hC _ _ _ _ _
  let Δ : θ.toLax.Modification η.toLax :=
    { app := fun a => inv (LaxTrans.Modification.app Γ a)
      naturality := by
        intro a b f
        rw [← cancel_mono (F.map f ◁ LaxTrans.Modification.app Γ b)]
        simp only [Category.assoc]
        rw [← Γ.naturality f, ← Category.assoc, ← Bicategory.comp_whiskerRight,
          IsIso.inv_hom_id, Bicategory.id_whiskerRight, Category.id_comp,
          ← Bicategory.whiskerLeft_comp, IsIso.inv_hom_id, Bicategory.whiskerLeft_id,
          Category.comp_id] }
  refine ⟨⟨Δ, ?_, ?_⟩⟩
  · apply LaxTrans.Modification.ext; funext a
    rw [StrongTrans.homCategory_comp_app, StrongTrans.homCategory_id_app]
    exact @IsIso.hom_inv_id _ _ _ _ _ (hΓ a)
  · apply LaxTrans.Modification.ext; funext a
    rw [StrongTrans.homCategory_comp_app, StrongTrans.homCategory_id_app]
    exact @IsIso.inv_hom_id _ _ _ _ _ (hΓ a)

/-- Degenerate case: over the empty shape there is a strong transformation between any two
diagrams, and exactly one modification between any two strong transformations. -/
theorem diag_empty (F G : Emp ⥤ᴸ C) : Nonempty (StrongTrans F G) ∧
    ∀ η θ : StrongTrans F G, Nonempty (η ⟶ θ) ∧ Subsingleton (η ⟶ θ) :=
  ⟨⟨emptyTrans F G⟩, fun η θ => ⟨⟨emptyMod η.toLax θ.toLax⟩,
    ⟨fun _ _ => LaxTrans.Modification.ext (funext fun a => a.as.as.elim)⟩⟩⟩

/-- `Tr` preserves identities up to an invertible modification: `Tr(𝟙 x) ≅ 𝟙 (Tr x)`. -/
theorem constMap_id_iso (x : C) :
    Nonempty (StrongTrans.constMap B (𝟙 x) ≅ 𝟙 (Lax.const B x)) :=
  ⟨(StrongTrans.constPseudofunctor B C).mapId x⟩

/-- `Tr` preserves composition up to an invertible modification:
`Tr(f ≫ g) ≅ Tr f ≫ Tr g`. -/
theorem constMap_comp_iso {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    Nonempty (StrongTrans.constMap B (f ≫ g) ≅
      (StrongTrans.constMap B f).vComp (StrongTrans.constMap B g)) :=
  ⟨(StrongTrans.constPseudofunctor B C).mapComp f g⟩

/-- Over a nonempty shape, the pseudofunctor `Tr` is faithful on 2-morphisms: distinct 2-cells
of `C` give distinct modifications. -/
theorem constPseudofunctor_map₂_injective (b : B) {x y : C} {f g : x ⟶ y} (η η' : f ⟶ g)
    (h : (StrongTrans.constPseudofunctor B C).map₂ η =
      (StrongTrans.constPseudofunctor B C).map₂ η') : η = η' :=
  congrArg (fun Γ => LaxTrans.Modification.app Γ b) h

/-- Over the point shape `X`, the pseudofunctor `Tr` is bijective on 2-morphisms: every
modification between trivial transformations is `Tr` of exactly one 2-cell of `C`. -/
theorem constPseudofunctor_map₂_bijective_point {x y : C} (f g : x ⟶ y) :
    Function.Bijective fun η : f ⟶ g => (StrongTrans.constPseudofunctor Pt C).map₂ η := by
  refine ⟨fun η η' h => congrArg (fun Γ => LaxTrans.Modification.app Γ ⟨⟨PUnit.unit⟩⟩) h,
    fun Γ => ⟨LaxTrans.Modification.app Γ ⟨⟨PUnit.unit⟩⟩, ?_⟩⟩
  apply LaxTrans.Modification.ext; funext a
  rcases a with ⟨⟨⟨⟩⟩⟩; rfl

end Diag

section Trace

variable (B : Type u₁) [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- `Tr(x)` is a pseudofunctor: its structure 2-cells are invertible. -/
theorem trace_pseudo (x : C) {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    IsIso ((Lax.const B x).mapComp f g) ∧ IsIso ((Lax.const B x).mapId a) := by
  rw [Lax.const_mapComp, Lax.const_mapId]
  constructor <;> infer_instance

/-- `Tr(x)` factors through the point bicategory `X`: in `Diag_B(C)` it is equivalent to the
composite `B → X → C` of the constant diagram at the point and the constant diagram at `x`. -/
theorem trace_factors (x : C) :
    Nonempty (Bicategory.Equivalence (Lax.const B x)
      ((Lax.const B (⟨⟨PUnit.unit⟩⟩ : Pt)).comp (Lax.const Pt x))) := by
  have h : (Lax.const B (⟨⟨PUnit.unit⟩⟩ : Pt)).comp (Lax.const Pt x) = Lax.const B x := by
    dsimp only [LaxFunctor.comp, Lax.const]
    congr
    · funext a; exact Category.comp_id _
    · funext a b c f g; exact Category.comp_id _
  rw [h]
  exact ⟨Bicategory.Equivalence.id _⟩

end Trace

section Bicolim

/-- The empty diagram in the point bicategory has a bicolimit, with apex the unique
object. -/
theorem bicolimit_empty_in_point :
    Nonempty (Bicategory.Bicolimit (Lax.const Emp (⟨⟨PUnit.unit⟩⟩ : Pt))) :=
  ⟨{ pt := ⟨⟨PUnit.unit⟩⟩
     cocone := emptyTrans _ _
     essSurj := fun _ _ => ⟨⟨Discrete.eqToHom rfl⟩,
       ⟨{ hom := emptyMod _ _, inv := emptyMod _ _
          hom_inv_id := LaxTrans.Modification.ext (funext fun a => a.as.as.elim)
          inv_hom_id := LaxTrans.Modification.ext (funext fun a => a.as.as.elim) }⟩⟩
     bijective := fun _ _ _ => ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ =>
       ⟨eqToHom (Discrete.ext (Subsingleton.elim _ _)),
         LaxTrans.Modification.ext (funext fun a => a.as.as.elim)⟩⟩ }⟩

/-- Degenerate case: a bicolimit of the empty diagram is bi-initial: between any two
1-morphisms out of its apex there is exactly one 2-morphism. -/
theorem bicolimit_empty_unique_twoCell {C : Type u₂} [Bicategory.{w₂, v₂} C] {X : Emp ⥤ᴸ C}
    (L : Bicategory.Bicolimit X) {Y : C} (f g : L.pt ⟶ Y) :
    Nonempty (f ⟶ g) ∧ Subsingleton (f ⟶ g) := by
  have h := L.bijective Y f g
  refine ⟨?_, ⟨fun _ _ => h.1 (LaxTrans.Modification.ext (funext fun a => a.as.as.elim))⟩⟩
  obtain ⟨η, -⟩ := h.2 (emptyMod _ _)
  exact ⟨η⟩

/-- Non-instance: in the locally discrete bicategory on `Bool` (no 1-morphism between distinct
objects) the empty diagram has no bicolimit. -/
theorem bicolimit_empty_in_bool_isEmpty (x : LocallyDiscrete (Discrete Bool)) :
    IsEmpty (Bicategory.Bicolimit (Lax.const Emp x)) := by
  refine ⟨fun L => ?_⟩
  obtain ⟨f, -⟩ := L.essSurj ⟨⟨!L.pt.as.as⟩⟩ (emptyTrans _ _)
  have h := f.as.down.down
  simp only [Bool.eq_not_self] at h

end Bicolim

section Shape

open Bicategory.TruncatedBarShape Quiver.Path

/-- `D` has the 2-cell `κ₁ : g₁ ≫ f₂ ⟶ g₃ ≫ f₁`. -/
theorem shape_κ₁ : Cell ((nil.cons Gen.g₁).cons Gen.f₂) ((nil.cons Gen.g₃).cons Gen.f₁) := .κ₁

/-- `κ₁` is not invertible in `D`: there is no 2-cell `g₃ ≫ f₁ ⟶ g₁ ≫ f₂`. -/
theorem shape_κ₁_not_invertible :
    ¬ Cell ((nil.cons Gen.g₃).cons Gen.f₁) ((nil.cons Gen.g₁).cons Gen.f₂) := by
  rintro ⟨⟩

/-- `D` has no 2-cell `g₁ ≫ f₁ ⟶ g₁ ≫ f₂`: its 2-cells are exactly the identities and `κᵢ`. -/
theorem shape_no_cell :
    ¬ Cell ((nil.cons Gen.g₁).cons Gen.f₁) ((nil.cons Gen.g₁).cons Gen.f₂) := by
  rintro ⟨⟩

/-- The lax functor built from generator data sends `κ₁` to the supplied 2-cell
`g₁ ≫ f₂ ⟶ g₃ ≫ f₁` (conjugated by the left unitors of the length-one paths `𝟙 ≫ gᵢ`). -/
theorem laxFunctorMk_map₂_κ₁ {C : Type u₂} [Bicategory.{w₂, v₂} C] (d : LaxData C) :
    (laxFunctorMk d).map₂ (f := ((nil.cons Gen.g₁).cons Gen.f₂ : Quiver.Path Obj.a Obj.c))
      (g := (nil.cons Gen.g₃).cons Gen.f₁) ⟨Cell.κ₁⟩ =
      (λ_ d.g₁).hom ▷ d.f₂ ≫ d.κ₁ ≫ (λ_ d.g₃).inv ▷ d.f₁ := by
  have hne : ((nil.cons Gen.g₁).cons Gen.f₂ : Quiver.Path Obj.a Obj.c) ≠
      (nil.cons Gen.g₃).cons Gen.f₁ := fun h => by cases h
  simp only [laxFunctorMk, LaxData.mapCell, LaxData.mapCellAC, hne, dite_false, and_self, dite_true,
    eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- The lax functor built from generator data sends `κ₂` to the supplied 2-cell
`g₁ ≫ f₁ ⟶ g₂ ≫ f₁` (conjugated by the left unitors of the length-one paths `𝟙 ≫ gᵢ`). -/
theorem laxFunctorMk_map₂_κ₂ {C : Type u₂} [Bicategory.{w₂, v₂} C] (d : LaxData C) :
    (laxFunctorMk d).map₂ (f := ((nil.cons Gen.g₁).cons Gen.f₁ : Quiver.Path Obj.a Obj.c))
      (g := (nil.cons Gen.g₂).cons Gen.f₁) ⟨Cell.κ₂⟩ =
      (λ_ d.g₁).hom ▷ d.f₁ ≫ d.κ₂ ≫ (λ_ d.g₂).inv ▷ d.f₁ := by
  have hne : ((nil.cons Gen.g₁).cons Gen.f₁ : Quiver.Path Obj.a Obj.c) ≠
      (nil.cons Gen.g₂).cons Gen.f₁ := fun h => by cases h
  have h₁ : ((nil.cons Gen.g₁).cons Gen.f₁ : Quiver.Path Obj.a Obj.c) ≠
      (nil.cons Gen.g₁).cons Gen.f₂ := fun h => by cases h
  simp only [laxFunctorMk, LaxData.mapCell, LaxData.mapCellAC, hne, h₁, dite_false, false_and,
    and_self, dite_true, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- The lax functor built from generator data sends `κ₃` to the supplied 2-cell
`g₃ ≫ f₂ ⟶ g₂ ≫ f₂` (conjugated by the left unitors of the length-one paths `𝟙 ≫ gᵢ`). -/
theorem laxFunctorMk_map₂_κ₃ {C : Type u₂} [Bicategory.{w₂, v₂} C] (d : LaxData C) :
    (laxFunctorMk d).map₂ (f := ((nil.cons Gen.g₃).cons Gen.f₂ : Quiver.Path Obj.a Obj.c))
      (g := (nil.cons Gen.g₂).cons Gen.f₂) ⟨Cell.κ₃⟩ =
      (λ_ d.g₃).hom ▷ d.f₂ ≫ d.κ₃ ≫ (λ_ d.g₂).inv ▷ d.f₂ := by
  have hne : ((nil.cons Gen.g₃).cons Gen.f₂ : Quiver.Path Obj.a Obj.c) ≠
      (nil.cons Gen.g₂).cons Gen.f₂ := fun h => by cases h
  have h₁ : ((nil.cons Gen.g₃).cons Gen.f₂ : Quiver.Path Obj.a Obj.c) ≠
      (nil.cons Gen.g₁).cons Gen.f₂ := fun h => by cases h
  have h₂ : ((nil.cons Gen.g₃).cons Gen.f₂ : Quiver.Path Obj.a Obj.c) ≠
      (nil.cons Gen.g₁).cons Gen.f₁ := fun h => by cases h
  simp only [laxFunctorMk, LaxData.mapCell, LaxData.mapCellAC, hne, h₁, h₂, dite_false,
    false_and, and_self, dite_true, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

end Shape

namespace Prep

section Coproduct

variable {P : Type} [SemilatticeSup P]

/-- The pair `a, b` as a diagram of shape the discrete two-object 2-category in the poset `P`
(a locally discrete 2-category): `false ↦ a`, `true ↦ b`. -/
def pairDiagram (a b : P) : LocallyDiscrete (Discrete Bool) ⥤ᴸ LocallyDiscrete P :=
  (Discrete.functor (fun t : Bool => if t then b else a)).toPseudofunctor.toLax

lemma pairDiagram_obj_le (a b : P) (t : LocallyDiscrete (Discrete Bool)) :
    ((pairDiagram a b).obj t).as ≤ a ⊔ b := by
  rcases t with ⟨⟨_ | _⟩⟩
  · exact le_sup_left
  · exact le_sup_right

/-- Any two parallel 1-morphisms of `LocallyDiscrete P` are equal. -/
lemma locDisc_hom_eq {x y : LocallyDiscrete P} (f g : x ⟶ y) : f = g := by
  rcases f with ⟨f⟩; rcases g with ⟨g⟩
  exact congrArg _ (Subsingleton.elim f g)

/-- The invertible 2-morphism between two parallel 1-morphisms of `LocallyDiscrete P`. -/
def locDiscHomIso {x y : LocallyDiscrete P} (f g : x ⟶ y) : f ≅ g :=
  eqToIso (locDisc_hom_eq f g)

/-- The modification between any two lax transformations between diagrams in
`LocallyDiscrete P`. -/
def pairMod {F G : LocallyDiscrete (Discrete Bool) ⥤ᴸ LocallyDiscrete P}
    (η θ : LaxTrans F G) : LaxTrans.Modification η θ where
  app _ := (locDiscHomIso _ _).hom
  naturality := by intros; exact Subsingleton.elim _ _

lemma mod_subsingleton {F G : LocallyDiscrete (Discrete Bool) ⥤ᴸ LocallyDiscrete P}
    {η θ : LaxTrans F G} (Γ Δ : LaxTrans.Modification η θ) : Γ = Δ :=
  LaxTrans.Modification.ext (funext fun _ => Subsingleton.elim _ _)

end Coproduct

section Bar

open MonoidalCategory

variable (A : Type u₁) [Category.{v₁} A] [MonoidalCategory A]

/-- `G₁ (m, a, b, n) = (m ⊗ a, b, n)`. -/
@[simps]
def barG₁ : (A × A × A × A) ⥤ (A × A × A) where
  obj x := (x.1 ⊗ x.2.1, x.2.2.1, x.2.2.2)
  map f := (f.1 ⊗ₘ f.2.1, f.2.2.1, f.2.2.2)

/-- `G₂ (m, a, b, n) = (m, a ⊗ b, n)`. -/
@[simps]
def barG₂ : (A × A × A × A) ⥤ (A × A × A) where
  obj x := (x.1, x.2.1 ⊗ x.2.2.1, x.2.2.2)
  map f := (f.1, f.2.1 ⊗ₘ f.2.2.1, f.2.2.2)

/-- `G₃ (m, a, b, n) = (m, a, b ⊗ n)`. -/
@[simps]
def barG₃ : (A × A × A × A) ⥤ (A × A × A) where
  obj x := (x.1, x.2.1, x.2.2.1 ⊗ x.2.2.2)
  map f := (f.1, f.2.1, f.2.2.1 ⊗ₘ f.2.2.2)

/-- `F₁ (m, a, n) = (m ⊗ a, n)`. -/
@[simps]
def barF₁ : (A × A × A) ⥤ (A × A) where
  obj x := (x.1 ⊗ x.2.1, x.2.2)
  map f := (f.1 ⊗ₘ f.2.1, f.2.2)

/-- `F₂ (m, a, n) = (m, a ⊗ n)`. -/
@[simps]
def barF₂ : (A × A × A) ⥤ (A × A) where
  obj x := (x.1, x.2.1 ⊗ x.2.2)
  map f := (f.1, f.2.1 ⊗ₘ f.2.2)

/-- `κ₁ : F₂ ∘ G₁ ⟶ F₁ ∘ G₃`, the identity of `(m ⊗ a, b ⊗ n)`. -/
def barκ₁ : barG₁ A ⋙ barF₂ A ⟶ barG₃ A ⋙ barF₁ A where
  app x := 𝟙 (x.1 ⊗ x.2.1, x.2.2.1 ⊗ x.2.2.2)
  naturality _ _ f := by ext <;> simp [barG₁, barG₃, barF₁, barF₂]

/-- `κ₂ : F₁ ∘ G₁ ⟶ F₁ ∘ G₂`, the associator `((m ⊗ a) ⊗ b, n) ⟶ (m ⊗ (a ⊗ b), n)`. -/
def barκ₂ : barG₁ A ⋙ barF₁ A ⟶ barG₂ A ⋙ barF₁ A where
  app x := ((α_ x.1 x.2.1 x.2.2.1).hom, 𝟙 x.2.2.2)
  naturality _ _ f := by
    ext
    · exact associator_naturality f.1 f.2.1 f.2.2.1
    · simp [barG₁, barG₂, barF₁]

/-- `κ₃ : F₂ ∘ G₃ ⟶ F₂ ∘ G₂`, the inverse associator `(m, a ⊗ (b ⊗ n)) ⟶ (m, (a ⊗ b) ⊗ n)`. -/
def barκ₃ : barG₃ A ⋙ barF₂ A ⟶ barG₂ A ⋙ barF₂ A where
  app x := (𝟙 x.1, (α_ x.2.1 x.2.2.1 x.2.2.2).inv)
  naturality _ _ f := by
    ext
    · simp [barG₂, barG₃, barF₂]
    · exact associator_inv_naturality f.2.1 f.2.2.1 f.2.2.2

end Bar

end Prep

namespace Prep

variable {P : Type} [SemilatticeSup P]

/-- A strong transformation from `pairDiagram a b` to a constant diagram at `y` whose objects
sit above `a` and `b`. -/
def pairCocone (a b : P) (y : LocallyDiscrete P)
    (h : ∀ t, (pairDiagram a b).obj t ⟶ y) :
    StrongTrans (pairDiagram a b) (Lax.const _ y) where
  app t := h t
  naturality _ := locDiscHomIso _ _
  naturality_naturality := by intros; exact Subsingleton.elim _ _
  naturality_id := by intros; exact Subsingleton.elim _ _
  naturality_comp := by intros; exact Subsingleton.elim _ _

/-- The join `a ⊔ b` in a join-semilattice `P`, viewed as a locally discrete 2-category, is a
bicolimit of the pair diagram `a, b`: the apex is `a ⊔ b`, the cocone the two inclusions. -/
def pairBicolimit (a b : P) : Bicategory.Bicolimit (pairDiagram a b) where
  pt := ⟨a ⊔ b⟩
  cocone := pairCocone a b _ fun t => ⟨homOfLE (pairDiagram_obj_le a b t)⟩
  essSurj Y σ := by
    have ha : a ≤ Y.as := (σ.app ⟨⟨false⟩⟩).as.le
    have hb : b ≤ Y.as := (σ.app ⟨⟨true⟩⟩).as.le
    exact ⟨⟨homOfLE (sup_le ha hb)⟩,
      ⟨{ hom := pairMod _ _, inv := pairMod _ _
         hom_inv_id := mod_subsingleton _ _
         inv_hom_id := mod_subsingleton _ _ }⟩⟩
  bijective Y f g := ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ =>
    ⟨eqToHom (locDisc_hom_eq f g), mod_subsingleton _ _⟩⟩

/-- The truncated bar diagram `A⁴ ⇉⇉⇉ A³ ⇉ A²` of the regular module `A` over a monoidal
category `A`, as generator data of a diagram of shape `D` in the 2-category `Cat`. -/
def barLaxData (A : Type u₁) [Category.{v₁} A] [MonoidalCategory A] :
    TruncatedBarShape.LaxData Cat.{v₁, u₁} where
  xa := Cat.of (A × A × A × A)
  xb := Cat.of (A × A × A)
  xc := Cat.of (A × A)
  g₁ := (barG₁ A).toCatHom
  g₂ := (barG₂ A).toCatHom
  g₃ := (barG₃ A).toCatHom
  f₁ := (barF₁ A).toCatHom
  f₂ := (barF₂ A).toCatHom
  κ₁ := (barκ₁ A).toCatHom₂
  κ₂ := (barκ₂ A).toCatHom₂
  κ₃ := (barκ₃ A).toCatHom₂

end Prep

/-- The coproduct `{2} ∪ {3} = {2, 3}` in `Finset ℕ` (a locally discrete 2-category) is a
bicolimit of the two-object discrete diagram `{2}, {3}`: a genuine binary coproduct, whose apex
is neither diagram object.
Catalogue: qt-def-bicolimit. -/
def finsetCoprod_prepWitness :
    Bicategory.Bicolimit (Prep.pairDiagram ({2} : Finset ℕ) {3}) :=
  Prep.pairBicolimit _ _

/-- The apex of `finsetCoprod_prepWitness` is `{2, 3}`, neither of the two diagram objects.
Catalogue: qt-def-bicolimit. -/
theorem finsetCoprod_prepWitness_pt : finsetCoprod_prepWitness.pt.as = {2, 3} := rfl

noncomputable section

/-- The truncated bar construction of the regular module `ModuleCat ℚ` over the monoidal
category `(ModuleCat ℚ, ⊗)` in `Cat`: `G₁ G₂ G₃`, `F₁ F₂` the action functors, `κ₁` the
identity, `κ₂ κ₃` the associators (Cooke, Definition 2.19, with the cartesian product of
categories in place of `⊠`).
Catalogue: qt-def-two-sided-bar-construction-truncated. -/
def moduleCatBar_prepWitness : TruncatedBarShape.LaxData Cat.{0, 1} :=
  Prep.barLaxData (ModuleCat.{0} ℚ)

end

end CategoryTheory.BicolimitSanity
