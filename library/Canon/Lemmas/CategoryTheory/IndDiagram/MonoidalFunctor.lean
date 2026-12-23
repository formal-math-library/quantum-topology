/-
Monoidal functors of two variables on ind-objects given by filtered diagrams.
-/
import Canon.Lemmas.CategoryTheory.IndDiagram.Monoidal
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Monoidal functors on filtered diagrams

* `CategoryTheory.IndDiagram.monoidalUncurry`: a functor of two variables that is monoidal for the
  componentwise tensor product is so on diagrams.
-/

universe v u u₁ u₂

namespace CategoryTheory.IndDiagram

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

variable {A : Type u} [Category.{v} A] [MonoidalCategory A]
variable {B : Type u₁} [Category.{v} B] [MonoidalCategory B]
variable {P : Type u₂} [Category.{v} P] [MonoidalCategory P]

variable (T : A ⥤ B ⥤ P)

variable [(Functor.uncurry.obj T).Monoidal]

omit [MonoidalCategory P] [(Functor.uncurry.obj T).Monoidal] in
theorem uncurry_map_tensorHom {p p' q q' : A × B} (f : p ⟶ p') (g : q ⟶ q') :
    (Functor.uncurry.obj T).map (f ⊗ₘ g) = (Functor.uncurry.obj T).map
      (Prod.mkHom (f.1 ▷ q.1 ≫ p'.1 ◁ g.1) (f.2 ▷ q.2 ≫ p'.2 ◁ g.2)) :=
  congrArg _ (Prod.ext (tensorHom_def _ _) (tensorHom_def _ _))

theorem tensorator_naturality {p p' q q' : A × B} (f : p ⟶ p') (g : q ⟶ q') :
    ((Functor.uncurry.obj T).map f ▷ _ ≫ _ ◁ (Functor.uncurry.obj T).map g) ≫
        μ (Functor.uncurry.obj T) p' q' =
      μ (Functor.uncurry.obj T) p q ≫ (Functor.uncurry.obj T).map
        (Prod.mkHom (f.1 ▷ q.1 ≫ p'.1 ◁ g.1) (f.2 ▷ q.2 ≫ p'.2 ◁ g.2)) := by
  rw [← tensorHom_def, μ_natural, uncurry_map_tensorHom]

theorem tensorator_inv_naturality {p p' q q' : A × B} (f : p ⟶ p') (g : q ⟶ q') :
    (Functor.uncurry.obj T).map (Prod.mkHom (f.1 ▷ q.1 ≫ p'.1 ◁ g.1) (f.2 ▷ q.2 ≫ p'.2 ◁ g.2)) ≫
        δ (Functor.uncurry.obj T) p' q' =
      δ (Functor.uncurry.obj T) p q ≫
        ((Functor.uncurry.obj T).map f ▷ _ ≫ _ ◁ (Functor.uncurry.obj T).map g) := by
  rw [← uncurry_map_tensorHom, ← δ_natural, ← tensorHom_def]

/-- The tensorator of a functor of two variables, index by index. -/
def tensorator (p q : IndDiagram A × IndDiagram B) :
    mapObj₂ T p.1 p.2 ⊗ mapObj₂ T q.1 q.2 ≅ mapObj₂ T (p.1 ⊗ q.1) (p.2 ⊗ q.2) where
  hom := level (fun i => ((i.1.1, i.2.1), (i.1.2, i.2.2)))
    (fun i => μ (Functor.uncurry.obj T) (p.1.F.obj i.1.1, p.2.F.obj i.1.2)
      (q.1.F.obj i.2.1, q.2.F.obj i.2.2))
    fun u => ⟨((u.1.1, u.2.1), (u.1.2, u.2.2)), tensorator_naturality T
      (Prod.mkHom (p.1.F.map u.1.1) (p.2.F.map u.1.2))
      (Prod.mkHom (q.1.F.map u.2.1) (q.2.F.map u.2.2))⟩
  inv := level (fun i => ((i.1.1, i.2.1), (i.1.2, i.2.2)))
    (fun i => δ (Functor.uncurry.obj T) (p.1.F.obj i.1.1, p.2.F.obj i.2.1)
      (q.1.F.obj i.1.2, q.2.F.obj i.2.2))
    fun u => ⟨((u.1.1, u.2.1), (u.1.2, u.2.2)), tensorator_inv_naturality T
      (Prod.mkHom (p.1.F.map u.1.1) (p.2.F.map u.2.1))
      (Prod.mkHom (q.1.F.map u.1.2) (q.2.F.map u.2.2))⟩
  hom_inv_id := hom_ext fun _ => congrArg Point.mk (Functor.Monoidal.μ_δ _ _ _)
  inv_hom_id := hom_ext fun _ => congrArg Point.mk (Functor.Monoidal.δ_μ _ _ _)

theorem rep_tensorator (p q : IndDiagram A × IndDiagram B) (i₁ : p.1.J) (i₂ : p.2.J) (j₁ : q.1.J)
    (j₂ : q.2.J) :
    Rep (X := mapObj₂ T p.1 p.2 ⊗ mapObj₂ T q.1 q.2) (Y := mapObj₂ T (p.1 ⊗ q.1) (p.2 ⊗ q.2))
      (j := ((i₁, i₂), (j₁, j₂))) (k := ((i₁, j₁), (i₂, j₂))) (tensorator T p q).hom
      (μ (Functor.uncurry.obj T) (p.1.F.obj i₁, p.2.F.obj i₂) (q.1.F.obj j₁, q.2.F.obj j₂)) :=
  rfl

theorem rep_tensorator_inv (p q : IndDiagram A × IndDiagram B) (i₁ : p.1.J) (i₂ : p.2.J)
    (j₁ : q.1.J) (j₂ : q.2.J) :
    Rep (Y := mapObj₂ T p.1 p.2 ⊗ mapObj₂ T q.1 q.2) (X := mapObj₂ T (p.1 ⊗ q.1) (p.2 ⊗ q.2))
      (k := ((i₁, i₂), (j₁, j₂))) (j := ((i₁, j₁), (i₂, j₂))) (tensorator T p q).inv
      (δ (Functor.uncurry.obj T) (p.1.F.obj i₁, p.2.F.obj i₂) (q.1.F.obj j₁, q.2.F.obj j₂)) :=
  rfl

/-- A functor of two variables that is monoidal for the componentwise tensor product is so on
diagrams. -/
instance monoidalUncurry : (Functor.uncurry.obj (map₂ T)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso :=
        { hom := level (X := 𝟙_ (IndDiagram P)) (Y := mapObj₂ T (𝟙_ _) (𝟙_ _))
            (fun _ => (⟨⟨⟩⟩, ⟨⟨⟩⟩)) (fun _ => ε (Functor.uncurry.obj T)) fun _ => ⟨𝟙 _,
              (Category.id_comp _).trans ((congrArg (ε (Functor.uncurry.obj T) ≫ ·)
                ((Functor.uncurry.obj T).map_id (𝟙_ A, 𝟙_ B))).trans (Category.comp_id _)).symm⟩
          inv := level (Y := 𝟙_ (IndDiagram P)) (X := mapObj₂ T (𝟙_ _) (𝟙_ _))
            (fun _ => ⟨⟨⟩⟩) (fun _ => η (Functor.uncurry.obj T)) fun _ => ⟨𝟙 _,
              ((congrArg (· ≫ η (Functor.uncurry.obj T)) ((Functor.uncurry.obj T).map_id
                (𝟙_ A, 𝟙_ B))).trans (Category.id_comp _)).trans (Category.comp_id _).symm⟩
          hom_inv_id := hom_ext fun _ => congrArg Point.mk (Functor.Monoidal.ε_η _)
          inv_hom_id := hom_ext fun _ => congrArg Point.mk (Functor.Monoidal.η_ε _) }
      μIso := tensorator T
      μIso_hom_natural_left := fun {p p'} f q => hom_ext fun i => by
        obtain ⟨_, f₁, h₁⟩ := exists_rep f.1 i.1.1
        obtain ⟨_, f₂, h₂⟩ := exists_rep f.2 i.1.2
        exact ((rep_whiskerRight (rep_uncurry_map T h₁ h₂) _ i.2).comp
          (rep_tensorator T p' q _ _ i.2.1 i.2.2)).eq
            ((rep_tensorator T p q i.1.1 i.1.2 i.2.1 i.2.2).comp
              (rep_uncurry_map T (rep_whiskerRight h₁ q.1 i.2.1) (rep_whiskerRight h₂ q.2 i.2.2)))
            (μ_natural_left (Functor.uncurry.obj T) (Prod.mkHom f₁ f₂)
              (q.1.F.obj i.2.1, q.2.F.obj i.2.2))
      μIso_hom_natural_right := fun {p p'} q f => hom_ext fun i => by
        obtain ⟨_, f₁, h₁⟩ := exists_rep f.1 i.2.1
        obtain ⟨_, f₂, h₂⟩ := exists_rep f.2 i.2.2
        exact ((rep_whiskerLeft _ i.1 (rep_uncurry_map T h₁ h₂)).comp
          (rep_tensorator T q p' i.1.1 i.1.2 _ _)).eq
            ((rep_tensorator T q p i.1.1 i.1.2 i.2.1 i.2.2).comp
              (rep_uncurry_map T (rep_whiskerLeft q.1 i.1.1 h₁) (rep_whiskerLeft q.2 i.1.2 h₂)))
            (μ_natural_right (Functor.uncurry.obj T) (q.1.F.obj i.1.1, q.2.F.obj i.1.2)
              (Prod.mkHom f₁ f₂))
      associativity := fun p q r => hom_ext fun i => congrArg Point.mk
        (Functor.LaxMonoidal.associativity (Functor.uncurry.obj T)
          (p.1.F.obj i.1.1.1, p.2.F.obj i.1.1.2) (q.1.F.obj i.1.2.1, q.2.F.obj i.1.2.2)
          (r.1.F.obj i.2.1, r.2.F.obj i.2.2))
      left_unitality := fun p => hom_ext fun i => congrArg Point.mk
        (Functor.LaxMonoidal.left_unitality (Functor.uncurry.obj T)
          (p.1.F.obj i.2.1, p.2.F.obj i.2.2))
      right_unitality := fun p => hom_ext fun i => congrArg Point.mk
        (Functor.LaxMonoidal.right_unitality (Functor.uncurry.obj T)
          (p.1.F.obj i.1.1, p.2.F.obj i.1.2)) }

theorem rep_unit : Rep (X := 𝟙_ (IndDiagram P)) (Y := mapObj₂ T (𝟙_ _) (𝟙_ _)) (j := ⟨⟨⟩⟩)
    (k := (⟨⟨⟩⟩, ⟨⟨⟩⟩)) (ε (Functor.uncurry.obj (map₂ T))) (ε (Functor.uncurry.obj T)) :=
  rfl

end CategoryTheory.IndDiagram
