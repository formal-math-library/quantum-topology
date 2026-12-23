/-
Functors to the Drinfeld centre on ind-objects given by filtered diagrams.
-/
import Canon.Lemmas.CategoryTheory.IndDiagram.Monoidal
import Mathlib.CategoryTheory.Monoidal.Center

/-!
# Central functors on filtered diagrams

* `CategoryTheory.IndDiagram.centralFunctor`: a functor of two variables to the Drinfeld centre of
  `C`, applied to diagrams.
-/

universe v u u₁ u₂

namespace CategoryTheory.IndDiagram

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

variable {A : Type u} [Category.{v} A] {B : Type u₁} [Category.{v} B]
variable {C : Type u₂} [Category.{v} C] [MonoidalCategory C] (Φ : A × B ⥤ Center C)

/-- The objects of a functor of two variables to the Drinfeld centre, as a functor of two
variables. -/
abbrev centralCurry : A ⥤ B ⥤ C :=
  Functor.curry.obj (Φ ⋙ Center.forget C)

theorem uncurry_centralCurry_map {p q : A × B} (f : p ⟶ q) :
    (Functor.uncurry.obj (centralCurry Φ)).map f = (Φ.map f).f := by
  change (Φ.map _).f ≫ (Φ.map _).f = _
  rw [← Center.comp_f, ← Φ.map_comp]
  congr 2
  ext <;> simp

omit [Category.{v} A] [Category.{v} B] in
theorem halfBraiding_naturality {z z' : Center C} (f : z ⟶ z') {U U' : C} (g : U ⟶ U') :
    (f.f ▷ U ≫ z'.1 ◁ g) ≫ (z'.2.β U').hom = (z.2.β U).hom ≫ g ▷ z.1 ≫ U' ◁ f.f := by
  rw [Category.assoc, HalfBraiding.naturality, Center.Hom.comm_assoc, whisker_exchange]

omit [Category.{v} A] [Category.{v} B] in
theorem halfBraiding_inv_naturality {z z' : Center C} (f : z ⟶ z') {U U' : C} (g : U ⟶ U') :
    (g ▷ z.1 ≫ U' ◁ f.f) ≫ (z'.2.β U').inv = (z.2.β U).inv ≫ f.f ▷ U ≫ z'.1 ◁ g := by
  rw [Iso.comp_inv_eq, Category.assoc, halfBraiding_naturality, Iso.inv_hom_id_assoc]

theorem map_id_f (p : A × B) : (Functor.uncurry.obj (centralCurry Φ)).map (𝟙 p) = 𝟙 (Φ.obj p).1 :=
  (Functor.uncurry.obj (centralCurry Φ)).map_id p

/-- The half-braidings of a central functor, index by index. -/
def halfBraidingIso (X : IndDiagram A) (Y : IndDiagram B) (U : IndDiagram C) :
    mapObj₂ (centralCurry Φ) X Y ⊗ U ≅ U ⊗ mapObj₂ (centralCurry Φ) X Y where
  hom := level (fun i => (i.2, i.1))
    (fun i => ((Φ.obj (X.F.obj i.1.1, Y.F.obj i.1.2)).2.β (U.F.obj i.2)).hom)
    fun u => ⟨(u.2, u.1), by
      have h := halfBraiding_naturality (Φ.map (Prod.mkHom (X.F.map u.1.1) (Y.F.map u.1.2)))
        (U.F.map u.2)
      rw [← uncurry_centralCurry_map] at h
      exact h⟩
  inv := level (fun i => (i.2, i.1))
    (fun i => ((Φ.obj (X.F.obj i.2.1, Y.F.obj i.2.2)).2.β (U.F.obj i.1)).inv)
    fun u => ⟨(u.2, u.1), by
      have h := halfBraiding_inv_naturality (Φ.map (Prod.mkHom (X.F.map u.2.1) (Y.F.map u.2.2)))
        (U.F.map u.1)
      rw [← uncurry_centralCurry_map] at h
      exact h⟩
  hom_inv_id := hom_ext fun _ => congrArg Point.mk (Iso.hom_inv_id _)
  inv_hom_id := hom_ext fun _ => congrArg Point.mk (Iso.inv_hom_id _)

theorem rep_halfBraidingIso (X : IndDiagram A) (Y : IndDiagram B) (U : IndDiagram C) (i : X.J)
    (j : Y.J) (l : U.J) :
    Rep (X := mapObj₂ (centralCurry Φ) X Y ⊗ U) (Y := U ⊗ mapObj₂ (centralCurry Φ) X Y)
      (j := ((i, j), l)) (k := (l, (i, j))) (halfBraidingIso Φ X Y U).hom
      ((Φ.obj (X.F.obj i, Y.F.obj j)).2.β (U.F.obj l)).hom :=
  rfl

/-- A pair of diagrams, as a central object. -/
def centralObj (p : IndDiagram A × IndDiagram B) : Center (IndDiagram C) :=
  ⟨mapObj₂ (centralCurry Φ) p.1 p.2,
    { β := halfBraidingIso Φ p.1 p.2
      monoidal := fun U U' => hom_ext fun i => congrArg Point.mk (HalfBraiding.monoidal _ _ _)
      naturality := fun {U U'} f => hom_ext fun i => by
        obtain ⟨_, g, hg⟩ := exists_rep f i.2
        exact ((rep_whiskerLeft _ i.1 hg).comp (rep_halfBraidingIso Φ p.1 p.2 U' i.1.1 i.1.2 _)).eq
          ((rep_halfBraidingIso Φ p.1 p.2 U i.1.1 i.1.2 i.2).comp (rep_whiskerRight hg _ i.1))
          (HalfBraiding.naturality _ _) }⟩

theorem rep_uncurry_centralCurry_map {p q : IndDiagram A × IndDiagram B} {s : p ⟶ q} {i : p.1.J}
    {i' : q.1.J} {f : p.1.F.obj i ⟶ q.1.F.obj i'} (hf : Rep s.1 f) {j : p.2.J} {j' : q.2.J}
    {g : p.2.F.obj j ⟶ q.2.F.obj j'} (hg : Rep s.2 g) :
    Rep (X := mapObj₂ (centralCurry Φ) p.1 p.2) (Y := mapObj₂ (centralCurry Φ) q.1 q.2)
      (j := (i, j)) (k := (i', j')) ((Functor.uncurry.obj (map₂ (centralCurry Φ))).map s)
      (Φ.map (Prod.mkHom f g)).f :=
  (rep_uncurry_map (centralCurry Φ) hf hg).trans
    (congrArg Point.mk (uncurry_centralCurry_map Φ (Prod.mkHom f g)))

/-- A functor of two variables to the Drinfeld centre, applied to diagrams. -/
def centralFunctor : IndDiagram A × IndDiagram B ⥤ Center (IndDiagram C) where
  obj := centralObj Φ
  map {p q} s := Center.Hom.mk ((Functor.uncurry.obj (map₂ (centralCurry Φ))).map s) fun U =>
    hom_ext fun i => by
      obtain ⟨i', f, hf⟩ := exists_rep s.1 i.1.1
      obtain ⟨j', g, hg⟩ := exists_rep s.2 i.1.2
      exact ((rep_whiskerRight (rep_uncurry_centralCurry_map Φ hf hg) U i.2).comp
        (rep_halfBraidingIso Φ q.1 q.2 U i' j' i.2)).eq
          ((rep_halfBraidingIso Φ p.1 p.2 U i.1.1 i.1.2 i.2).comp
            (rep_whiskerLeft U i.2 (rep_uncurry_centralCurry_map Φ hf hg))) (Center.Hom.comm _ _)
  map_id p := Center.ext _ _ ((Functor.uncurry.obj (map₂ (centralCurry Φ))).map_id p)
  map_comp s t := Center.ext _ _ ((Functor.uncurry.obj (map₂ (centralCurry Φ))).map_comp s t)

section Monoidal

variable [MonoidalCategory A] [MonoidalCategory B]

theorem map_tensorHom_f {p p' q q' : A × B} (f : p ⟶ p') (g : q ⟶ q') :
    (Φ.map (Prod.mkHom (f.1 ▷ q.1 ≫ p'.1 ◁ g.1) (f.2 ▷ q.2 ≫ p'.2 ◁ g.2))).f =
      (Φ.map (f ⊗ₘ g)).f :=
  congrArg (fun t => (Φ.map t).f) (Prod.ext (tensorHom_def _ _).symm (tensorHom_def _ _).symm)

variable [Φ.Monoidal]

theorem centralTensorator_naturality {p p' q q' : A × B} (f : p ⟶ p') (g : q ⟶ q') :
    ((Φ.map f).f ▷ _ ≫ _ ◁ (Φ.map g).f) ≫ (μ Φ p' q').f =
      (μ Φ p q).f ≫ (Φ.map (Prod.mkHom (f.1 ▷ q.1 ≫ p'.1 ◁ g.1) (f.2 ▷ q.2 ≫ p'.2 ◁ g.2))).f := by
  rw [map_tensorHom_f, ← tensorHom_def]
  exact congrArg Center.Hom.f (μ_natural Φ f g)

theorem centralTensorator_inv_naturality {p p' q q' : A × B} (f : p ⟶ p') (g : q ⟶ q') :
    (Φ.map (Prod.mkHom (f.1 ▷ q.1 ≫ p'.1 ◁ g.1) (f.2 ▷ q.2 ≫ p'.2 ◁ g.2))).f ≫ (δ Φ p' q').f =
      (δ Φ p q).f ≫ ((Φ.map f).f ▷ _ ≫ _ ◁ (Φ.map g).f) :=
  (congrArg (· ≫ (δ Φ p' q').f) (map_tensorHom_f Φ f g)).trans
    ((congrArg Center.Hom.f (δ_natural Φ f g)).symm.trans
      (congrArg ((δ Φ p q).f ≫ ·) (tensorHom_def _ _)))

/-- The tensorator of a central functor, index by index. -/
noncomputable def centralTensorator (p q : IndDiagram A × IndDiagram B) :
    centralObj Φ p ⊗ centralObj Φ q ≅ centralObj Φ (p ⊗ q) where
  hom := Center.Hom.mk (level
      (X := mapObj₂ (centralCurry Φ) p.1 p.2 ⊗ mapObj₂ (centralCurry Φ) q.1 q.2)
      (Y := mapObj₂ (centralCurry Φ) (p.1 ⊗ q.1) (p.2 ⊗ q.2))
      (fun i => ((i.1.1, i.2.1), (i.1.2, i.2.2)))
      (fun i => (μ Φ (p.1.F.obj i.1.1, p.2.F.obj i.1.2) (q.1.F.obj i.2.1, q.2.F.obj i.2.2)).f)
      fun u => ⟨((u.1.1, u.2.1), (u.1.2, u.2.2)), by
        have h := centralTensorator_naturality Φ (Prod.mkHom (p.1.F.map u.1.1) (p.2.F.map u.1.2))
          (Prod.mkHom (q.1.F.map u.2.1) (q.2.F.map u.2.2))
        rw [← uncurry_centralCurry_map, ← uncurry_centralCurry_map, ← uncurry_centralCurry_map] at h
        exact h⟩)
    fun U => hom_ext fun i => congrArg Point.mk (Center.Hom.comm
      (μ Φ (p.1.F.obj i.1.1.1, p.2.F.obj i.1.1.2) (q.1.F.obj i.1.2.1, q.2.F.obj i.1.2.2))
      (U.F.obj i.2))
  inv := Center.Hom.mk (level
      (Y := mapObj₂ (centralCurry Φ) p.1 p.2 ⊗ mapObj₂ (centralCurry Φ) q.1 q.2)
      (X := mapObj₂ (centralCurry Φ) (p.1 ⊗ q.1) (p.2 ⊗ q.2))
      (fun i => ((i.1.1, i.2.1), (i.1.2, i.2.2)))
      (fun i => (δ Φ (p.1.F.obj i.1.1, p.2.F.obj i.2.1) (q.1.F.obj i.1.2, q.2.F.obj i.2.2)).f)
      fun u => ⟨((u.1.1, u.2.1), (u.1.2, u.2.2)), by
        have h := centralTensorator_inv_naturality Φ
          (Prod.mkHom (p.1.F.map u.1.1) (p.2.F.map u.2.1))
          (Prod.mkHom (q.1.F.map u.1.2) (q.2.F.map u.2.2))
        rw [← uncurry_centralCurry_map, ← uncurry_centralCurry_map, ← uncurry_centralCurry_map] at h
        exact h⟩)
    fun U => hom_ext fun i => congrArg Point.mk (Center.Hom.comm
      (δ Φ (p.1.F.obj i.1.1.1, p.2.F.obj i.1.2.1) (q.1.F.obj i.1.1.2, q.2.F.obj i.1.2.2))
      (U.F.obj i.2))
  hom_inv_id := Center.ext _ _ (hom_ext fun i => congrArg Point.mk
    (congrArg Center.Hom.f (Functor.Monoidal.μ_δ Φ (p.1.F.obj i.1.1, p.2.F.obj i.1.2)
      (q.1.F.obj i.2.1, q.2.F.obj i.2.2))))
  inv_hom_id := Center.ext _ _ (hom_ext fun i => congrArg Point.mk
    (congrArg Center.Hom.f (Functor.Monoidal.δ_μ Φ (p.1.F.obj i.1.1, p.2.F.obj i.2.1)
      (q.1.F.obj i.1.2, q.2.F.obj i.2.2))))

theorem rep_centralTensorator (p q : IndDiagram A × IndDiagram B) (i₁ : p.1.J) (i₂ : p.2.J)
    (j₁ : q.1.J) (j₂ : q.2.J) :
    Rep (X := mapObj₂ (centralCurry Φ) p.1 p.2 ⊗ mapObj₂ (centralCurry Φ) q.1 q.2)
      (Y := mapObj₂ (centralCurry Φ) (p.1 ⊗ q.1) (p.2 ⊗ q.2)) (j := ((i₁, i₂), (j₁, j₂)))
      (k := ((i₁, j₁), (i₂, j₂))) (centralTensorator Φ p q).hom.f
      (μ Φ (p.1.F.obj i₁, p.2.F.obj i₂) (q.1.F.obj j₁, q.2.F.obj j₂)).f :=
  rfl

/-- The unit of a central functor, as a diagram. -/
noncomputable def centralUnit : 𝟙_ (Center (IndDiagram C)) ≅ centralObj Φ (𝟙_ _) where
  hom := Center.Hom.mk (level (X := 𝟙_ (IndDiagram C)) (Y := mapObj₂ (centralCurry Φ) (𝟙_ _) (𝟙_ _))
      (fun _ => (⟨⟨⟩⟩, ⟨⟨⟩⟩)) (fun _ => (ε Φ).f) fun _ => ⟨𝟙 _, (Category.id_comp _).trans
        ((congrArg ((ε Φ).f ≫ ·) (map_id_f Φ (𝟙_ _))).trans (Category.comp_id _)).symm⟩)
    fun U => hom_ext fun i => congrArg Point.mk (Center.Hom.comm (ε Φ) (U.F.obj i.2))
  inv := Center.Hom.mk (level (Y := 𝟙_ (IndDiagram C)) (X := mapObj₂ (centralCurry Φ) (𝟙_ _) (𝟙_ _))
      (fun _ => ⟨⟨⟩⟩) (fun _ => (η Φ).f) fun _ => ⟨𝟙 _, ((congrArg (· ≫ (η Φ).f)
        (map_id_f Φ (𝟙_ _))).trans (Category.id_comp _)).trans (Category.comp_id _).symm⟩)
    fun U => hom_ext fun i => congrArg Point.mk (Center.Hom.comm (η Φ) (U.F.obj i.2))
  hom_inv_id := Center.ext _ _ (hom_ext fun _ => congrArg Point.mk
    (congrArg Center.Hom.f (Functor.Monoidal.ε_η Φ)))
  inv_hom_id := Center.ext _ _ (hom_ext fun _ => congrArg Point.mk
    (congrArg Center.Hom.f (Functor.Monoidal.η_ε Φ)))

theorem rep_centralUnit : Rep (X := 𝟙_ (IndDiagram C))
    (Y := mapObj₂ (centralCurry Φ) (𝟙_ _) (𝟙_ _)) (j := ⟨⟨⟩⟩) (k := (⟨⟨⟩⟩, ⟨⟨⟩⟩))
      (centralUnit Φ).hom.f (ε Φ).f :=
  rfl

/-- A monoidal functor of two variables to the Drinfeld centre is monoidal on diagrams. -/
noncomputable instance centralMonoidal : (centralFunctor Φ).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := centralUnit Φ
      μIso := centralTensorator Φ
      μIso_hom_natural_left := fun {p p'} f q => Center.ext _ _ (hom_ext fun i => by
        obtain ⟨_, f₁, h₁⟩ := exists_rep f.1 i.1.1
        obtain ⟨_, f₂, h₂⟩ := exists_rep f.2 i.1.2
        exact ((rep_whiskerRight (rep_uncurry_centralCurry_map Φ h₁ h₂) _ i.2).comp
          (rep_centralTensorator Φ p' q _ _ i.2.1 i.2.2)).eq
            ((rep_centralTensorator Φ p q i.1.1 i.1.2 i.2.1 i.2.2).comp
              (rep_uncurry_centralCurry_map Φ (rep_whiskerRight h₁ q.1 i.2.1)
                (rep_whiskerRight h₂ q.2 i.2.2)))
            (congrArg Center.Hom.f (μ_natural_left Φ (Prod.mkHom f₁ f₂)
              (q.1.F.obj i.2.1, q.2.F.obj i.2.2))))
      μIso_hom_natural_right := fun {p p'} q f => Center.ext _ _ (hom_ext fun i => by
        obtain ⟨_, f₁, h₁⟩ := exists_rep f.1 i.2.1
        obtain ⟨_, f₂, h₂⟩ := exists_rep f.2 i.2.2
        exact ((rep_whiskerLeft _ i.1 (rep_uncurry_centralCurry_map Φ h₁ h₂)).comp
          (rep_centralTensorator Φ q p' i.1.1 i.1.2 _ _)).eq
            ((rep_centralTensorator Φ q p i.1.1 i.1.2 i.2.1 i.2.2).comp
              (rep_uncurry_centralCurry_map Φ (rep_whiskerLeft q.1 i.1.1 h₁)
                (rep_whiskerLeft q.2 i.1.2 h₂)))
            (congrArg Center.Hom.f (μ_natural_right Φ (q.1.F.obj i.1.1, q.2.F.obj i.1.2)
              (Prod.mkHom f₁ f₂))))
      associativity := fun p q r => Center.ext _ _ (hom_ext fun i =>
        ((rep_whiskerRight (rep_centralTensorator Φ p q i.1.1.1 i.1.1.2 i.1.2.1 i.1.2.2) _
          i.2).comp ((rep_centralTensorator Φ (p ⊗ q) r (i.1.1.1, i.1.2.1) (i.1.1.2, i.1.2.2) i.2.1
            i.2.2).comp (rep_uncurry_centralCurry_map Φ (rep_associator p.1 q.1 r.1 _ _ _)
              (rep_associator p.2 q.2 r.2 _ _ _)))).eq rfl
          (congrArg Center.Hom.f (Functor.LaxMonoidal.associativity Φ
            (p.1.F.obj i.1.1.1, p.2.F.obj i.1.1.2) (q.1.F.obj i.1.2.1, q.2.F.obj i.1.2.2)
            (r.1.F.obj i.2.1, r.2.F.obj i.2.2))))
      left_unitality := fun p => Center.ext _ _ (hom_ext fun i => Rep.eq rfl
        ((rep_whiskerRight (rep_centralUnit Φ) _ i.2).comp
          ((rep_centralTensorator Φ (𝟙_ _) p _ _ i.2.1 i.2.2).comp
            (rep_uncurry_centralCurry_map Φ (rep_leftUnitor p.1 _) (rep_leftUnitor p.2 _))))
        (congrArg Center.Hom.f (Functor.LaxMonoidal.left_unitality Φ
          (p.1.F.obj i.2.1, p.2.F.obj i.2.2))))
      right_unitality := fun p => Center.ext _ _ (hom_ext fun i => Rep.eq rfl
        ((rep_whiskerLeft _ i.1 (rep_centralUnit Φ)).comp
          ((rep_centralTensorator Φ p (𝟙_ _) i.1.1 i.1.2 _ _).comp
            (rep_uncurry_centralCurry_map Φ (rep_rightUnitor p.1 _) (rep_rightUnitor p.2 _))))
        (congrArg Center.Hom.f (Functor.LaxMonoidal.right_unitality Φ
          (p.1.F.obj i.1.1, p.2.F.obj i.1.2)))) }

end Monoidal

end CategoryTheory.IndDiagram
