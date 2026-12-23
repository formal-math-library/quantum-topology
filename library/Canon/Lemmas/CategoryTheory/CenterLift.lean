import Mathlib.CategoryTheory.Monoidal.Center

/-!
# Lifting a monoidal functor to the Drinfeld centre

Let `G : P ⥤ M` be a functor to a monoidal category and `b` a family of half-braidings of the
objects `G p` with which the morphisms `G f` commute.  Then `p ↦ (G p, b p)` is a functor
`CategoryTheory.Center.liftFunctor G b hmap` from `P` to the Drinfeld centre of `M`, over `G`.
When `G` is monoidal and its unit map and tensorators commute with the half-braidings `b`,
the lifted functor is monoidal with the same unit map and tensorators
(`CategoryTheory.Center.liftFunctorMonoidal`), and when `P` is braided and `G` sends the
braiding of `p` and `q` to the half-braiding `b p` at `G q`, it is braided
(`CategoryTheory.Center.liftFunctorBraided`).
-/

namespace CategoryTheory.Center

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe v₁ v₂ u₁ u₂

variable {P : Type u₁} [Category.{v₁} P] {M : Type u₂} [Category.{v₂} M] [MonoidalCategory M]

/-- A two-sided inverse of the underlying morphism of a morphism of the Drinfeld centre
commutes with the half-braidings. -/
theorem comm_of_inverse {X Y : Center M} (f : X ⟶ Y) (g : Y.1 ⟶ X.1)
    (h₁ : f.f ≫ g = 𝟙 X.1) (h₂ : g ≫ f.f = 𝟙 Y.1) (U : M) :
    g ▷ U ≫ (X.2.β U).hom = (Y.2.β U).hom ≫ U ◁ g := by
  calc g ▷ U ≫ (X.2.β U).hom
      = g ▷ U ≫ ((X.2.β U).hom ≫ U ◁ f.f) ≫ U ◁ g := by
        rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, h₁,
          MonoidalCategory.whiskerLeft_id, Category.comp_id]
    _ = g ▷ U ≫ (f.f ▷ U ≫ (Y.2.β U).hom) ≫ U ◁ g := by rw [f.comm U]
    _ = (Y.2.β U).hom ≫ U ◁ g := by
        rw [Category.assoc, ← comp_whiskerRight_assoc, h₂, id_whiskerRight, Category.id_comp]

section Lift

variable (G : P ⥤ M) (b : ∀ p, HalfBraiding (G.obj p))
  (hmap : ∀ {p q : P} (f : p ⟶ q) (U : M),
    G.map f ▷ U ≫ ((b q).β U).hom = ((b p).β U).hom ≫ U ◁ G.map f)

/-- The functor to the Drinfeld centre over a functor `G`, given by half-braidings of the
values of `G` with which the images of the morphisms commute. -/
def liftFunctor : P ⥤ Center M where
  obj p := ⟨G.obj p, b p⟩
  map f := ⟨G.map f, hmap f⟩
  map_id p := Center.ext _ _ (G.map_id p)
  map_comp f g := Center.ext _ _ (G.map_comp f g)

/-- The lifted functor is faithful when `G` is. -/
theorem liftFunctor_faithful [G.Faithful] : (liftFunctor G b hmap).Faithful where
  map_injective h := G.map_injective (congrArg Center.Hom.f h)

/-- The lifted functor is full when every morphism `G p ⟶ G q` that commutes with the
half-braidings is the image of a morphism. -/
theorem liftFunctor_full
    (hfull : ∀ {p q : P} (g : G.obj p ⟶ G.obj q),
      (∀ U : M, g ▷ U ≫ ((b q).β U).hom = ((b p).β U).hom ≫ U ◁ g) → ∃ f : p ⟶ q, G.map f = g) :
    (liftFunctor G b hmap).Full where
  map_surjective {p q} g := by
    obtain ⟨f, hf⟩ := hfull g.f g.comm
    exact ⟨f, Center.ext _ _ hf⟩

variable [MonoidalCategory P] [G.Monoidal]
  (hε : ∀ U : M, ε G ▷ U ≫ ((b (𝟙_ P)).β U).hom =
    ((𝟙_ (Center M)).2.β U).hom ≫ U ◁ ε G)
  (hμ : ∀ (p q : P) (U : M), μ G p q ▷ U ≫ ((b (p ⊗ q)).β U).hom =
    ((α_ (G.obj p) (G.obj q) U).hom ≫ G.obj p ◁ ((b q).β U).hom ≫
      (α_ (G.obj p) U (G.obj q)).inv ≫ ((b p).β U).hom ▷ G.obj q ≫
        (α_ U (G.obj p) (G.obj q)).hom) ≫ U ◁ μ G p q)

/-- The unit isomorphism of the lifted functor, over that of `G`. -/
def liftFunctorεIso : 𝟙_ (Center M) ≅ (liftFunctor G b hmap).obj (𝟙_ P) where
  hom := ⟨ε G, hε⟩
  inv := ⟨η G, comm_of_inverse (X := 𝟙_ (Center M)) (Y := (liftFunctor G b hmap).obj (𝟙_ P))
    ⟨ε G, hε⟩ (η G) (Functor.Monoidal.ε_η G) (Functor.Monoidal.η_ε G)⟩
  hom_inv_id := Center.ext _ _ (Functor.Monoidal.ε_η G)
  inv_hom_id := Center.ext _ _ (Functor.Monoidal.η_ε G)

/-- The tensorator isomorphisms of the lifted functor, over those of `G`. -/
def liftFunctorμIso (p q : P) :
    (liftFunctor G b hmap).obj p ⊗ (liftFunctor G b hmap).obj q ≅
      (liftFunctor G b hmap).obj (p ⊗ q) where
  hom := ⟨μ G p q, hμ p q⟩
  inv := ⟨δ G p q, comm_of_inverse
    (X := (liftFunctor G b hmap).obj p ⊗ (liftFunctor G b hmap).obj q)
    (Y := (liftFunctor G b hmap).obj (p ⊗ q)) ⟨μ G p q, hμ p q⟩ (δ G p q)
    (Functor.Monoidal.μ_δ G p q) (Functor.Monoidal.δ_μ G p q)⟩
  hom_inv_id := Center.ext _ _ (Functor.Monoidal.μ_δ G p q)
  inv_hom_id := Center.ext _ _ (Functor.Monoidal.δ_μ G p q)

/-- The lifted functor is monoidal, with the unit map and the tensorators of `G`, when these
commute with the half-braidings. -/
@[instance_reducible]
noncomputable def liftFunctorMonoidal : (liftFunctor G b hmap).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := liftFunctorεIso G b hmap hε
      μIso := liftFunctorμIso G b hmap hμ
      μIso_hom_natural_left := fun f X' => Center.ext _ _ (μ_natural_left G f X')
      μIso_hom_natural_right := fun X' f => Center.ext _ _ (μ_natural_right G X' f)
      associativity := fun X Y Z => Center.ext _ _ (Functor.LaxMonoidal.associativity G X Y Z)
      left_unitality := fun X => Center.ext _ _ (Functor.LaxMonoidal.left_unitality G X)
      right_unitality := fun X => Center.ext _ _ (Functor.LaxMonoidal.right_unitality G X) }

/-- The lifted functor is braided when `G` sends the braiding of `p` and `q` to the
half-braiding of `G p` at `G q`, up to the tensorators. -/
@[instance_reducible]
noncomputable def liftFunctorBraided [BraidedCategory P]
    (hbr : ∀ p q : P, μ G p q ≫ G.map (β_ p q).hom = ((b p).β (G.obj q)).hom ≫ μ G q p) :
    (liftFunctor G b hmap).Braided :=
  letI := liftFunctorMonoidal G b hmap hε hμ
  { braided := fun p q => Center.ext _ _ (hbr p q) }

end Lift

end CategoryTheory.Center
