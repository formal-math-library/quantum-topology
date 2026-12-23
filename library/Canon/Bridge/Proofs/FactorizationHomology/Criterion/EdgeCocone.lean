/-
Cocones on data of maps into the simplicial set of locally presentable linear categories.
-/
import Canon.Lemmas.PrOperad.CellMap.Cylinder
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Cocones on vertices, edges and triangles

For data `D` on a simplicial set `K` and a family `E`:

* `FactorizationHomology.Bridge.EdgeCocone D E`: a morphism to `E` at every vertex, an
  isomorphism at every edge and an equation at every triangle, a groupoid;
* `EdgeCocone.postcomp`: composition with a morphism out of `E`;
* `EdgeCocone.IsUniversal`: every cocone factors, and isomorphisms of cocones come from exactly
  one isomorphism of morphisms;
* `EdgeCocone.ofTransf`, `EdgeCocone.toTransf`: cocones are the data between `D` and constant
  data.
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam

variable {k : Type w} [CommRing k] {K L : SSet.{w + 2}}

/-- Two commuting squares side by side. -/
theorem comp_square {A : Type*} [Category A] {a₀ a₁ a₂ b₀ b₁ b₂ : A} {f : a₀ ⟶ a₁} {g : a₁ ⟶ a₂}
    {f' : b₀ ⟶ b₁} {g' : b₁ ⟶ b₂} {u₀ : a₀ ⟶ b₀} {u₁ : a₁ ⟶ b₁} {u₂ : a₂ ⟶ b₂}
    (h : f ≫ u₁ = u₀ ≫ f') (h' : g ≫ u₂ = u₁ ≫ g') : (f ≫ g) ≫ u₂ = u₀ ≫ f' ≫ g' := by
  rw [Category.assoc, h', reassoc_of% h]

/-- A commuting square with two sides inverted. -/
theorem inv_square {A : Type*} [Category A] {a₀ a₁ b₀ b₁ : A} {f : a₀ ⟶ a₁} {fi : a₁ ⟶ a₀}
    {f' : b₀ ⟶ b₁} {fi' : b₁ ⟶ b₀} {u₀ : a₀ ⟶ b₀} {u₁ : a₁ ⟶ b₁} (h : f ≫ u₁ = u₀ ≫ f')
    (hi : fi ≫ f = 𝟙 _) (hi' : f' ≫ fi' = 𝟙 _) : fi ≫ u₀ = u₁ ≫ fi' := by
  rw [← Category.comp_id u₀, ← hi', ← reassoc_of% h, reassoc_of% hi]

/-- A morphism of families discards no member. -/
def IsUnaryHom {X Y : PrOp.Fam.{w} k} (f : X ⟶ Y) : Prop :=
  ∀ i, f.1.1 (some i) ≠ none

theorem IsUnaryHom.comp {X Y Z : PrOp.Fam.{w} k} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsUnaryHom f)
    (hg : IsUnaryHom g) : IsUnaryHom (f ≫ g) := fun i => by
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hf i)
  change g.1.1 (f.1.1 (some i)) ≠ none
  rw [hj]
  exact hg j

theorem IsUnaryHom.of_hom {X Y : PrOp.Fam.{w} k} {f g : X ⟶ Y} (a : f ⟶ g) (hg : IsUnaryHom g) :
    IsUnaryHom f := fun i => by
  rw [a.2]
  exact hg i

theorem isUnaryHom_id (X : PrOp.Fam.{w} k) : IsUnaryHom (𝟙 X) := fun i => Option.some_ne_none i

/-- The constant data at a family. -/
@[implicit_reducible] def CellMap.constData (K : SSet.{w + 2}) (E : PrOp.Fam.{w} k) :
    CellMap k K where
  obj _ := E
  map _ := 𝟙 E
  cell _ := eqToHom (Category.id_comp _).symm
  map_id _ := rfl
  cell_idComp _ := rfl
  cell_compId _ := rfl
  cocycle _ _ _ _ _ _ _ _ _ _ := rfl

/-- A cocone with vertex `E`: a morphism at every vertex, an isomorphism at every edge and one
equation at every triangle. -/
structure EdgeCocone (D : CellMap k K) (E : PrOp.Fam.{w} k) where
  /-- The morphism at a vertex. -/
  leg : ∀ a, D.obj a ⟶ E
  isUnary_leg : ∀ a, IsUnaryHom (leg a)
  /-- The isomorphism at an edge. -/
  cell : ∀ {a b : K _⦋0⦌} (e : SSet.Edge a b), leg a ⟶ D.map e ≫ leg b
  cell_comp : ∀ {a b c : K _⦋0⦌} {e₀₁ : SSet.Edge a b} {e₁₂ : SSet.Edge b c}
    {e₀₂ : SSet.Edge a c} (t : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂) (x : (D.obj a).total),
    cellApp (cell e₀₁) x ≫ cellApp (cell e₁₂) ((Hom.functor (D.map e₀₁)).obj x) =
      cellApp (cell e₀₂) x ≫ (Hom.functor (leg c)).map (cellApp (D.cell t) x)

namespace EdgeCocone

variable {D : CellMap k K} {E E' : PrOp.Fam.{w} k}

/-- An isomorphism of cocones. -/
@[ext]
structure Hom (G G' : EdgeCocone D E) where
  /-- The isomorphism at a vertex. -/
  app : ∀ a, G.leg a ⟶ G'.leg a
  comm : ∀ {a b : K _⦋0⦌} (e : SSet.Edge a b) (x : (D.obj a).total),
    cellApp (app a) x ≫ cellApp (G'.cell e) x =
      cellApp (G.cell e) x ≫ cellApp (app b) ((Hom.functor (D.map e)).obj x)

attribute [reassoc] Hom.comm cell_comp

/-- Cocones form a category. -/
instance : Category (EdgeCocone D E) where
  Hom := Hom
  id _ := ⟨fun _ => 𝟙 _, fun _ _ => (Category.id_comp _).trans (Category.comp_id _).symm⟩
  comp m m' := ⟨fun a => m.app a ≫ m'.app a, fun e x =>
    comp_square (m.comm e x) (m'.comm e x)⟩
  id_comp _ := Hom.ext (funext fun _ => Category.id_comp _)
  comp_id _ := Hom.ext (funext fun _ => Category.comp_id _)
  assoc _ _ _ := Hom.ext (funext fun _ => Category.assoc _ _ _)

@[ext]
theorem hom_ext {G G' : EdgeCocone D E} {m m' : G ⟶ G'} (h : ∀ a, m.app a = m'.app a) : m = m' :=
  Hom.ext (funext h)

@[simp]
theorem comp_app {G G' G'' : EdgeCocone D E} (m : G ⟶ G') (m' : G' ⟶ G'') (a : K _⦋0⦌) :
    (m ≫ m').app a = m.app a ≫ m'.app a :=
  rfl

@[simp]
theorem id_app (G : EdgeCocone D E) (a : K _⦋0⦌) : Hom.app (𝟙 G) a = 𝟙 (G.leg a) :=
  rfl

/-- Cocones form a groupoid. -/
instance : Groupoid (EdgeCocone D E) where
  inv m := ⟨fun a => Groupoid.inv (m.app a), fun e x => inv_square (m.comm e x)
    (CellMap.inv_hom_comp_cellApp _ _) (CellMap.hom_inv_comp_cellApp _ _)⟩
  inv_comp _ := hom_ext fun _ => Groupoid.inv_comp _
  comp_inv _ := hom_ext fun _ => Groupoid.comp_inv _

/-- A cocone composed with a morphism out of its vertex. -/
def postcomp (G : EdgeCocone D E) (f : E ⟶ E') (hf : IsUnaryHom f) : EdgeCocone D E' where
  leg a := G.leg a ≫ f
  isUnary_leg a := (G.isUnary_leg a).comp hf
  cell e := PrOp.Fam.whiskerRight (G.cell e) f
  cell_comp t x := by
    simp only [cellApp_whiskerRight]
    exact ((Hom.functor f).map_comp _ _).symm.trans
      ((congrArg (Hom.functor f).map (G.cell_comp t x)).trans ((Hom.functor f).map_comp _ _))

/-- The cocone is universal: every cocone factors through it, and every isomorphism of cocones
comes from exactly one isomorphism of morphisms. -/
structure IsUniversal (G : EdgeCocone D E) : Prop where
  exists_fac : ∀ {E' : PrOp.Fam.{w} k}, E'.1 = 1 → ∀ G' : EdgeCocone D E',
    ∃ (f : E ⟶ E') (hf : IsUnaryHom f), Nonempty (G.postcomp f hf ⟶ G')
  exists_cell : ∀ {E' : PrOp.Fam.{w} k}, E'.1 = 1 → ∀ {f g : E ⟶ E'} {hf : IsUnaryHom f}
    {hg : IsUnaryHom g} (m : G.postcomp f hf ⟶ G.postcomp g hg),
    ∃ γ : f ⟶ g, ∀ a x, cellApp γ ((Hom.functor (G.leg a)).obj x) = cellApp (m.app a) x
  cell_ext : ∀ {E' : PrOp.Fam.{w} k}, E'.1 = 1 → ∀ {f g : E ⟶ E'}, IsUnaryHom g →
    ∀ (γ γ' : f ⟶ g), (∀ a x, cellApp γ ((Hom.functor (G.leg a)).obj x) =
      cellApp γ' ((Hom.functor (G.leg a)).obj x)) → γ = γ'

/-! ### Cocones and data between the ends -/

/-- The data between `D` and constant data of a cocone. -/
def toTransf (G : EdgeCocone D E) : Transf ![D, CellMap.constData K E] where
  app a := G.leg a
  nat e := G.cell e
  comp t x := (G.cell_comp t x).symm.trans (Category.id_comp _).symm

/-- The cocone of data between `D` and constant data. -/
def ofTransf (τ : Transf ![D, CellMap.constData K E]) (hτ : ∀ a, IsUnaryHom (τ.app a)) :
    EdgeCocone D E where
  leg a := τ.app a
  isUnary_leg := hτ
  cell e := τ.nat e
  cell_comp t x := ((τ.comp t x).trans (Category.id_comp _)).symm

end EdgeCocone

end FactorizationHomology.Bridge

end
