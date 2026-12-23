import Canon.CobordismSingularities.LoopMorphisms
import Canon.Lemmas.HigherCat.Equivariant
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.CategoryTheory.Pi.Basic

/-!
# Products with the cube of looped directions, the boundary at the unit

For `k + m = n`, a diagram `A` over pairs of an object of Segal's category and a multi-index in
`m` directions gives one in `n` directions, its product with the cube of the first `k`, at the unit
on the boundary: at `(⟨l⟩, c)` it consists of the pairs of a map from `c` to the cell
`(1, …, 1, 0, …, 0)` with `k` entries `1` and a simplex of `A` at `⟨l⟩`
and the last `m` entries of `c`, which comes from the unit, the values at `⟨0⟩`, when the map is
on the boundary in the first `k` directions.  Coherent maps out of it stand for maps
of `A` into a `k`-fold looping at the unit.

A simplicial group acting on `A` acts on the product.  A cell of `A` in multi-index
`(0, …, 0)` gives a map to the product from the pointed cell of the objects of the looping,
and one in multi-index `(1, 0, …, 0)` whose start is at the unit gives a map from that of the
arrows out of the unit.

## Main definitions

* `CobordismSingularities.cubeProductUnitOnBoundary e A`: the product with the cube of the looped
  directions, the boundary at the unit.
* `CobordismSingularities.cubeProductUnitOnBoundaryMod G k e A`: that product for a diagram with
  an action.
* `CobordismSingularities.cubeProductCell`, `CobordismSingularities.cubeProductUnitCell`: the maps
  from the pointed cells.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace CobordismSingularities

open HigherCat

variable {n k m : ℕ}

/-- The morphism of `⟨l⟩` to itself that sends everything to the base point. -/
def toBasePoint (l : SegalGamma) : l ⟶ l :=
  SegalGamma.ofFun (m := l) (m' := l) fun _ => 0

/-- The morphism to the base point takes the value `0`. -/
theorem toBasePoint_toFun (l : SegalGamma) (x : Fin (Nat.succ l)) :
    (toBasePoint l).hom.toFun x = 0 := by
  induction x using Fin.cases <;> rfl

/-- The morphisms to the base point commute with all morphisms. -/
theorem toBasePoint_comp {l l' : SegalGamma} (g : l ⟶ l') :
    toBasePoint l ≫ g = g ≫ toBasePoint l' := by
  refine SegalGamma.hom_ext fun j => ?_
  show g.hom.toFun ((toBasePoint l).hom.toFun j) = (toBasePoint l').hom.toFun (g.hom.toFun j)
  rw [toBasePoint_toFun, toBasePoint_toFun]
  exact g.hom.map_point

/-- The morphism to the base point is idempotent. -/
theorem toBasePoint_idem (l : SegalGamma) : toBasePoint l ≫ toBasePoint l = toBasePoint l :=
  SegalGamma.hom_ext fun j => by
    show (toBasePoint l).hom.toFun ((toBasePoint l).hom.toFun j) =
      (toBasePoint l).hom.toFun j
    rw [toBasePoint_toFun, toBasePoint_toFun]

section Product

variable {c : Fin n → SimplexCategory} (B : UnitPart c)
  (F : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u})

/-- What the morphism to the base point does to the values of a diagram: the projection onto what
comes from the values at `⟨0⟩`. -/
def unitPoint (X : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) : F.obj X ⟶ F.obj X :=
  F.map (Prod.mkHom (toBasePoint X.1) (𝟙 X.2))

/-- The projection to the unit commutes with the maps of the diagram. -/
theorem unitPoint_naturality {X Y : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ} (f : X ⟶ Y)
    (Δ : SimplexCategoryᵒᵖ) (a : (F.obj X).obj Δ) :
    (F.map f).app Δ ((unitPoint F X).app Δ a) = (unitPoint F Y).app Δ ((F.map f).app Δ a) := by
  have e : unitPoint F X ≫ F.map f = F.map f ≫ unitPoint F Y := by
    simp only [unitPoint, ← F.map_comp]
    exact congrArg F.map (Prod.ext (toBasePoint_comp f.1)
      ((Category.id_comp f.2).trans (Category.comp_id f.2).symm))
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e Δ) a

/-- The projection to the unit is idempotent. -/
theorem unitPoint_idem (X : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (Δ : SimplexCategoryᵒᵖ)
    (a : (F.obj X).obj Δ) :
    (unitPoint F X).app Δ ((unitPoint F X).app Δ a) = (unitPoint F X).app Δ a := by
  have e : unitPoint F X ≫ unitPoint F X = unitPoint F X := by
    simp only [unitPoint, ← F.map_comp]
    exact congrArg F.map (Prod.ext (toBasePoint_idem X.1) (Category.id_comp _))
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e Δ) a

/-- The values of the product of the cell `c`, pointed by its part `B`, with a diagram `F`: the
pairs of a morphism into `c` and a simplex of `F`, which is at the unit when the morphism lies in
`B`. -/
def pointedProductObj (X : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) : SSet.{u} where
  obj Δ := {p : (X.2.unop ⟶ c) × (F.obj X).obj Δ // B.Mem p.1 → (unitPoint F X).app Δ p.2 = p.2}
  map θ := ↾fun p => ⟨(p.1.1, (F.obj X).map θ p.1.2), fun h => by
    rw [NatTrans.naturality_apply, p.2 h]⟩
  map_id Δ := ConcreteCategory.hom_ext _ _ fun p =>
    by exact Subtype.ext (Prod.ext rfl (ConcreteCategory.congr_hom ((F.obj X).map_id Δ) p.1.2))
  map_comp θ θ' := ConcreteCategory.hom_ext _ _ fun p =>
    by exact Subtype.ext (Prod.ext rfl
      (ConcreteCategory.congr_hom ((F.obj X).map_comp θ θ') p.1.2))

open scoped Classical in
/-- The image of a simplex under a map of the product: it is moved by the map of `F`, and then to
the unit if the new morphism into `c` lies in `B`. -/
noncomputable def pointedProductStep {X Y : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ} (f : X ⟶ Y)
    (φ : X.2.unop ⟶ c) (Δ : SimplexCategoryᵒᵖ) (a : (F.obj X).obj Δ) : (F.obj Y).obj Δ :=
  if B.Mem (f.2.unop ≫ φ) then (unitPoint F Y).app Δ ((F.map f).app Δ a) else (F.map f).app Δ a

/-- The product of the cell `c`, pointed by its part `B`, with a diagram `F`. -/
noncomputable def pointedProduct : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u} where
  obj := pointedProductObj B F
  map {X Y} f :=
    { app := fun Δ => ↾fun p =>
        ⟨(f.2.unop ≫ p.1.1, pointedProductStep B F f p.1.1 Δ p.1.2), fun h => by
          rw [pointedProductStep, if_pos h, unitPoint_idem]⟩
      naturality := fun Δ Δ' θ => ConcreteCategory.hom_ext _ _ fun p => by
        refine Subtype.ext (Prod.ext rfl ?_)
        show pointedProductStep B F f p.1.1 Δ' ((F.obj X).map θ p.1.2) =
          (F.obj Y).map θ (pointedProductStep B F f p.1.1 Δ p.1.2)
        simp only [pointedProductStep]
        split <;> simp only [NatTrans.naturality_apply] }
  map_id X := by
    refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun p => ?_)
    refine Subtype.ext (Prod.ext (Category.id_comp p.1.1) ?_)
    show pointedProductStep B F (𝟙 X) p.1.1 Δ p.1.2 = p.1.2
    have hF : (F.map (𝟙 X)).app Δ p.1.2 = p.1.2 := by
      rw [F.map_id]
      rfl
    rw [pointedProductStep, hF]
    split
    next h => exact p.2 ((Category.id_comp p.1.1) ▸ h)
    next h => rfl
  map_comp {X Y Z} f g := by
    refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun p => ?_)
    refine Subtype.ext (Prod.ext (Category.assoc _ _ p.1.1) ?_)
    show pointedProductStep B F (f ≫ g) p.1.1 Δ p.1.2 =
      pointedProductStep B F g (f.2.unop ≫ p.1.1) Δ (pointedProductStep B F f p.1.1 Δ p.1.2)
    have e : (f ≫ g).2.unop ≫ p.1.1 = g.2.unop ≫ f.2.unop ≫ p.1.1 := Category.assoc _ _ _
    have hF : (F.map (f ≫ g)).app Δ p.1.2 = (F.map g).app Δ ((F.map f).app Δ p.1.2) := by
      rw [F.map_comp]
      rfl
    simp only [pointedProductStep, hF]
    classical
    rw [if_congr (iff_of_eq (congrArg (fun t => B.Mem t) e)) rfl rfl]
    by_cases h : B.Mem (f.2.unop ≫ p.1.1)
    · simp only [if_pos (B.comp g.2.unop h), if_pos h, unitPoint_naturality, unitPoint_idem]
    · rw [if_neg h]

variable {F}

/-- The map of products with a pointed cell given by a map of diagrams. -/
noncomputable def pointedProductMap {F' : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
    (α : F ⟶ F') : pointedProduct B F ⟶ pointedProduct B F' where
  app X :=
    { app := fun Δ => ↾fun p => ⟨(p.1.1, (α.app X).app Δ p.1.2), fun h => by
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app
          (α.naturality (Prod.mkHom (toBasePoint X.1) (𝟙 X.2))) Δ) p.1.2).symm.trans ?_
        exact congrArg _ (p.2 h)⟩
      naturality := fun Δ Δ' θ => ConcreteCategory.hom_ext _ _ fun p => by
        exact Subtype.ext (Prod.ext rfl (NatTrans.naturality_apply (α.app X) θ p.1.2 :)) }
  naturality X Y f := by
    refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun p => ?_)
    refine Subtype.ext (Prod.ext rfl ?_)
    show (α.app Y).app Δ (pointedProductStep B F f p.1.1 Δ p.1.2) =
      pointedProductStep B F' f p.1.1 Δ ((α.app X).app Δ p.1.2)
    have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (α.naturality f) Δ) p.1.2
    simp only [pointedProductStep]
    split
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app
        (α.naturality (Prod.mkHom (toBasePoint Y.1) (𝟙 Y.2))) Δ) _).trans
        (congrArg ((unitPoint F' Y).app Δ) h₁)
    · exact h₁

section Cell

variable {c' : Fin n → SimplexCategory} (p : (F.obj (((1 : ℕ), op c') : SegalGamma × _)) _⦋0⦌)

/-- The restriction of a cell of `F⟨1⟩` along a morphism into its multi-index, moved by a
morphism out of `⟨1⟩`. -/
def movedCell {X : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ}
    (g : @Quiver.Hom SegalGamma _ (1 : ℕ) X.1) (φ : X.2.unop ⟶ c') : (F.obj X) _⦋0⦌ :=
  (F.map (Prod.mkHom g φ.op : (((1 : ℕ), op c') : SegalGamma × _) ⟶ X)).app _ p

/-- Restricted and moved cells go to restricted and moved cells. -/
theorem map_movedCell {X Y : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ} (f : X ⟶ Y)
    (g : @Quiver.Hom SegalGamma _ (1 : ℕ) X.1) (φ : X.2.unop ⟶ c') :
    (F.map f).app _ (movedCell p g φ) = movedCell p (g ≫ f.1) (f.2.unop ≫ φ) := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp _ f).symm _) p).trans ?_
  rfl

/-- The projection to the unit moves a cell by the morphism to the base point. -/
theorem unitPoint_movedCell {X : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ}
    (g : @Quiver.Hom SegalGamma _ (1 : ℕ) X.1) (φ : X.2.unop ⟶ c') :
    (unitPoint F X).app _ (movedCell p g φ) = movedCell p (g ≫ toBasePoint X.1) φ :=
  (map_movedCell p _ g φ).trans (congrArg (movedCell p _) (Category.id_comp φ))

/-- The morphism out of `⟨1⟩` at the base point factors through the morphism to the base
point. -/
theorem ofFun_zero_eq {l : SegalGamma} (g : @Quiver.Hom SegalGamma _ (1 : ℕ) l) :
    (SegalGamma.ofFun (m := 1) fun _ => 0) = g ≫ toBasePoint l :=
  SegalGamma.hom_ext fun j => by
    show _ = (toBasePoint l).hom.toFun (g.hom.toFun j)
    rw [toBasePoint_toFun]
    induction j using Fin.cases <;> rfl

/-- The map from a pointed cell to a product that a cell `p` of `F⟨1⟩` and a map `v` of
multi-indices give, when only the part `B'` is sent into `B` and `p` is at the unit on the rest of
`B'`. -/
noncomputable def pointedProductCell {B' : UnitPart c'} (v : c' ⟶ c)
    (hv : ∀ ⦃l : Fin n → SimplexCategory⦄ (φ : l ⟶ c'), B.Mem (φ ≫ v) → B'.Mem φ)
    (hp : ∀ ⦃l : Fin n → SimplexCategory⦄ (φ : l ⟶ c'), B'.Mem φ → ¬ B.Mem (φ ≫ v) →
      (unitPoint F (((1 : ℕ), op l) : SegalGamma × _)).app _
          (movedCell (X := (((1 : ℕ), op l) : SegalGamma × _)) p (𝟙 _) φ) =
        movedCell (X := (((1 : ℕ), op l) : SegalGamma × _)) p (𝟙 _) φ) :
    pointedCellDiagram.{u} B' ⟶ pointedProduct B F where
  app X := discreteLift (K := pointedProductObj B F X) fun s =>
    ⟨(s.down.1.1 ≫ v,
      movedCell p (SegalGamma.ofFun (m := 1) fun _ => s.down.1.2) s.down.1.1), fun h => by
      rw [unitPoint_movedCell, s.down.2 (hv _ h), ← ofFun_zero_eq]⟩
  naturality X Y f := by
    refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun s => ?_)
    rcases s with ⟨⟨⟨φ, j⟩, hj⟩⟩
    classical
    show (pointedProductObj B F Y).map _ _ =
      ((pointedProduct B F).map f).app Δ ((pointedProductObj B F X).map _ _)
    refine Eq.trans ?_ (NatTrans.naturality_apply ((pointedProduct B F).map f) _ _).symm
    refine congrArg _ (Subtype.ext (Prod.ext (Category.assoc _ _ _) ?_))
    let j' : Fin (Nat.succ Y.1) := if B'.Mem (f.2.unop ≫ φ) then 0 else f.1.hom.toFun j
    let g : @Quiver.Hom SegalGamma _ (1 : ℕ) X.1 := SegalGamma.ofFun (m := 1) fun _ => j
    show movedCell p (SegalGamma.ofFun (m := 1) fun _ => j') (f.2.unop ≫ φ) =
      pointedProductStep B F f (φ ≫ v) _ (movedCell p g φ)
    rw [pointedProductStep, map_movedCell, unitPoint_movedCell]
    have hu : f.2.unop ≫ φ ≫ v = (f.2.unop ≫ φ) ≫ v := (Category.assoc _ _ _).symm
    by_cases hB' : B'.Mem (f.2.unop ≫ φ)
    · have ej : j' = 0 := if_pos hB'
      rw [ej, ofFun_zero_eq (g ≫ f.1)]
      split
      · rfl
      next h =>
        rw [hu] at h
        have e := congrArg ((F.map (Prod.mkHom (g ≫ f.1) (𝟙 Y.2) :
          (((1 : ℕ), Y.2) : SegalGamma × _) ⟶ Y)).app _) (hp _ hB' h)
        rw [unitPoint_naturality, map_movedCell, unitPoint_movedCell] at e
        simpa [Prod.mkHom] using e
    · have ej : j' = f.1.hom.toFun j := if_neg hB'
      rw [if_neg fun h => hB' (hv _ (hu ▸ h)), ej]
      refine congrArg (fun t => movedCell p t (f.2.unop ≫ φ)) (SegalGamma.hom_ext fun t => ?_)
      induction t using Fin.cases with
      | zero => exact (g ≫ f.1).hom.map_point.symm
      | succ t => rfl

end Cell

section Action

variable (G : SSet.{u}) [GrpObj G]
  (F' : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ Mod SSet.{u} G)

/-- The maps of a diagram with an action are equivariant on simplices. -/
theorem map_hom_smulApp {X Y : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ} (f : X ⟶ Y)
    (Δ : SimplexCategoryᵒᵖ) (g : G.obj Δ) (a : (F'.obj X).X.obj Δ) :
    (F'.map f).hom.app Δ (smulApp G (F'.obj X).X g a) =
      smulApp G (F'.obj Y).X g ((F'.map f).hom.app Δ a) :=
  (isModHom_iff_smulApp G _ _ _).1 inferInstance Δ g a

/-- The action on the pairs of a morphism and a simplex: the morphism is kept. -/
noncomputable def pointedProductSmul (X : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) :
    G ⊗ pointedProductObj B (F' ⋙ Mod.forget _) X ⟶
      pointedProductObj B (F' ⋙ Mod.forget _) X where
  app Δ := ↾fun q : G.obj Δ × (pointedProductObj B (F' ⋙ Mod.forget _) X).obj Δ =>
    (⟨(q.2.1.1, smulApp G (F'.obj X).X q.1 q.2.1.2), fun h =>
      (map_hom_smulApp G F' _ Δ q.1 q.2.1.2).trans (congrArg (smulApp G _ q.1) (q.2.2 h))⟩ :
      (pointedProductObj B (F' ⋙ Mod.forget _) X).obj Δ)
  naturality Δ Δ' θ := ConcreteCategory.hom_ext _ _
    fun q : G.obj Δ × (pointedProductObj B (F' ⋙ Mod.forget _) X).obj Δ => by
      exact Subtype.ext (Prod.ext rfl (map_smulApp G (F'.obj X).X θ q.1 q.2.1.2).symm)

/-- A group acting on a diagram acts on the values of its product with a pointed cell through the
diagram. -/
noncomputable abbrev pointedProductModObj (X : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) :
    ModObj G ((pointedProduct B (F' ⋙ Mod.forget _)).obj X) where
  smul := pointedProductSmul B G F' X
  one_smul := SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _
    fun q : (𝟙_ SSet.{u}).obj Δ × (pointedProductObj B (F' ⋙ Mod.forget _) X).obj Δ => by
      exact Subtype.ext (Prod.ext rfl (oneApp_smulApp G (F'.obj X).X q.2.1.2))
  mul_smul := SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _
    fun q : (G.obj Δ × G.obj Δ) × (pointedProductObj B (F' ⋙ Mod.forget _) X).obj Δ => by
      exact Subtype.ext (Prod.ext rfl (mulApp_smulApp G (F'.obj X).X q.1.1 q.1.2 q.2.1.2))

/-- The maps of the product with a pointed cell are equivariant. -/
theorem isModHom_pointedProduct {X Y : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ} (f : X ⟶ Y) :
    letI := pointedProductModObj B G F'
    IsModHom G ((pointedProduct B (F' ⋙ Mod.forget _)).map f) := by
  let _ := pointedProductModObj B G F'
  refine (isModHom_iff_smulApp G _ _ _).2 fun Δ g q => Subtype.ext (Prod.ext rfl ?_)
  show pointedProductStep B (F' ⋙ Mod.forget _) f q.1.1 Δ (smulApp G (F'.obj X).X g q.1.2) =
    smulApp G (F'.obj Y).X g (pointedProductStep B (F' ⋙ Mod.forget _) f q.1.1 Δ q.1.2)
  simp only [pointedProductStep]
  split
  · exact (congrArg ((unitPoint (F' ⋙ Mod.forget _) Y).app Δ)
      (map_hom_smulApp G F' f Δ g q.1.2)).trans (map_hom_smulApp G F' _ Δ g _)
  · exact map_hom_smulApp G F' f Δ g q.1.2

end Action

end Product

section LastDirections

variable (e : k + m = n)

/-- The direction `k + j`: the `j`-th of the last `m` directions. -/
def lastDirection (j : Fin m) : Fin n :=
  ⟨k + j, e ▸ Nat.add_lt_add_left j.isLt k⟩

/-- The last `m` entries of a multi-index of `k + m` entries. -/
def lastDirections : (Fin n → SimplexCategory) ⥤ (Fin m → SimplexCategory) :=
  Pi.comap (fun _ : Fin n => SimplexCategory) (lastDirection e)

/-- A diagram in `m` directions, read in the last `m` of `k + m` directions. -/
def inLastDirections {E : Type*} [Category E]
    (A : SegalGamma × (Fin m → SimplexCategory)ᵒᵖ ⥤ E) :
    SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ E :=
  Functor.prod (𝟭 SegalGamma) (lastDirections e).op ⋙ A

/-- The product of a diagram `A` in `m` directions with the cube `(1, …, 1)` of `k` further,
first directions, with the boundary of the cube collapsed along the unit, for `k + m = n`: the
pushout of the product of the cube with `A` and the product of its boundary with the value of `A`
at `⟨0⟩`, over the product of its boundary with `A`.  At `(⟨l⟩, c)` it consists of the pairs of a
morphism from `c` to `(1, …, 1, 0, …, 0)` with `k` entries `1` and a simplex of `A` at `⟨l⟩` and
the last `m` entries of `c`, which comes from `⟨0⟩` when the morphism is constant in one of the
first `k` directions; a map of the diagram sends the simplex through `⟨0⟩` when the new morphism is
constant in one of them.

See more: standard textbooks
Convention: the boundary ∂□ × A is collapsed to ∂□ × A⟨0⟩ along the unit: a boundary simplex is fixed by A of ⟨l⟩ → ⟨0⟩ → ⟨l⟩, so it is one of A⟨0⟩, and maps into the boundary project to it; ∂□ is not shrunk further, as A⟨0⟩ need not be a point; the cube is in the first k directions, A in the last m. -/
noncomputable def cubeProductUnitOnBoundary
    (A : SegalGamma × (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}) :
    SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u} :=
  pointedProduct (UnitPart.looped k (morphismIndex n k)) (inLastDirections e A)

/-- The map of products with the cube given by a map of diagrams. -/
noncomputable def cubeProductMap {A A' : SegalGamma × (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
    (t : A ⟶ A') : cubeProductUnitOnBoundary e A ⟶ cubeProductUnitOnBoundary e A' :=
  pointedProductMap _ (Functor.whiskerLeft (Functor.prod (𝟭 SegalGamma) (lastDirections e).op) t)

end LastDirections

variable (G : SSet.{u}) [GrpObj G]

/-- The product with the cube, at the unit on its boundary, of a diagram with an action of a
simplicial group `G`: its underlying diagram is `cubeProductUnitOnBoundary` of the underlying
diagram of `A`, so pairs of a morphism to the cube and a simplex of `A`, one from `⟨0⟩` over the
boundary, and a simplex `g` of `G` sends such a pair `(φ, a)` to `(φ, g • a)`.

See more: standard textbooks
Convention: G acts through the factor A alone, so it keeps the boundary and the values from ⟨0⟩; the boundary is collapsed along the unit as in cubeProductUnitOnBoundary; the cube is in the first k directions, A in the last m. -/
noncomputable def cubeProductUnitOnBoundaryMod (k : ℕ) (e : k + m = n)
    (A : SegalGamma × (Fin m → SimplexCategory)ᵒᵖ ⥤ Mod SSet.{u} G) :
    SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ Mod SSet.{u} G where
  obj X :=
    letI : ModObj G ((cubeProductUnitOnBoundary e (A ⋙ Mod.forget _)).obj X) :=
      pointedProductModObj (UnitPart.looped k (morphismIndex n k)) G (inLastDirections e A) X
    ⟨(cubeProductUnitOnBoundary e (A ⋙ Mod.forget _)).obj X⟩
  map f := @Mod.Hom.mk _ _ _ _ _ _ G _ _ _ ((cubeProductUnitOnBoundary e (A ⋙ Mod.forget _)).map f)
    (isModHom_pointedProduct (UnitPart.looped k (morphismIndex n k)) G (inLastDirections e A) f)
  map_id X := Mod.hom_ext _ _ ((cubeProductUnitOnBoundary e (A ⋙ Mod.forget _)).map_id X)
  map_comp f g :=
    Mod.hom_ext _ _ ((cubeProductUnitOnBoundary e (A ⋙ Mod.forget _)).map_comp f g)

/-- Forgetting the action, the product with an action is the product. -/
theorem cubeProductUnitOnBoundaryMod_forget (e : k + m = n)
    (A : SegalGamma × (Fin m → SimplexCategory)ᵒᵖ ⥤ Mod SSet.{u} G) :
    cubeProductUnitOnBoundaryMod G k e A ⋙ Mod.forget _ =
      cubeProductUnitOnBoundary e (A ⋙ Mod.forget _) :=
  rfl

/-- The map of products with the cube, with actions, given by an equivariant map of diagrams. -/
noncomputable def cubeProductModMap (k : ℕ) (e : k + m = n)
    {A A' : SegalGamma × (Fin m → SimplexCategory)ᵒᵖ ⥤ Mod SSet.{u} G} (t : A ⟶ A') :
    cubeProductUnitOnBoundaryMod G k e A ⟶ cubeProductUnitOnBoundaryMod G k e A' where
  app X :=
    @Mod.Hom.mk _ _ _ _ _ _ G _ _ _
      ((cubeProductMap e (Functor.whiskerRight t (Mod.forget _))).app X)
      ((isModHom_iff_smulApp G _ _ _).2 fun Δ g q => Subtype.ext (Prod.ext rfl
        ((isModHom_iff_smulApp G _ _ _).1 (t.app _).isModHom Δ g q.1.2)))
  naturality _ _ f :=
    Mod.hom_ext _ _ ((cubeProductMap e (Functor.whiskerRight t (Mod.forget _))).naturality f)

/-- The map from the pointed cell of the objects of the `k`-fold looping to a product with the cube
given by a cell of multi-index `(0, …, 0)`. -/
noncomputable def cubeProductCell (k : ℕ) (e : k + m = n)
    (A : SegalGamma × (Fin m → SimplexCategory)ᵒᵖ ⥤ Mod SSet.{u} G)
    (p : (A.obj (((1 : ℕ), op (zeroIndex m)) : SegalGamma × _)).X _⦋0⦌) :
    pointedCellDiagram.{u} (UnitPart.looped k (morphismIndex n k)) ⟶
      cubeProductUnitOnBoundaryMod G k e A ⋙ Mod.forget _ :=
  (pointedProductCell _
    ((A.map (Prod.mkHom (𝟙 _) (toZero ((lastDirections e).obj (morphismIndex n k))).op :
      (((1 : ℕ), op (zeroIndex m)) : SegalGamma × _) ⟶
        ((1 : ℕ), op ((lastDirections e).obj (morphismIndex n k))))).hom.app _ p)
    (𝟙 _) (fun _ φ h => by rwa [Category.comp_id] at h)
    fun _ φ h h' => absurd ((Category.comp_id φ).symm ▸ h) h' :
    _ ⟶ pointedProduct (UnitPart.looped k (morphismIndex n k))
      (inLastDirections e A ⋙ Mod.forget _))

/-- The last entries of the multi-index of the arrows in the looping are those of the
1-morphisms. -/
theorem lastDirections_morphismIndex (e : k + (m + 1) = n) :
    (lastDirections e).obj (morphismIndex n (k + 1)) = morphismIndex (m + 1) 1 := by
  funext j
  show morphismIndex n (k + 1) (lastDirection e j) = morphismIndex (m + 1) 1 j
  simp only [morphismIndex, lastDirection, Nat.add_lt_add_iff_left]

/-- The map of multi-indices that forgets the direction `k`. -/
def toLooped (n k : ℕ) : morphismIndex n (k + 1) ⟶ morphismIndex n k :=
  fun j => if hj : j.val < k then
    eqToHom ((morphismIndex_of_lt (Nat.lt_succ_of_lt hj)).trans (morphismIndex_of_lt hj).symm)
  else SimplexCategory.const _ _ 0

/-- A morphism is on the looped boundary exactly when it is after forgetting the direction
`k`. -/
theorem looped_comp_toLooped ⦃l : Fin n → SimplexCategory⦄ (φ : l ⟶ morphismIndex n (k + 1)) :
    (UnitPart.looped k (morphismIndex n k)).Mem (φ ≫ toLooped n k) ↔
      (UnitPart.looped k (morphismIndex n (k + 1))).Mem φ := by
  have key : ∀ {x y : SimplexCategory} (p : x = y) (z : Fin (x.len + 1)),
      ((eqToHom p).toOrderHom z).val = z.val := by
    rintro x y rfl z
    rfl
  constructor
  · rintro ⟨j, hj, a, ha⟩
    refine ⟨j, hj, (φ j).toOrderHom 0, fun x => Fin.ext ?_⟩
    have hx := congrArg Fin.val ((ha x).trans (ha 0).symm)
    change ((toLooped n k j).toOrderHom _).val = ((toLooped n k j).toOrderHom _).val at hx
    simp only [toLooped, dif_pos hj] at hx
    rwa [key, key] at hx
  · rintro ⟨j, hj, a, ha⟩
    exact ⟨j, hj, (toLooped n k j).toOrderHom a,
      fun x => congrArg (toLooped n k j).toOrderHom (ha x)⟩

/-- The map from the pointed cell of the arrows out of the unit of the `k`-fold looping to a
product with the cube given by a cell of multi-index `(1, 0, …, 0)` whose start is at the unit. -/
noncomputable def cubeProductUnitCell (k : ℕ) (e : k + (m + 1) = n)
    (A : SegalGamma × (Fin (m + 1) → SimplexCategory)ᵒᵖ ⥤ Mod SSet.{u} G)
    (p : (A.obj (((1 : ℕ), op (morphismIndex (m + 1) 1)) : SegalGamma × _)).X _⦋0⦌)
    (hp : (UnitPart.outOfUnit (0 : Fin (m + 1)) (morphismIndex (m + 1) 1)).IsTrivialOn
      (A := Functor.curry.obj (A ⋙ Mod.forget _)) p) :
    pointedCellDiagram.{u} (UnitPart.outOfUnit ⟨k, by omega⟩ (morphismIndex n (k + 1))) ⟶
      cubeProductUnitOnBoundaryMod G k e A ⋙ Mod.forget _ :=
  (pointedProductCell _
    ((A.map (Prod.mkHom (𝟙 _) (eqToHom (lastDirections_morphismIndex e)).op :
      (((1 : ℕ), op (morphismIndex (m + 1) 1)) : SegalGamma × _) ⟶
        ((1 : ℕ), op ((lastDirections e).obj (morphismIndex n (k + 1)))))).hom.app _ p)
    (toLooped n k) (fun _ φ h => Or.inl ((looped_comp_toLooped φ).1 h))
    fun l φ hφ hn => by
      let ψ : (lastDirections e).obj l ⟶ morphismIndex (m + 1) 1 :=
        (lastDirections e).map φ ≫ eqToHom (lastDirections_morphismIndex e)
      have hk : k < n := by omega
      have hstart : ∀ x, (φ ⟨k, hk⟩).toOrderHom x = 0 :=
        hφ.resolve_left fun h => hn ((looped_comp_toLooped φ).2 h)
      have hψ : (UnitPart.outOfUnit (0 : Fin (m + 1)) (morphismIndex (m + 1) 1)).Mem ψ := by
        refine Or.inr fun x => Fin.ext ?_
        have key : ∀ {a b : Fin (m + 1) → SimplexCategory} (q : a = b) (j : Fin (m + 1))
            (z : Fin ((a j).len + 1)), (((eqToHom q : a ⟶ b) j).toOrderHom z).val = z.val := by
          rintro a b rfl j z
          rfl
        refine (key _ _ _).trans ?_
        have h0 : lastDirection e (0 : Fin (m + 1)) = ⟨k, hk⟩ := Fin.ext (Nat.add_zero _)
        have hst : ∀ i : Fin n, i = ⟨k, hk⟩ → ∀ y, ((φ i).toOrderHom y).val = 0 := by
          rintro i rfl y
          exact congrArg Fin.val (hstart y)
        exact hst _ h0 x
      have hc : movedCell (F := inLastDirections e A ⋙ Mod.forget _)
          (X := (((1 : ℕ), op l) : SegalGamma × _))
          ((A.map (Prod.mkHom (𝟙 _) (eqToHom (lastDirections_morphismIndex e)).op :
            (((1 : ℕ), op (morphismIndex (m + 1) 1)) : SegalGamma × _) ⟶
              ((1 : ℕ), op ((lastDirections e).obj (morphismIndex n (k + 1)))))).hom.app _ p)
          (𝟙 _) φ =
            (((Functor.curry.obj (A ⋙ Mod.forget _)).obj (1 : ℕ)).map ψ.op).app _ p := by
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app
          ((A ⋙ Mod.forget _).map_comp _ _).symm _) p).trans ?_
        refine congrArg (fun t => ((A ⋙ Mod.forget _).map t).app (op ⦋0⦌) p)
          (Prod.ext (Category.id_comp _) rfl)
      refine (congrArg _ hc).trans ?_
      exact (hp ψ hψ).trans hc.symm :
    _ ⟶ pointedProduct (UnitPart.looped k (morphismIndex n k))
      (inLastDirections e A ⋙ Mod.forget _))

end CobordismSingularities
