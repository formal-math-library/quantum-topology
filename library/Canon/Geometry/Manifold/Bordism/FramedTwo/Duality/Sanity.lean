import Canon.Geometry.Manifold.Bordism.FramedTwo.Duality
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

universe u

open Matrix unitInterval Real CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace CategoryTheory.Bicategory

/-- The one object of the test bicategory `Wt`. -/
structure Wt : Type where
  mk ::

/-- The 1-cells of `Wt`, integer weights. -/
structure WtHom : Type where
  /-- The weight. -/
  w : ℤ
  deriving DecidableEq

/-- One 2-cell between any two 1-cells of `Wt`. -/
instance : Category.{0} WtHom where
  Hom _ _ := PUnit.{1}
  id _ := ⟨⟩
  comp _ _ := ⟨⟩

/-- `Wt`, composition adds weights. -/
instance : Bicategory.{0, 0} Wt where
  Hom _ _ := WtHom
  id _ := ⟨0⟩
  comp f g := ⟨f.w + g.w⟩
  whiskerLeft _ _ _ _ := PUnit.unit
  whiskerRight _ _ := PUnit.unit
  associator _ _ _ := ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩
  leftUnitor _ := ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩
  rightUnitor _ := ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩

/-- The 2-cells of `Wt` form a subsingleton. -/
instance {X Y : Wt} (f g : X ⟶ Y) : Subsingleton (f ⟶ g) := ⟨fun _ _ => rfl⟩

/-- The 2-isomorphism between two parallel 1-cells of `Wt`. -/
def wtIso {X Y : Wt} (f g : X ⟶ Y) : f ≅ g := ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩

/-- The tensor of `Wt`, adding weights. -/
def tensorT : Wt × Wt ⥤ᵖ Wt where
  obj _ := ⟨⟩
  map f := ⟨f.1.w + f.2.w⟩
  map₂ _ := PUnit.unit
  mapId _ := wtIso _ _
  mapComp _ _ := wtIso _ _

section Equiv

variable {B : Type*} [Bicategory B] (F G : B ⥤ᵖ Wt)

/-- A strong transformation into `Wt` from components. -/
def wtTrans (app : ∀ x, F.obj x ⟶ G.obj x) : F ⟶ G where
  app := app
  naturality _ := wtIso _ _

/-- An equivalence of homomorphisms into `Wt` from components both ways. -/
def wtEquiv (app : ∀ x, F.obj x ⟶ G.obj x) (inv : ∀ x, G.obj x ⟶ F.obj x) : F ≌ G :=
  Equivalence.mkOfAdjointifyCounit (f := wtTrans F G app) (g := wtTrans G F inv)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => wtIso _ _) (fun _ => Subsingleton.elim _ _))
    (Pseudofunctor.StrongTrans.isoMk (fun _ => wtIso _ _) (fun _ => Subsingleton.elim _ _))

end Equiv

/-- The associator of `Wt`, weight `10`, its inverse weight `20`. -/
def assocT : TensorAssociator Wt :=
  ⟨tensorT, wtEquiv _ _ (fun _ => WtHom.mk 10) (fun _ => WtHom.mk 20)⟩

/-- The unit of `Wt`; `l` has weight `100` (inverse `200`), `r` weight `1000` (`2000`). -/
def unitT : TensorUnit assocT :=
  ⟨⟨⟩, wtEquiv _ _ (fun _ => WtHom.mk 100) (fun _ => WtHom.mk 200),
    wtEquiv _ _ (fun _ => WtHom.mk 1000) (fun _ => WtHom.mk 2000)⟩

/-- The braiding of `Wt`, `b` of weight `1`, its inverse of weight `2`. -/
def braidingT : Braiding assocT := wtEquiv _ _ (fun _ => WtHom.mk 1) (fun _ => WtHom.mk 2)

/-- Test (computation): with `Z₀(cap)`, `Z₁(cup)`, `σ(pt₋)` of weights `3`, `7`, `5`, the
transpose has weight `200 + 3 + 10 + (5 + 1) + 20 + 7 + 100 = 346`: it uses `l⁻¹`, `a`, the
braiding `b` (not `b⁻¹`), `a⁻¹` and `l`, once each. Fails for the inverse braiding (`347`).
Catalogue: qt-con-the-transpose-1-morphism-pt-and-repackaging-of-transformatio. -/
theorem transpose_weight :
    (braidingT.transpose unitT (X₀ := ⟨⟩) (X₀' := ⟨⟩) (X₁ := ⟨⟩) (X₁' := ⟨⟩) (WtHom.mk 3)
      (WtHom.mk 7) (WtHom.mk 5)).w = 346 := rfl

/-- `σ̃(pt₊)` depends on `σ(pt₋)`: weights `5` and `6` give different transposes.
Catalogue: qt-con-the-transpose-1-morphism-pt-and-repackaging-of-transformatio. -/
theorem transpose_ne :
    braidingT.transpose unitT (X₀ := ⟨⟩) (X₀' := ⟨⟩) (X₁ := ⟨⟩) (X₁' := ⟨⟩) (WtHom.mk 3)
      (WtHom.mk 7) (WtHom.mk 5) ≠
    braidingT.transpose unitT (X₀ := ⟨⟩) (X₀' := ⟨⟩) (X₁ := ⟨⟩) (X₁' := ⟨⟩) (WtHom.mk 3)
      (WtHom.mk 7) (WtHom.mk 6) := fun h => absurd (congrArg WtHom.w h) (by decide)

end CategoryTheory.Bicategory
