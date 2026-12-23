/-
The cells of the standard embeddings of strips, read on coordinates.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.Generators
import Canon.FactorizationHomology.Coefficient

/-!
# Cells of strips on coordinates

Let the multiplication and the unit of planes by strips, their whiskerings and the exchange be
isomorphic, on coordinates, to the tensor product, the unit and their whiskerings, so that the
standard isotopies carry them to one another with the associator, the unitors, the braiding and
the twist. Nothing is asked on the compatibility of the isomorphisms with one another.

## Main definitions

* `PlaneCoordinates.ofNatIso`: a natural isomorphism as morphisms into one coordinate.
* `PlaneCoordinates.pairTo`: a morphism into two planes from its two coordinates.
* `FactorizationHomology.Bridge.StripCells`: the isomorphisms and their equations.
-/

universe vA uA v u w

open CategoryTheory MonoidalCategory Canon InfinityCat InfinityCat.OperadicNerve
  FactorizationHomology.Disk2Op
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

open DiskFunctor DiskFunctor.Elements

variable {hC : ContinuousComp (OperadicNerve.Fam (Surface.forget.{w} false)
    (Surface.continuous_comp.{w} false))}
  {P : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) → Prop}
  {F : DiskFunctor.{v, u} hC P} {A : Type uA} [Category.{vA} A]
  (K : PlaneCoordinates F A) {l : ℕ}

namespace PlaneCoordinates

/-- The two entries of a pair of objects. -/
abbrev pairObj (a b : A) : Fin 2 → A :=
  Fin.cons a (Fin.cons b Fin.elim0)

/-- The morphisms into one coordinate of a natural isomorphism on coordinates. -/
def ofNatIso {f : planes.{w} l ⟶ planes.{w} 1} {G : (Fin l → A) ⥤ A}
    (e : K.mult l ⋙ F.app (X := K.planesObj l) (Y := K.planesObj 1) f ≅ G ⋙ K.one)
    (x : Fin l → A) : K.pt l x ⟶ K.val (G.obj x) :=
  ⟨f, e.hom.app x⟩

@[simp]
theorem ofNatIso_base {f : planes.{w} l ⟶ planes.{w} 1} {G : (Fin l → A) ⥤ A}
    (e : K.mult l ⋙ F.app (X := K.planesObj l) (Y := K.planesObj 1) f ≅ G ⋙ K.one)
    (x : Fin l → A) : Hom.base (K.ofNatIso e x) = f :=
  rfl

instance {f : planes.{w} l ⟶ planes.{w} 1} {G : (Fin l → A) ⥤ A}
    (e : K.mult l ⋙ F.app (X := K.planesObj l) (Y := K.planesObj 1) f ≅ G ⋙ K.one)
    (x : Fin l → A) : IsIso (Hom.fibre (K.ofNatIso e x)) :=
  (e.app x).isIso_hom

/-- These morphisms are natural. -/
@[reassoc]
theorem lift_comp_ofNatIso {f : planes.{w} l ⟶ planes.{w} 1} {G : (Fin l → A) ⥤ A}
    (e : K.mult l ⋙ F.app (X := K.planesObj l) (Y := K.planesObj 1) f ≅ G ⋙ K.one)
    {x y : Fin l → A} (φ : x ⟶ y) :
    Elements.lift ((K.mult l).map φ) ≫ K.ofNatIso e y =
      K.ofNatIso e x ≫ Elements.lift (K.one.map (G.map φ)) := by
  rw [lift_comp, comp_lift]
  exact congrArg (Hom.mk _) (e.hom.naturality φ)

variable {X : F.Elements}

/-- The base of a morphism into two planes from its two coordinates. -/
theorem pairTo_base_comp (f : X.base.1 ⟶ planes.{w} 2) {a b : A} (c₀ : X ⟶ K.val a)
    (c₁ : X ⟶ K.val b) (h₀ : f ≫ planeProj 0 = Hom.base c₀)
    (h₁ : f ≫ planeProj 1 = Hom.base c₁) (j : Fin 2) :
    f ≫ planeProj j = Hom.base (Fin.cases (motive := fun j => X ⟶ K.val (pairObj a b j)) c₀
      (Fin.cases (motive := fun j : Fin 1 => X ⟶ K.val (pairObj a b j.succ)) c₁
        fun i => i.elim0) j) := by
  revert j
  exact Fin.cases h₀ (Fin.cases h₁ fun i => i.elim0)

/-- A morphism into two planes from its two coordinates. -/
def pairTo (f : X.base.1 ⟶ planes.{w} 2) {a b : A} (c₀ : X ⟶ K.val a) (c₁ : X ⟶ K.val b)
    (h₀ : f ≫ planeProj 0 = Hom.base c₀) (h₁ : f ≫ planeProj 1 = Hom.base c₁) :
    X ⟶ K.pt 2 (pairObj a b) :=
  K.ofProj f _ (K.pairTo_base_comp f c₀ c₁ h₀ h₁)

variable (f : X.base.1 ⟶ planes.{w} 2) {a b : A} (c₀ : X ⟶ K.val a) (c₁ : X ⟶ K.val b)
  (h₀ : f ≫ planeProj 0 = Hom.base c₀) (h₁ : f ≫ planeProj 1 = Hom.base c₁)

@[simp]
theorem pairTo_base : Hom.base (K.pairTo f c₀ c₁ h₀ h₁) = f :=
  rfl

@[reassoc]
theorem pairTo_π_zero : K.pairTo f c₀ c₁ h₀ h₁ ≫ K.π (pairObj a b) 0 = c₀ :=
  K.ofProj_π _ _ _ 0

@[reassoc]
theorem pairTo_π_one : K.pairTo f c₀ c₁ h₀ h₁ ≫ K.π (pairObj a b) 1 = c₁ :=
  K.ofProj_π _ _ _ 1

end PlaneCoordinates

variable [MonoidalCategory A]

/-- The product of two of the variables. -/
abbrev tensorAt (i j : Fin l) : (Fin l → A) ⥤ A :=
  Functor.prod' (Pi.eval _ i) (Pi.eval _ j) ⋙ tensor A

/-- A morphism of planes followed by a projection is, on coordinates, a functor of the
variables. -/
abbrev CoordIso {n : ℕ} (f : planes.{w} l ⟶ planes.{w} n) (j : Fin n) (G : (Fin l → A) ⥤ A) :=
  K.mult l ⋙ F.app (X := K.planesObj l) (Y := K.planesObj 1) (f ≫ planeProj j) ≅ G ⋙ K.one

/-- The generators by strips with their whiskerings, on coordinates. -/
structure StripValues where
  /-- The multiplication. -/
  mul : K.mult 2 ⋙ F.app (X := K.planesObj 2) (Y := K.planesObj 1) mulMap.toHom ≅
    tensorAt 0 1 ⋙ K.one
  /-- The unit. -/
  unit : K.mult 0 ⋙ F.app (X := K.planesObj 0) (Y := K.planesObj 1) unitMap.toHom ≅
    (Functor.const _).obj (𝟙_ A) ⋙ K.one
  /-- The product of the first two planes, before the third. -/
  left₀ : CoordIso K mulLeftMap.toHom 0 (tensorAt 0 1)
  /-- The third plane, after the product of the first two. -/
  left₁ : CoordIso K mulLeftMap.toHom 1 (Pi.eval _ 2)
  /-- The first plane, before the product of the last two. -/
  right₀ : CoordIso K mulRightMap.toHom 0 (Pi.eval _ 0)
  /-- The product of the last two planes. -/
  right₁ : CoordIso K mulRightMap.toHom 1 (tensorAt 1 2)
  /-- The unit before a plane. -/
  unitLeft₀ : CoordIso K unitLeftMap.toHom 0 ((Functor.const _).obj (𝟙_ A))
  /-- A plane after the unit. -/
  unitLeft₁ : CoordIso K unitLeftMap.toHom 1 (Pi.eval _ 0)
  /-- A plane before the unit. -/
  unitRight₀ : CoordIso K unitRightMap.toHom 0 (Pi.eval _ 0)
  /-- The unit after a plane. -/
  unitRight₁ : CoordIso K unitRightMap.toHom 1 ((Functor.const _).obj (𝟙_ A))
  /-- The second plane, first after the exchange. -/
  swap₀ : CoordIso K swapMap.toHom 0 (Pi.eval _ 1)
  /-- The first plane, second after the exchange. -/
  swap₁ : CoordIso K swapMap.toHom 1 (Pi.eval _ 0)

namespace StripValues

open PlaneCoordinates

variable {K} (V : StripValues K)

/-- The multiplication by strips of two given objects. -/
def mulHom (a b : A) : K.pt 2 (pairObj a b) ⟶ K.val (a ⊗ b) :=
  K.ofNatIso V.mul (pairObj a b)

/-- The first two planes multiplied, beside the third. -/
def leftHom (x : Fin 3 → A) : K.pt 3 x ⟶ K.pt 2 (pairObj (x 0 ⊗ x 1) (x 2)) :=
  K.pairTo mulLeftMap.toHom (K.ofNatIso V.left₀ x) (K.ofNatIso V.left₁ x) rfl rfl

/-- The last two planes multiplied, after the first. -/
def rightHom (x : Fin 3 → A) : K.pt 3 x ⟶ K.pt 2 (pairObj (x 0) (x 1 ⊗ x 2)) :=
  K.pairTo mulRightMap.toHom (K.ofNatIso V.right₀ x) (K.ofNatIso V.right₁ x) rfl rfl

/-- The unit put before a plane. -/
def unitLeftHom (x : Fin 1 → A) : K.pt 1 x ⟶ K.pt 2 (pairObj (𝟙_ A) (x 0)) :=
  K.pairTo unitLeftMap.toHom (K.ofNatIso V.unitLeft₀ x) (K.ofNatIso V.unitLeft₁ x) rfl rfl

/-- The unit put after a plane. -/
def unitRightHom (x : Fin 1 → A) : K.pt 1 x ⟶ K.pt 2 (pairObj (x 0) (𝟙_ A)) :=
  K.pairTo unitRightMap.toHom (K.ofNatIso V.unitRight₀ x) (K.ofNatIso V.unitRight₁ x) rfl rfl

/-- Two planes exchanged. -/
def swapHom (x : Fin 2 → A) : K.pt 2 x ⟶ K.pt 2 (pairObj (x 1) (x 0)) :=
  K.pairTo swapMap.toHom (K.ofNatIso V.swap₀ x) (K.ofNatIso V.swap₁ x) rfl rfl

end StripValues

open PlaneCoordinates in
/-- The generators by strips on coordinates, with the standard isotopies acting as the associator,
the unitors, the braiding and the twist. -/
structure StripCells [BraidedCategory A] [BalancedBraided A] extends StripValues K where
  assoc : ∀ x g (γ : Path (Hom.base (toStripValues.rightHom x ≫ toStripValues.mulHom _ _)) g),
    (∀ t, γ t = (assocIsotopy (σ t)).toHom) →
      Elements.move (toStripValues.rightHom x ≫ toStripValues.mulHom _ _) γ =
        toStripValues.leftHom x ≫ toStripValues.mulHom _ _ ≫
          Elements.lift (K.one.map (α_ (x 0) (x 1) (x 2)).hom)
  unit_left : ∀ x g (γ : Path (Hom.base (K.π x (0 : Fin 1))) g),
    (∀ t, γ t = (unitIsotopy IncreasingMap.exp t).toHom) →
      Elements.move (K.π x (0 : Fin 1)) γ =
        toStripValues.unitLeftHom x ≫ toStripValues.mulHom _ _ ≫
          Elements.lift (K.one.map (λ_ (x 0)).hom)
  unit_right : ∀ x g (γ : Path (Hom.base (K.π x (0 : Fin 1))) g),
    (∀ t, γ t = (unitIsotopy IncreasingMap.negExp t).toHom) →
      Elements.move (K.π x (0 : Fin 1)) γ =
        toStripValues.unitRightHom x ≫ toStripValues.mulHom _ _ ≫
          Elements.lift (K.one.map (ρ_ (x 0)).hom)
  braiding : ∀ a b g
      (γ : Path (Hom.base (toStripValues.swapHom (pairObj a b) ≫ toStripValues.mulHom _ _)) g),
    (∀ t, γ t = (braidIsotopy (σ t)).toHom) →
      Elements.move (toStripValues.swapHom (pairObj a b) ≫ toStripValues.mulHom _ _) γ =
        toStripValues.mulHom a b ≫ Elements.lift (K.one.map (β_ a b).hom)
  twist : ∀ x g (γ : Path (Hom.base (K.π x (0 : Fin 1))) g),
    (∀ t, γ t = (rotationIsotopy (σ t)).toHom) →
      Elements.move (K.π x (0 : Fin 1)) γ =
        K.π x 0 ≫ Elements.lift (K.one.map (BalancedBraided.twist (x 0)).hom)

end FactorizationHomology.Bridge

end
