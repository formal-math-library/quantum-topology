import Canon.CategoryTheory.Monoidal.HigherAlgebra
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Topology.Homotopy.HomotopyGroup


noncomputable section

open CategoryTheory TensorProduct
open scoped Topology

universe u v w

namespace GroupoidRing

variable (K : Type w) [CommRing K]

def basepoint {X : Type*} [TopologicalSpace X] (c : ZerothHomotopy X) : X :=
  Quotient.out c

abbrev LocalSystem (D : Type u) [Category.{v} D] (X : Type*) [TopologicalSpace X] : Type _ :=
  FundamentalGroupoid X ⥤ D

abbrev ComponentFunctions (X : Type*) [TopologicalSpace X] : Type _ :=
  ZerothHomotopy X → K

abbrev GroupoidAlgebra (X : Type*) [TopologicalSpace X] : Type _ :=
  Π c : ZerothHomotopy X, MonoidAlgebra K (FundamentalGroup X (basepoint c))

abbrev TowerAlgebra (m : ℕ) (X : Type*) [TopologicalSpace X] : Type _ :=
  Π c : ZerothHomotopy X, ((i : Fin m) → π_ ((i : ℕ) + 1) X (basepoint c)) →
    MonoidAlgebra K (π_ (m + 1) X (basepoint c))

abbrev SimplyConnectedAlgebra (m : ℕ) (X : Type*) [TopologicalSpace X] (x : X) : Type _ :=
  ((i : Fin m) → π_ ((i : ℕ) + 2) X x) → MonoidAlgebra K (π_ (m + 2) X x)

abbrev ComponentCrossedProduct (m : ℕ) (X : Type*) [TopologicalSpace X] (x : X) : Type _ :=
  FundamentalGroup X x → SimplyConnectedAlgebra K m X x

structure PostnikovData (G A : Type*) [Group G] [CommGroup A] where
  act : G →* MulAut A
  k : G → G → G → A
  cocycle : ∀ g h l n : G,
    act g (k h l n) * k g (h * l) n * k g h l = k (g * h) l n * k g h (l * n)

structure BraidedPostnikovData (B C : Type*) [CommGroup B] [CommGroup C]
    extends PostnikovData B C where
  act_eq_one : act = 1
  braid : B → B → C
  hexagon_left : ∀ x y z : B,
    k y z x * braid x (y * z) * k x y z = braid x y * k y x z * braid x z
  hexagon_right : ∀ x y z : B,
    (k z x y)⁻¹ * braid (x * y) z * (k x y z)⁻¹ = braid y z * (k x z y)⁻¹ * braid x z

abbrev CrossedProduct (G A : Type*) [Group G] [CommGroup A] : Type _ :=
  G → MonoidAlgebra K A

namespace CrossedProduct

variable {K} {G A : Type*} [Group G] [CommGroup A]

def mulLeft : (G → MonoidAlgebra K A) →ₐ[K] (G × G → MonoidAlgebra K A) :=
  AlgHom.pi fun p => Pi.evalAlgHom K (fun _ : G => MonoidAlgebra K A) (p.1 * p.2)

def mulRight (d : PostnikovData G A) :
    (G → MonoidAlgebra K A) ⊗[K] (G → MonoidAlgebra K A) →ₐ[K] (G × G → MonoidAlgebra K A) :=
  Algebra.TensorProduct.lift
    (AlgHom.pi fun p => Pi.evalAlgHom K (fun _ : G => MonoidAlgebra K A) p.1)
    (AlgHom.pi fun p => (MonoidAlgebra.mapDomainAlgHom K K (d.act p.1).toMonoidHom).comp
      (Pi.evalAlgHom K (fun _ : G => MonoidAlgebra K A) p.2))
    fun _ _ => Commute.all _ _

def unit : (G → MonoidAlgebra K A) →ₐ[K] MonoidAlgebra K A :=
  Pi.evalAlgHom K (fun _ : G => MonoidAlgebra K A) 1

def associator (d : PostnikovData G A) : (G × G × G → MonoidAlgebra K A)ˣ :=
  (MonoidHom.compLeft (MonoidAlgebra.of K A) (G × G × G)).toHomUnits
    fun p => d.k p.1 p.2.1 p.2.2

def braiding {B C : Type*} [CommGroup B] [CommGroup C] (d : BraidedPostnikovData B C) :
    (B × B → MonoidAlgebra K C)ˣ :=
  (MonoidHom.compLeft (MonoidAlgebra.of K C) (B × B)).toHomUnits fun p => d.braid p.1 p.2

end CrossedProduct

namespace BraidedPostnikovData

variable {B C : Type*} [CommGroup B] [CommGroup C]

@[ext]
structure Obj (d : BraidedPostnikovData B C) where
  as : B

@[ext]
structure Hom {d : BraidedPostnikovData B C} (x y : d.Obj) where
  eq : x.as = y.as
  val : C

variable (d : BraidedPostnikovData B C)

instance : Category d.Obj where
  Hom := Hom
  id _ := ⟨rfl, 1⟩
  comp f g := ⟨f.eq.trans g.eq, f.val * g.val⟩
  id_comp f := Hom.ext (one_mul f.val)
  comp_id f := Hom.ext (mul_one f.val)
  assoc f g h := Hom.ext (mul_assoc f.val g.val h.val)

variable {d}

def isoMk {x y : d.Obj} (h : x.as = y.as) (c : C) : x ≅ y where
  hom := ⟨h, c⟩
  inv := ⟨h.symm, c⁻¹⟩
  hom_inv_id := Hom.ext (mul_inv_cancel c)
  inv_hom_id := Hom.ext (inv_mul_cancel c)

variable (d)

instance : MonoidalCategory d.Obj where
  tensorObj x y := ⟨x.as * y.as⟩
  whiskerLeft x _ _ f := ⟨congrArg (x.as * ·) f.eq, f.val⟩
  whiskerRight f y := ⟨congrArg (· * y.as) f.eq, f.val⟩
  tensorHom f g := ⟨congrArg₂ (· * ·) f.eq g.eq, f.val * g.val⟩
  tensorUnit := ⟨1⟩
  associator x y z := isoMk (mul_assoc x.as y.as z.as) (d.k x.as y.as z.as)
  leftUnitor x := isoMk (one_mul x.as) (d.k 1 1 x.as)⁻¹
  rightUnitor x := isoMk (mul_one x.as) (d.k x.as 1 1)
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := Hom.ext (mul_one 1)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := Hom.ext (mul_mul_mul_comm f₁.val f₂.val g₁.val g₂.val)
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality {x₁ x₂ x₃ y₁ y₂ y₃} f₁ f₂ f₃ := by
    obtain rfl : x₁ = y₁ := Obj.ext f₁.eq
    obtain rfl : x₂ = y₂ := Obj.ext f₂.eq
    obtain rfl : x₃ = y₃ := Obj.ext f₃.eq
    exact Hom.ext (show f₁.val * f₂.val * f₃.val * d.k x₁.as x₂.as x₃.as =
      d.k x₁.as x₂.as x₃.as * (f₁.val * (f₂.val * f₃.val)) by ac_rfl)
  leftUnitor_naturality {x y} f := by
    obtain rfl : x = y := Obj.ext f.eq
    exact Hom.ext (mul_comm f.val _)
  rightUnitor_naturality {x y} f := by
    obtain rfl : x = y := Obj.ext f.eq
    exact Hom.ext (mul_comm f.val _)
  pentagon w x y z := Hom.ext (by
    have h := d.cocycle w.as x.as y.as z.as
    rw [d.act_eq_one, MonoidHom.one_apply, MulAut.one_apply] at h
    change d.k w.as x.as y.as * (d.k w.as (x.as * y.as) z.as * d.k x.as y.as z.as) =
      d.k (w.as * x.as) y.as z.as * d.k w.as x.as (y.as * z.as)
    rw [← h]
    ac_rfl)
  triangle x y := Hom.ext (by
    have h := d.cocycle x.as 1 1 y.as
    rw [d.act_eq_one, MonoidHom.one_apply, MulAut.one_apply, mul_one, one_mul, mul_one] at h
    have h' : d.k x.as 1 y.as = d.k x.as 1 1 * d.k 1 1 y.as :=
      mul_left_cancel (a := d.k x.as 1 y.as) (by rw [← h]; ac_rfl)
    change d.k x.as 1 y.as * (d.k 1 1 y.as)⁻¹ = d.k x.as 1 1
    rw [h', mul_inv_cancel_right])

instance : BraidedCategory d.Obj where
  braiding x y := isoMk (mul_comm x.as y.as) (d.braid x.as y.as)
  braiding_naturality_right x {y z} f := by
    obtain rfl : y = z := Obj.ext f.eq
    exact Hom.ext (mul_comm f.val _)
  braiding_naturality_left {x y} f z := by
    obtain rfl : x = y := Obj.ext f.eq
    exact Hom.ext (mul_comm f.val _)
  hexagon_forward x y z := Hom.ext (by
    have h := d.hexagon_left x.as y.as z.as
    change d.k x.as y.as z.as * (d.braid x.as (y.as * z.as) * d.k y.as z.as x.as) =
      d.braid x.as y.as * (d.k y.as x.as z.as * d.braid x.as z.as)
    rw [show d.braid x.as y.as * (d.k y.as x.as z.as * d.braid x.as z.as) =
      d.braid x.as y.as * d.k y.as x.as z.as * d.braid x.as z.as by ac_rfl, ← h]
    ac_rfl)
  hexagon_reverse x y z := Hom.ext (by
    have h := d.hexagon_right x.as y.as z.as
    change (d.k x.as y.as z.as)⁻¹ * (d.braid (x.as * y.as) z.as * (d.k z.as x.as y.as)⁻¹) =
      d.braid y.as z.as * ((d.k x.as z.as y.as)⁻¹ * d.braid x.as z.as)
    rw [show d.braid y.as z.as * ((d.k x.as z.as y.as)⁻¹ * d.braid x.as z.as) =
      d.braid y.as z.as * (d.k x.as z.as y.as)⁻¹ * d.braid x.as z.as by ac_rfl, ← h]
    ac_rfl)

def braidedTensorCat : BraidedTensorCat := ⟨d.Obj⟩

end BraidedPostnikovData

end GroupoidRing
