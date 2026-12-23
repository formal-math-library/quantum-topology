/-
The group of points of an affine group scheme over a commutative ring, given by its Hopf algebra.
-/
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.CategoryTheory.Yoneda
import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# Points of an affine group scheme

An affine group scheme `G` over a commutative ring `k` is given by its coordinate ring, a
commutative Hopf algebra `H` over `k`: `G = Spec H`.  For a commutative `k`-algebra `R`, the
points of `G` with values in `R` are the `k`-algebra maps `H → R`.  They form a group under
convolution: the product of `g` and `h` is `x ↦ ∑ g x₁ * h x₂`, where the comultiplication of
`H` sends `x` to `∑ x₁ ⊗ x₂`; the unit is the counit of `H` followed by the structure map of
`R`, and the inverse of `g` is `g` composed with the antipode.

## Main definitions

* `AffineGroup.Points k H R`: the group of `R`-valued points of `Spec H`.
* `AffineGroup.Points.map f`: the group homomorphism of points induced by an algebra map `f`.
* `AffineGroup.points k H`: the functor of points, from commutative `k`-algebras to groups.
-/

open CategoryTheory WithConv

universe u v w w'

noncomputable section

namespace AffineGroup

variable (k : Type u) [CommRing k] (H : Type v) [CommRing H] [HopfAlgebra k H]

/-- The type of points of the affine group scheme `Spec H` with values in the commutative
`k`-algebra `R`: the `k`-algebra maps from `H` to `R`.  It is a copy of the type of algebra maps
that carries the convolution product. -/
def Points (R : Type w) [CommRing R] [Algebra k R] : Type (max v w) :=
  WithConv (H →ₐ[k] R)

namespace Points

variable {k H}
variable {R : Type w} [CommRing R] [Algebra k R] {S : Type w'} [CommRing S] [Algebra k S]

/-- The point given by an algebra map. -/
def of (f : H →ₐ[k] R) : Points k H R :=
  toConv f

/-- The algebra map underlying a point. -/
def hom (g : Points k H R) : H →ₐ[k] R :=
  ofConv g

@[simp]
theorem hom_of (f : H →ₐ[k] R) : (of f).hom = f :=
  rfl

@[simp]
theorem of_hom (g : Points k H R) : of g.hom = g :=
  rfl

@[ext]
theorem ext {g h : Points k H R} (w : ∀ x, g.hom x = h.hom x) : g = h :=
  ofConv_injective (AlgHom.ext w)

instance instMonoid : Monoid (Points k H R) :=
  inferInstanceAs (Monoid (WithConv (H →ₐ[k] R)))

theorem one_hom : (1 : Points k H R).hom = (Algebra.ofId k R).comp (Bialgebra.counitAlgHom k H) :=
  rfl

@[simp]
theorem one_hom_apply (x : H) :
    (1 : Points k H R).hom x = algebraMap k R (Coalgebra.counit (R := k) x) :=
  rfl

theorem mul_hom (g h : Points k H R) :
    (g * h).hom = (Algebra.TensorProduct.lmul' k).comp
      ((Algebra.TensorProduct.map g.hom h.hom).comp (Bialgebra.comulAlgHom k H)) :=
  rfl

instance instInv : Inv (Points k H R) where
  inv g := of (g.hom.comp (HopfAlgebra.antipodeAlgHom k H))

theorem inv_hom (g : Points k H R) : g⁻¹.hom = g.hom.comp (HopfAlgebra.antipodeAlgHom k H) :=
  rfl

@[simp]
theorem inv_hom_apply (g : Points k H R) (x : H) :
    g⁻¹.hom x = g.hom (HopfAlgebra.antipode k x) :=
  rfl

/-- The map of points induced by a `k`-algebra map `f : R → S`: composition with `f`. -/
def mapFun (f : R →ₐ[k] S) (g : Points k H R) : Points k H S :=
  of (f.comp g.hom)

theorem mapFun_one (f : R →ₐ[k] S) : mapFun f (1 : Points k H R) = 1 := by
  ext x
  simp [mapFun]

theorem mapFun_mul (f : R →ₐ[k] S) (g h : Points k H R) :
    mapFun f (g * h) = mapFun f g * mapFun f h :=
  ofConv_injective (AlgHom.comp_convMul_distrib f g h)

theorem inv_mul_cancel' (g : Points k H R) : g⁻¹ * g = 1 := by
  have h1 : g⁻¹ = mapFun g.hom (of (HopfAlgebra.antipodeAlgHom k H)) := rfl
  have h2 : g = mapFun g.hom (of (AlgHom.id k H)) := rfl
  have h3 : (of (HopfAlgebra.antipodeAlgHom k H) : Points k H H) * of (AlgHom.id k H) = 1 :=
    AlgHom.antipode_id_cancel
  calc g⁻¹ * g = mapFun g.hom (of (HopfAlgebra.antipodeAlgHom k H)) *
        mapFun g.hom (of (AlgHom.id k H)) := by rw [← h1, ← h2]
    _ = 1 := by rw [← mapFun_mul, h3, mapFun_one]

instance instGroup : Group (Points k H R) :=
  { instMonoid, instInv with inv_mul_cancel := inv_mul_cancel' }

/-- The group homomorphism of points induced by a `k`-algebra map `f : R → S`: composition
with `f`. -/
def map (f : R →ₐ[k] S) : Points k H R →* Points k H S where
  toFun := mapFun f
  map_one' := mapFun_one f
  map_mul' := mapFun_mul f

@[simp]
theorem map_hom (f : R →ₐ[k] S) (g : Points k H R) : (map f g).hom = f.comp g.hom :=
  rfl

@[simp]
theorem map_id (g : Points k H R) : map (AlgHom.id k R) g = g :=
  rfl

theorem map_comp {T : Type*} [CommRing T] [Algebra k T] (f : R →ₐ[k] S) (f' : S →ₐ[k] T)
    (g : Points k H R) : map (f'.comp f) g = map f' (map f g) :=
  rfl

end Points

/-- The functor of points of the affine group scheme `Spec H` over `k`, from commutative
`k`-algebras to groups: an algebra `R` goes to the group of `k`-algebra maps `H → R` under
convolution, and an algebra map `f` goes to composition with `f`.

See more: standard textbooks
Convention: the product of the points g and h is x ↦ ∑ g x₁ * h x₂ for comul x = ∑ x₁ ⊗ x₂, so that a point of the multiplicative group is a unit and the product of points is the product of units. -/
def points (k : Type u) [CommRing k] (H : Type u) [CommRing H] [HopfAlgebra k H] :
    CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj R := GrpCat.of (Points k H R)
  map f := GrpCat.ofHom (Points.map f.hom)

/-- The functor of points of `Spec H` is corepresented by the algebra `H`. -/
def pointsCorepresentableBy (k : Type u) [CommRing k] (H : Type u) [CommRing H]
    [HopfAlgebra k H] :
    (points k H ⋙ forget GrpCat).CorepresentableBy (CommAlgCat.of k H) where
  homEquiv :=
    { toFun := fun f => Points.of f.hom
      invFun := fun g => CommAlgCat.ofHom (Points.hom g)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  homEquiv_comp _ _ := rfl

instance points_isCorepresentable (k : Type u) [CommRing k] (H : Type u) [CommRing H]
    [HopfAlgebra k H] : (points k H ⋙ forget GrpCat).IsCorepresentable :=
  (pointsCorepresentableBy k H).isCorepresentable

end AffineGroup
