import Canon.CategoryTheory.Bicategory.FullyDualizable
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

namespace CategoryTheory

universe w v u

namespace Bicategory.GrayMonoid

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] (M : GrayMonoid B)

/-- A *monoidal 2-category with duals* (`n = 2`, `k = 1`) on a Gray monoid: each object `x` has a
dual `x*` with unit `i_x : 1 ⟶ x ⊗ x*` and counit `e_x : x* ⊗ x ⟶ 1` satisfying the triangle
identities up to 2-isomorphism (`DualityData`); each 1-morphism `f : x ⟶ y` has a dual
`f† : y ⟶ x` with `ι_f`, `ε_f` satisfying the triangle identities strictly (`f† ⊣ f`); each
2-morphism `α : f ⟶ g` has a dual `α̂ : g ⟶ f`; and `(αβ)^ = β̂α̂`, `α̂̂ = α`, `x** = x`,
`(x ⊗ y)* = y* ⊗ x*`, `f†† = f`, `(fg)† = g†f†`, `e_x† = i_{x*}`, `ε̂_f = ι_{f†}`.
See more: Baez–Dolan, Higher-dimensional algebra and topological quantum field theory, §7,
  p.26-27, prose.
Catalogue: qt-def-monoidal-2-category-with-duals-n-2-k-1-case. -/
structure Duals where
  /-- The dual object `x*`. -/
  dual : B → B
  /-- `i_x : 1 ⟶ x ⊗ x*`, `e_x : x* ⊗ x ⟶ 1` and the weak triangle 2-isomorphisms. -/
  duality (x : B) : M.DualityData x (dual x)
  /-- The dual `f† : y ⟶ x` of `f : x ⟶ y`. -/
  dagger {x y : B} : (x ⟶ y) → (y ⟶ x)
  /-- `ι_f : 𝟙 y ⟶ f† ≫ f` (unit), `ε_f : f ≫ f† ⟶ 𝟙 x` (counit), triangle identities. -/
  adj {x y : B} (f : x ⟶ y) : dagger f ⊣ f
  /-- The dual `α̂ : g ⟶ f` of `α : f ⟶ g`. -/
  hat {x y : B} {f g : x ⟶ y} : (f ⟶ g) → (g ⟶ f)
  hat_comp {x y : B} {f g h : x ⟶ y} (α : f ⟶ g) (β : g ⟶ h) : hat (α ≫ β) = hat β ≫ hat α
  hat_hat {x y : B} {f g : x ⟶ y} (α : f ⟶ g) : hat (hat α) = α
  dual_dual (x : B) : dual (dual x) = x
  dual_tensorObj (x y : B) : dual (M.tensorObj x y) = M.tensorObj (dual y) (dual x)
  dagger_dagger {x y : B} (f : x ⟶ y) : dagger (dagger f) = f
  dagger_comp {x y z : B} (f : x ⟶ y) (g : y ⟶ z) : dagger (f ≫ g) = dagger g ≫ dagger f
  dagger_ev (x : B) :
    dagger (duality x).ev = (duality (dual x)).coev ≫ eqToHom (by rw [dual_dual])
  hat_counit {x y : B} (f : x ⟶ y) :
    hat (adj f).counit = (adj (dagger f)).unit ≫ eqToHom (by rw [dagger_dagger])

namespace Duals

variable {M} (D : M.Duals) (x : B)

/-- The birth of a (clockwise) circle: the unit of the counit of `x`, `ι_{e_x} : 1_1 ⇒ e_x e_x†`.
See more: Baez–Dolan, Higher-dimensional algebra and topological quantum field theory, §7,
  p.27, prose, Figure 33.
Catalogue: qt-con-birth-death-and-saddle-point-2-morphisms-as-units-counits-of. -/
def birth : 𝟙 M.tensorUnit ⟶ D.dagger (D.duality x).ev ≫ (D.duality x).ev :=
  (D.adj _).unit

/-- The death of a (clockwise) circle: the counit of the unit of `x`, `ε_{i_x} : i_x† i_x ⇒ 1_1`.
See more: Baez–Dolan, Higher-dimensional algebra and topological quantum field theory, §7,
  p.27, prose, Figure 33.
Catalogue: qt-con-birth-death-and-saddle-point-2-morphisms-as-units-counits-of. -/
def death : (D.duality x).coev ≫ D.dagger (D.duality x).coev ⟶ 𝟙 M.tensorUnit :=
  (D.adj _).counit

/-- A saddle point: the unit of the unit of `x`, `ι_{i_x} : 1_{x⊗x*} ⇒ i_x i_x†`.
See more: Baez–Dolan, Higher-dimensional algebra and topological quantum field theory, §7,
  p.27, prose, Figure 33.
Catalogue: qt-con-birth-death-and-saddle-point-2-morphisms-as-units-counits-of. -/
def saddleUnit :
    𝟙 (M.tensorObj x (D.dual x)) ⟶ D.dagger (D.duality x).coev ≫ (D.duality x).coev :=
  (D.adj _).unit

/-- The other saddle point: the counit of the counit of `x`, `ε_{e_x} : e_x† e_x ⇒ 1_{x*⊗x}`.
See more: Baez–Dolan, Higher-dimensional algebra and topological quantum field theory, §7,
  p.27, prose, Figure 33.
Catalogue: qt-con-birth-death-and-saddle-point-2-morphisms-as-units-counits-of. -/
def saddleCounit :
    (D.duality x).ev ≫ D.dagger (D.duality x).ev ⟶ 𝟙 (M.tensorObj (D.dual x) x) :=
  (D.adj _).counit

end Duals

end Bicategory.GrayMonoid

end CategoryTheory
