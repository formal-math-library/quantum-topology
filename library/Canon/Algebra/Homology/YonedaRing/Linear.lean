import Canon.Algebra.Homology.YonedaRing
import Mathlib.Algebra.DirectSum.Algebra
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear

/-!
# The Yoneda algebra in a linear category

For an object `X` of a `k`-linear abelian category the Yoneda ring `Ext^•(X, X)` is an algebra
over `k`.

## Main definitions

* `CategoryTheory.Abelian.ExtAlgebra.instAlgebra`: the `k`-algebra structure on the Yoneda ring
  `CategoryTheory.Abelian.ExtAlgebra X`.
-/

noncomputable section

universe t w v u

open DirectSum CategoryTheory.Limits

namespace CategoryTheory.Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] (X : C)

attribute [local instance] extGMul extGOne extGRing

variable (k : Type t) [CommRing k] [Linear k C]

/-- In a `k`-linear category the Yoneda product is bilinear over `k`. -/
theorem extGRing_smul_mul (r : k) {i j : ℕ} (f : Ext X X i) (g : Ext X X j) :
    GradedMonoid.GMul.mul (A := fun n : ℕ => Ext X X n) (r • f) g =
      r • GradedMonoid.GMul.mul (A := fun n : ℕ => Ext X X n) f g :=
  Ext.comp_smul g f _ r

/-- In a `k`-linear category the Yoneda product is linear over `k` in the second argument. -/
theorem extGRing_mul_smul (r : k) {i j : ℕ} (f : Ext X X i) (g : Ext X X j) :
    GradedMonoid.GMul.mul (A := fun n : ℕ => Ext X X n) f (r • g) =
      r • GradedMonoid.GMul.mul (A := fun n : ℕ => Ext X X n) f g :=
  Ext.smul_comp g f _ r

/-- Scalar multiples of the class of the identity are central for the Yoneda product, multiply
as the scalars do, and act as the scalars. -/
theorem extGAlgebra_laws :
    (∀ r s : k, GradedMonoid.mk (A := fun n : ℕ => Ext X X n) 0 ((r * s) • Ext.mk₀ (𝟙 X)) =
      ⟨_, GradedMonoid.GMul.mul (A := fun n : ℕ => Ext X X n) (r • Ext.mk₀ (𝟙 X))
        (s • Ext.mk₀ (𝟙 X))⟩) ∧
    (∀ (r : k) (x : GradedMonoid fun n : ℕ => Ext X X n),
      GradedMonoid.mk 0 (r • Ext.mk₀ (𝟙 X)) * x = x * ⟨0, r • Ext.mk₀ (𝟙 X)⟩) ∧
    ∀ (r : k) (x : GradedMonoid fun n : ℕ => Ext X X n),
      r • x = GradedMonoid.mk 0 (r • Ext.mk₀ (𝟙 X)) * x :=
  let e : GAlgebra k fun n : ℕ => Ext X X n :=
    GAlgebra.ofSMulMul (fun r _ _ f g => extGRing_smul_mul X k r f g)
      fun r _ _ f g => extGRing_mul_smul X k r f g
  ⟨e.map_mul, e.commutes, e.smul_def⟩

/-- The `k`-linear structure on the graded ring of self-extensions. -/
@[instance_reducible]
def extGAlgebra : GAlgebra k fun n : ℕ => Ext X X n where
  toFun :=
    { toFun := fun r => r • Ext.mk₀ (𝟙 X)
      map_zero' := zero_smul k _
      map_add' := fun r s => add_smul r s _ }
  map_one := one_smul k _
  map_mul := (extGAlgebra_laws X k).1
  commutes := (extGAlgebra_laws X k).2.1
  smul_def := (extGAlgebra_laws X k).2.2

attribute [local instance] extGAlgebra

set_option backward.inferInstanceAs.wrap false in
/-- In a `k`-linear category `Ext^•(X, X)` is a `k`-algebra under the Yoneda product: a scalar `r`
is `r` times the class of the identity in degree `0`, so `k` acts degreewise by the linear
structure.

See more: etingof-ostrik-finite-tensor-categories p.10
See more: standard textbooks -/
instance ExtAlgebra.instAlgebra : Algebra k (ExtAlgebra X) :=
  inferInstanceAs (Algebra k (⨁ n : ℕ, Ext X X n))

end CategoryTheory.Abelian
