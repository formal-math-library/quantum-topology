import Canon.Lemmas.Algebra.DirectSumGradedMul
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.DirectSum.Ring
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic

/-!
# The Yoneda ring of an object

For an object `X` of an abelian category the groups `Ext^n(X, X)` form a graded ring under the
Yoneda product.

## Main definitions

* `CategoryTheory.Abelian.extGRing X`: the graded ring structure on the classes of each degree.
* `CategoryTheory.Abelian.ExtAlgebra X`: the ring `⨁ n, Ext^n(X, X)`.
* `CategoryTheory.Abelian.ExtAlgebra.of n`: its part of degree `n`.
-/

noncomputable section

universe w v u

open DirectSum CategoryTheory.Limits

namespace CategoryTheory.Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] (X : C)

/-- The Yoneda product: `f * g` is `g` followed by `f`, as for endomorphisms. -/
@[instance_reducible]
def extGMul : GradedMonoid.GMul fun n : ℕ => Ext X X n where
  mul {i j} f g := g.comp f (add_comm j i)

/-- The graded unit is the class of the identity. -/
@[instance_reducible]
def extGOne : GradedMonoid.GOne fun n : ℕ => Ext X X n where
  one := Ext.mk₀ (𝟙 X)

attribute [local instance] extGMul extGOne

variable {X} in
/-- A composite of classes does not depend on the name of its degree. -/
theorem Ext.mk_comp_congr {a b c c' : ℕ} (α : Ext X X a) (β : Ext X X b) (h : a + b = c)
    (h' : a + b = c') :
    GradedMonoid.mk (A := fun n : ℕ => Ext X X n) c (α.comp β h) =
      GradedMonoid.mk c' (α.comp β h') := by
  subst h
  subst h'
  rfl

/-- The classes of `Ext^n(X, X)`, `n ≥ 0`, form a graded ring under the **Yoneda product**: the
product `f * g` of classes of degrees `i` and `j` is the composite `g` followed by `f`, of degree
`i + j`, and the unit is the class of the identity.

See more: etingof-ostrik-finite-tensor-categories p.10
See more: standard textbooks -/
@[instance_reducible]
def extGRing : GRing fun n : ℕ => Ext X X n where
  mul_zero {i j} f := show (0 : Ext X X j).comp f (add_comm j i) = 0 by simp
  zero_mul {i j} g := show g.comp (0 : Ext X X i) (add_comm j i) = 0 by simp
  mul_add f g g' := Ext.add_comp _ _ _ _
  add_mul f f' g := Ext.comp_add _ _ _ _
  one_mul := fun ⟨n, f⟩ => by
    show GradedMonoid.mk (0 + n) (f.comp (Ext.mk₀ (𝟙 X)) _) = _
    rw [Ext.mk_comp_congr f (Ext.mk₀ (𝟙 X)) (c' := n) _ (add_zero n), Ext.comp_mk₀_id]
    rfl
  mul_one := fun ⟨n, f⟩ => by
    show GradedMonoid.mk (n + 0) ((Ext.mk₀ (𝟙 X)).comp f _) = _
    rw [Ext.mk_comp_congr (Ext.mk₀ (𝟙 X)) f (c' := n) _ (zero_add n), Ext.mk₀_id_comp]
    rfl
  mul_assoc := fun ⟨i, f⟩ ⟨j, g⟩ ⟨l, h⟩ => by
    show GradedMonoid.mk (i + j + l) (h.comp (g.comp f (add_comm j i)) (add_comm l (i + j))) =
      GradedMonoid.mk (i + (j + l))
        ((h.comp g (add_comm l j)).comp f (add_comm (j + l) i))
    rw [← Ext.comp_assoc h g f (show l + j = j + l by omega) (show j + i = i + j by omega)
      (show l + j + i = i + j + l by omega)]
    exact Ext.mk_comp_congr _ _ _ _
  natCast n := n • Ext.mk₀ (𝟙 X)
  natCast_zero := zero_nsmul _
  natCast_succ n := succ_nsmul _ n
  intCast z := z • Ext.mk₀ (𝟙 X)
  intCast_ofNat n := natCast_zsmul _ n
  intCast_negSucc_ofNat n := negSucc_zsmul _ n

attribute [local instance] extGRing

/-- The **Yoneda ring** `Ext^•(X, X) = ⨁_{n ≥ 0} Ext^n(X, X)` of an object `X` of an abelian
category: the ring on this direct sum whose multiplication is the Yoneda product.  Its unit is the
identity in degree `0`, and in degree `0` it is `End X`.

See more: etingof-ostrik-finite-tensor-categories p.10
See more: standard textbooks
Convention: `Ext` is Mathlib's, by morphisms in the derived category; the product `f * g` is the composite `g` followed by `f`, the order of composition in `End X`. -/
def ExtAlgebra : RingCat.{w} :=
  letI := extGRing X
  RingCat.of (⨁ n : ℕ, Ext X X n)

namespace ExtAlgebra

variable {X} in
/-- The class in the Yoneda ring of an element of `Ext^n(X, X)`: the inclusion of the part of
degree `n`.

See more: standard textbooks -/
def of (n : ℕ) : Ext X X n →+ ExtAlgebra X :=
  DirectSum.of (fun m => Ext X X m) n

variable {X} in
/-- The product of two classes is their Yoneda composite. -/
theorem of_mul_of {i j : ℕ} (f : Ext X X i) (g : Ext X X j) :
    of i f * of j g = of (i + j) (g.comp f (add_comm j i)) :=
  DirectSum.of_mul_of f g

variable {X} in
/-- The unit is the class of the identity. -/
theorem one_def : (1 : ExtAlgebra X) = of 0 (Ext.mk₀ (𝟙 X)) :=
  rfl

variable {X} in
/-- A predicate holds on the Yoneda ring when it holds on the classes of each degree and is stable under
sums. -/
theorem induction_on {P : ExtAlgebra X → Prop} (x : ExtAlgebra X) (zero : P 0)
    (of' : ∀ (n : ℕ) (f : Ext X X n), P (of n f)) (add : ∀ x y, P x → P y → P (x + y)) : P x :=
  DirectSum.induction_on x zero of' add

end ExtAlgebra

end CategoryTheory.Abelian
