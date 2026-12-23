import Canon.CategoryTheory.Idempotents.Condensation
import Canon.AlgebraicTopology.TQFT.Extended.Duals
import Canon.CategoryTheory.Presentable.LocallyFinitelyPresentable
import Canon.CategoryTheory.Monoidal.Graphical.Pivotal
import Mathlib.CategoryTheory.Bicategory.InducedBicategory
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Monoidal.Comon_
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.LinearAlgebra.Dimension.Finrank

universe w v u v₁ u₁

namespace CategoryTheory

open Limits MonoidalCategory

set_option linter.checkUnivs false in
/-- An object of `KarCat_k` (`1KarCat_k`): a `k`-linear category which is additive (finite
biproducts) and Karoubi complete (idempotents split).

See more: Johnson-Freyd, On the classification of topological orders, §II.A, unnumbered (p. 5-6).
Catalogue: qt-not-nkarcat-c. -/
structure KarCat.Obj (k : Type w) [CommRing k] extends LinearCat.{w, v, u} k where
  [hasFiniteBiproducts : HasFiniteBiproducts carrier]
  [isIdempotentComplete : IsIdempotentComplete carrier]

attribute [instance] KarCat.Obj.hasFiniteBiproducts KarCat.Obj.isIdempotentComplete

set_option linter.checkUnivs false in
/-- `KarCat_k`, the 2-category of `k`-linear additive Karoubi-complete categories, all `k`-linear
functors and all natural transformations: the full sub-bicategory of `LinearCat k` on these.

See more: Johnson-Freyd, On the classification of topological orders, §II.A, unnumbered (p. 5-6).
Catalogue: qt-not-nkarcat-c. -/
abbrev KarCat (k : Type w) [CommRing k] :=
  Bicategory.InducedBicategory (LinearCat.{w, v, u} k) (KarCat.Obj.toLinearCat (k := k))

/-- A *Karoubi-completed tensor product* `P = A ⊠ B = Kar(A ⊗ B)` of `A, B ∈ KarCat_k`: a
bifunctor `T : A ⥤ B ⥤ P` inducing `k`-linear isomorphisms `hom(a,a') ⊗ hom(b,b') ≅
hom(T a b, T a' b')` (so the naive tensor product `A ⊗ B` embeds fully faithfully), such that
every object of `P` is a retract of some `T a b` (so `P` is its Karoubi envelope).

See more: Johnson-Freyd, On the classification of topological orders, §II.B, unnumbered (p. 6).
Catalogue: qt-con-karoubi-completed-tensor-product-on-nkarcat-c. -/
structure KarCat.BoxTensor {k : Type w} [CommRing k] (A B : KarCat.Obj.{w, v, u} k) where
  /-- The underlying object `A ⊠ B`. -/
  P : KarCat.Obj.{w, v, u} k
  /-- The bifunctor `(a, b) ↦ a ⊠ b`. -/
  T : A.carrier ⥤ B.carrier ⥤ P.carrier
  /-- The hom-spaces of the naive tensor product. -/
  homEquiv (a a' : A.carrier) (b b' : B.carrier) :
    _root_.TensorProduct k (a ⟶ a') (b ⟶ b') ≃ₗ[k] ((T.obj a).obj b ⟶ (T.obj a').obj b')
  homEquiv_tmul {a a' : A.carrier} {b b' : B.carrier} (f : a ⟶ a') (g : b ⟶ b') :
    homEquiv a a' b b' (TensorProduct.tmul k f g) = (T.map f).app b ≫ (T.obj a').map g
  /-- Every object is a retract of an object of `A ⊗ B`. -/
  retract (p : P.carrier) :
    ∃ (a : A.carrier) (b : B.carrier), Nonempty (Retract p ((T.obj a).obj b))

/-- The *Bestiary Hypothesis* for a `k`-linear monoidal 1-category `D` (`n = 0`): `D^{fd} ≃
Σ k = Vec_k^{fd}`. As in the source, the monoidal structure is `k`-linear: `⊗` is additive and
`k`-linear in each variable (`MonoidalPreadditive`, `MonoidalLinear`). Unwound: `D` is additive
and Karoubi complete, `ΩD = End(𝟙)` is `k` (`r ↦ r • 𝟙` bijective), and every dualizable object
is a finite direct sum of copies of `𝟙` (the base convention `Σ(pt) = Vec^{fd}` reads
⸢condensate of `𝟙`⸣ as this). Departure from the source: no braiding or symmetry is assumed
(there is no `BraidedCategory` or `SymmetricCategory` hypothesis), so the definition applies to
any `k`-linear monoidal category, wider than the symmetric monoidal setting of the source.

See more: Johnson-Freyd, On the classification of topological orders, Remark II.7 (p. 8).
Catalogue: qt-def-bestiary-hypothesis. -/
def MonoidalCategory.BestiaryHypothesis (k : Type w) [Field k] (D : Type u) [Category.{v} D]
    [Preadditive D] [Linear k D] [MonoidalCategory D] [MonoidalPreadditive D]
    [MonoidalLinear k D] : Prop :=
  HasFiniteBiproducts D ∧ IsIdempotentComplete D ∧ Function.Bijective (fun r : k => r • 𝟙 (𝟙_ D)) ∧
    ∀ X : D, Nonempty (HasRightDual X) → ∃ (n : ℕ) (b : Bicone fun _ : Fin n => 𝟙_ D),
      Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ X)

/-- The *Bestiary Hypothesis* for a `k`-linear monoidal 2-category (a Gray monoid, `n = 1`). As
in the source, composition and tensor product are `k`-linear: `B` is `k`-linear
(`Bicategory.IsLinear`) and the Gray tensor functors `a ⊗ -`, `- ⊗ b` are additive and
`k`-linear on 2-morphisms. Unwound: `B` is additive and Karoubi complete, `ΩC` (a `k`-linear
monoidal category, its tensor product being composition) satisfies the Bestiary Hypothesis, and
the remaining conditions of the source's remark hold (as encoded in the hypotheses below).

See more: Johnson-Freyd, On the classification of topological orders, Remark II.7 (p. 8).
Catalogue: qt-def-bestiary-hypothesis. -/
def Bicategory.GrayMonoid.BestiaryHypothesis (k : Type w) [Field k] {B : Type u}
    [Bicategory.{w, v} B] [Bicategory.Strict B] (M : GrayMonoid B) [∀ a b : B, Preadditive (a ⟶ b)]
    [∀ a b : B, Linear k (a ⟶ b)] [IsLinear k B]
    [∀ a x y : B, (M.leftTensor a (x := x) (y := y)).Additive]
    [∀ a x y : B, (M.leftTensor a (x := x) (y := y)).Linear k]
    [∀ b x y : B, (M.rightTensor b (x := x) (y := y)).Additive]
    [∀ b x y : B, (M.rightTensor b (x := x) (y := y)).Linear k] : Prop :=
  IsAdditive B ∧ IsKaroubiComplete B ∧
    (letI : Preadditive M.Loop := inferInstanceAs (Preadditive (M.tensorUnit ⟶ M.tensorUnit))
     letI : Linear k M.Loop := inferInstanceAs (Linear k (M.tensorUnit ⟶ M.tensorUnit))
     letI : MonoidalPreadditive M.Loop :=
       { whiskerLeft_zero := fun {X _ _} => by
           rw [← zero_smul k (0 : _ ⟶ _)]
           exact (IsLinear.whiskerLeft_smul X _ _).trans (zero_smul k _)
         zero_whiskerRight := fun {X _ _} => by
           rw [← zero_smul k (0 : _ ⟶ _)]
           exact (IsLinear.smul_whiskerRight _ _ X).trans (zero_smul k _)
         whiskerLeft_add := fun {X _ _} f g => IsLinear.whiskerLeft_add (R := k) X f g
         add_whiskerRight := fun {X _ _} f g => IsLinear.add_whiskerRight (R := k) f g X }
     letI : MonoidalLinear k M.Loop :=
       { whiskerLeft_smul := fun X _ _ r f => IsLinear.whiskerLeft_smul X r f
         smul_whiskerRight := fun r _ _ f X => IsLinear.smul_whiskerRight r f X }
     MonoidalCategory.BestiaryHypothesis k M.Loop) ∧
    ∀ x : B, M.IsFullyDualizable x → Nonempty (Condensation M.tensorUnit x)

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

/-- A 2d *condensable algebra* in a `k`-linear braided category (the line operators of a
(2+1)d topological order): a monoid object `A` which is commutative, separable (`μ` has an
`A`-bimodule section) and connected (`dim Hom(𝟙, A) = 1`).

See more: Johnson-Freyd, On the classification of topological orders, Remark II.4 (p. 5).
Catalogue: qt-def-condensable-algebra-2-1-dimensional-case. -/
structure IsCondensableCommAlgebra (k : Type w) [Field k] [Linear k C] [BraidedCategory C] (A : C)
    [MonObj A] : Prop where
  comm : IsCommMonObj A
  separable : ∃ s : A ⟶ A ⊗ A, s ≫ MonObj.mul = 𝟙 A ∧
    A ◁ s ≫ (α_ A A A).inv ≫ MonObj.mul ▷ A = MonObj.mul ≫ s ∧
    s ▷ A ≫ (α_ A A A).hom ≫ A ◁ MonObj.mul = MonObj.mul ≫ s
  connected : Module.finrank k (𝟙_ C ⟶ A) = 1

end CategoryTheory
