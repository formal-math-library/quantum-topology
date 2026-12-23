/-
Associators and unitors of commutative algebras, multiplied by scalars.
-/
import Canon.Lemmas.ComplementaryLemmas.TwoAlgebra.Central
import Canon.Lemmas.ComplementaryLemmas.TwoAlgebra.Multiples

/-!
# Which multiples of the associators and unitors are coherent

The multiplication of a commutative algebra `A` has an associator and two unitors that carry `1` to
`1`. This file multiplies them by scalars and says when the pentagon and the triangle equation hold.
The same is done for two commutative algebras `A` and `B` and an algebra `N` over both.

## Main definitions

* `ComplementaryLemmas.TwoAlgebraCells.Product k`: an algebra with a bimodule that multiplies left modules,
  an associator and unitors, without equations.
* `ComplementaryLemmas.TwoAlgebraCells.Actions A B`: an algebra whose left modules are acted on by those of
  `B` from the left and of `A` from the right, without equations.
* `ComplementaryLemmas.TwoAlgebraCells.commProduct k A`, `ComplementaryLemmas.TwoAlgebraCells.commActions`: the
  examples of commutative algebras.
-/

universe u

open CategoryTheory Bicategory Morita Morita.Alg2 ComplementaryLemmas.TwoAlgebraLaws

namespace ComplementaryLemmas.TwoAlgebraCells

/-- A `k`-algebra `A` with a bimodule that multiplies left `A`-modules, a left `A`-module, an
associator and two unitors, subject to no equation. -/
structure Product (k : Type u) [CommRing k] where
  /-- The algebra. -/
  A : Alg2.{u} k
  /-- The bimodule that multiplies left modules. -/
  mul : A ⟶ (tensorAssociator k).tensorObj A A
  /-- The neutral module. -/
  unit : A ⟶ (tensorUnit k).unit
  /-- The associator. -/
  assoc : mul ≫ (tensorAssociator k).tensorHom (𝟙 A) mul ≅
    mul ≫ (tensorAssociator k).tensorHom mul (𝟙 A) ≫ (tensorAssociator k).assocApp A A A
  /-- The left unitor. -/
  leftUnit : mul ≫ (tensorAssociator k).tensorHom unit (𝟙 A) ≫ (tensorUnit k).lApp A ≅ 𝟙 A
  /-- The right unitor. -/
  rightUnit : mul ≫ (tensorAssociator k).tensorHom (𝟙 A) unit ≫ (tensorUnit k).rApp A ≅ 𝟙 A

variable {k : Type u} [CommRing k]

/-- The same product, with the associator multiplied by `c` and the unitors by `l` and `r`. -/
def Product.rescale (P : Product k) (c l r : kˣ) : Product k where
  A := P.A
  mul := P.mul
  unit := P.unit
  assoc := scale c _ ≪≫ P.assoc
  leftUnit := scale l _ ≪≫ P.leftUnit
  rightUnit := scale r _ ≪≫ P.rightUnit

/-- A `k`-algebra `N` with bimodules by which left `B`-modules act on left `N`-modules from the left
and left `A`-modules from the right, with associators and unitors, subject to no equation. -/
structure Actions (A B : Product k) where
  /-- The algebra. -/
  N : Alg2.{u} k
  /-- The bimodule of the left action. -/
  left : N ⟶ (tensorAssociator k).tensorObj B.A N
  /-- The bimodule of the right action. -/
  right : N ⟶ (tensorAssociator k).tensorObj N A.A
  /-- The associator of the left action. -/
  left_assoc : left ≫ (tensorAssociator k).tensorHom (𝟙 B.A) left ≅
    left ≫ (tensorAssociator k).tensorHom B.mul (𝟙 N) ≫ (tensorAssociator k).assocApp B.A B.A N
  /-- The associator between the two actions. -/
  middle_assoc : left ≫ (tensorAssociator k).tensorHom (𝟙 B.A) right ≅
    right ≫ (tensorAssociator k).tensorHom left (𝟙 A.A) ≫ (tensorAssociator k).assocApp B.A N A.A
  /-- The associator of the right action. -/
  right_assoc : right ≫ (tensorAssociator k).tensorHom (𝟙 N) A.mul ≅
    right ≫ (tensorAssociator k).tensorHom right (𝟙 A.A) ≫ (tensorAssociator k).assocApp N A.A A.A
  /-- The unitor of the left action. -/
  left_unit : left ≫ (tensorAssociator k).tensorHom B.unit (𝟙 N) ≫ (tensorUnit k).lApp N ≅ 𝟙 N
  /-- The unitor of the right action. -/
  right_unit : right ≫ (tensorAssociator k).tensorHom (𝟙 N) A.unit ≫ (tensorUnit k).rApp N ≅ 𝟙 N

/-- The same actions, with the three associators multiplied by `a`, `m` and `b` and the two unitors
by `l` and `r`. -/
def Actions.rescale {A B : Product k} (F : Actions A B) (a m b l r : kˣ) : Actions A B where
  N := F.N
  left := F.left
  right := F.right
  left_assoc := scale a _ ≪≫ F.left_assoc
  middle_assoc := scale m _ ≪≫ F.middle_assoc
  right_assoc := scale b _ ≪≫ F.right_assoc
  left_unit := scale l _ ≪≫ F.left_unit
  right_unit := scale r _ ≪≫ F.right_unit

section Product

variable (k) (A : Type u) [CommRing A] [Algebra k A]

/-- The multiplication of a commutative algebra `A`, whose associator and unitors preserve `1`. -/
def commProduct : Product k where
  A := of k A
  mul := mulCell k A
  unit := oneCell k A
  assoc := leftAssoc (AlgHom.id k A) commute_id
  leftUnit := leftOne (AlgHom.id k A) commute_id
  rightUnit := rightOne (AlgHom.id k A) commute_id

theorem pentagon_commProduct : Pentagon (pentagonator k) (commProduct k A).assoc
    (commProduct k A).assoc (commProduct k A).assoc (commProduct k A).assoc
    (commProduct k A).assoc := by
  have h := pentagon_of_preserves (leftAssoc (AlgHom.id k A) commute_id)
    (leftAssoc (AlgHom.id k A) commute_id) (leftAssoc (AlgHom.id k A) commute_id)
    (leftAssoc (AlgHom.id k A) commute_id) (leftAssoc (AlgHom.id k A) commute_id)
  exact h

theorem triangle_commProduct : Triangle (twoUnitors k) (commProduct k A).assoc
    (commProduct k A).leftUnit (commProduct k A).rightUnit := by
  have h := triangle_of_preserves (leftAssoc (AlgHom.id k A) commute_id)
    (leftOne (AlgHom.id k A) commute_id) (rightOne (AlgHom.id k A) commute_id)
  exact h

variable [FaithfulSMul k A] (c l r : kˣ)

/-- The pentagon equation holds for no multiple of the associator but the associator itself. -/
theorem pentagon_commProduct_rescale_iff :
    Pentagon (pentagonator k) ((commProduct k A).rescale c l r).assoc
      ((commProduct k A).rescale c l r).assoc ((commProduct k A).rescale c l r).assoc
      ((commProduct k A).rescale c l r).assoc ((commProduct k A).rescale c l r).assoc ↔ c = 1 := by
  have : FaithfulSMul k (of k A).carrier := ‹_›
  have h := pentagon_iff (scale c _ ≪≫ leftAssoc (AlgHom.id k A) commute_id)
    (scale c _ ≪≫ leftAssoc (AlgHom.id k A) commute_id)
    (scale c _ ≪≫ leftAssoc (AlgHom.id k A) commute_id)
    (scale c _ ≪≫ leftAssoc (AlgHom.id k A) commute_id)
    (scale c _ ≪≫ leftAssoc (AlgHom.id k A) commute_id)
  refine h.trans ?_
  simp only [mul_one, ← Units.val_mul, Units.val_inj, mul_eq_right]

/-- The triangle equation for multiples of the associator and the unitors. -/
theorem triangle_commProduct_rescale_iff :
    Triangle (twoUnitors k) ((commProduct k A).rescale c l r).assoc
      ((commProduct k A).rescale c l r).leftUnit ((commProduct k A).rescale c l r).rightUnit ↔
      l = c * r := by
  have : FaithfulSMul k (of k A).carrier := ‹_›
  have h := triangle_iff (scale c _ ≪≫ leftAssoc (AlgHom.id k A) commute_id)
    (scale l _ ≪≫ leftOne (AlgHom.id k A) commute_id)
    (scale r _ ≪≫ rightOne (AlgHom.id k A) commute_id)
  refine h.trans ?_
  simp only [mul_one, ← Units.val_mul, Units.val_inj]

end Product

section Actions

variable {A B N : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [Ring N]
  [Algebra k N] (f : B →ₐ[k] N) (hf : ∀ b n, Commute (f b) n) (g : A →ₐ[k] N)
  (hg : ∀ a n, Commute (g a) n)

/-- The actions on an algebra `N` of two commutative algebras that map to its centre. -/
def commActions : Actions (commProduct k A) (commProduct k B) where
  N := of k N
  left := leftAct f hf
  right := rightAct g hg
  left_assoc := leftAssoc f hf
  middle_assoc := middleAssoc f hf g hg
  right_assoc := rightAssoc g hg
  left_unit := leftOne f hf
  right_unit := rightOne g hg

variable [FaithfulSMul k N] (a m b l r : kˣ)

/-- The pentagon equation of the left action holds for every multiple of its associator. -/
theorem pentagon_left_rescale :
    Pentagon (pentagonator k) (commProduct k B).assoc
      ((commActions f hf g hg).rescale a m b l r).left_assoc
      ((commActions f hf g hg).rescale a m b l r).left_assoc
      ((commActions f hf g hg).rescale a m b l r).left_assoc
      ((commActions f hf g hg).rescale a m b l r).left_assoc := by
  have : FaithfulSMul k (of k N).carrier := ‹_›
  have h := pentagon_iff (leftAssoc (AlgHom.id k B) commute_id) (scale a _ ≪≫ leftAssoc f hf)
    (scale a _ ≪≫ leftAssoc f hf) (scale a _ ≪≫ leftAssoc f hf) (scale a _ ≪≫ leftAssoc f hf)
  refine h.2 ?_
  simp only [mul_one]

/-- The pentagon equation for two factors that act from the left and one from the right. -/
theorem pentagon_middle_left_rescale_iff :
    Pentagon (pentagonator k) ((commActions f hf g hg).rescale a m b l r).left_assoc
      ((commActions f hf g hg).rescale a m b l r).middle_assoc
      ((commActions f hf g hg).rescale a m b l r).middle_assoc
      ((commActions f hf g hg).rescale a m b l r).middle_assoc
      ((commActions f hf g hg).rescale a m b l r).left_assoc ↔ m = 1 := by
  have : FaithfulSMul k (of k N).carrier := ‹_›
  have h := pentagon_iff (scale a _ ≪≫ leftAssoc f hf) (scale m _ ≪≫ middleAssoc f hf g hg)
    (scale m _ ≪≫ middleAssoc f hf g hg) (scale m _ ≪≫ middleAssoc f hf g hg)
    (scale a _ ≪≫ leftAssoc f hf)
  refine h.trans ?_
  simp only [mul_one, ← Units.val_mul, Units.val_inj, mul_comm a m, mul_eq_right]

/-- The pentagon equation for one factor that acts from the left and two from the right. -/
theorem pentagon_middle_right_rescale_iff :
    Pentagon (pentagonator k) ((commActions f hf g hg).rescale a m b l r).middle_assoc
      ((commActions f hf g hg).rescale a m b l r).right_assoc
      ((commActions f hf g hg).rescale a m b l r).right_assoc
      ((commActions f hf g hg).rescale a m b l r).middle_assoc
      ((commActions f hf g hg).rescale a m b l r).middle_assoc ↔ m = 1 := by
  have : FaithfulSMul k (of k N).carrier := ‹_›
  have h := pentagon_iff (scale m _ ≪≫ middleAssoc f hf g hg) (scale b _ ≪≫ rightAssoc g hg)
    (scale b _ ≪≫ rightAssoc g hg) (scale m _ ≪≫ middleAssoc f hf g hg)
    (scale m _ ≪≫ middleAssoc f hf g hg)
  refine h.trans ?_
  simp only [mul_one, ← Units.val_mul, Units.val_inj, mul_left_comm b m m, mul_comm b m,
    mul_eq_right]

/-- The pentagon equation of the right action holds for every multiple of its associator. -/
theorem pentagon_right_rescale :
    Pentagon (pentagonator k) ((commActions f hf g hg).rescale a m b l r).right_assoc
      (commProduct k A).assoc ((commActions f hf g hg).rescale a m b l r).right_assoc
      ((commActions f hf g hg).rescale a m b l r).right_assoc
      ((commActions f hf g hg).rescale a m b l r).right_assoc := by
  have : FaithfulSMul k (of k N).carrier := ‹_›
  have h := pentagon_iff (scale b _ ≪≫ rightAssoc g hg) (leftAssoc (AlgHom.id k A) commute_id)
    (scale b _ ≪≫ rightAssoc g hg) (scale b _ ≪≫ rightAssoc g hg) (scale b _ ≪≫ rightAssoc g hg)
  refine h.2 ?_
  simp only [mul_one, one_mul]

/-- The triangle equation of the left action. -/
theorem triangle_left_rescale_iff :
    Triangle (twoUnitors k) ((commActions f hf g hg).rescale a m b l r).left_assoc
      ((commActions f hf g hg).rescale a m b l r).left_unit (commProduct k B).rightUnit ↔
      l = a := by
  have : FaithfulSMul k (of k N).carrier := ‹_›
  have h := triangle_iff (scale a _ ≪≫ leftAssoc f hf) (scale l _ ≪≫ leftOne f hf)
    (rightOne (AlgHom.id k B) commute_id)
  refine h.trans ?_
  simp only [mul_one, Units.val_inj]

/-- The triangle equation of the right action. -/
theorem triangle_right_rescale_iff :
    Triangle (twoUnitors k) ((commActions f hf g hg).rescale a m b l r).right_assoc
      (commProduct k A).leftUnit ((commActions f hf g hg).rescale a m b l r).right_unit ↔
      b * r = 1 := by
  have : FaithfulSMul k (of k N).carrier := ‹_›
  have h := triangle_iff (scale b _ ≪≫ rightAssoc g hg) (leftOne (AlgHom.id k A) commute_id)
    (scale r _ ≪≫ rightOne g hg)
  refine h.trans ?_
  rw [eq_comm, ← Units.val_inj]
  simp only [mul_one, Units.val_mul, Units.val_one]

end Actions

end ComplementaryLemmas.TwoAlgebraCells
