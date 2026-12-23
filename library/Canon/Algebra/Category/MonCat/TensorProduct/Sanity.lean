/-
Tests for `IsBiadditive`, the bilinear maps of commutative monoids.
-/
import Canon.Algebra.Category.MonCat.TensorProduct
import Mathlib.Algebra.Order.Monoid.WithTop
import Mathlib.Algebra.Order.Ring.WithTop
import Mathlib.Data.Nat.Cast.WithTop

/-!
# Tests for bilinear maps of commutative monoids

* the four identities (two zero laws, additivity in each variable) give the notion back;
* examples: the universal map into the tensor product, with its universal property; the product
  of natural numbers; the scalar action of `ℕ`;
* non-examples: the sum; maps that are additive in one variable only; a constant map at an
  idempotent, which obeys both additivity laws and neither zero law;
* stability: under a homomorphism of the target, under exchange of the variables, under sums.
-/

namespace IsBiadditiveSanity

open scoped TensorProduct

universe u

variable {M N P Q : Type*} [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P] [AddCommMonoid Q]

/-- A map is bilinear exactly when it satisfies the two zero laws and is additive in each
variable. -/
theorem isBiadditive_iff (b : M × N → P) :
    IsBiadditive b ↔ (∀ x, b (x, 0) = 0) ∧ (∀ y, b (0, y) = 0) ∧
      (∀ x x' y, b (x + x', y) = b (x, y) + b (x', y)) ∧
      (∀ x y y', b (x, y + y') = b (x, y) + b (x, y')) := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨fun x => ?_, fun y => ?_, fun x x' y => ?_, fun x y y' => ?_⟩
    · rw [← hf, map_zero]
    · rw [← hf, map_zero, AddMonoidHom.zero_apply]
    · rw [← hf, ← hf, ← hf, map_add, AddMonoidHom.add_apply]
    · rw [← hf, ← hf, ← hf, map_add]
  · rintro ⟨h0r, h0l, hl, hr⟩
    exact ⟨{ toFun := fun x => { toFun := fun y => b (x, y), map_zero' := h0r x,
                                  map_add' := hr x }
             map_zero' := AddMonoidHom.ext h0l
             map_add' := fun x x' => AddMonoidHom.ext (hl x x') },
      fun _ _ => rfl⟩

/-- The universal map `(x, y) ↦ x ⊗ y` into the tensor product of two commutative monoids is
bilinear. -/
theorem isBiadditive_tensorBilinear (A B : AddCommMonCat.{u}) :
    IsBiadditive (AddCommMonCat.tensorBilinear A B) :=
  (isBiadditive_iff _).mpr ⟨fun x => TensorProduct.tmul_zero _ x,
    fun y => TensorProduct.zero_tmul _ y, fun x x' y => TensorProduct.add_tmul x x' y,
    fun x y y' => TensorProduct.tmul_add x y y'⟩

/-- The universal property of the tensor product: a map `b` out of `A × B` is bilinear exactly
when it factors through the universal map by a unique homomorphism of monoids. -/
theorem isBiadditive_iff_existsUnique_lift (A B : AddCommMonCat.{u}) (b : A × B → P) :
    IsBiadditive b ↔
      ∃! g : TensorProduct ℕ A B →+ P, ∀ x y, g (AddCommMonCat.tensorBilinear A B (x, y)) = b (x, y) := by
  constructor
  · rintro ⟨f, hf⟩
    have hbal : ∀ (r : ℕ) (x : A) (y : B), f (r • x) y = f x (r • y) := fun r x y => by
      rw [map_nsmul, map_nsmul, AddMonoidHom.nsmul_apply]
    refine ⟨TensorProduct.liftAddHom f hbal, fun x y => ?_, fun g hg => ?_⟩
    · exact (TensorProduct.liftAddHom_tmul f hbal x y).trans (hf x y)
    · apply AddMonoidHom.toNatLinearMap_injective
      apply TensorProduct.ext'
      intro x y
      exact (hg x y).trans ((hf x y).symm.trans (TensorProduct.liftAddHom_tmul f hbal x y).symm)
  · rintro ⟨g, hg, -⟩
    obtain ⟨f, hf⟩ := isBiadditive_tensorBilinear A B
    exact ⟨(AddMonoidHom.compHom g).comp f, fun x y => by
      show g (f x y) = b (x, y)
      rw [hf x y, hg x y]⟩

/-- The product of natural numbers is bilinear. -/
theorem isBiadditive_mul_nat : IsBiadditive (fun p : ℕ × ℕ => p.1 * p.2) :=
  (isBiadditive_iff _).mpr ⟨fun x => Nat.mul_zero x, fun y => Nat.zero_mul y,
    fun x x' y => Nat.add_mul x x' y, fun x y y' => Nat.mul_add x y y'⟩

/-- The action `(n, x) ↦ n • x` of the natural numbers on a commutative monoid is bilinear. -/
theorem isBiadditive_nsmul : IsBiadditive (fun p : ℕ × M => p.1 • p.2) :=
  (isBiadditive_iff _).mpr ⟨fun n => nsmul_zero n, fun x => zero_nsmul x,
    fun n n' x => add_nsmul x n n', fun n x x' => nsmul_add x x' n⟩

/-- The sum of natural numbers is not bilinear: `1 + 0 ≠ 0`. -/
theorem not_isBiadditive_add_nat : ¬ IsBiadditive (fun p : ℕ × ℕ => p.1 + p.2) := by
  intro h
  have := ((isBiadditive_iff _).mp h).1 1
  norm_num at this

/-- The map `(x, y) ↦ x * (y + 1)` is additive in `x` and vanishes at `x = 0`, but it is not
bilinear: it is not additive in `y`. -/
theorem not_isBiadditive_mul_succ : ¬ IsBiadditive (fun p : ℕ × ℕ => p.1 * (p.2 + 1)) := by
  intro h
  have := ((isBiadditive_iff _).mp h).1 1
  norm_num at this

/-- The map `(x, y) ↦ (x + 1) * y` is additive in `y` and vanishes at `y = 0`, but it is not
bilinear: it is not additive in `x`. -/
theorem not_isBiadditive_succ_mul : ¬ IsBiadditive (fun p : ℕ × ℕ => (p.1 + 1) * p.2) := by
  intro h
  have := ((isBiadditive_iff _).mp h).2.1 1
  norm_num at this

/-- The constant map at the idempotent `⊤` of `ℕ ∪ {⊤}` obeys both additivity laws. -/
theorem const_top_additive (x x' y y' : ℕ) :
    (fun _ : ℕ × ℕ => (⊤ : WithTop ℕ)) (x + x', y) =
        (fun _ : ℕ × ℕ => (⊤ : WithTop ℕ)) (x, y) + (fun _ : ℕ × ℕ => (⊤ : WithTop ℕ)) (x', y) ∧
      (fun _ : ℕ × ℕ => (⊤ : WithTop ℕ)) (x, y + y') =
        (fun _ : ℕ × ℕ => (⊤ : WithTop ℕ)) (x, y) + (fun _ : ℕ × ℕ => (⊤ : WithTop ℕ)) (x, y') :=
  ⟨(WithTop.top_add _).symm, (WithTop.top_add _).symm⟩

/-- The constant map at the idempotent `⊤` of `ℕ ∪ {⊤}` is not bilinear, although it obeys both
additivity laws: the zero laws are not consequences of additivity in a monoid. -/
theorem not_isBiadditive_const_top : ¬ IsBiadditive (fun _ : ℕ × ℕ => (⊤ : WithTop ℕ)) := by
  intro h
  exact WithTop.top_ne_zero (((isBiadditive_iff _).mp h).1 0)

/-- A bilinear map followed by a homomorphism of monoids is bilinear. -/
theorem isBiadditive_comp_addMonoidHom {b : M × N → P} (hb : IsBiadditive b) (g : P →+ Q) :
    IsBiadditive (fun p => g (b p)) := by
  obtain ⟨f, hf⟩ := hb
  exact ⟨(AddMonoidHom.compHom g).comp f, fun x y => by
    show g (f x y) = g (b (x, y))
    rw [hf x y]⟩

/-- Exchanging the two variables preserves bilinearity. -/
theorem isBiadditive_swap_iff (b : M × N → P) :
    IsBiadditive (fun p : N × M => b (p.2, p.1)) ↔ IsBiadditive b := by
  rw [isBiadditive_iff, isBiadditive_iff]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h2, h1, fun x x' y => h4 y x x', fun x y y' => h3 y y' x⟩,
    fun ⟨h1, h2, h3, h4⟩ => ⟨h2, h1, fun y y' x => h4 x y y', fun y x x' => h3 x x' y⟩⟩

/-- The pointwise sum of two bilinear maps is bilinear. -/
theorem isBiadditive_add {b b' : M × N → P} (hb : IsBiadditive b) (hb' : IsBiadditive b') :
    IsBiadditive (fun p => b p + b' p) := by
  obtain ⟨f, hf⟩ := hb
  obtain ⟨f', hf'⟩ := hb'
  exact ⟨f + f', fun x y => by
    show f x y + f' x y = b (x, y) + b' (x, y)
    rw [hf x y, hf' x y]⟩

/-- A bilinear map commutes with natural multiples in the first variable. -/
theorem isBiadditive_map_nsmul_left {b : M × N → P} (hb : IsBiadditive b) (n : ℕ) (x : M)
    (y : N) : b (n • x, y) = n • b (x, y) := by
  obtain ⟨f, hf⟩ := hb
  rw [← hf, ← hf, map_nsmul, AddMonoidHom.nsmul_apply]

end IsBiadditiveSanity
