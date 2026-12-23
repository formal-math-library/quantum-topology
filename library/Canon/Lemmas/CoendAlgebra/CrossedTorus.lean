import Canon.Lemmas.CoendAlgebra.CrossedLegs

/-!
# The product of the punctured torus on the coend of crossed sets

For the coend `F` of the braided category of crossed `G`-sets and relations, whose points are the
pairs `(s, c)` of elements of `G`, the product of two points is defined when the second is
composable with the first.  The linked crossing, the bijection `linkedPt` of pairs of points,
is compatible with this product on both sides, and so the product
`(x ⊗ u) (y ⊗ v) = x y' ⊗ u' v` on `F ⊗ F`, where `y' ⊗ u'` is the crossing of `u ⊗ y`, is
associative.

## Main results

* `CategoryTheory.CrossedRel.linkedPt_mul_left`, `CategoryTheory.CrossedRel.linkedPt_mul_right`:
  the linked crossing of a product with a point, and of a point with a product.
* `CategoryTheory.CrossedRel.torusPt_assoc`: the product of the punctured torus is associative
  on points.
* `CategoryTheory.CrossedRel.pairMul_assoc`: the product `pairMul c` of `F ⊗ F` is associative
  when `c` is the linked crossing.
-/

open CategoryTheory MonoidalCategory BraidedCategory

namespace CategoryTheory.CrossedRel

variable {G : Type} [Group G]

/-- The points `p`, `q` of the coend of crossed sets have a product: the second point of `q`
starts where the pair `p` ends. -/
def CoendPt.Composable (p q : CoendPt G) : Prop :=
  q.move = p.move * p.twist

/-- Whether two points of the coend have a product is decidable when equality in the group is. -/
instance [DecidableEq G] (p q : CoendPt G) : Decidable (p.Composable q) :=
  inferInstanceAs (Decidable (q.move = p.move * p.twist))

/-- The points `p` and `q` of the coend have a product if and only if `q.move⁻¹ * (p.move * p.twist)
= 1`. -/
theorem CoendPt.composable_iff (p q : CoendPt G) :
    p.Composable q ↔ q.move⁻¹ * (p.move * p.twist) = 1 := by
  rw [inv_mul_eq_one]
  exact Iff.rfl

/-- The point `p₁` has a product with `p₂.mul p₃` if and only if it has one with `p₂`. -/
theorem CoendPt.composable_mul_right (p₁ p₂ p₃ : CoendPt G) :
    p₁.Composable (p₂.mul p₃) ↔ p₁.Composable p₂ :=
  Iff.rfl

/-- When `p₁` and `p₂` have a product, this product has a product with `p₃` if and only if `p₂` has
one. -/
theorem CoendPt.composable_mul_left {p₁ p₂ : CoendPt G} (h : p₁.Composable p₂) (p₃ : CoendPt G) :
    (p₁.mul p₂).Composable p₃ ↔ p₂.Composable p₃ := by
  change p₃.move = p₁.move * (p₁.mul p₂).twist ↔ p₃.move = p₂.move * p₂.twist
  rw [CoendPt.twist_mul h, ← mul_assoc, ← (h : p₂.move = p₁.move * p₁.twist)]

/-- The product of points of the coend of crossed sets is associative. -/
theorem CoendPt.mul_mul {p₁ p₂ : CoendPt G} (h : p₁.Composable p₂) (p₃ : CoendPt G) :
    (p₁.mul p₂).mul p₃ = p₁.mul (p₂.mul p₃) := by
  refine CoendPt.ext ?_ rfl
  change (p₁.mul p₂).base * (p₁.mul p₂).twist * p₃.base * ((p₁.mul p₂).twist)⁻¹ =
    p₁.base * p₁.twist * (p₂.base * p₂.twist * p₃.base * p₂.twist⁻¹) * p₁.twist⁻¹
  rw [CoendPt.twist_mul h]
  change p₁.base * p₁.twist * p₂.base * p₁.twist⁻¹ * (p₁.twist * p₂.twist) * p₃.base *
    (p₁.twist * p₂.twist)⁻¹ = _
  group

/-- The linked crossing of a product with a point: the second factor crosses first, then the
first. -/
theorem linkedPt_mul_left {p₁ p₂ : CoendPt G} (h : p₁.Composable p₂) (p₃ : CoendPt G) :
    linkedPt (p₁.mul p₂) p₃ =
      ((linkedPt p₁ (linkedPt p₂ p₃).1).1,
        (linkedPt p₁ (linkedPt p₂ p₃).1).2.mul (linkedPt p₂ p₃).2) := by
  obtain ⟨s₁, c₁⟩ := p₁
  obtain ⟨s₂, c₂⟩ := p₂
  obtain ⟨s₃, c₃⟩ := p₃
  obtain rfl : c₂ = c₁ * (s₁⁻¹ * c₁ * s₁ * c₁⁻¹) := h
  refine _root_.Prod.ext (CoendPt.ext ?_ ?_) (CoendPt.ext ?_ ?_) <;>
    simp only [linkedPt, CoendPt.mul, CoendPt.twist, CoendPt.target, mul_assoc, mul_inv_rev,
      inv_inv, inv_mul_cancel_left, mul_inv_cancel_left, inv_mul_cancel, mul_one]

/-- The two points that a product of two points gives after the linked crossing with a third
are composable exactly when the two points are. -/
theorem composable_linkedPt_left (p₁ p₂ p₃ : CoendPt G) :
    (linkedPt p₁ (linkedPt p₂ p₃).1).2.Composable (linkedPt p₂ p₃).2 ↔ p₁.Composable p₂ := by
  rw [CoendPt.composable_iff, CoendPt.composable_iff]
  have key : (linkedPt p₂ p₃).2.move⁻¹ * ((linkedPt p₁ (linkedPt p₂ p₃).1).2.move *
      (linkedPt p₁ (linkedPt p₂ p₃).1).2.twist) =
      (p₂.target * p₃.target⁻¹ * p₂.target⁻¹) * (p₂.move⁻¹ * (p₁.move * p₁.twist)) *
        (p₂.target * p₃.target⁻¹ * p₂.target⁻¹)⁻¹ := by
    simp only [linkedPt, CoendPt.twist, CoendPt.target, mul_assoc, mul_inv_rev, inv_inv,
      inv_mul_cancel_left, mul_inv_cancel_left, mul_inv_cancel, mul_one]
  rw [key, conj_eq_one_iff]

/-- The linked crossing of a point with a product: the point crosses the first factor, then
the second. -/
theorem linkedPt_mul_right (p₁ : CoendPt G) {p₂ p₃ : CoendPt G} (h : p₂.Composable p₃) :
    linkedPt p₁ (p₂.mul p₃) =
      ((linkedPt p₁ p₂).1.mul (linkedPt (linkedPt p₁ p₂).2 p₃).1,
        (linkedPt (linkedPt p₁ p₂).2 p₃).2) := by
  obtain ⟨s₁, c₁⟩ := p₁
  obtain ⟨s₂, c₂⟩ := p₂
  obtain ⟨s₃, c₃⟩ := p₃
  obtain rfl : c₃ = c₂ * (s₂⁻¹ * c₂ * s₂ * c₂⁻¹) := h
  refine _root_.Prod.ext (CoendPt.ext ?_ ?_) (CoendPt.ext ?_ ?_) <;>
    simp only [linkedPt, CoendPt.mul, CoendPt.twist, CoendPt.target, mul_assoc, mul_inv_rev,
      inv_inv, inv_mul_cancel_left, mul_inv_cancel_left, mul_inv_cancel, mul_one]

/-- The two points that a point gives after the linked crossing with a product of two points
are composable exactly when the two points are. -/
theorem composable_linkedPt_right (p₁ p₂ p₃ : CoendPt G) :
    (linkedPt p₁ p₂).1.Composable (linkedPt (linkedPt p₁ p₂).2 p₃).1 ↔ p₂.Composable p₃ := by
  rw [CoendPt.composable_iff, CoendPt.composable_iff]
  have key : (linkedPt (linkedPt p₁ p₂).2 p₃).1.move⁻¹ * ((linkedPt p₁ p₂).1.move *
      (linkedPt p₁ p₂).1.twist) =
      (p₁.target * p₂.target⁻¹ * p₁.target⁻¹ * p₁.twist * p₂.base * p₂.move⁻¹ * p₃.move) *
        (p₃.move⁻¹ * (p₂.move * p₂.twist)) *
        (p₁.target * p₂.target⁻¹ * p₁.target⁻¹ * p₁.twist * p₂.base * p₂.move⁻¹ * p₃.move)⁻¹ := by
    simp only [linkedPt, CoendPt.twist, CoendPt.target, mul_assoc, mul_inv_rev, inv_inv,
      inv_mul_cancel_left, mul_inv_cancel_left, mul_inv_cancel, mul_one]
  rw [key, conj_eq_one_iff]

/-- The points `X = (x, u)` and `Y = (y, v)` of `F ⊗ F` have a product for the punctured
torus: with `(y', u')` the linked crossing of `(u, y)`, the products `x y'` and `u' v` are
defined. -/
def TorusComposable (X Y : CoendPt G × CoendPt G) : Prop :=
  X.1.Composable (linkedPt X.2 Y.1).1 ∧ (linkedPt X.2 Y.1).2.Composable Y.2

/-- Whether two points of `F ⊗ F` have a product for the punctured torus is decidable when equality
in the group is. -/
instance [DecidableEq G] (X Y : CoendPt G × CoendPt G) : Decidable (TorusComposable X Y) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The product of the points `X = (x, u)` and `Y = (y, v)` of `F ⊗ F` for the punctured torus:
`(x y', u' v)`, with `(y', u')` the linked crossing of `(u, y)`. -/
def torusPt (X Y : CoendPt G × CoendPt G) : CoendPt G × CoendPt G :=
  (X.1.mul (linkedPt X.2 Y.1).1, (linkedPt X.2 Y.1).2.mul Y.2)

/-- The two ways of bracketing a product of three points of `F ⊗ F` for the punctured
torus are defined under the same four conditions. -/
theorem torusComposable_left_iff (x u y v z w : CoendPt G) :
    TorusComposable (x, u) (y, v) ∧ TorusComposable (torusPt (x, u) (y, v)) (z, w) ↔
      (x.Composable (linkedPt u y).1 ∧ (linkedPt u y).2.Composable v) ∧
        (linkedPt u y).1.Composable (linkedPt (linkedPt u y).2 (linkedPt v z).1).1 ∧
        (linkedPt v z).2.Composable w := by
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    have h₃' : (x.mul (linkedPt u y).1).Composable
        (linkedPt ((linkedPt u y).2.mul v) z).1 := h₃
    have h₄' : (linkedPt ((linkedPt u y).2.mul v) z).2.Composable w := h₄
    rw [linkedPt_mul_left h₂ z] at h₃' h₄'
    exact ⟨⟨h₁, h₂⟩, (CoendPt.composable_mul_left h₁ _).1 h₃',
      (CoendPt.composable_mul_left ((composable_linkedPt_left _ v z).2 h₂) w).1 h₄'⟩
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    refine ⟨⟨h₁, h₂⟩, ?_, ?_⟩
    · change (x.mul (linkedPt u y).1).Composable (linkedPt ((linkedPt u y).2.mul v) z).1
      rw [linkedPt_mul_left h₂ z]
      exact (CoendPt.composable_mul_left h₁ _).2 h₃
    · change (linkedPt ((linkedPt u y).2.mul v) z).2.Composable w
      rw [linkedPt_mul_left h₂ z]
      exact (CoendPt.composable_mul_left ((composable_linkedPt_left _ v z).2 h₂) w).2 h₄

/-- The conditions of `torusComposable_left_iff` for the other bracketing. -/
theorem torusComposable_right_iff (x u y v z w : CoendPt G) :
    TorusComposable (y, v) (z, w) ∧ TorusComposable (x, u) (torusPt (y, v) (z, w)) ↔
      (x.Composable (linkedPt u y).1 ∧ (linkedPt u y).2.Composable v) ∧
        (linkedPt u y).1.Composable (linkedPt (linkedPt u y).2 (linkedPt v z).1).1 ∧
        (linkedPt v z).2.Composable w := by
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    have h₃' : x.Composable (linkedPt u (y.mul (linkedPt v z).1)).1 := h₃
    have h₄' : (linkedPt u (y.mul (linkedPt v z).1)).2.Composable ((linkedPt v z).2.mul w) := h₄
    rw [linkedPt_mul_right u h₁] at h₃' h₄'
    exact ⟨⟨h₃', (composable_linkedPt_left _ v z).1 h₄'⟩,
      (composable_linkedPt_right u y _).2 h₁, h₂⟩
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    have h₅ : y.Composable (linkedPt v z).1 := (composable_linkedPt_right u y _).1 h₃
    refine ⟨⟨h₅, h₄⟩, ?_, ?_⟩
    · change x.Composable (linkedPt u (y.mul (linkedPt v z).1)).1
      rw [linkedPt_mul_right u h₅]
      exact h₁
    · change (linkedPt u (y.mul (linkedPt v z).1)).2.Composable ((linkedPt v z).2.mul w)
      rw [linkedPt_mul_right u h₅]
      exact (composable_linkedPt_left _ v z).2 h₂

/-- The two ways of bracketing a product of three points of `F ⊗ F` for the punctured torus are
defined together. -/
theorem torusComposable_assoc (X Y Z : CoendPt G × CoendPt G) :
    TorusComposable X Y ∧ TorusComposable (torusPt X Y) Z ↔
      TorusComposable Y Z ∧ TorusComposable X (torusPt Y Z) :=
  (torusComposable_left_iff X.1 X.2 Y.1 Y.2 Z.1 Z.2).trans
    (torusComposable_right_iff X.1 X.2 Y.1 Y.2 Z.1 Z.2).symm

/-- The product of points of `F ⊗ F` for the punctured torus is associative. -/
theorem torusPt_assoc {X Y Z : CoendPt G × CoendPt G} (h : TorusComposable X Y)
    (h' : TorusComposable (torusPt X Y) Z) :
    torusPt (torusPt X Y) Z = torusPt X (torusPt Y Z) := by
  obtain ⟨x, u⟩ := X
  obtain ⟨y, v⟩ := Y
  obtain ⟨z, w⟩ := Z
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := (torusComposable_left_iff x u y v z w).1 ⟨h, h'⟩
  have h₅ : y.Composable (linkedPt v z).1 := (composable_linkedPt_right u y _).1 h₃
  change (((x.mul (linkedPt u y).1).mul (linkedPt ((linkedPt u y).2.mul v) z).1,
      (linkedPt ((linkedPt u y).2.mul v) z).2.mul w) : CoendPt G × CoendPt G) =
    (x.mul (linkedPt u (y.mul (linkedPt v z).1)).1,
      (linkedPt u (y.mul (linkedPt v z).1)).2.mul ((linkedPt v z).2.mul w))
  rw [linkedPt_mul_left h₂ z, linkedPt_mul_right u h₅, CoendPt.mul_mul h₁,
    CoendPt.mul_mul ((composable_linkedPt_left _ v z).2 h₂)]

/-- The product on `F ⊗ F`, for the coend `F` of crossed sets, in which the second factor of the
first pair passes the first factor of the second by `c`:
`(x ⊗ u) (y ⊗ v) = (m ⊗ m) (x ⊗ c (u ⊗ y) ⊗ v)`, with `m` the product of `F`. -/
def pairMul (c : coend G ⊗ coend G ⟶ coend G ⊗ coend G) :
    (coend G ⊗ coend G) ⊗ (coend G ⊗ coend G) ⟶ coend G ⊗ coend G :=
  (α_ _ _ _).hom ≫ (coend G ◁ ((α_ _ _ _).inv ≫ (c ▷ coend G) ≫ (α_ _ _ _).hom)) ≫
    (α_ _ _ _).inv ≫ (coendMul ⊗ₘ coendMul)

/-- The product `pairMul c` on points, when `c` is a map of pairs of points. -/
theorem rel_pairMul {c : coend G ⊗ coend G ⟶ coend G ⊗ coend G}
    {f : CoendPt G → CoendPt G → CoendPt G × CoendPt G}
    (hc : ∀ (p₁ p₂ : CoendPt G) (q : CoendPt G × CoendPt G),
      Hom.rel c ((p₁, p₂) : CoendPt G × CoendPt G) q ↔ q = f p₁ p₂)
    (X Y q : CoendPt G × CoendPt G) :
    Hom.rel (pairMul c) ((X, Y) : (CoendPt G × CoendPt G) × (CoendPt G × CoendPt G)) q ↔
      (X.1.Composable (f X.2 Y.1).1 ∧ (f X.2 Y.1).2.Composable Y.2) ∧
        q = (X.1.mul (f X.2 Y.1).1, (f X.2 Y.1).2.mul Y.2) := by
  obtain ⟨x, u⟩ := X
  obtain ⟨y, v⟩ := Y
  simp only [pairMul, rel_comp, rel_whiskerLeft, rel_whiskerRight, rel_associator_hom,
    rel_associator_inv, rel_tensorHom, exists_tensor, exists_eq_left']
  constructor
  · rintro ⟨_, a, b, _, ⟨rfl, a', b', _, ⟨hab, rfl⟩, h⟩, h₁, h₂⟩
    obtain ⟨rfl, rfl, rfl⟩ : a' = a ∧ b' = b ∧ v = _ := by
      simpa only [Prod.mk.injEq] using h
    have hf := (hc u y _).1 hab
    have e₁ : a' = (f u y).1 := congrArg _root_.Prod.fst hf
    have e₂ : b' = (f u y).2 := congrArg _root_.Prod.snd hf
    subst e₁ e₂
    obtain ⟨h₁, h₁'⟩ := (rel_coendMul _ _ _).1 h₁
    obtain ⟨h₂, h₂'⟩ := (rel_coendMul _ _ _).1 h₂
    exact ⟨⟨h₁, h₂⟩, _root_.Prod.ext h₁' h₂'⟩
  · rintro ⟨⟨h₁, h₂⟩, rfl⟩
    exact ⟨x, (f u y).1, (f u y).2, v, ⟨rfl, (f u y).1, (f u y).2, v, ⟨(hc u y _).2 rfl, rfl⟩, rfl⟩,
      (rel_coendMul _ _ _).2 ⟨h₁, rfl⟩, (rel_coendMul _ _ _).2 ⟨h₂, rfl⟩⟩

/-- The product `pairMul c` on points, when `c` is the linked crossing: the product of the
punctured torus. -/
theorem rel_pairMul_linked {c : coend G ⊗ coend G ⟶ coend G ⊗ coend G}
    (hc : ∀ (p₁ p₂ : CoendPt G) (q : CoendPt G × CoendPt G),
      Hom.rel c ((p₁, p₂) : CoendPt G × CoendPt G) q ↔ q = linkedPt p₁ p₂)
    (X Y q : CoendPt G × CoendPt G) :
    Hom.rel (pairMul c) ((X, Y) : (CoendPt G × CoendPt G) × (CoendPt G × CoendPt G)) q ↔
      TorusComposable X Y ∧ q = torusPt X Y :=
  rel_pairMul hc X Y q

/-- The product of the punctured torus on `F ⊗ F`, for the coend `F` of crossed sets, is
associative. -/
theorem pairMul_assoc {c : coend G ⊗ coend G ⟶ coend G ⊗ coend G}
    (hc : ∀ (p₁ p₂ : CoendPt G) (q : CoendPt G × CoendPt G),
      Hom.rel c ((p₁, p₂) : CoendPt G × CoendPt G) q ↔ q = linkedPt p₁ p₂) :
    pairMul c ▷ (coend G ⊗ coend G) ≫ pairMul c =
      (α_ _ _ _).hom ≫ (coend G ⊗ coend G) ◁ pairMul c ≫ pairMul c := by
  refine hom_ext fun p q => ?_
  obtain ⟨⟨X, Y⟩, Z⟩ := p
  simp only [rel_comp, rel_whiskerLeft, rel_whiskerRight, rel_associator_hom, exists_tensor,
    exists_eq_left', rel_pairMul_linked hc]
  constructor
  · rintro ⟨a, b, z, w, ⟨⟨h₁, hab⟩, rfl⟩, h₂, rfl⟩
    rw [hab] at h₂ ⊢
    obtain ⟨h₃, h₄⟩ := (torusComposable_assoc X Y _).1 ⟨h₁, h₂⟩
    exact ⟨X.1, X.2, (torusPt Y _).1, (torusPt Y _).2, ⟨rfl, h₃, rfl⟩, h₄, torusPt_assoc h₁ h₂⟩
  · rintro ⟨x, u, a, b, ⟨rfl, h₃, hab⟩, h₄, rfl⟩
    rw [hab] at h₄ ⊢
    obtain ⟨h₁, h₂⟩ := (torusComposable_assoc _ Y Z).2 ⟨h₃, h₄⟩
    exact ⟨(torusPt _ Y).1, (torusPt _ Y).2, Z.1, Z.2, ⟨⟨h₁, rfl⟩, rfl⟩, h₂,
      (torusPt_assoc h₁ h₂).symm⟩

end CategoryTheory.CrossedRel
