import Canon.Lemmas.CoendAlgebra.CrossedTorus

/-!
# The product of two nested handles on the coend of crossed sets

For the coend `F` of the braided category of crossed `G`-sets and relations, the product
`(x ⊗ u) (y ⊗ v) = x y' ⊗ u' v` on `F ⊗ F`, where `y' ⊗ u'` is the crossing of `u ⊗ y`, is
associative as soon as the crossing, a map of pairs of points, is compatible with the product of
points on both sides.  The nested crossing, the bijection `nestedPt`, is.

## Main results

* `CategoryTheory.CrossedRel.IsPointCrossing`: a map of pairs of points is compatible with the
  product of points on both sides.
* `CategoryTheory.CrossedRel.pairMul_assoc_of_isPointCrossing`: the product `pairMul c` of
  `F ⊗ F` is associative when `c` is such a map.
* `CategoryTheory.CrossedRel.isPointCrossing_nestedPt`: the nested crossing is such a map.
-/

open CategoryTheory MonoidalCategory BraidedCategory

namespace CategoryTheory.CrossedRel

variable {G : Type} [Group G]

/-- A map `f` of pairs of points of the coend of crossed sets is compatible with the product of
points on both sides: a product crosses a point factor by factor, the second factor first, a
point crosses a product factor by factor, the first factor first, and the points that result
are composable exactly when the factors are. -/
structure IsPointCrossing (f : CoendPt G → CoendPt G → CoendPt G × CoendPt G) : Prop where
  mul_left {p₁ p₂ : CoendPt G} (h : p₁.Composable p₂) (p₃ : CoendPt G) :
    f (p₁.mul p₂) p₃ = ((f p₁ (f p₂ p₃).1).1, (f p₁ (f p₂ p₃).1).2.mul (f p₂ p₃).2)
  composable_left (p₁ p₂ p₃ : CoendPt G) :
    (f p₁ (f p₂ p₃).1).2.Composable (f p₂ p₃).2 ↔ p₁.Composable p₂
  mul_right (p₁ : CoendPt G) {p₂ p₃ : CoendPt G} (h : p₂.Composable p₃) :
    f p₁ (p₂.mul p₃) = ((f p₁ p₂).1.mul (f (f p₁ p₂).2 p₃).1, (f (f p₁ p₂).2 p₃).2)
  composable_right (p₁ p₂ p₃ : CoendPt G) :
    (f p₁ p₂).1.Composable (f (f p₁ p₂).2 p₃).1 ↔ p₂.Composable p₃

/-- The linked crossing is compatible with the product of points on both sides. -/
theorem isPointCrossing_linkedPt : IsPointCrossing (linkedPt (G := G)) :=
  ⟨linkedPt_mul_left, composable_linkedPt_left, linkedPt_mul_right, composable_linkedPt_right⟩

/-- The nested crossing is compatible with the product of points on both sides. -/
theorem isPointCrossing_nestedPt : IsPointCrossing (nestedPt (G := G)) where
  mul_left {p₁ p₂} h p₃ := by
    obtain ⟨s₁, c₁⟩ := p₁
    obtain ⟨s₂, c₂⟩ := p₂
    obtain ⟨s₃, c₃⟩ := p₃
    obtain rfl : c₂ = c₁ * (s₁⁻¹ * c₁ * s₁ * c₁⁻¹) := h
    refine _root_.Prod.ext (CoendPt.ext ?_ ?_) (CoendPt.ext ?_ ?_) <;>
      simp only [nestedPt, CoendPt.mul, CoendPt.twist, CoendPt.target, mul_assoc, mul_inv_rev,
        inv_inv, inv_mul_cancel_left, mul_inv_cancel_left, inv_mul_cancel, mul_one]
  composable_left p₁ p₂ p₃ := by
    rw [CoendPt.composable_iff, CoendPt.composable_iff]
    have key : (nestedPt p₂ p₃).2.move⁻¹ * ((nestedPt p₁ (nestedPt p₂ p₃).1).2.move *
        (nestedPt p₁ (nestedPt p₂ p₃).1).2.twist) =
        p₃.target⁻¹ * (p₂.move⁻¹ * (p₁.move * p₁.twist)) * (p₃.target⁻¹)⁻¹ := by
      simp only [nestedPt, CoendPt.twist, CoendPt.target, mul_assoc, mul_inv_rev, inv_inv,
        inv_mul_cancel_left, mul_inv_cancel_left]
    rw [key, conj_eq_one_iff]
  mul_right p₁ {p₂ p₃} h := by
    obtain ⟨s₁, c₁⟩ := p₁
    obtain ⟨s₂, c₂⟩ := p₂
    obtain ⟨s₃, c₃⟩ := p₃
    obtain rfl : c₃ = c₂ * (s₂⁻¹ * c₂ * s₂ * c₂⁻¹) := h
    refine _root_.Prod.ext (CoendPt.ext ?_ ?_) (CoendPt.ext ?_ ?_) <;>
      simp only [nestedPt, CoendPt.mul, CoendPt.twist, CoendPt.target, mul_assoc, mul_inv_rev,
        inv_inv, inv_mul_cancel_left, mul_inv_cancel_left]
  composable_right p₁ p₂ p₃ := by
    rw [CoendPt.composable_iff, CoendPt.composable_iff]
    have key : (nestedPt (nestedPt p₁ p₂).2 p₃).1.move⁻¹ * ((nestedPt p₁ p₂).1.move *
        (nestedPt p₁ p₂).1.twist) =
        (p₂.target⁻¹ * p₁.twist * p₂.target) * (p₃.move⁻¹ * (p₂.move * p₂.twist)) *
          (p₂.target⁻¹ * p₁.twist * p₂.target)⁻¹ := by
      simp only [nestedPt, CoendPt.twist, CoendPt.target, mul_assoc, mul_inv_rev, inv_inv,
        inv_mul_cancel_left, mul_inv_cancel_left]
    rw [key, conj_eq_one_iff]

section

variable {f : CoendPt G → CoendPt G → CoendPt G × CoendPt G}

/-- The points `X = (x, u)` and `Y = (y, v)` of `F ⊗ F` have a product for the crossing `f`:
with `(y', u')` the crossing of `(u, y)`, the products `x y'` and `u' v` are defined. -/
def PairComposable (f : CoendPt G → CoendPt G → CoendPt G × CoendPt G)
    (X Y : CoendPt G × CoendPt G) : Prop :=
  X.1.Composable (f X.2 Y.1).1 ∧ (f X.2 Y.1).2.Composable Y.2

/-- The product of the points `X = (x, u)` and `Y = (y, v)` of `F ⊗ F` for the crossing `f`:
`(x y', u' v)`, with `(y', u')` the crossing of `(u, y)`. -/
def pairPt (f : CoendPt G → CoendPt G → CoendPt G × CoendPt G)
    (X Y : CoendPt G × CoendPt G) : CoendPt G × CoendPt G :=
  (X.1.mul (f X.2 Y.1).1, (f X.2 Y.1).2.mul Y.2)

/-- The two ways of bracketing a product of three points of `F ⊗ F` are defined under
the same four conditions. -/
theorem pairComposable_left_iff (hf : IsPointCrossing f) (x u y v z w : CoendPt G) :
    PairComposable f (x, u) (y, v) ∧ PairComposable f (pairPt f (x, u) (y, v)) (z, w) ↔
      (x.Composable (f u y).1 ∧ (f u y).2.Composable v) ∧
        (f u y).1.Composable (f (f u y).2 (f v z).1).1 ∧ (f v z).2.Composable w := by
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    have h₃' : (x.mul (f u y).1).Composable (f ((f u y).2.mul v) z).1 := h₃
    have h₄' : (f ((f u y).2.mul v) z).2.Composable w := h₄
    rw [hf.mul_left h₂ z] at h₃' h₄'
    exact ⟨⟨h₁, h₂⟩, (CoendPt.composable_mul_left h₁ _).1 h₃',
      (CoendPt.composable_mul_left ((hf.composable_left _ v z).2 h₂) w).1 h₄'⟩
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    refine ⟨⟨h₁, h₂⟩, ?_, ?_⟩
    · change (x.mul (f u y).1).Composable (f ((f u y).2.mul v) z).1
      rw [hf.mul_left h₂ z]
      exact (CoendPt.composable_mul_left h₁ _).2 h₃
    · change (f ((f u y).2.mul v) z).2.Composable w
      rw [hf.mul_left h₂ z]
      exact (CoendPt.composable_mul_left ((hf.composable_left _ v z).2 h₂) w).2 h₄

/-- The conditions of `pairComposable_left_iff` for the other bracketing. -/
theorem pairComposable_right_iff (hf : IsPointCrossing f) (x u y v z w : CoendPt G) :
    PairComposable f (y, v) (z, w) ∧ PairComposable f (x, u) (pairPt f (y, v) (z, w)) ↔
      (x.Composable (f u y).1 ∧ (f u y).2.Composable v) ∧
        (f u y).1.Composable (f (f u y).2 (f v z).1).1 ∧ (f v z).2.Composable w := by
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    have h₃' : x.Composable (f u (y.mul (f v z).1)).1 := h₃
    have h₄' : (f u (y.mul (f v z).1)).2.Composable ((f v z).2.mul w) := h₄
    rw [hf.mul_right u h₁] at h₃' h₄'
    exact ⟨⟨h₃', (hf.composable_left _ v z).1 h₄'⟩, (hf.composable_right u y _).2 h₁, h₂⟩
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    have h₅ : y.Composable (f v z).1 := (hf.composable_right u y _).1 h₃
    refine ⟨⟨h₅, h₄⟩, ?_, ?_⟩
    · change x.Composable (f u (y.mul (f v z).1)).1
      rw [hf.mul_right u h₅]
      exact h₁
    · change (f u (y.mul (f v z).1)).2.Composable ((f v z).2.mul w)
      rw [hf.mul_right u h₅]
      exact (hf.composable_left _ v z).2 h₂

/-- The two ways of bracketing a product of three points of `F ⊗ F` are defined together. -/
theorem pairComposable_assoc (hf : IsPointCrossing f) (X Y Z : CoendPt G × CoendPt G) :
    PairComposable f X Y ∧ PairComposable f (pairPt f X Y) Z ↔
      PairComposable f Y Z ∧ PairComposable f X (pairPt f Y Z) :=
  (pairComposable_left_iff hf X.1 X.2 Y.1 Y.2 Z.1 Z.2).trans
    (pairComposable_right_iff hf X.1 X.2 Y.1 Y.2 Z.1 Z.2).symm

/-- The product of points of `F ⊗ F` for a crossing that is compatible with the product of
points is associative. -/
theorem pairPt_assoc (hf : IsPointCrossing f) {X Y Z : CoendPt G × CoendPt G}
    (h : PairComposable f X Y) (h' : PairComposable f (pairPt f X Y) Z) :
    pairPt f (pairPt f X Y) Z = pairPt f X (pairPt f Y Z) := by
  obtain ⟨x, u⟩ := X
  obtain ⟨y, v⟩ := Y
  obtain ⟨z, w⟩ := Z
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := (pairComposable_left_iff hf x u y v z w).1 ⟨h, h'⟩
  have h₅ : y.Composable (f v z).1 := (hf.composable_right u y _).1 h₃
  change (((x.mul (f u y).1).mul (f ((f u y).2.mul v) z).1,
      (f ((f u y).2.mul v) z).2.mul w) : CoendPt G × CoendPt G) =
    (x.mul (f u (y.mul (f v z).1)).1, (f u (y.mul (f v z).1)).2.mul ((f v z).2.mul w))
  rw [hf.mul_left h₂ z, hf.mul_right u h₅, CoendPt.mul_mul h₁,
    CoendPt.mul_mul ((hf.composable_left _ v z).2 h₂)]

/-- The product `pairMul c` on `F ⊗ F`, for the coend `F` of crossed sets, is associative when
`c` is a map of pairs of points that is compatible with the product of points on both sides. -/
theorem pairMul_assoc_of_isPointCrossing (hf : IsPointCrossing f)
    {c : coend G ⊗ coend G ⟶ coend G ⊗ coend G}
    (hc : ∀ (p₁ p₂ : CoendPt G) (q : CoendPt G × CoendPt G),
      Hom.rel c ((p₁, p₂) : CoendPt G × CoendPt G) q ↔ q = f p₁ p₂) :
    pairMul c ▷ (coend G ⊗ coend G) ≫ pairMul c =
      (α_ _ _ _).hom ≫ (coend G ⊗ coend G) ◁ pairMul c ≫ pairMul c := by
  have hr : ∀ X Y q : CoendPt G × CoendPt G,
      Hom.rel (pairMul c) ((X, Y) : (CoendPt G × CoendPt G) × (CoendPt G × CoendPt G)) q ↔
        PairComposable f X Y ∧ q = pairPt f X Y := rel_pairMul hc
  refine hom_ext fun p q => ?_
  obtain ⟨⟨X, Y⟩, Z⟩ := p
  simp only [rel_comp, rel_whiskerLeft, rel_whiskerRight, rel_associator_hom, exists_tensor,
    exists_eq_left', hr]
  constructor
  · rintro ⟨a, b, z, w, ⟨⟨h₁, hab⟩, rfl⟩, h₂, rfl⟩
    rw [hab] at h₂ ⊢
    obtain ⟨h₃, h₄⟩ := (pairComposable_assoc hf X Y _).1 ⟨h₁, h₂⟩
    exact ⟨X.1, X.2, (pairPt f Y _).1, (pairPt f Y _).2, ⟨rfl, h₃, rfl⟩, h₄,
      pairPt_assoc hf h₁ h₂⟩
  · rintro ⟨x, u, a, b, ⟨rfl, h₃, hab⟩, h₄, rfl⟩
    rw [hab] at h₄ ⊢
    obtain ⟨h₁, h₂⟩ := (pairComposable_assoc hf _ Y Z).2 ⟨h₃, h₄⟩
    exact ⟨(pairPt f _ Y).1, (pairPt f _ Y).2, Z.1, Z.2, ⟨⟨h₁, rfl⟩, rfl⟩, h₂,
      (pairPt_assoc hf h₁ h₂).symm⟩

end

end CategoryTheory.CrossedRel
