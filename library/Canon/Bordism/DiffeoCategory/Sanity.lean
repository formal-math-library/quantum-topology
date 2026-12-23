/-
Tests for the category of closed oriented manifolds and orientation-preserving diffeomorphisms.
-/
import Canon.Bordism.DiffeoCategory
import Canon.Bordism.Circle
import Canon.Bordism.Monoidal
import Canon.Bordism.Reverse
import Canon.Bordism.Witnesses.Interval
import Canon.Lemmas.Surface.TorusOrientation
import Canon.Manifold.OrientedDiffeomorphic
import Mathlib.CategoryTheory.Iso

/-!
# Tests for `BordismB.ClosedOrientedManifold.manCategory`

In this file the type `ClosedOrientedManifold n` carries the category `Man_n` as a local
instance, so that `M ⟶ N`, `𝟙 M` and `f ≫ g` are read in `Man_n`.

* The examples of the source: the exchange of the two copies in `S⁰ ⊔ S⁰`, a morphism of
  `Man_0` which is an involution and is not the identity, and the identity of the circle in
  `Man_1`, which is the rotation by `1`.
* Composition is composition of maps: the rotations of the circle compose as the elements of the
  circle multiply, and different rotations are different morphisms.
* What is not a morphism: the inversion `z ↦ z⁻¹` of the circle, which reverses orientation (it
  is a morphism from the circle to the circle with the opposite orientation); the squaring map
  of the circle, which preserves orientation and is not injective; any map from the positive
  point to the negative point; the map which exchanges the two points of `S⁰`.
* Every morphism is invertible, and two objects are joined by a morphism exactly when they are
  diffeomorphic as oriented manifolds (`Manifold.Orientation.Diffeomorphic`).
-/

noncomputable section

namespace BordismB.ClosedOrientedManifold.ManCategorySanity

open CategoryTheory

open scoped Manifold ContDiff

attribute [local instance 1100] manCategory

variable {n : ℕ} {M N : ClosedOrientedManifold n}

/-! ### Morphisms are invertible, and they are the oriented diffeomorphisms -/

/-- Composition in `Man_n` is composition of maps, in the order of the arrows: for two
morphisms `f` and `g` from `M` to itself, `f ≫ g` is the map `x ↦ g (f x)`. -/
theorem comp_apply (f g : M ⟶ M) (x : M.carrier) :
    (f ≫ g).toFun x = g.toFun (f.toFun x) :=
  rfl

/-- Every morphism of `Man_n` is an isomorphism: the inverse of a diffeomorphism which preserves
orientation preserves orientation. -/
theorem isIso_hom (f : M ⟶ N) : IsIso f :=
  ⟨⟨⟨f.1.symm, f.2.diffeomorph_symm⟩,
    OrientedDiffeo.ext fun x => f.1.symm_apply_apply x,
    OrientedDiffeo.ext fun y => f.1.apply_symm_apply y⟩⟩

/-- There is a morphism from `M` to `N` in `Man_n` exactly when `M` and `N` are diffeomorphic as
oriented manifolds. -/
theorem nonempty_hom_iff :
    Nonempty (M ⟶ N) ↔ M.orientation.Diffeomorphic N.orientation :=
  ⟨fun ⟨f⟩ => ⟨f.1, f.2⟩, fun ⟨f, hf⟩ => ⟨⟨f, hf⟩⟩⟩

/-- Two objects of `Man_n` are isomorphic exactly when they are diffeomorphic as oriented
manifolds. -/
theorem nonempty_iso_iff :
    Nonempty (M ≅ N) ↔ M.orientation.Diffeomorphic N.orientation := by
  refine ⟨fun ⟨e⟩ => nonempty_hom_iff.1 ⟨e.hom⟩, fun h => ?_⟩
  obtain ⟨f⟩ := nonempty_hom_iff.2 h
  have := isIso_hom f
  exact ⟨asIso f⟩

/-! ### The circle: rotations, the inversion and the squaring map -/

/-- The rotation `z ↦ a z` of the circle, a diffeomorphism. -/
def rotDiffeo (a : Circle) : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle where
  toEquiv := Equiv.mulLeft a
  contMDiff_toFun := contMDiff_mul_left
  contMDiff_invFun := contMDiff_mul_left

/-- The inversion `z ↦ z⁻¹` of the circle, a diffeomorphism. -/
def invDiffeo : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle where
  toEquiv := Equiv.inv Circle
  contMDiff_toFun := contMDiff_id.inv
  contMDiff_invFun := contMDiff_id.inv

/-- The rotation `z ↦ a z` of the circle, a morphism of `Man_1`. -/
def rot (a : Circle) : circle ⟶ circle :=
  ⟨rotDiffeo a, Surface.preserves_circleOrientation_mul_left a⟩

/-- The identity of the circle in `Man_1` is the identity map: it is the rotation by `1`. -/
theorem rot_one : rot 1 = 𝟙 circle :=
  OrientedDiffeo.ext fun z => one_mul (M := Circle) z

/-- Composition in `Man_1` is composition of maps: the rotation by `a` followed by the rotation
by `b` is the rotation by `b a`. -/
theorem rot_comp_rot (a b : Circle) : rot a ≫ rot b = rot (b * a) :=
  OrientedDiffeo.ext fun z => (mul_assoc (G := Circle) b a z).symm

/-- Different rotations are different morphisms of `Man_1`: the morphisms are the maps, not
their isotopy classes. -/
theorem rot_injective : Function.Injective rot := by
  intro a b h
  have h1 : (rot a).toFun (1 : Circle) = (rot b).toFun (1 : Circle) := by rw [h]
  exact (mul_one a).symm.trans (h1.trans (mul_one b))

/-- The inversion `z ↦ z⁻¹` of the circle is not a morphism of `Man_1` from the circle to
itself: it reverses orientation. -/
theorem not_exists_hom_inv :
    ¬ ∃ f : circle ⟶ circle, ∀ z : Circle, f.toFun z = z⁻¹ := by
  rintro ⟨f, hf⟩
  have h1 : Surface.circleOrientation.Preserves Surface.circleOrientation
      fun z : Circle => z⁻¹ := by
    have h2 : (f.1 : Circle → Circle) = fun z : Circle => z⁻¹ := funext hf
    rw [← h2]
    exact f.2
  exact (h1 1).not_neg (Surface.reverses_circleOrientation_inv 1)

/-- The inversion `z ↦ z⁻¹` is a morphism of `Man_1` from the circle to the circle with the
opposite orientation. -/
theorem exists_hom_reverse_inv :
    ∃ f : circle ⟶ circle.reverse, ∀ z : Circle, f.toFun z = z⁻¹ :=
  ⟨⟨invDiffeo, Surface.reverses_circleOrientation_inv⟩, fun _ => rfl⟩

/-- The squaring map `z ↦ z²` of the circle is not a morphism of `Man_1`, although it is smooth
and preserves orientation: a morphism is injective. -/
theorem not_exists_hom_sq :
    ¬ ∃ f : circle ⟶ circle, ∀ z : Circle, f.toFun z = z * z := by
  rintro ⟨f, hf⟩
  have h0 : Circle.exp Real.pi * Circle.exp Real.pi = 1 := by
    rw [← Circle.exp_add, ← two_mul, Circle.exp_two_pi]
  have h1 : f.toFun (1 : Circle) = f.toFun (Circle.exp Real.pi) := by
    rw [hf, hf, h0, one_mul]
  have h2 : (1 : Circle) = Circle.exp Real.pi := f.1.injective h1
  have h3 : ((1 : Circle) : ℂ) = (Circle.exp Real.pi : ℂ) := congrArg _ h2
  rw [Circle.coe_exp] at h3
  norm_num at h3

/-! ### Dimension zero: signed points and the sphere `S⁰` -/

/-- There is no morphism of `Man_0` from the positive point to the negative point. -/
theorem isEmpty_hom_point_negPoint : IsEmpty (point ⟶ negPoint) := by
  refine ⟨fun f => ?_⟩
  have h := pointSign_eq_of_preservesAt (f.2 (0 : EuclideanSpace ℝ (Fin 0)))
  have h1 : pointSign point (0 : EuclideanSpace ℝ (Fin 0)) = 1 := pointSign_point _
  have h2 : pointSign negPoint (f.1 (0 : EuclideanSpace ℝ (Fin 0))) = -1 :=
    pointSign_negPoint _
  rw [h1, h2] at h
  norm_num at h

/-- The antipodal map `x ↦ -x` of the sphere `S⁰`, which exchanges its two points, is not a
morphism of `Man_0`: the two points have opposite signs. -/
theorem not_exists_hom_unitSphere_zero_neg :
    ¬ ∃ f : unitSphere 0 ⟶ unitSphere 0,
      ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1,
        (f.toFun x).1 = -x.1 := by
  rintro ⟨f, hf⟩
  let p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  have h : pointSign (unitSphere 0) (f.toFun p) = pointSign (unitSphere 0) p :=
    pointSign_eq_of_preservesAt (f.2 p)
  have h1 := pointSign_unitSphere_zero p
  have h2 := pointSign_unitSphere_zero (f.toFun p)
  rw [h1, h2, hf p] at h
  simp [p] at h

/-! ### The exchange of the two summands of a disjoint union -/

/-- The exchange of the two summands of a disjoint union, a morphism `M ⊔ N ⟶ N ⊔ M` of
`Man_n`. -/
def swap (M N : ClosedOrientedManifold n) : M.sum N ⟶ N.sum M :=
  ⟨sumComm M N, preserves_sumComm M N⟩

/-- The exchange of the summands, done twice, is the identity. -/
theorem swap_comp_swap (M N : ClosedOrientedManifold n) : swap M N ≫ swap N M = 𝟙 (M.sum N) :=
  OrientedDiffeo.ext fun x => by
    rcases x with x | x <;> rfl

/-- The exchange of the two copies of a nonempty manifold `M` in `M ⊔ M` is not the identity
of `M ⊔ M`. -/
theorem swap_ne_id (M : ClosedOrientedManifold n) [Nonempty M.carrier] :
    swap M M ≠ 𝟙 (M.sum M) := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty M.carrier›
  have h1 : (swap M M).toFun (Sum.inl x) = (𝟙 (M.sum M) : M.sum M ⟶ M.sum M).toFun
      (Sum.inl x) := by rw [h]
  exact Sum.inr_ne_inl h1

/-- The example of the source in `Man_0`: the exchange of the two copies of `S⁰` in `S⁰ ⊔ S⁰`
is a morphism which is not the identity. -/
theorem swap_unitSphere_zero_ne_id :
    swap (unitSphere 0) (unitSphere 0) ≠ 𝟙 ((unitSphere 0).sum (unitSphere 0)) :=
  haveI := nonempty_unitSphere 0
  swap_ne_id (unitSphere 0)

end BordismB.ClosedOrientedManifold.ManCategorySanity

end
