/-
Tests for the orientation-preserving diffeomorphisms of closed oriented manifolds.
-/
import Canon.Geometry.Manifold.Bordism.OrientedDiffeomorph
import Canon.Geometry.Manifold.Bordism.SmoothCob.Construction.Sum
import Canon.Lemmas.Bordism.OpenClosedEquivalence
import Canon.Models.CircleSwap
import Canon.Models.ProductInterval

/-!
# Tests for `ClosedOrientedManifold.OrientedDiffeomorph`

* The identity is the identity map and the composite is the composite of the maps, in the order
  of the arrows; a morphism is determined by its map; every morphism has an inverse.
* The examples of the source: the exchange of the two copies in `S⁰ ⊔ S⁰`, an involution which
  is not the identity, and the identity of the circle.  Further ones: the rotation by `π` which
  exchanges the two circles of `Σ₂`, and the exchange of the two summands of any disjoint union.
* What is not a morphism: the mirror of `Σ₂`, a diffeomorphism which reverses orientation; the
  identity map from a nonempty manifold to the same manifold with the opposite orientation; any
  map from the positive point to the negative point; the exchange of the two points of `S⁰`.
* The order of composition is seen on `Σ₂ ⊔ Σ₂`: rotating the first copy and exchanging the two
  copies do not commute.
* The structure is the same as `SmoothCob.OrientedDiffeo`, which records in addition that the
  inverse preserves orientation.
-/

noncomputable section

namespace ClosedOrientedManifold.OrientedDiffeomorph.Tests

open Module PlaneCircles CircleSwap ProductIntervalModel
open scoped Manifold ContDiff

universe u

variable {n : ℕ} {M N P Q : ClosedOrientedManifold.{u} n}

/-! ### Identity and composition -/

/-- The identity of `M` is the identity map of `M`. -/
theorem refl_apply (M : ClosedOrientedManifold.{u} n) (x : M) :
    (refl M).toDiffeomorph x = x :=
  rfl

/-- The composite of two morphisms is the composite of the maps: first `f`, then `g`. -/
theorem trans_apply (f : OrientedDiffeomorph M N) (g : OrientedDiffeomorph N P) (x : M) :
    (f.trans g).toDiffeomorph x = g.toDiffeomorph (f.toDiffeomorph x) :=
  rfl

/-- The same for two morphisms from `M` to itself. -/
theorem trans_apply_self (f g : OrientedDiffeomorph M M) (x : M) :
    (f.trans g).toDiffeomorph x = g.toDiffeomorph (f.toDiffeomorph x) :=
  rfl

/-- A morphism is determined by its map: two morphisms with the same values are equal. -/
theorem eq_of_apply_eq {f g : OrientedDiffeomorph M N}
    (h : ∀ x, f.toDiffeomorph x = g.toDiffeomorph x) : f = g :=
  OrientedDiffeomorph.ext (Diffeomorph.ext h)

/-- The identity is neutral on the left. -/
theorem refl_trans (f : OrientedDiffeomorph M N) : (refl M).trans f = f :=
  eq_of_apply_eq fun _ => rfl

/-- The identity is neutral on the right. -/
theorem trans_refl (f : OrientedDiffeomorph M N) : f.trans (refl N) = f :=
  eq_of_apply_eq fun _ => rfl

/-- Composition is associative. -/
theorem trans_assoc (f : OrientedDiffeomorph M N) (g : OrientedDiffeomorph N P)
    (h : OrientedDiffeomorph P Q) : (f.trans g).trans h = f.trans (g.trans h) :=
  eq_of_apply_eq fun _ => rfl

/-- Every morphism is invertible: the inverse map is a morphism, and it is inverse to `f` on
both sides. -/
theorem exists_inverse (f : OrientedDiffeomorph M N) :
    ∃ g : OrientedDiffeomorph N M, (∀ y, g.toDiffeomorph y = f.toDiffeomorph.symm y) ∧
      f.trans g = refl M ∧ g.trans f = refl N :=
  ⟨⟨f.toDiffeomorph.symm, f.isPreservedBy.symm_diffeomorph⟩, fun _ => rfl,
    eq_of_apply_eq fun x => f.toDiffeomorph.symm_apply_apply x,
    eq_of_apply_eq fun y => f.toDiffeomorph.apply_symm_apply y⟩

/-! ### The circle and the two circles -/

/-- The example of the source in `Man_1`: the identity of the circle is the identity map. -/
theorem refl_circle_apply (z : Circles 1) : (refl (sigmaCircles 1)).toDiffeomorph z = z :=
  rfl

/-- The rotation by `π` which exchanges the two circles of `Σ₂`, a morphism of `Man_1`. -/
def rotation : OrientedDiffeomorph (sigmaCircles 2) (sigmaCircles 2) :=
  ⟨swapDiffeo, isPreservedBy_swap⟩

/-- The rotation, done twice, is the identity. -/
theorem rotation_trans_rotation : rotation.trans rotation = refl (sigmaCircles 2) :=
  eq_of_apply_eq swapFun_swapFun

/-- The rotation is not the identity: it moves the point `(2, 0)`. -/
theorem rotation_ne_refl : rotation ≠ refl (sigmaCircles 2) := fun h =>
  swapFun_ne pt2 (congrArg (fun f => f.toDiffeomorph pt2) h)

/-- The mirror of `Σ₂` in the line `x = 9/2` is a diffeomorphism and not a morphism of `Man_1`:
it reverses orientation. -/
theorem not_exists_toDiffeomorph_eq_mirror :
    ¬ ∃ f : OrientedDiffeomorph (sigmaCircles 2) (sigmaCircles 2),
      f.toDiffeomorph = mirrorDiffeo := by
  rintro ⟨f, hf⟩
  exact not_isPreservedBy_mirror (hf ▸ f.isPreservedBy)

/-! ### The opposite orientation -/

/-- The manifold `M` with the opposite orientation. -/
def reverse (M : ClosedOrientedManifold.{u} n) : ClosedOrientedManifold.{u} n where
  carrier := M
  orientation := M.orientation.neg

/-- The identity map of a nonempty manifold is not a morphism from `M` to `M` with the opposite
orientation. -/
theorem not_exists_apply_eq_reverse (M : ClosedOrientedManifold.{u} n) [Nonempty M] :
    ¬ ∃ f : OrientedDiffeomorph M (reverse M), ∀ x : M, f.toDiffeomorph x = x := by
  rintro ⟨f, hf⟩
  obtain ⟨x₀⟩ := ‹Nonempty M›
  let b : Basis (Fin n) ℝ (TangentSpace (𝓡 n) x₀) := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hfun : (f.toDiffeomorph : M → M) = id := funext hf
  have hd : mfderiv (𝓡 n) (𝓡 n) (f.toDiffeomorph : M → M) x₀ =
      ContinuousLinearMap.id ℝ (TangentSpace (𝓡 n) x₀) := by
    rw [hfun]
    exact mfderiv_id
  have h2 : ∀ y : M, y = x₀ →
      (reverse M).orientation.toFun y = -M.orientation.toFun x₀ := by
    rintro _ rfl
    rfl
  have key := f.isPreservedBy x₀ b b fun i => by
    rw [hd]
    rfl
  rw [h2 _ (hf x₀)] at key
  exact iff_not_self (key.trans (SmoothCob.orientation_eq_neg_iff b _))

/-- There is no morphism of `Man_0` from the positive point to the negative point. -/
theorem isEmpty_pointPlus_reverse :
    IsEmpty (OrientedDiffeomorph pointPlus (reverse pointPlus)) := by
  refine ⟨fun f => ?_⟩
  have hs : Subsingleton pointPlus :=
    (Module.finrank_zero_iff.mp finrank_euclideanSpace_fin :
      Subsingleton (EuclideanSpace ℝ (Fin 0)))
  have hn : Nonempty pointPlus := ⟨(0 : EuclideanSpace ℝ (Fin 0))⟩
  exact not_exists_apply_eq_reverse pointPlus ⟨f, fun x => hs.elim (f.toDiffeomorph x) x⟩

/-! ### Disjoint unions and the sphere `S⁰` -/

/-- The exchange of the two summands of a disjoint union, a morphism `M ⊔ N ⟶ N ⊔ M` of
`Man_n`. -/
def swap (M N : ClosedOrientedManifold.{u} n) :
    OrientedDiffeomorph (SmoothCob.SumObject.sum M N) (SmoothCob.SumObject.sum N M) :=
  ⟨Diffeomorph.sumComm (𝓡 n) M ∞ N,
    SmoothCob.SumOrientation.isPreservedBy_swap M.orientation N.orientation⟩

/-- The exchange of the summands, done twice, is the identity. -/
theorem swap_trans_swap (M N : ClosedOrientedManifold.{u} n) :
    (swap M N).trans (swap N M) = refl (SmoothCob.SumObject.sum M N) :=
  eq_of_apply_eq fun x => by
    rcases x with x | x <;> rfl

/-- The exchange of the two copies of a nonempty manifold `M` in `M ⊔ M` is not the identity of
`M ⊔ M`. -/
theorem swap_ne_refl (M : ClosedOrientedManifold.{u} n) [Nonempty M] :
    swap M M ≠ refl (SmoothCob.SumObject.sum M M) := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty M›
  have h1 : (swap M M).toDiffeomorph (Sum.inl x) =
      (refl (SmoothCob.SumObject.sum M M)).toDiffeomorph (Sum.inl x) := by rw [h]
  exact Sum.inr_ne_inl h1

/-- The sphere `S⁰` as an object of `Man_0`: the positive point and the negative point. -/
def sphereZero : ClosedOrientedManifold.{0} 0 :=
  SmoothCob.SumObject.sum pointPlus (reverse pointPlus)

/-- The example of the source in `Man_0`: the exchange of the two copies of `S⁰` in `S⁰ ⊔ S⁰` is
a morphism which is not the identity. -/
theorem swap_sphereZero_ne_refl :
    swap sphereZero sphereZero ≠ refl (SmoothCob.SumObject.sum sphereZero sphereZero) :=
  have : Nonempty sphereZero := ⟨Sum.inl (0 : EuclideanSpace ℝ (Fin 0))⟩
  swap_ne_refl sphereZero

/-- No morphism from `S⁰` to itself sends the positive point to the negative point; in
particular the map which exchanges the two points of `S⁰` is not a morphism of `Man_0`. -/
theorem not_exists_apply_inl_eq_inr_sphereZero :
    ¬ ∃ f : OrientedDiffeomorph sphereZero sphereZero,
      ∃ (x : pointPlus) (y : reverse pointPlus), f.toDiffeomorph (Sum.inl x) = Sum.inr y := by
  rintro ⟨f, x, y, hxy⟩
  have hs : Subsingleton (EuclideanSpace ℝ (Fin 0)) :=
    Module.finrank_zero_iff.mp finrank_euclideanSpace_fin
  obtain rfl : x = y := hs.elim x y
  let p : sphereZero := Sum.inl x
  let b : Basis (Fin 0) ℝ (TangentSpace (𝓡 0) p) := Basis.empty (EuclideanSpace ℝ (Fin 0))
  have h2 : ∀ z : sphereZero, z = Sum.inr x →
      sphereZero.orientation.toFun z = -pointPlus.orientation.toFun x := by
    rintro _ rfl
    rfl
  have key := f.isPreservedBy p b b fun i => i.elim0
  rw [h2 _ hxy] at key
  exact iff_not_self (key.trans (SmoothCob.orientation_eq_neg_iff b _))

/-! ### The order of composition -/

/-- The rotation by `π` of the first copy of `Σ₂` in `Σ₂ ⊔ Σ₂`, the second copy being fixed: a
morphism of `Man_1`. -/
def rotateLeft :
    OrientedDiffeomorph (SmoothCob.SumObject.sum (sigmaCircles 2) (sigmaCircles 2))
      (SmoothCob.SumObject.sum (sigmaCircles 2) (sigmaCircles 2)) :=
  ⟨Diffeomorph.sumCongr swapDiffeo (Diffeomorph.refl (𝓡 1) (sigmaCircles 2) ∞),
    SmoothCob.SumOrientation.isPreservedBy_sumMap swapDiffeo.contMDiff
      (Diffeomorph.refl (𝓡 1) (sigmaCircles 2) ∞).contMDiff isPreservedBy_swap
      (TangentOrientation.isPreservedBy_diffeomorph_refl _)⟩

/-- First the rotation of the first copy, then the exchange of the two copies: a point `q` of
the first copy goes to the rotated point in the second copy. -/
theorem rotateLeft_trans_swap_apply_inl (q : Circles 2) :
    (rotateLeft.trans (swap (sigmaCircles 2) (sigmaCircles 2))).toDiffeomorph (Sum.inl q) =
      Sum.inr (swapFun q) :=
  rfl

/-- First the exchange of the two copies, then the rotation of the first copy: a point `q` of
the first copy goes to the same point of the second copy. -/
theorem swap_trans_rotateLeft_apply_inl (q : Circles 2) :
    ((swap (sigmaCircles 2) (sigmaCircles 2)).trans rotateLeft).toDiffeomorph (Sum.inl q) =
      Sum.inr q :=
  rfl

/-- The two composites are different morphisms: composition is not commutative, and its order
matters. -/
theorem rotateLeft_trans_swap_ne :
    rotateLeft.trans (swap (sigmaCircles 2) (sigmaCircles 2)) ≠
      (swap (sigmaCircles 2) (sigmaCircles 2)).trans rotateLeft := fun h =>
  swapFun_ne pt2 (Sum.inr_injective
    (congrArg (fun f => f.toDiffeomorph (Sum.inl pt2)) h))

/-! ### The same notion as `SmoothCob.OrientedDiffeo` -/

/-- The orientation-preserving diffeomorphisms of this file are those of
`SmoothCob.OrientedDiffeo`, which records in addition that the inverse preserves orientation:
the two structures have the same elements, with the same maps. -/
def equivSmoothCob (M N : ClosedOrientedManifold.{u} n) :
    OrientedDiffeomorph M N ≃ SmoothCob.OrientedDiffeo M N where
  toFun f := ⟨f.toDiffeomorph, f.isPreservedBy, f.isPreservedBy.symm_diffeomorph⟩
  invFun g := ⟨g.toDiffeo, g.isPreservedBy⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The correspondence keeps the map. -/
theorem equivSmoothCob_toDiffeo (f : OrientedDiffeomorph M N) :
    (equivSmoothCob M N f).toDiffeo = f.toDiffeomorph :=
  rfl

/-- The correspondence carries the identity to the identity. -/
theorem equivSmoothCob_refl (M : ClosedOrientedManifold.{u} n) :
    equivSmoothCob M M (refl M) = SmoothCob.OrientedDiffeo.refl M :=
  rfl

/-- The correspondence carries composites to composites. -/
theorem equivSmoothCob_trans (f : OrientedDiffeomorph M N) (g : OrientedDiffeomorph N P) :
    equivSmoothCob M P (f.trans g) = (equivSmoothCob M N f).trans (equivSmoothCob N P g) :=
  rfl

end ClosedOrientedManifold.OrientedDiffeomorph.Tests

end
