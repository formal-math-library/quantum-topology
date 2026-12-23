/-
Vectors at the cusps of a group of orientation-preserving isometries of hyperbolic space.
-/
import Canon.Lemmas.ExtendedBloch.DecoratedValue
import Canon.Lemmas.ExtendedBloch.Decorated.PreBlochValue
import Canon.Lemmas.Hyperbolic.CuspBound
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Vectors at cusps

An action by orientation-preserving isometries of hyperbolic space lifts to `SL(2, ℂ)` up to sign.
A parabolic isometry fixes up to sign every vector over its fixed point, so the points at the
centres of an equivariant family of horoballs, whose stabilisers act on the horoballs by
translations, lift to an equivariant family of vectors of the plane up to sign.

## Main definitions and results

* `CuspChains.ProjectiveLift.ofHom`: the lift up to sign.
* `DecoratedSimplex.SignedVec.point`: the point of the Riemann sphere of a vector up to sign.
* `CuspChains.ProjectiveLift.exists_cusp_vectors`: equivariant vectors over the centres.
-/

noncomputable section

open Hyperbolic Matrix DecoratedSimplex
open scoped MatrixGroups

namespace DecoratedSimplex.SignedVec

/-- The point of the Riemann sphere of a vector up to sign. -/
def point (u : SignedVec) : OnePoint ℂ :=
  pointOf u.rep

/-- The point of the class of a vector. -/
theorem point_mk (v : ℂ × ℂ) (hv : v ≠ 0) : point (mk v hv) = pointOf v := by
  obtain ⟨r, hr, e⟩ := rep_mk v hv
  rw [point, e, pointOf_smul]
  rcases hr with rfl | rfl <;> norm_num

/-- The point of the image is the image of the point. -/
theorem point_smul (A : SL(2, ℂ)) (u : SignedVec) :
    point (A • u) = SpecialLinearGroup.toGL A • point u := by
  have key : ∀ x : OnePoint ℂ,
      pointOf (act A (PreBloch.coord x)) = SpecialLinearGroup.toGL A • x := fun x => by
    induction x using OnePoint.rec with
    | infty =>
      simp [act, PreBloch.coord, pointOf, OnePoint.smul_infty_eq_ite]
      congr
    | coe z =>
      simp [act, PreBloch.coord, pointOf, OnePoint.smul_some_eq_ite]
      congr
  obtain ⟨r, hr, e⟩ := exists_smul_coord u.rep_ne_zero
  rw [← u.mk_rep, smul_mk, point_mk, point_mk, e, act_smul, pointOf_smul hr, pointOf_smul hr,
    key, pointOf_coord]

/-- Vectors over different points have nonzero squared determinant. -/
theorem areaSq_ne_zero {u v : SignedVec} (h : point u ≠ point v) : areaSq u v ≠ 0 := by
  obtain ⟨r, hr, e⟩ := exists_smul_coord u.rep_ne_zero
  obtain ⟨s, hs, e'⟩ := exists_smul_coord v.rep_ne_zero
  rw [areaSq, e, e', area_smul_smul, ← det_eq_area]
  exact pow_ne_zero _ (mul_ne_zero (mul_ne_zero hr hs) (mt (PreBloch.det_eq_zero_iff _ _).1 h))

/-- A vector over the centre of the horoball with coordinate `g`. -/
def cusp (g : SL(2, ℂ)) : SignedVec :=
  g • mk (1, 0) (by simp)

/-- The point of this vector is the centre. -/
theorem point_cusp (g : SL(2, ℂ)) :
    point (cusp g) = SpecialLinearGroup.toGL g • (OnePoint.infty : OnePoint ℂ) := by
  rw [cusp, point_smul, point_mk]
  simp [pointOf]

/-- A matrix with the action of a translation in the coordinate `g` fixes the vector up to
sign. -/
theorem smul_cusp_of_shift {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} {g A : SL(2, ℂ)} {w : ℂ}
    (h : ∀ p, γ (g • p) = g • UpperHalfSpace.shift w p) (hA : moebius A = γ) :
    A • cusp g = cusp g := by
  rw [eq_conj_translation h, ← moebius_translationMatrix, ← map_inv, ← map_mul, ← map_mul] at hA
  have hT : (g * translationMatrix w * g⁻¹) • cusp g = cusp g := by
    rw [cusp, ← mul_smul, inv_mul_cancel_right, mul_smul, smul_mk]
    congr 1
    simp [act, translationMatrix]
  rcases (moebius_eq_one_iff ((g * translationMatrix w * g⁻¹)⁻¹ * A)).1
    (by rw [map_mul, hA, map_inv, inv_mul_cancel]) with e | e
  · rwa [inv_mul_eq_one.1 e] at hT
  · rw [inv_mul_eq_iff_eq_mul] at e
    rw [e, mul_smul, neg_one_smul_signedVec, hT]

end DecoratedSimplex.SignedVec

namespace CuspChains.ProjectiveLift

variable {G : Type*} [Group G]

/-- The lift up to sign of a homomorphism into the orientation-preserving isometries. -/
def ofHom (f : G →* (UpperHalfSpace ≃ᵢ UpperHalfSpace))
    (hf : ∀ x, f x ∈ orientationPreserving) : ProjectiveLift G where
  toFun x := (MonoidHom.mem_range.1 (hf x)).choose
  map_mul x y := by
    have h : moebius (((MonoidHom.mem_range.1 (hf x)).choose *
        (MonoidHom.mem_range.1 (hf y)).choose)⁻¹ * (MonoidHom.mem_range.1 (hf (x * y))).choose) = 1 := by
      rw [_root_.map_mul, map_inv, _root_.map_mul, (MonoidHom.mem_range.1 (hf x)).choose_spec,
        (MonoidHom.mem_range.1 (hf y)).choose_spec,
        (MonoidHom.mem_range.1 (hf (x * y))).choose_spec, _root_.map_mul, inv_mul_cancel]
    refine ((moebius_eq_one_iff _).1 h).imp (fun e => (inv_mul_eq_one.1 e).symm) fun e => ?_
    rw [inv_mul_eq_iff_eq_mul] at e
    rw [e, mul_neg, mul_one]

/-- The lift acts as the isometry. -/
theorem moebius_ofHom (f : G →* (UpperHalfSpace ≃ᵢ UpperHalfSpace))
    (hf : ∀ x, f x ∈ orientationPreserving) (x : G) : moebius ((ofHom f hf).toFun x) = f x :=
  (MonoidHom.mem_range.1 (hf x)).choose_spec

/-- **Equivariant vectors over an equivariant family of centres** whose stabilisers act in the
coordinates at the centres by translations. -/
theorem exists_cusp_vectors (ρ : ProjectiveLift G) {P : Type*} [MulAction G P]
    (g : P → SL(2, ℂ))
    (hcentre : ∀ x p, SpecialLinearGroup.toGL (ρ.toFun x * g p) • (OnePoint.infty : OnePoint ℂ) =
      SpecialLinearGroup.toGL (g (x • p)) • OnePoint.infty)
    (hstab : ∀ x p, x • p = p →
      ∃ w, ∀ q, moebius (ρ.toFun x) (g p • q) = g p • UpperHalfSpace.shift w q) :
    ∃ v : P → SignedVec, (∀ (x : G) p, v (x • p) = ρ.toFun x • v p) ∧
      ∀ p, (v p).point = SpecialLinearGroup.toGL (g p) • (OnePoint.infty : OnePoint ℂ) := by
  let _ : MulAction G SignedVec := ρ.compAction neg_one_smul_signedVec
  obtain ⟨v, hv, hp⟩ := EquivariantChain.exists_equivariant_section (G := G)
    (fun p (y : SignedVec) => y.point = (SignedVec.cusp (g p)).point)
    (fun x p y hy => by
      show (ρ.toFun x • y).point = _
      rw [SignedVec.point_smul, hy, SignedVec.point_cusp, SignedVec.point_cusp, ← hcentre x p,
        _root_.map_mul, mul_smul])
    fun p => ⟨_, rfl, fun x hx =>
      let ⟨_, hw⟩ := hstab x p hx
      SignedVec.smul_cusp_of_shift hw rfl⟩
  exact ⟨v, hv, fun p => (hp p).trans (SignedVec.point_cusp _)⟩

end CuspChains.ProjectiveLift

end
