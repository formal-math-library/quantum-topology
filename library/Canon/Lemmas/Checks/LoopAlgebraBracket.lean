/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Geometry.Manifold.LoopGroup.SobolevLoop
import Canon.Lemmas.Analysis.SobolevCircle.ValuedBounds
import Canon.Lemmas.Geometry.Manifold.LieGroup.HomBracket
import Canon.Lemmas.Geometry.Manifold.LieGroup.UnitQuaternionWessZumino
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.Action

/-!
# The bracket of the loop algebra depends on the group

The maps of a Sobolev class from the circle to the Lie algebra of a Lie group depend on the model
space of the group alone.  Their pointwise bracket does not: the unit quaternions and the additive
group `ℝ³` have one model space and different brackets.

## Main results

* `Checks.LoopAlgebraBracket.bracket_eq_zero`: for a commutative group the bracket is zero.
* `Checks.LoopAlgebraBracket.bracket_unitSphere_ne`: two groups with different brackets.
-/

open LieGroup SobolevCircle
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace Checks.LoopAlgebraBracket

section Commutative

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [TopologicalSpace G] [ChartedSpace E G] [CommGroup G] [LieGroup 𝓘(ℝ, E) ∞ G]

/-- The Lie algebra of a commutative Lie group has the bracket zero, because inversion is a
homomorphism with the differential `-1`. -/
theorem lie_eq_zero [LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G]
    (v w : GroupLieAlgebra 𝓘(ℝ, E) G) : ⁅v, w⁆ = 0 := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have e := fun u : GroupLieAlgebra 𝓘(ℝ, E) G => mfderiv_inv_one (I := 𝓘(ℝ, E)) u
  have h : -⁅v, w⁆ = ⁅-v, -w⁆ := (e ⁅v, w⁆).symm.trans
    ((GroupLieAlgebra.mfderiv_map_lie (invMonoidHom (α := G)) (contMDiff_inv 𝓘(ℝ, E) ∞) v w).trans
      (congrArg₂ (fun a b : GroupLieAlgebra 𝓘(ℝ, E) G => ⁅a, b⁆) (e v) (e w)))
  rw [neg_lie, lie_neg, neg_neg] at h
  have h2 : (2 : ℝ) • ⁅v, w⁆ = 0 := (two_smul ℝ _).trans (add_eq_zero_iff_eq_neg.2 h.symm)
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- The bracket of the loop algebra of a commutative Lie group is zero. -/
theorem bracket_eq_zero {s : ℝ} [hs : Fact (1 / 2 < s)] (ξ η : LoopAlgebra E s) :
    LoopAlgebra.bracket E s G ξ η = 0 := by
  have : LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G :=
    LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; norm_cast)
  refine Vec.ext_vals (T := (1 : ℝ)) hs.out fun x => ?_
  rw [LoopAlgebra.vals_bracket, map_zero]
  exact lie_eq_zero _ _

end Commutative

section Additive

variable (E : Type) [NormedAddCommGroup E]

/-- A normed space with its addition as the group operation, charted by itself. -/
local instance : ChartedSpace E (Multiplicative E) := chartedSpaceSelf E

/-- With its addition as the group operation a normed space is a Lie group. -/
local instance [NormedSpace ℝ E] : LieGroup 𝓘(ℝ, E) ∞ (Multiplicative E) where
  toIsManifold := inferInstanceAs (IsManifold 𝓘(ℝ, E) ∞ E)
  contMDiff_mul := contMDiff_add 𝓘(ℝ, E) ∞ (G := E)
  contMDiff_inv := contMDiff_neg 𝓘(ℝ, E) ∞ (G := E)

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.lieGroup_infty_unitSphere Quaternion.lieGroup_three_unitSphere

/-- **The bracket depends on the group**: the loop algebras of the unit quaternions and of the
additive group `ℝ³` have the same elements and different brackets. -/
theorem bracket_unitSphere_ne (s : ℝ) [hs : Fact (1 / 2 < s)] :
    LoopAlgebra.bracket (EuclideanSpace ℝ (Fin 3)) s (Metric.sphere (0 : ℍ[ℝ]) 1) ≠
      LoopAlgebra.bracket _ s (Multiplicative (EuclideanSpace ℝ (Fin 3))) := by
  refine fun h => Quaternion.isSimple_groupLieAlgebra.non_abelian ⟨fun a b => ?_⟩
  let c (v : EuclideanSpace ℝ (Fin 3)) : Vec (EuclideanSpace ℝ (Fin 3)) s := Vec.const (1 : ℝ) v
  have hc : ∀ v, Vec.vals (T := (1 : ℝ)) hs.out (c v) 0 = v := fun v =>
    Vec.vals_const (T := (1 : ℝ)) hs.out v 0
  have h0 : Vec.vals (T := (1 : ℝ)) hs.out
      (LoopAlgebra.bracket _ s (Metric.sphere (0 : ℍ[ℝ]) 1) (c a) (c b)) 0 = 0 := by
    rw [h, bracket_eq_zero]
    exact DFunLike.congr_fun (map_zero (Vec.vals hs.out)) 0
  rw [LoopAlgebra.vals_bracket, hc a, hc b] at h0
  exact h0

end Additive

end Checks.LoopAlgebraBracket
