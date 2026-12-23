/-
A weighted signed count of points, an invariant of the bordism classes of maps from manifolds of
dimension zero.
-/
import Canon.Bordism.SingularBordismGroup
import Canon.Bordism.Witnesses.Interval
import Canon.Lemmas.Bordism.SingularBordism
import Canon.Lemmas.Bordism.WeightedCountInvariant

/-!
# The weighted signed count of a map from a manifold of dimension zero

A continuous map `f` from a closed oriented manifold `M` of dimension zero to a space `X` is a
finite family of points of `X` with signs.  For a function `c : X → ℤ`, the weighted count of `f`
is the sum of the values of `c` at these points, each taken with its sign.  When `c` is locally
constant this is an invariant of the bordism class of `f`, additive for disjoint unions, so it
gives a homomorphism from the oriented bordism group `Ω_0(X)` to the integers.  It tells apart
the classes of two points lying in different open and closed pieces of `X`.

## Main definitions

* `BordismB.weightedCount c f`: the weighted signed count of the map `f`.
* `BordismB.SingularBordismGroup.weightedCountHom c hc`: the homomorphism `Ω_0(X) → ℤ` given by
  a locally constant function `c`.

## Main statements

* `BordismB.weightedCount_eq_of_isBordantMap`: bordant maps have the same weighted count.
* `BordismB.weightedCount_sumMap`, `BordismB.weightedCount_point`,
  `BordismB.weightedCount_negPoint`: the weighted count of a disjoint union and of a map from an
  oriented point.
* `BordismB.SingularBordismGroup.weightedCountHom_mk_const_point`,
  `BordismB.SingularBordismGroup.weightedCountHom_mk_const_negPoint`: the values of the
  homomorphism on the classes of the oriented points of `X`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BordismB

universe u

variable {X : Type u} [TopologicalSpace X]

/-- The weighted signed count of a map `f` from a closed oriented manifold `M` of dimension zero
to `X`, for a function `c` on `X` with integer values: the sum over the points `x` of `M` of the
value of `c` at `f x` times the sign of `x`. -/
def weightedCount (c : X → ℤ) {M : ClosedOrientedManifold 0} (f : C(M.carrier, X)) : ℤ :=
  ∑ᶠ x : M.carrier, c (f x) * pointSign M x

/-- Bordant maps have the same weighted count, for a locally constant weight. -/
theorem weightedCount_eq_of_isBordantMap {c : X → ℤ} (hc : IsLocallyConstant c)
    {M N : ClosedOrientedManifold 0} {f : C(M.carrier, X)} {g : C(N.carrier, X)}
    (h : IsBordantMap f g) : weightedCount c f = weightedCount c g := by
  obtain ⟨W, F, hf, hg⟩ := h
  have key := finsum_mul_sign_eq_of_bordism W (g := c ∘ F) (hc.comp_continuous F.continuous)
  simp only [Function.comp_apply, hf, hg] at key
  exact key

/-- The weighted count of the map on a disjoint union is the sum of the weighted counts. -/
theorem weightedCount_sumMap (c : X → ℤ) {M N : ClosedOrientedManifold 0} (f : C(M.carrier, X))
    (g : C(N.carrier, X)) :
    weightedCount c (sumMap f g) = weightedCount c f + weightedCount c g := by
  have : Finite M.carrier := Manifold.finite_of_chartedSpace_euclidean_zero _
  have : Finite N.carrier := Manifold.finite_of_chartedSpace_euclidean_zero _
  have := Fintype.ofFinite M.carrier
  have := Fintype.ofFinite N.carrier
  show (∑ᶠ x : M.carrier ⊕ N.carrier, c (Sum.elim f g x) * pointSign (M.sum N) x) =
    (∑ᶠ x : M.carrier, c (f x) * pointSign M x) + ∑ᶠ x : N.carrier, c (g x) * pointSign N x
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  exact Fintype.sum_sum_type _

/-- The weighted count of a map from the positive point is the weight of its value. -/
theorem weightedCount_point (c : X → ℤ) (f : C(point.carrier, X)) :
    weightedCount c f = c (f (0 : EuclideanSpace ℝ (Fin 0))) := by
  have h := finsum_eq_single (fun x : EuclideanSpace ℝ (Fin 0) => c (f x) * pointSign point x) 0
    (fun x hx => absurd (Subsingleton.elim x 0) hx)
  exact h.trans ((congrArg (fun s : ℤ => c (f (0 : EuclideanSpace ℝ (Fin 0))) * s)
    (pointSign_point _)).trans (mul_one _))

/-- The weighted count of a map from the negative point is the opposite of the weight of its
value. -/
theorem weightedCount_negPoint (c : X → ℤ) (f : C(negPoint.carrier, X)) :
    weightedCount c f = -c (f (0 : EuclideanSpace ℝ (Fin 0))) := by
  have h := finsum_eq_single
    (fun x : EuclideanSpace ℝ (Fin 0) => c (f x) * pointSign negPoint x) 0
    (fun x hx => absurd (Subsingleton.elim x 0) hx)
  exact h.trans ((congrArg (fun s : ℤ => c (f (0 : EuclideanSpace ℝ (Fin 0))) * s)
    (pointSign_negPoint _)).trans (mul_neg_one _))

namespace SingularBordismGroup

/-- The homomorphism from the oriented bordism group `Ω_0(X)` to the integers given by a locally
constant function `c` on `X`: the class of a map goes to its weighted count. -/
def weightedCountHom (c : X → ℤ) (hc : IsLocallyConstant c) : SingularBordismGroup X 0 →+ ℤ :=
  lift (fun _ f => weightedCount c f) (fun _ _ _ _ h => weightedCount_eq_of_isBordantMap hc h)
    fun _ _ f g => weightedCount_sumMap c f g

/-- The weighted count homomorphism sends the class of a map to its weighted count. -/
theorem weightedCountHom_mk {c : X → ℤ} (hc : IsLocallyConstant c) {M : ClosedOrientedManifold 0}
    (f : C(M.carrier, X)) : weightedCountHom c hc (mk f) = weightedCount c f :=
  lift_mk _ _ _ f

/-- The weighted count homomorphism sends the class of a positive point at `x` to the weight of
`x`. -/
theorem weightedCountHom_mk_const_point {c : X → ℤ} (hc : IsLocallyConstant c) (x : X) :
    weightedCountHom c hc (mk (ContinuousMap.const point.carrier x)) = c x :=
  (weightedCountHom_mk hc _).trans (weightedCount_point c _)

/-- The weighted count homomorphism sends the class of a negative point at `x` to the opposite
of the weight of `x`. -/
theorem weightedCountHom_mk_const_negPoint {c : X → ℤ} (hc : IsLocallyConstant c) (x : X) :
    weightedCountHom c hc (mk (ContinuousMap.const negPoint.carrier x)) = -c x :=
  (weightedCountHom_mk hc _).trans (weightedCount_negPoint c _)

end SingularBordismGroup

end BordismB
