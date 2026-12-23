import Canon.Cluster.FeedTransformation
import Canon.RingTheory.ClusterAlgebra.ExchangePattern
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.Order.Positive.Field
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Setoid.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Logic.Equiv.Basic

/-!
# Positive real and tropical points of a cluster ensemble

A feed `i = (I, ε, d)` of Fock and Goncharov has a feed `A`-torus and a feed `X`-torus, split
tori with coordinates `A_i` and `X_i`, `i ∈ I`.  For a semifield `P` the points of such a torus
with values in `P` are the families `I → P` of coordinates.  The mutations of the tori are
given by formulas without subtraction, so they act on these points, by bijections, and every
feed cluster transformation gives a bijection between the sets of points of the tori at its
ends.  Gluing the sets of points of the tori of all feeds reached from `i` along these
bijections gives the sets `A(P)` and `X(P)` of points of the cluster ensemble with values in
`P`.  The monomial maps `p^* X_i = ∏_j A_j ^ ε_ij` of the tori commute with the bijections and
give a map `p : A(P) → X(P)`.

For the semifield of positive real numbers the sets `A(ℝ>0)` and `X(ℝ>0)` are real manifolds:
in the torus of each feed reached from `i` the logarithms of the coordinates give a bijection
with `ℝ^I`, and the bijections of two tori differ by a diffeomorphism of `ℝ^I`.  The bijections
are the diffeomorphisms `α` of `A(ℝ>0)` and `β` of `X(ℝ>0)` with `ℝ^I`.  For the tropical
semifields the sets are the sets of tropical points.

## Main definitions

* `Cluster.RationalFeed.ensemblePoints f`: the positive real and the tropical points of the
  cluster ensemble of the feed `f`, with the diffeomorphisms `α` and `β` of every feed reached
  from `f` and the map `p`.

Its parts are the following.

* `Cluster.RationalFeed.ensemblePoints.aPoints f P`,
  `Cluster.RationalFeed.ensemblePoints.xPoints f P`: the sets `A(P)` and `X(P)`.
* `Cluster.RationalFeed.ClusterTransformation.aPoint c a`,
  `Cluster.RationalFeed.ClusterTransformation.xPoint c x`: the point of `A(P)` or `X(P)` with
  the coordinates `a` or `x` in the torus at the end of the feed cluster transformation `c`.
* `Cluster.RationalFeed.ClusterTransformation.aPointEquiv P c`,
  `Cluster.RationalFeed.ClusterTransformation.xPointEquiv P c`: the bijections of the sets of
  points of the tori that `c` gives.
* `Cluster.RationalFeed.ensemblePoints.pointMap f P`: the map `p : A(P) → X(P)`.
* `Cluster.RationalFeed.ClusterTransformation.aChart c P`,
  `Cluster.RationalFeed.ClusterTransformation.xChart c P`: the bijections of `A(P)` and `X(P)`
  with the set of points of the torus at the end of `c`.
* the topology and the charted space structure of `A(ℝ>0)` and `X(ℝ>0)`, modelled on `ℝ^I`.
* `Cluster.RationalFeed.ClusterTransformation.aLogChart c`,
  `Cluster.RationalFeed.ClusterTransformation.xLogChart c`: the diffeomorphisms `α` and `β` at
  the end of `c`.
-/

namespace Cluster.RationalFeed

open ClusterAlgebra (CoefficientSemifield)

open scoped Manifold ContDiff

universe u v

section Steps

variable {J : Type*} [Finite J] {P : Type*} [CoefficientSemifield P]

open Classical in
/-- The mutation `μ_k` of feed `A`-tori in the direction `k`, from the feed `A`-torus of a feed
`g = (J, ε, d)` to that of the mutated feed, on points with values in a semifield: the image of
the point with coordinates `a` has the coordinates `a j` for `j ≠ k` and the coordinate
`(a k)⁻¹ * (∏_{j : ε k j > 0} a j ^ ε k j + ∏_{j : ε k j < 0} a j ^ (-ε k j))` at `k`. -/
noncomputable def ensemblePoints.mutateAPoint (g : RationalFeed J) (k : J) (a : J → P) : J → P :=
  Function.update a k
    ((a k)⁻¹ * (∏ᶠ j, a j ^ (g.ε k j).toNat + ∏ᶠ j, a j ^ (-g.ε k j).toNat))

open ensemblePoints

open Classical in
/-- The mutation `μ_k` of feed `X`-tori in the direction `k`, from the feed `X`-torus of a feed
`g = (J, ε, d)` to that of the mutated feed, on points with values in a semifield: the image of
the point with coordinates `x` has the coordinate `(x k)⁻¹` at `k` and the coordinate
`x j * (1 + x k ^ (-sgn ε j k)) ^ (-ε j k)` at `j ≠ k`. -/
noncomputable def ensemblePoints.mutateXPoint (g : RationalFeed J) (k : J) (x : J → P) : J → P :=
  fun j => if j = k then (x k)⁻¹ else x j * (1 + x k ^ (-Int.sign (g.ε j k))) ^ (-g.ε j k)

/-- The diagonal entries of the exchange matrix of a feed vanish. -/
theorem ε_self_eq_zero (g : RationalFeed J) (k : J) : g.ε k k = 0 := by
  have h := ClusterTransformation.d_mul_ε_eq_neg g k k
  have hd := (g.d_pos k).ne'
  have h2 : g.d k * (g.ε k k : ℚ) = 0 := by linear_combination (1 / 2 : ℚ) * h
  exact_mod_cast (mul_eq_zero.1 h2).resolve_left hd

/-- The row `k` and the column `k` of the exchange matrix change sign in the mutation in the
direction `k`. -/
theorem mutation_ε_eq_neg (g : RationalFeed J) {k i j : J} (h : i = k ∨ j = k) :
    (ClusterTransformation.mutation g k).ε i j = -g.ε i j := by
  simp [ClusterTransformation.mutation, ClusterTransformation.mutationMatrix, h]

/-- The mutation of a feed in one direction, twice, gives the feed back. -/
theorem mutation_mutation_eq (g : RationalFeed J) (k : J) :
    ClusterTransformation.mutation (ClusterTransformation.mutation g k) k = g := by
  have h1 : ∀ (g : RationalFeed J) (i j : J), i ≠ k → j ≠ k →
      (ClusterTransformation.mutation g k).ε i j =
        g.ε i j + (|g.ε i k| * g.ε k j + g.ε i k * |g.ε k j|) / 2 := by
    intro g i j hi hj
    simp [ClusterTransformation.mutation, ClusterTransformation.mutationMatrix, hi, hj]
  ext i j
  · by_cases hi : i = k
    · rw [mutation_ε_eq_neg _ (Or.inl hi), mutation_ε_eq_neg _ (Or.inl hi), neg_neg]
    · by_cases hj : j = k
      · rw [mutation_ε_eq_neg _ (Or.inr hj), mutation_ε_eq_neg _ (Or.inr hj), neg_neg]
      · have h2 := ClusterTransformation.two_dvd_abs_mul_add (g.ε i k) (g.ε k j)
        have h3 : |g.ε i k| * -g.ε k j + -g.ε i k * |g.ε k j| =
            -(|g.ε i k| * g.ε k j + g.ε i k * |g.ε k j|) := by ring
        rw [h1 _ i j hi hj, h1 g i j hi hj, mutation_ε_eq_neg g (Or.inr rfl),
          mutation_ε_eq_neg g (Or.inl rfl), abs_neg, abs_neg, h3, Int.neg_ediv_of_dvd h2]
        ring
  · rfl

/-- The mutations of the feed `A`-tori in one direction, there and back, give the identity on
points with values in a semifield. -/
theorem mutateAPoint_mutation (g : RationalFeed J) (k : J) (a : J → P) :
    mutateAPoint (ClusterTransformation.mutation g k) k (mutateAPoint g k a) = a := by
  classical
  cases nonempty_fintype J
  have key : ∀ (e : J → ℕ), e k = 0 →
      ∏ j, mutateAPoint g k a j ^ e j = ∏ j, a j ^ e j := by
    intro e he
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j = k
    · subst hj
      rw [he, pow_zero, pow_zero]
    · rw [mutateAPoint, Function.update_of_ne hj]
  funext i
  by_cases hi : i = k
  · subst hi
    rw [mutateAPoint, Function.update_self]
    simp only [finprod_eq_prod_of_fintype]
    rw [key _ (by simp [ε_self_eq_zero]), key _ (by simp [ε_self_eq_zero])]
    rw [mutateAPoint, Function.update_self]
    simp [finprod_eq_prod_of_fintype, mutation_ε_eq_neg, add_comm]
  · rw [mutateAPoint, Function.update_of_ne hi, mutateAPoint, Function.update_of_ne hi]

/-- The mutations of the feed `X`-tori in one direction, there and back, give the identity on
points with values in a semifield. -/
theorem mutateXPoint_mutation (g : RationalFeed J) (k : J) (x : J → P) :
    mutateXPoint (ClusterTransformation.mutation g k) k (mutateXPoint g k x) = x := by
  funext i
  by_cases hi : i = k
  · subst hi
    simp [mutateXPoint]
  · simp [mutateXPoint, hi, mutation_ε_eq_neg]

end Steps

open ensemblePoints

namespace ClusterTransformation

variable {I : Type u} [Finite I] {f : RationalFeed I}

/-- The bijection of the sets of points with values in a semifield `P` of the feed `A`-tori of
the feeds `f` and `g` given by a feed cluster transformation `c` from `f` to `g`.  The empty
sequence gives the identity; an elementary mutation in the direction `k` acts by
`Cluster.RationalFeed.ensemblePoints.mutateAPoint`; a relabelling along a bijection `σ` carries
the coordinate at `i` to the coordinate at `σ i`. -/
noncomputable def aPointEquiv (P : Type v) [CoefficientSemifield P] :
    {J : Type u} → [Finite J] → {g : RationalFeed J} → ClusterTransformation f g →
      ((I → P) ≃ (J → P))
  | _, _, _, nil => Equiv.refl _
  | _, _, _, mutate (g := g) c k =>
    (aPointEquiv P c).trans
      ⟨mutateAPoint g k, mutateAPoint (mutation g k) k, mutateAPoint_mutation g k, fun a => by
        have h := mutateAPoint_mutation (mutation g k) k a
        rwa [mutation_mutation_eq] at h⟩
  | _, _, _, relabel c σ _ => (aPointEquiv P c).trans (Equiv.arrowCongr σ (Equiv.refl P))

/-- The bijection of the sets of points with values in a semifield `P` of the feed `X`-tori of
the feeds `f` and `g` given by a feed cluster transformation `c` from `f` to `g`.  The empty
sequence gives the identity; an elementary mutation in the direction `k` acts by
`Cluster.RationalFeed.ensemblePoints.mutateXPoint`; a relabelling along a bijection `σ` carries
the coordinate at `i` to the coordinate at `σ i`. -/
noncomputable def xPointEquiv (P : Type v) [CoefficientSemifield P] :
    {J : Type u} → [Finite J] → {g : RationalFeed J} → ClusterTransformation f g →
      ((I → P) ≃ (J → P))
  | _, _, _, nil => Equiv.refl _
  | _, _, _, mutate (g := g) c k =>
    (xPointEquiv P c).trans
      ⟨mutateXPoint g k, mutateXPoint (mutation g k) k, mutateXPoint_mutation g k, fun x => by
        have h := mutateXPoint_mutation (mutation g k) k x
        rwa [mutation_mutation_eq] at h⟩
  | _, _, _, relabel c σ _ => (xPointEquiv P c).trans (Equiv.arrowCongr σ (Equiv.refl P))

end ClusterTransformation

variable {I : Type u} [Finite I]

/-- The gluing of the feed `A`-tori on points with values in a semifield `P`, a relation on the
disjoint union of the sets `I → P` of points of the tori at the ends of the feed cluster
transformations from `f` to the feeds `g` on `I`: the point `a` of the torus at the end of `c`
and the point `a'` of the torus at the end of `c'` are glued if the bijection given by `c`
backwards followed by `c'` carries `a` to `a'`. -/
def ensemblePoints.aSetoid (f : RationalFeed I) (P : Type v) [CoefficientSemifield P] :
    Setoid (Σ g : RationalFeed I, ClusterTransformation f g × (I → P)) where
  r p q := q.2.1.aPointEquiv P ((p.2.1.aPointEquiv P).symm p.2.2) = q.2.2
  iseqv :=
    ⟨fun p => Equiv.apply_symm_apply _ _, fun {p q} h => by
      rw [← h, Equiv.symm_apply_apply, Equiv.apply_symm_apply], fun {p q r} h h' => by
      rw [← h', ← h, Equiv.symm_apply_apply]⟩

/-- The gluing of the feed `X`-tori on points with values in a semifield `P`, a relation on the
disjoint union of the sets `I → P` of points of the tori at the ends of the feed cluster
transformations from `f` to the feeds `g` on `I`: the point `x` of the torus at the end of `c`
and the point `x'` of the torus at the end of `c'` are glued if the bijection given by `c`
backwards followed by `c'` carries `x` to `x'`. -/
def ensemblePoints.xSetoid (f : RationalFeed I) (P : Type v) [CoefficientSemifield P] :
    Setoid (Σ g : RationalFeed I, ClusterTransformation f g × (I → P)) where
  r p q := q.2.1.xPointEquiv P ((p.2.1.xPointEquiv P).symm p.2.2) = q.2.2
  iseqv :=
    ⟨fun p => Equiv.apply_symm_apply _ _, fun {p q} h => by
      rw [← h, Equiv.symm_apply_apply, Equiv.apply_symm_apply], fun {p q r} h h' => by
      rw [← h', ← h, Equiv.symm_apply_apply]⟩

/-- The set `A(P)` of points with values in a semifield `P` of the cluster `A`-space of a feed
`i = (I, ε, d)`: the sets of points `I → P` of the feed `A`-tori at the ends of all feed cluster
transformations from `i` to feeds on `I`, glued along the bijections that the feed cluster
transformations give.  The bijection of an elementary mutation `μ_k` carries `a` to the point
with the coordinates `a j` for `j ≠ k` and
`(a k)⁻¹ * (∏_{j : ε k j > 0} a j ^ ε k j + ∏_{j : ε k j < 0} a j ^ (-ε k j))` at `k`, and that
of a relabelling `σ` carries the coordinate at `j` to the coordinate at `σ j`.

For the semifield of positive real numbers these are the positive real points, and for the
semifields `Tropical ℤᵒᵈ`, `Tropical ℚᵒᵈ` and `Tropical ℝᵒᵈ`, in which the product is the sum
and the sum is the maximum, the tropical points. -/
def ensemblePoints.aPoints (f : RationalFeed I) (P : Type v) [CoefficientSemifield P] :
    Type (max (u + 1) v) :=
  Quotient (aSetoid f P)

/-- The set `X(P)` of points with values in a semifield `P` of the cluster `X`-space of a feed
`i = (I, ε, d)`: the sets of points `I → P` of the feed `X`-tori at the ends of all feed cluster
transformations from `i` to feeds on `I`, glued along the bijections that the feed cluster
transformations give.  The bijection of an elementary mutation `μ_k` carries `x` to the point
with the coordinates `(x k)⁻¹` at `k` and `x j * (1 + x k ^ (-sgn ε j k)) ^ (-ε j k)` at
`j ≠ k`, and that of a relabelling `σ` carries the coordinate at `j` to the coordinate at `σ j`.

For the semifield of positive real numbers these are the positive real points, and for the
semifields `Tropical ℤᵒᵈ`, `Tropical ℚᵒᵈ` and `Tropical ℝᵒᵈ`, in which the product is the sum
and the sum is the maximum, the tropical points. -/
def ensemblePoints.xPoints (f : RationalFeed I) (P : Type v) [CoefficientSemifield P] :
    Type (max (u + 1) v) :=
  Quotient (xSetoid f P)

namespace ClusterTransformation

variable {f g : RationalFeed I}

/-- The point of `A(P)` with the coordinates `a` in the feed `A`-torus at the end of the feed
cluster transformation `c`. -/
def aPoint {P : Type v} [CoefficientSemifield P] (c : ClusterTransformation f g) (a : I → P) :
    aPoints f P :=
  Quotient.mk (aSetoid f P) ⟨g, c, a⟩

/-- The point of `X(P)` with the coordinates `x` in the feed `X`-torus at the end of the feed
cluster transformation `c`. -/
def xPoint {P : Type v} [CoefficientSemifield P] (c : ClusterTransformation f g) (x : I → P) :
    xPoints f P :=
  Quotient.mk (xSetoid f P) ⟨g, c, x⟩

end ClusterTransformation

section Steps

variable {J : Type*} [Finite J] {P : Type*} [CoefficientSemifield P]

/-- The monomial map `p` from the feed `A`-torus to the feed `X`-torus of a feed
`g = (J, ε, d)`, on points with values in a semifield: the image of the point with coordinates
`a` has the coordinate `∏_j a j ^ ε i j` at `i`. -/
noncomputable def ensemblePoints.monomialPoint (g : RationalFeed J) (a : J → P) : J → P :=
  fun i => ∏ᶠ j, a j ^ g.ε i j

end Steps

variable {I : Type u} [Finite I]

/-- The map `p : A(P) → X(P)` of the sets of points with values in a semifield `P` of the
cluster ensemble of a feed `f = (I, ε, d)`: the monomial map of `f` in the coordinates of the
tori of `f` itself.  A point of `A(P)` is carried to the point of `X(P)` whose coordinate at `i`
in the feed `X`-torus of `f` is `∏_j a j ^ ε i j`, for the coordinates `a` of the point in the
feed `A`-torus of `f`.  The monomial maps commute with the bijections along which the tori are
glued, so in the tori of every feed reached from `f` the map is the monomial map of that feed
as well. -/
noncomputable def ensemblePoints.pointMap (f : RationalFeed I) (P : Type v)
    [CoefficientSemifield P] : aPoints f P → xPoints f P :=
  Quotient.lift (s := aSetoid f P)
    (fun p => (ClusterTransformation.nil (f := f)).xPoint
      (monomialPoint f ((p.2.1.aPointEquiv P).symm p.2.2))) fun p q h => by
      have h' : q.2.1.aPointEquiv P ((p.2.1.aPointEquiv P).symm p.2.2) = q.2.2 := h
      rw [← h', Equiv.symm_apply_apply]

/-- The positive real numbers, with the usual sum and product, are a semifield. -/
noncomputable instance ensemblePoints.positiveRealSemifield :
    CoefficientSemifield {x : ℝ // 0 < x} :=
  { (inferInstance : CommGroup {x : ℝ // 0 < x}),
    (inferInstance : AddCommSemigroup {x : ℝ // 0 < x}) with
    add_mul := fun a b c => Subtype.ext (add_mul (a : ℝ) b c) }

/-- The logarithms of the coordinates: the bijection of the set `J → ℝ>0` of points with
positive real coordinates of a torus with `J → ℝ`, carrying `a` to `j ↦ log (a j)`. -/
noncomputable def ensemblePoints.logCoordinates (J : Type*) : (J → {x : ℝ // 0 < x}) ≃ (J → ℝ) :=
  Equiv.piCongrRight fun _ =>
    ⟨fun x => Real.log x, fun y => ⟨Real.exp y, Real.exp_pos y⟩,
      fun x => Subtype.ext (Real.exp_log x.2), fun y => Real.log_exp y⟩

/-- The logarithms of the coordinates of a point. -/
theorem logCoordinates_apply {J : Type*} (a : J → {x : ℝ // 0 < x}) (j : J) :
    logCoordinates J a j = Real.log (a j) :=
  rfl

/-- The coordinates of the point with given logarithms of the coordinates. -/
theorem coe_logCoordinates_symm_apply {J : Type*} (y : J → ℝ) (j : J) :
    (((logCoordinates J).symm y j : {x : ℝ // 0 < x}) : ℝ) = Real.exp (y j) :=
  rfl

/-- The real number that is a product of positive real numbers. -/
theorem coe_prod_positive {ι : Type*} (s : Finset ι) (u : ι → {x : ℝ // 0 < x}) :
    ((∏ i ∈ s, u i : {x : ℝ // 0 < x}) : ℝ) = ∏ i ∈ s, (u i : ℝ) :=
  map_prod (⟨⟨Subtype.val, rfl⟩, fun _ _ => rfl⟩ : {x : ℝ // 0 < x} →* ℝ) u s

section Smooth

variable {J : Type*} [Fintype J]

/-- The logarithm of an exchange binomial in the exponentials of the coordinates, divided by
one of the exponentials, is a smooth function of the coordinates. -/
theorem contDiff_log_inv_exp_mul (j : J) (m n : J → ℕ) :
    ContDiff ℝ ∞ fun y : J → ℝ => Real.log ((Real.exp (y j))⁻¹ *
      (∏ i, Real.exp (y i) ^ m i + ∏ i, Real.exp (y i) ^ n i)) := by
  fun_prop (disch := intros; positivity)

/-- The logarithm of the product of an exponential of a coordinate and an integer power of
`1 + exp (y k) ^ m` is a smooth function of the coordinates. -/
theorem contDiff_log_exp_mul_zpow (j k : J) (m n : ℤ) :
    ContDiff ℝ ∞ fun y : J → ℝ =>
      Real.log (Real.exp (y j) * (1 + Real.exp (y k) ^ m) ^ n) := by
  have h : (fun y : J → ℝ => Real.log (Real.exp (y j) * (1 + Real.exp (y k) ^ m) ^ n)) =
      fun y => y j + (n : ℝ) * Real.log (1 + Real.exp (y k * (m : ℝ))) := by
    funext y
    rw [Real.log_mul (Real.exp_pos _).ne' (zpow_ne_zero _ (by positivity)), Real.log_exp,
      Real.log_zpow, Real.exp_mul, Real.rpow_intCast]
  rw [h]
  fun_prop (disch := intros; positivity)

/-- In the logarithms of the coordinates, the mutation of the feed `A`-tori on positive real
points is a smooth map. -/
theorem contDiff_mutateAPoint (g : RationalFeed J) (k : J) :
    ContDiff ℝ ∞ (logCoordinates J ∘ mutateAPoint g k ∘ (logCoordinates J).symm) := by
  classical
  refine contDiff_pi.2 fun j => ?_
  by_cases hj : j = k
  · subst hj
    simp only [Function.comp_apply, logCoordinates_apply, mutateAPoint, Function.update_self,
      finprod_eq_prod_of_fintype, Positive.val_mul, Positive.coe_inv, Positive.coe_add,
      coe_prod_positive, Positive.val_pow, coe_logCoordinates_symm_apply]
    exact contDiff_log_inv_exp_mul j _ _
  · simp only [Function.comp_apply, logCoordinates_apply, mutateAPoint,
      Function.update_of_ne hj, coe_logCoordinates_symm_apply, Real.log_exp]
    exact contDiff_apply ℝ ℝ j

/-- In the logarithms of the coordinates, the mutation of the feed `X`-tori on positive real
points is a smooth map. -/
theorem contDiff_mutateXPoint (g : RationalFeed J) (k : J) :
    ContDiff ℝ ∞ (logCoordinates J ∘ mutateXPoint g k ∘ (logCoordinates J).symm) := by
  classical
  refine contDiff_pi.2 fun j => ?_
  by_cases hj : j = k
  · subst hj
    simp only [Function.comp_apply, logCoordinates_apply, mutateXPoint, if_true,
      Positive.coe_inv, coe_logCoordinates_symm_apply, Real.log_inv, Real.log_exp]
    exact (contDiff_apply ℝ ℝ j).neg
  · simp only [Function.comp_apply, logCoordinates_apply, mutateXPoint, if_neg hj,
      Positive.val_mul, Positive.coe_zpow, Positive.coe_add, Positive.val_one,
      coe_logCoordinates_symm_apply]
    exact contDiff_log_exp_mul_zpow j k _ _

end Smooth

namespace ClusterTransformation

variable {I : Type u} [hI : Fintype I] {f : RationalFeed I}

/-- In the logarithms of the coordinates, the bijection of the sets of positive real points of
the feed `A`-tori given by a feed cluster transformation is a smooth map with a smooth
inverse. -/
theorem contDiff_aPointEquiv {J : Type u} [Finite J] {g : RationalFeed J}
    (c : ClusterTransformation f g) : ∀ [Fintype J],
    ContDiff ℝ ∞ (logCoordinates J ∘ c.aPointEquiv {x : ℝ // 0 < x} ∘ (logCoordinates I).symm) ∧
      ContDiff ℝ ∞
        (logCoordinates I ∘ (c.aPointEquiv {x : ℝ // 0 < x}).symm ∘ (logCoordinates J).symm) := by
  induction c with
  | nil =>
    intro inst
    obtain rfl : inst = hI := Subsingleton.elim _ _
    have h : logCoordinates I ∘ (Equiv.refl (I → {x : ℝ // 0 < x})) ∘ (logCoordinates I).symm =
        id := by
      funext y
      simp
    exact ⟨h ▸ contDiff_id, h ▸ contDiff_id⟩
  | @mutate J _ g c k ih =>
    intro _
    obtain ⟨h1, h2⟩ := ih
    refine ⟨?_, ?_⟩
    · have h : logCoordinates J ∘ (c.mutate k).aPointEquiv {x : ℝ // 0 < x} ∘
          (logCoordinates I).symm =
          (logCoordinates J ∘ mutateAPoint g k ∘ (logCoordinates J).symm) ∘
            (logCoordinates J ∘ c.aPointEquiv {x : ℝ // 0 < x} ∘ (logCoordinates I).symm) := by
        funext y
        simp [aPointEquiv]
      rw [h]
      exact (contDiff_mutateAPoint g k).comp h1
    · have h : logCoordinates I ∘ ((c.mutate k).aPointEquiv {x : ℝ // 0 < x}).symm ∘
          (logCoordinates J).symm =
          (logCoordinates I ∘ (c.aPointEquiv {x : ℝ // 0 < x}).symm ∘ (logCoordinates J).symm) ∘
            (logCoordinates J ∘ mutateAPoint (mutation g k) k ∘ (logCoordinates J).symm) := by
        funext y
        simp [aPointEquiv]
      rw [h]
      exact h2.comp (contDiff_mutateAPoint (mutation g k) k)
  | @relabel J J' _ _ g g' c σ hσ ih =>
    intro _
    cases nonempty_fintype J
    obtain ⟨h1, h2⟩ := ih
    refine ⟨?_, ?_⟩
    · have h : logCoordinates J' ∘ (c.relabel σ hσ).aPointEquiv {x : ℝ // 0 < x} ∘
          (logCoordinates I).symm =
          (fun z : J → ℝ => z ∘ σ.symm) ∘
            (logCoordinates J ∘ c.aPointEquiv {x : ℝ // 0 < x} ∘ (logCoordinates I).symm) := by
        funext y
        rfl
      rw [h]
      exact (contDiff_pi.2 fun j => contDiff_apply ℝ ℝ (σ.symm j)).comp h1
    · have h : logCoordinates I ∘ ((c.relabel σ hσ).aPointEquiv {x : ℝ // 0 < x}).symm ∘
          (logCoordinates J').symm =
          (logCoordinates I ∘ (c.aPointEquiv {x : ℝ // 0 < x}).symm ∘ (logCoordinates J).symm) ∘
            fun z : J' → ℝ => z ∘ σ := by
        funext y
        rfl
      rw [h]
      exact h2.comp (contDiff_pi.2 fun j => contDiff_apply ℝ ℝ (σ j))

/-- In the logarithms of the coordinates, the bijection of the sets of positive real points of
the feed `X`-tori given by a feed cluster transformation is a smooth map with a smooth
inverse. -/
theorem contDiff_xPointEquiv {J : Type u} [Finite J] {g : RationalFeed J}
    (c : ClusterTransformation f g) : ∀ [Fintype J],
    ContDiff ℝ ∞ (logCoordinates J ∘ c.xPointEquiv {x : ℝ // 0 < x} ∘ (logCoordinates I).symm) ∧
      ContDiff ℝ ∞
        (logCoordinates I ∘ (c.xPointEquiv {x : ℝ // 0 < x}).symm ∘ (logCoordinates J).symm) := by
  induction c with
  | nil =>
    intro inst
    obtain rfl : inst = hI := Subsingleton.elim _ _
    have h : logCoordinates I ∘ (Equiv.refl (I → {x : ℝ // 0 < x})) ∘ (logCoordinates I).symm =
        id := by
      funext y
      simp
    exact ⟨h ▸ contDiff_id, h ▸ contDiff_id⟩
  | @mutate J _ g c k ih =>
    intro _
    obtain ⟨h1, h2⟩ := ih
    refine ⟨?_, ?_⟩
    · have h : logCoordinates J ∘ (c.mutate k).xPointEquiv {x : ℝ // 0 < x} ∘
          (logCoordinates I).symm =
          (logCoordinates J ∘ mutateXPoint g k ∘ (logCoordinates J).symm) ∘
            (logCoordinates J ∘ c.xPointEquiv {x : ℝ // 0 < x} ∘ (logCoordinates I).symm) := by
        funext y
        simp [xPointEquiv]
      rw [h]
      exact (contDiff_mutateXPoint g k).comp h1
    · have h : logCoordinates I ∘ ((c.mutate k).xPointEquiv {x : ℝ // 0 < x}).symm ∘
          (logCoordinates J).symm =
          (logCoordinates I ∘ (c.xPointEquiv {x : ℝ // 0 < x}).symm ∘ (logCoordinates J).symm) ∘
            (logCoordinates J ∘ mutateXPoint (mutation g k) k ∘ (logCoordinates J).symm) := by
        funext y
        simp [xPointEquiv]
      rw [h]
      exact h2.comp (contDiff_mutateXPoint (mutation g k) k)
  | @relabel J J' _ _ g g' c σ hσ ih =>
    intro _
    cases nonempty_fintype J
    obtain ⟨h1, h2⟩ := ih
    refine ⟨?_, ?_⟩
    · have h : logCoordinates J' ∘ (c.relabel σ hσ).xPointEquiv {x : ℝ // 0 < x} ∘
          (logCoordinates I).symm =
          (fun z : J → ℝ => z ∘ σ.symm) ∘
            (logCoordinates J ∘ c.xPointEquiv {x : ℝ // 0 < x} ∘ (logCoordinates I).symm) := by
        funext y
        rfl
      rw [h]
      exact (contDiff_pi.2 fun j => contDiff_apply ℝ ℝ (σ.symm j)).comp h1
    · have h : logCoordinates I ∘ ((c.relabel σ hσ).xPointEquiv {x : ℝ // 0 < x}).symm ∘
          (logCoordinates J').symm =
          (logCoordinates I ∘ (c.xPointEquiv {x : ℝ // 0 < x}).symm ∘ (logCoordinates J).symm) ∘
            fun z : J' → ℝ => z ∘ σ := by
        funext y
        rfl
      rw [h]
      exact h2.comp (contDiff_pi.2 fun j => contDiff_apply ℝ ℝ (σ j))

end ClusterTransformation

section Charts

variable {I : Type u} [Finite I] {f g : RationalFeed I}

namespace ClusterTransformation

/-- The chart of the set `A(P)` at the end of a feed cluster transformation `c` from `f` to a
feed on `I`: the bijection of `A(P)` with the set `I → P` of points of the feed `A`-torus at
the end of `c`, carrying a point to its coordinates in that torus; the inverse carries a point
of the torus to its class. -/
noncomputable def aChart (c : ClusterTransformation f g) (P : Type*) [CoefficientSemifield P] :
    aPoints f P ≃ (I → P) where
  toFun := Quotient.lift (s := aSetoid f P)
    (fun p => c.aPointEquiv P ((p.2.1.aPointEquiv P).symm p.2.2)) fun p q h => by
      have h' : q.2.1.aPointEquiv P ((p.2.1.aPointEquiv P).symm p.2.2) = q.2.2 := h
      rw [← h', Equiv.symm_apply_apply]
  invFun := c.aPoint
  left_inv := by
    rintro ⟨p⟩
    refine Quotient.sound (s := aSetoid f P) ?_
    change p.2.1.aPointEquiv P ((c.aPointEquiv P).symm (c.aPointEquiv P _)) = _
    rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  right_inv a := Equiv.apply_symm_apply _ _

/-- The chart of the set `X(P)` at the end of a feed cluster transformation `c` from `f` to a
feed on `I`: the bijection of `X(P)` with the set `I → P` of points of the feed `X`-torus at
the end of `c`, carrying a point to its coordinates in that torus; the inverse carries a point
of the torus to its class. -/
noncomputable def xChart (c : ClusterTransformation f g) (P : Type*) [CoefficientSemifield P] :
    xPoints f P ≃ (I → P) where
  toFun := Quotient.lift (s := xSetoid f P)
    (fun p => c.xPointEquiv P ((p.2.1.xPointEquiv P).symm p.2.2)) fun p q h => by
      have h' : q.2.1.xPointEquiv P ((p.2.1.xPointEquiv P).symm p.2.2) = q.2.2 := h
      rw [← h', Equiv.symm_apply_apply]
  invFun := c.xPoint
  left_inv := by
    rintro ⟨p⟩
    refine Quotient.sound (s := xSetoid f P) ?_
    change p.2.1.xPointEquiv P ((c.xPointEquiv P).symm (c.xPointEquiv P _)) = _
    rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  right_inv x := Equiv.apply_symm_apply _ _

/-- The bijection of `A(ℝ>0)` with `I → ℝ` at the end of a feed cluster transformation `c`:
the logarithms of the coordinates in the torus at the end of `c`. -/
noncomputable def aLogEquiv (c : ClusterTransformation f g) :
    aPoints f {x : ℝ // 0 < x} ≃ (I → ℝ) :=
  (c.aChart {x : ℝ // 0 < x}).trans (logCoordinates I)

/-- The bijection of `X(ℝ>0)` with `I → ℝ` at the end of a feed cluster transformation `c`:
the logarithms of the coordinates in the torus at the end of `c`. -/
noncomputable def xLogEquiv (c : ClusterTransformation f g) :
    xPoints f {x : ℝ // 0 < x} ≃ (I → ℝ) :=
  (c.xChart {x : ℝ // 0 < x}).trans (logCoordinates I)

end ClusterTransformation

variable (f)

/-- The topology of `A(ℝ>0)`: the one for which the logarithms of the coordinates of the torus
of the feed `f` itself give a homeomorphism with `I → ℝ`. -/
noncomputable instance ensemblePoints.aPoints.instTopologicalSpace :
    TopologicalSpace (aPoints f {x : ℝ // 0 < x}) :=
  TopologicalSpace.induced (ClusterTransformation.nil (f := f)).aLogEquiv inferInstance

/-- The topology of `X(ℝ>0)`: the one for which the logarithms of the coordinates of the torus
of the feed `f` itself give a homeomorphism with `I → ℝ`. -/
noncomputable instance ensemblePoints.xPoints.instTopologicalSpace :
    TopologicalSpace (xPoints f {x : ℝ // 0 < x}) :=
  TopologicalSpace.induced (ClusterTransformation.nil (f := f)).xLogEquiv inferInstance

instance ensemblePoints.aPoints.instNonempty : Nonempty (aPoints f {x : ℝ // 0 < x}) :=
  ⟨(ClusterTransformation.nil.aLogEquiv).symm 0⟩

instance ensemblePoints.xPoints.instNonempty : Nonempty (xPoints f {x : ℝ // 0 < x}) :=
  ⟨(ClusterTransformation.nil.xLogEquiv).symm 0⟩

/-- The logarithms of the coordinates of the torus of the feed `f` give an open embedding, a
homeomorphism, of `A(ℝ>0)` to `I → ℝ`. -/
theorem isOpenEmbedding_aLogEquiv_nil :
    Topology.IsOpenEmbedding (ClusterTransformation.nil (f := f)).aLogEquiv :=
  ((ClusterTransformation.nil (f := f)).aLogEquiv.toHomeomorphOfIsInducing
    ⟨rfl⟩).isOpenEmbedding

/-- The logarithms of the coordinates of the torus of the feed `f` give an open embedding, a
homeomorphism, of `X(ℝ>0)` to `I → ℝ`. -/
theorem isOpenEmbedding_xLogEquiv_nil :
    Topology.IsOpenEmbedding (ClusterTransformation.nil (f := f)).xLogEquiv :=
  ((ClusterTransformation.nil (f := f)).xLogEquiv.toHomeomorphOfIsInducing
    ⟨rfl⟩).isOpenEmbedding

/-- The charted space structure of `A(ℝ>0)`, modelled on `I → ℝ`: the atlas of the one chart
given by the logarithms of the coordinates of the torus of the feed `f`. -/
noncomputable instance ensemblePoints.aPoints.instChartedSpace :
    ChartedSpace (I → ℝ) (aPoints f {x : ℝ // 0 < x}) :=
  (isOpenEmbedding_aLogEquiv_nil f).singletonChartedSpace

/-- The charted space structure of `X(ℝ>0)`, modelled on `I → ℝ`: the atlas of the one chart
given by the logarithms of the coordinates of the torus of the feed `f`. -/
noncomputable instance ensemblePoints.xPoints.instChartedSpace :
    ChartedSpace (I → ℝ) (xPoints f {x : ℝ // 0 < x}) :=
  (isOpenEmbedding_xLogEquiv_nil f).singletonChartedSpace

end Charts

section Diffeomorph

variable {I : Type u} [Fintype I] {f g : RationalFeed I}

/-- The set `A(ℝ>0)` is a smooth real manifold. -/
instance ensemblePoints.aPoints.instIsManifold :
    IsManifold 𝓘(ℝ, I → ℝ) ∞ (aPoints f {x : ℝ // 0 < x}) :=
  (isOpenEmbedding_aLogEquiv_nil f).isManifold_singleton

/-- The set `X(ℝ>0)` is a smooth real manifold. -/
instance ensemblePoints.xPoints.instIsManifold :
    IsManifold 𝓘(ℝ, I → ℝ) ∞ (xPoints f {x : ℝ // 0 < x}) :=
  (isOpenEmbedding_xLogEquiv_nil f).isManifold_singleton

namespace ClusterTransformation

/-- The logarithms of the coordinates in the torus at the end of any feed cluster
transformation are a smooth map from `A(ℝ>0)` to `I → ℝ` with a smooth inverse. -/
theorem contMDiff_aLogEquiv (c : ClusterTransformation f g) :
    ContMDiff 𝓘(ℝ, I → ℝ) 𝓘(ℝ, I → ℝ) ∞ c.aLogEquiv ∧
      ContMDiff 𝓘(ℝ, I → ℝ) 𝓘(ℝ, I → ℝ) ∞ c.aLogEquiv.symm := by
  refine ⟨?_, ContMDiff.of_comp_isOpenEmbedding (isOpenEmbedding_aLogEquiv_nil f) ?_⟩
  · have h : ⇑c.aLogEquiv = (logCoordinates I ∘ c.aPointEquiv {x : ℝ // 0 < x} ∘
        (logCoordinates I).symm) ∘ (nil (f := f)).aLogEquiv := by
      funext p
      obtain ⟨y, rfl⟩ := (nil (f := f)).aLogEquiv.symm.surjective p
      simp only [Function.comp_apply, Equiv.apply_symm_apply]
      rfl
    rw [h]
    exact (contDiff_aPointEquiv c).1.contMDiff.comp
      (contMDiff_isOpenEmbedding (isOpenEmbedding_aLogEquiv_nil f))
  · have h : ⇑(nil (f := f)).aLogEquiv ∘ ⇑c.aLogEquiv.symm =
        logCoordinates I ∘ (c.aPointEquiv {x : ℝ // 0 < x}).symm ∘ (logCoordinates I).symm := by
      funext y
      rfl
    rw [h]
    exact (contDiff_aPointEquiv c).2.contMDiff

/-- The logarithms of the coordinates in the torus at the end of any feed cluster
transformation are a smooth map from `X(ℝ>0)` to `I → ℝ` with a smooth inverse. -/
theorem contMDiff_xLogEquiv (c : ClusterTransformation f g) :
    ContMDiff 𝓘(ℝ, I → ℝ) 𝓘(ℝ, I → ℝ) ∞ c.xLogEquiv ∧
      ContMDiff 𝓘(ℝ, I → ℝ) 𝓘(ℝ, I → ℝ) ∞ c.xLogEquiv.symm := by
  refine ⟨?_, ContMDiff.of_comp_isOpenEmbedding (isOpenEmbedding_xLogEquiv_nil f) ?_⟩
  · have h : ⇑c.xLogEquiv = (logCoordinates I ∘ c.xPointEquiv {x : ℝ // 0 < x} ∘
        (logCoordinates I).symm) ∘ (nil (f := f)).xLogEquiv := by
      funext p
      obtain ⟨y, rfl⟩ := (nil (f := f)).xLogEquiv.symm.surjective p
      simp only [Function.comp_apply, Equiv.apply_symm_apply]
      rfl
    rw [h]
    exact (contDiff_xPointEquiv c).1.contMDiff.comp
      (contMDiff_isOpenEmbedding (isOpenEmbedding_xLogEquiv_nil f))
  · have h : ⇑(nil (f := f)).xLogEquiv ∘ ⇑c.xLogEquiv.symm =
        logCoordinates I ∘ (c.xPointEquiv {x : ℝ // 0 < x}).symm ∘ (logCoordinates I).symm := by
      funext y
      rfl
    rw [h]
    exact (contDiff_xPointEquiv c).2.contMDiff

/-- The diffeomorphism `α : A(ℝ>0) → ℝ^I` of the set of positive real points of the cluster
`A`-space of a feed `i = (I, ε, d)`, for the feed at the end of a feed cluster transformation
`c` from `i`: it carries the class of the point with the coordinates `a j` of the feed
`A`-torus at the end of `c` to `j ↦ log (a j)`.  Here `A(ℝ>0)` is a smooth real manifold, with
the topology and the one chart given by the `α` of the feed `i` itself, and `α` is a
diffeomorphism for every `c`. -/
noncomputable def aLogChart (c : ClusterTransformation f g) :
    aPoints f {x : ℝ // 0 < x} ≃ₘ^∞⟮𝓘(ℝ, I → ℝ), 𝓘(ℝ, I → ℝ)⟯ (I → ℝ) :=
  ⟨c.aLogEquiv, (contMDiff_aLogEquiv c).1, (contMDiff_aLogEquiv c).2⟩

/-- The diffeomorphism `β : X(ℝ>0) → ℝ^I` of the set of positive real points of the cluster
`X`-space of a feed `i = (I, ε, d)`, for the feed at the end of a feed cluster transformation
`c` from `i`: it carries the class of the point with the coordinates `x j` of the feed
`X`-torus at the end of `c` to `j ↦ log (x j)`.  Here `X(ℝ>0)` is a smooth real manifold, with
the topology and the one chart given by the `β` of the feed `i` itself, and `β` is a
diffeomorphism for every `c`. -/
noncomputable def xLogChart (c : ClusterTransformation f g) :
    xPoints f {x : ℝ // 0 < x} ≃ₘ^∞⟮𝓘(ℝ, I → ℝ), 𝓘(ℝ, I → ℝ)⟯ (I → ℝ) :=
  ⟨c.xLogEquiv, (contMDiff_xLogEquiv c).1, (contMDiff_xLogEquiv c).2⟩

end ClusterTransformation

end Diffeomorph

section Ensemble

variable {I : Type u} [Fintype I]

/-- The positive real and the tropical points of the cluster ensemble of a feed
`i = (I, ε, d)`.  For a semifield `P` the sets `A(P)` and `X(P)` of points with values in `P`
are glued from the sets `I → P` of points of the feed `A`-tori and of the feed `X`-tori of the
feeds reached from `i`, along the bijections that the feed cluster transformations give; they
are `Cluster.RationalFeed.ensemblePoints.aPoints` and
`Cluster.RationalFeed.ensemblePoints.xPoints`.  The data are the following.

* Positive real points: `P` is the semifield of positive real numbers, and `A(ℝ>0)` and
  `X(ℝ>0)` are smooth real manifolds.  For every feed `i'` on `I` and every feed cluster
  transformation `c` from `i` to `i'`, the first component gives the diffeomorphisms
  `α : A(ℝ>0) → ℝ^I` and `β : X(ℝ>0) → ℝ^I` whose coordinates are the logarithms `log A_k` and
  `log X_k` of the cluster coordinates of `i'`.
* The second component is the map `p : A(ℝ>0) → X(ℝ>0)` given in the torus of each feed by the
  monomial map `p^* X_k = ∏_j A_j ^ ε_kj`.
* Tropical points: for a linearly ordered commutative group `𝔸`, such as `ℤ`, `ℚ` or `ℝ`, the
  tropical semifield `𝔸^t` is `Tropical 𝔸ᵒᵈ`, in which the product is the sum of `𝔸` and the
  sum is the maximum, and `A(𝔸^t)` and `X(𝔸^t)` are the sets of tropical points; the third
  component is the map `p : A(𝔸^t) → X(𝔸^t)` between them.

See more: fock-goncharov-cluster-ensembles p.12
See more: fock-goncharov-cluster-ensembles p.12
Convention: the seed `i` of the source is a feed reached from the given feed by a feed cluster transformation `c`, one torus for each `c`, so `α` and `β` depend on `c`; a semifield is a `ClusterAlgebra.CoefficientSemifield`; the map `p` on tropical points is added to the source's data. -/
noncomputable def ensemblePoints (f : RationalFeed I) :
    (∀ g : RationalFeed I, ClusterTransformation f g →
        (aPoints f {x : ℝ // 0 < x} ≃ₘ^∞⟮𝓘(ℝ, I → ℝ), 𝓘(ℝ, I → ℝ)⟯ (I → ℝ)) ×
          (xPoints f {x : ℝ // 0 < x} ≃ₘ^∞⟮𝓘(ℝ, I → ℝ), 𝓘(ℝ, I → ℝ)⟯ (I → ℝ))) ×
      (aPoints f {x : ℝ // 0 < x} → xPoints f {x : ℝ // 0 < x}) ×
        (∀ (𝔸 : Type) [AddCommGroup 𝔸] [LinearOrder 𝔸] [IsOrderedAddMonoid 𝔸],
          aPoints f (Tropical 𝔸ᵒᵈ) → xPoints f (Tropical 𝔸ᵒᵈ)) :=
  (fun _ c => (c.aLogChart, c.xLogChart), pointMap f {x : ℝ // 0 < x},
    fun 𝔸 _ _ _ => pointMap f (Tropical 𝔸ᵒᵈ))

end Ensemble

end Cluster.RationalFeed
