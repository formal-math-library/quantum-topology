/-
Topological field theories of dimension 0|1 over a manifold.
-/
import Canon.Supergeometry.Concordance

/-!
# Topological field theories of dimension `0|1`

A family of closed supermanifolds of dimension `0|1` over `S` is locally a union of copies of
`S × ℝ^{0|1}`.  These have Euclidean structures, which differ by dilations.  A Euclidean theory
respects the isometries `θ ↦ η ± θ` of the odd line, a topological one all its diffeomorphisms
`θ ↦ η + a θ`, and so does not depend on the Euclidean structure.

## Main definitions

* `FurtherTheorems.StolzTeichner.dilate P a`: the family `P` with the odd coordinate multiplied by `a`.
* `FurtherTheorems.StolzTeichner.TopologicalTheory n I X`: topological field theories of degree `n`.
* `FurtherTheorems.StolzTeichner.TopologicalTheory.IsConcordant`: their concordance.
-/

open CategoryTheory Supermanifold TopologicalSpace
open SuperCommAlgebra (ThetaPair)
open scoped Manifold ContDiff

noncomputable section

universe u

namespace FurtherTheorems.StolzTeichner

/-- The substitution `θ ↦ a θ` in `A[θ]`, for an even element `a`. -/
def dilation {A : SuperCommAlgebra.{u}} (a : A) (ha : A.parity a = a) :
    SuperCommAlgebra.Hom A.adjoinOdd A.adjoinOdd where
  toFun x := ThetaPair.mk (ThetaPair.const x) (a * ThetaPair.coeff x)
  map_one' := ThetaPair.ext rfl (mul_zero a)
  map_mul' x y := ThetaPair.ext rfl (by
    change a * (ThetaPair.coeff x * ThetaPair.const y +
      A.parity (ThetaPair.const x) * ThetaPair.coeff y) =
      a * ThetaPair.coeff x * ThetaPair.const y +
        A.parity (ThetaPair.const x) * (a * ThetaPair.coeff y)
    rw [mul_add, mul_assoc, ← mul_assoc (A.parity _) a, ← A.even_comm a _ ha, mul_assoc])
  map_zero' := ThetaPair.ext rfl (mul_zero a)
  map_add' x y := ThetaPair.ext rfl (mul_add a _ _)
  commutes' r := ThetaPair.ext rfl (mul_zero a)
  map_parity x := ThetaPair.ext rfl (by
    change a * -A.parity (ThetaPair.coeff x) = -A.parity (a * ThetaPair.coeff x)
    rw [map_mul, ha, mul_neg])

theorem parity_restrict {S : Supermanifold.{u}} {a : S.functions ⊤}
    (ha : (S.functions ⊤).parity a = a) (U : Opens S.space) :
    (S.functions U).parity (S.restrict le_top a) = S.restrict le_top a :=
  ((S.restrict le_top).map_parity a).symm.trans (congrArg _ ha)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-- The composite of a map `P : S × ℝ^{0|1} → X` with the dilation `θ ↦ a θ` of the odd line, for an
even function `a` on `S`. -/
def dilate {S : Supermanifold.{u}} (P : OddPath I X S) (a : S.functions ⊤)
    (ha : (S.functions ⊤).parity a = a) : OddPath I X S where
  toContinuousMap := P.toContinuousMap
  pullback V := (dilation _ (parity_restrict ha _)).toAlgHom.comp (P.pullback V)
  parity_pullback V f := ((dilation _ (parity_restrict ha _)).map_parity _).symm.trans
    (congrArg _ (P.parity_pullback V f))
  pullback_restrict h f := by
    have hr : S.restrict le_top a =
        S.restrict (OrderHomClass.mono (Opens.comap P.toContinuousMap) h) (S.restrict le_top a) :=
      (S.restrict_restrict _ _ a).symm
    have e := P.pullback_restrict h f
    have e₀ := congrArg ThetaPair.const e
    refine ThetaPair.ext e₀ ?_
    change S.restrict le_top a * ThetaPair.coeff (P.pullback _ (restrictFunction I h f)) =
      (S.restrict _).toAlgHom (S.restrict le_top a * ThetaPair.coeff (P.pullback _ f))
    rw [map_mul]
    exact congrArg₂ (· * ·) hr (congrArg ThetaPair.coeff e)

/-- A `0|1`-dimensional **topological field theory** of degree `n` over `X`: it respects all
diffeomorphisms of families of closed supermanifolds with a map to `X`, and not their isometries
only.  Its values are the functions of families that are natural for all morphisms of families, in
which no Euclidean structure occurs, by
`FurtherTheorems.StolzTeichner.exists_topologicalTheory_onPath_iff`.

So it has the values of a Euclidean theory, and composing a connected family `S × ℝ^{0|1} → X` with
the dilation by an invertible even function `a` on `S` multiplies the value by `a ^ n`.

See more: stolz-teichner-supersymmetric-field-theories p.8
See more: stolz-teichner-supersymmetric-field-theories p.9
See more: stolz-teichner-supersymmetric-field-theories p.10
Convention: in the twist of degree `n` the diffeomorphism `θ ↦ η + a θ` acts by `a ^ n`, which for isometries is the twist of Euclidean theories; every diffeomorphism is a dilation followed by an isometry, so the law for dilations is the one that Euclidean theories lack. Families are given with a Euclidean structure, which locally on the parameters every family has; the law makes the values independent of it. -/
structure TopologicalTheory (n : ℤ) (I : ModelWithCorners ℝ E H) (X : Type u) [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I ∞ X] extends EuclideanFieldTheory n I X where
  value_dilate : ∀ (S : Supermanifold.{u}) (P : OddPath I X S) (a : (S.functions ⊤)ˣ)
    (ha : (S.functions ⊤).parity a = a),
    toEuclideanFieldTheory.onPath (dilate P a ha) =
      (a ^ n : (S.functions ⊤)ˣ) * toEuclideanFieldTheory.onPath P

/-- Two topological field theories `Φ₀`, `Φ₁` of degree `n` over `X` are concordant if a topological
field theory `Θ` of degree `n` over `X × ℝ` has `i₀^* Θ` isomorphic to `Φ₀` and `i₁^* Θ` isomorphic
to `Φ₁`, for the inclusions `i_t : x ↦ (x, t)`.

See more: stolz-teichner-supersymmetric-field-theories p.10
Convention: the ends are the slices at the times `0` and `1`, as for Euclidean theories. -/
def TopologicalTheory.IsConcordant {n : ℤ} (Φ₀ Φ₁ : TopologicalTheory n I X) : Prop :=
  ∃ Θ : TopologicalTheory n (I.prod 𝓘(ℝ)) (X × ℝ),
    Nonempty (Θ.pullback (EuclideanFieldTheory.slice I X 0) ≅ Φ₀.toEuclideanFieldTheory) ∧
      Nonempty (Θ.pullback (EuclideanFieldTheory.slice I X 1) ≅ Φ₁.toEuclideanFieldTheory)

end FurtherTheorems.StolzTeichner
