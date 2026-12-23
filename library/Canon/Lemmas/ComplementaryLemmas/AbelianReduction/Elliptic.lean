import Canon.Lemmas.ComplementaryLemmas.AbelianReduction.Basic
import Canon.Lemmas.FurtherNotions.EllipticCurve.Weierstrass

/-!
# The reductions of an elliptic curve

An elliptic curve in Weierstrass form over a ring `R` is an abelian scheme.  A solution `(x, y)` of
its equation is a point whose reduction modulo every power of `p` is not the unit, unless `p` is a
unit of `R`.  The curve `y² = x³ - x` with the point `(0, 0)` is an example if `2` is a unit.

## Main definitions

* `ComplementaryLemmas.AbelianReduction.reductionPoint`: the reduction of a point of a group scheme.
* `ComplementaryLemmas.AbelianReduction.cubic`: the curve `y² = x³ - x`.

## Main results

* `ComplementaryLemmas.AbelianReduction.exists_isAbelianScheme_curve`: elliptic curves are abelian schemes.
* `ComplementaryLemmas.AbelianReduction.exists_cubic`: `y² = x³ - x` is an abelian scheme of relative
  dimension one with a point whose reductions are not the unit.
-/

universe u

open CategoryTheory hiding Projective
open Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open FurtherNotions.WeierstrassScheme
open WeierstrassCurve (Projective)
open scoped Obj WeierstrassCurve.Projective

noncomputable section

namespace ComplementaryLemmas.AbelianReduction

variable {R : Type u} [CommRing R]

/-- An elliptic curve in Weierstrass form is an abelian scheme with unit the zero section. -/
theorem exists_isAbelianScheme_curve (W : Projective R) [W.IsElliptic] :
    ∃ g : GrpObj (curve W), g.one = zeroSection W ∧ IsAbelianScheme (curve W) := by
  obtain ⟨g, hg⟩ := exists_grpObj W
  have h := smoothOfRelativeDimension_structureMap W
  exact ⟨g, hg, { toSmooth := h.smooth
                  toIsProper := isProper_structureMap W
                  toGeometricallyConnected := geometricallyConnected_structureMap W }⟩

section Point

variable (p : ℕ) {A : Over (Spec (.of R))}

/-- The reduction of a point of a scheme over `R` modulo `pⁿ⁺¹`. -/
def reductionPoint (a : 𝟙_ (Over (Spec (.of R))) ⟶ A) (n : ℕ) :
    𝟙_ (Over (Spec (.of (R ⧸ Ideal.span {(p : R) ^ (n + 1)})))) ⟶ reduction p A n :=
  Functor.LaxMonoidal.ε (Over.pullback _) ≫ (Over.pullback _).map a

/-- The reduction of the unit is the unit. -/
theorem reductionPoint_one [GrpObj A] (n : ℕ) : reductionPoint p (η : _ ⟶ A) n = η := rfl

/-- The reduction of a point, as a point of the scheme over `R`. -/
theorem reductionPoint_left_fst (a : 𝟙_ (Over (Spec (.of R))) ⟶ A) (n : ℕ) :
    (reductionPoint p a n).left ≫ pullback.fst A.hom _ = Spec.map (CommRingCat.ofHom
      (Ideal.Quotient.mk (Ideal.span {(p : R) ^ (n + 1)}))) ≫ a.left := by
  change ((Functor.LaxMonoidal.ε (Over.pullback _)).left ≫ ((Over.pullback _).map a).left) ≫ _ = _
  rw [Category.assoc, Over.ε_pullback_left, IsIso.inv_comp_eq]
  exact (pullback.lift_fst _ _ _).trans ((congrArg (· ≫ a.left)
    ((Category.comp_id _).symm.trans pullback.condition)).trans (Category.assoc _ _ _))

end Point

section Solution

variable (W : Projective R) {x y : R}

/-- A solution of a Weierstrass equation is a point of the curve. -/
theorem exists_solutionPoint (h : (W⁄R).Equation ![x, y, 1]) :
    ∃ a : 𝟙_ (Over (Spec (.of R))) ⟶ curve W, HasCoord W a.left ![x, y, 1] := by
  obtain ⟨a, ha⟩ := exists_hasCoord (i := 1) h isUnit_one
  exact ⟨Over.homMk a (ha.comp_structureMap.trans (Spec.map_id (.of R))), ha⟩

/-- The reductions of a solution differ from those of the zero section. -/
theorem reductionPoint_ne_zeroSection (p : ℕ) (hp : ¬ IsUnit (p : R))
    {a : 𝟙_ (Over (Spec (.of R))) ⟶ curve W} (ha : HasCoord W a.left ![x, y, 1]) (n : ℕ) :
    reductionPoint p a n ≠ reductionPoint p (zeroSection W) n := by
  intro h
  let B := R ⧸ Ideal.span {(p : R) ^ (n + 1)}
  have : Nontrivial B := Ideal.Quotient.nontrivial_iff.2 fun h => hp
    (isUnit_of_dvd_one ((dvd_pow_self _ n.succ_ne_zero).trans
      (Ideal.mem_span_singleton.1 ((Ideal.eq_top_iff_one _).1 h))))
  have h₁ := ha.map (Algebra.ofId R B)
  have h₂ := (hasCoord_zeroSection W).map (Algebra.ofId R B)
  have h₃ := (reductionPoint_left_fst p a n).symm.trans
    ((congrArg (fun b => b.left ≫ pullback.fst _ _) h).trans
      (reductionPoint_left_fst p (zeroSection W) n))
  obtain ⟨b, -, hb⟩ := h₂.exists_smul ((congrArg (HasCoord W · _) h₃).mp h₁)
  exact one_ne_zero (α := B) (by simpa using congrFun hb 2)

end Solution

/-- The Weierstrass equation `y² = x³ - x`. -/
def cubic (R : Type u) [CommRing R] : Projective R := ⟨0, 0, 0, -1, 0⟩

/-- The curve `y² = x³ - x` is an elliptic curve if `2` is a unit. -/
theorem isElliptic_cubic (h : IsUnit (2 : R)) : (cubic R).IsElliptic := ⟨by
  have : (cubic R).Δ = 2 ^ 6 := by
    simp [cubic, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  exact this ▸ h.pow 6⟩

/-- Over a ring in which `2` is a unit and `p` is not, the curve `y² = x³ - x` is an abelian scheme
of relative dimension one, and the reductions of its point `(0, 0)` modulo the powers of `p` are not
the unit. -/
theorem exists_cubic (h : IsUnit (2 : R)) (p : ℕ) (hp : ¬ IsUnit (p : R)) :
    ∃ (A : Over (Spec (.of R))) (_ : GrpObj A) (a : 𝟙_ (Over (Spec (.of R))) ⟶ A),
      IsAbelianScheme A ∧ SmoothOfRelativeDimension 1 A.hom ∧ ∀ n, reductionPoint p a n ≠ η := by
  have := isElliptic_cubic h
  obtain ⟨g, hg, hA⟩ := exists_isAbelianScheme_curve (cubic R)
  obtain ⟨a, ha⟩ := exists_solutionPoint (cubic R) (x := 0) (y := 0)
    (by simp [equation_algebra_iff, cubic])
  refine ⟨curve (cubic R), g, a, hA, smoothOfRelativeDimension_structureMap _, fun n h => ?_⟩
  refine reductionPoint_ne_zeroSection (cubic R) p hp ha n (h.trans ?_)
  rw [← hg]
  rfl

end ComplementaryLemmas.AbelianReduction
