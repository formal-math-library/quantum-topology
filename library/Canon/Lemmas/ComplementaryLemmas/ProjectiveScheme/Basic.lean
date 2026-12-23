/-
The projective scheme of a homogeneous ideal.
-/
import Canon.Lemmas.ComplementaryLemmas.ProjectiveScheme.Chart
import Canon.Lemmas.ComplementaryLemmas.ProjectiveScheme.Grading
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Projective schemes over a ring

The zero locus in projective space over a ring `R` of a homogeneous ideal, as a proper scheme over
`R`.  The part where a coordinate does not vanish is the spectrum of the quotient of the coordinate
ring in which this coordinate is one.

## Main definitions

* `ComplementaryLemmas.ProjectiveScheme.scheme`, `ComplementaryLemmas.ProjectiveScheme.hom`.
* `ComplementaryLemmas.ProjectiveScheme.chart`.

## Main statements

* `ComplementaryLemmas.ProjectiveScheme.exists_chart`: the charts cover the scheme.
-/

open AlgebraicGeometry CategoryTheory MvPolynomial

noncomputable section

universe u

namespace ComplementaryLemmas.ProjectiveScheme

attribute [local instance] MvPolynomial.gradedAlgebra

variable {σ : Type} {R : Type u} [CommRing R] (I : HomogeneousIdeal (homogeneousSubmodule σ R))

/-- The zero locus of a homogeneous ideal in projective space. -/
abbrev scheme : Scheme.{u} :=
  Proj (quotientGrading I)

/-- The structure morphism of a projective scheme. -/
def hom : scheme I ⟶ Spec (.of R) :=
  Proj.toSpecZero (quotientGrading I) ≫
    Spec.map (CommRingCat.ofHom (algebraMap R (quotientGrading I 0)))

/-- The functions on the part where a coordinate does not vanish. -/
def ChartRing (j : σ) : Type u :=
  (MvPolynomial σ R ⧸ I.toIdeal) ⧸ Ideal.span {Ideal.Quotient.mk I.toIdeal (X j) - 1}

instance (j : σ) : CommRing (ChartRing I j) :=
  inferInstanceAs (CommRing ((MvPolynomial σ R ⧸ I.toIdeal) ⧸ Ideal.span _))

instance (j : σ) : Algebra R (ChartRing I j) :=
  inferInstanceAs (Algebra R ((MvPolynomial σ R ⧸ I.toIdeal) ⧸ Ideal.span _))

/-- The homogeneous coordinates on a chart, one of which is one. -/
def coord (j i : σ) : ChartRing I j :=
  Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (X i))

theorem coord_self (j : σ) : coord I j j = 1 :=
  mk_eq_one _

section Lift

variable {I} {B : Type*} [CommRing B] [Algebra R B] {j : σ}

/-- Maps out of the functions on a chart are determined by the coordinates. -/
theorem chart_algHom_ext {f g : ChartRing I j →ₐ[R] B}
    (h : ∀ i, f (coord I j i) = g (coord I j i)) : f = g :=
  Ideal.Quotient.algHom_ext _ (Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext h))

theorem aeval_coord (p : MvPolynomial σ R) :
    aeval (coord I j) p = Ideal.Quotient.mk _ (Ideal.Quotient.mk _ p) := by
  have : aeval (coord I j) = (show _ →ₐ[R] ChartRing I j from
      (Ideal.Quotient.mkₐ R _).comp (Ideal.Quotient.mkₐ R I.toIdeal)) :=
    MvPolynomial.algHom_ext fun i => aeval_X _ i
  exact congrArg (fun f => f p) this

/-- The coordinates on a chart satisfy the equations. -/
theorem aeval_coord_eq_zero {p : MvPolynomial σ R} (hp : p ∈ I) : aeval (coord I j) p = 0 := by
  rw [aeval_coord, Ideal.Quotient.eq_zero_iff_mem.2 hp, map_zero]
  rfl

variable (P : σ → B) (hP : I.toIdeal ≤ RingHom.ker (aeval (R := R) P)) (hj : P j = 1)

/-- A solution of the equations with one coordinate equal to one is a map out of the functions on a
chart. -/
def chartLift : ChartRing I j →ₐ[R] B :=
  Ideal.Quotient.liftₐ _ (Ideal.Quotient.liftₐ _ (aeval P) hP) fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 ha
    have h : Ideal.Quotient.liftₐ I.toIdeal (aeval P) hP (Ideal.Quotient.mk _ (X j)) = 1 :=
      (aeval_X _ _).trans hj
    rw [map_mul, map_sub, h, map_one, sub_self, zero_mul]

theorem chartLift_coord (i : σ) : chartLift P hP hj (coord I j i) = P i :=
  aeval_X _ _

end Lift

theorem mk_X_mem (j : σ) : Ideal.Quotient.mk I.toIdeal (X j) ∈ quotientGrading I 1 :=
  mk_mem_quotientGrading I (isHomogeneous_X R j)

/-- The fractions with a power of a coordinate as denominator are the functions on the chart. -/
def awayChartEquiv (j : σ) :
    HomogeneousLocalization.Away (quotientGrading I) (Ideal.Quotient.mk I.toIdeal (X j)) ≃+*
      ChartRing I j :=
  awayEquiv _ (mk_X_mem I j)

/-- The part of a projective scheme where a coordinate does not vanish. -/
def chart (j : σ) : Spec (.of (ChartRing I j)) ⟶ scheme I :=
  Spec.map (awayChartEquiv I j).toCommRingCatIso.hom ≫
    Proj.awayι (quotientGrading I) _ (mk_X_mem I j) one_pos

instance (j : σ) : IsOpenImmersion (chart I j) :=
  IsOpenImmersion.comp _ _

@[reassoc]
theorem chart_hom (j : σ) :
    chart I j ≫ hom I = Spec.map (CommRingCat.ofHom (algebraMap R (ChartRing I j))) := by
  rw [chart, hom, Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun r => ?_)
  have h : HomogeneousLocalization.fromZeroRingHom (quotientGrading I) _ (algebraMap R _ r) =
      HomogeneousLocalization.Away.mk (quotientGrading I) (mk_X_mem I j) 0
        (algebraMap R _ r) (by
          rw [zero_smul]
          exact SetLike.algebraMap_mem_graded _ r) := by
    refine HomogeneousLocalization.val_injective _ ?_
    rw [HomogeneousLocalization.Away.val_mk]
    refine (HomogeneousLocalization.val_mk _).trans (Localization.mk_eq_mk_iff.2 ?_)
    exact Localization.r_of_eq (by simp)
  exact (congrArg _ h).trans (awayToQuotient_mk _ _ 0 _ _)

theorem exists_chart (x : scheme I) : ∃ j y, chart I j y = x := by
  have h : ⨆ j, Proj.basicOpen (quotientGrading I) (Ideal.Quotient.mk I.toIdeal (X j)) = ⊤ := by
    refine Proj.iSup_basicOpen_eq_top' _ _ (fun j => ⟨1, mk_X_mem I j⟩) (top_le_iff.1 fun y _ => ?_)
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    induction p using MvPolynomial.induction_on with
    | C r => exact Subalgebra.algebraMap_mem _ (algebraMap R (quotientGrading I 0) r)
    | add p q hp hq =>
      rw [map_add]
      exact add_mem (hp trivial) (hq trivial)
    | mul_X p j hp =>
      rw [map_mul]
      exact mul_mem (hp trivial) (Algebra.subset_adjoin ⟨j, rfl⟩)
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1 (h.ge (Set.mem_univ x))
  rw [← Proj.opensRange_awayι (quotientGrading I) _ (mk_X_mem I j) one_pos] at hj
  obtain ⟨y, hy⟩ := hj
  obtain ⟨z, rfl⟩ := (Spec.map (awayChartEquiv I j).toCommRingCatIso.hom).surjective y
  exact ⟨j, z, hy⟩

instance [Finite σ] : IsProper (hom I) := by
  have : IsScalarTower R (quotientGrading I 0) (MvPolynomial σ R ⧸ I.toIdeal) :=
    IsScalarTower.of_algebraMap_eq (S := quotientGrading I 0) fun _ => rfl
  have : Algebra.FiniteType (quotientGrading I 0) (MvPolynomial σ R ⧸ I.toIdeal) :=
    Algebra.FiniteType.of_restrictScalars_finiteType R _ _
  have : Function.Surjective (algebraMap R (quotientGrading I 0)) := by
    rintro ⟨_, p, hp, rfl⟩
    have : p.totalDegree = 0 := Nat.le_zero.1 (IsHomogeneous.totalDegree_le hp)
    exact ⟨p.coeff 0, Subtype.ext (congrArg (Ideal.Quotient.mk I.toIdeal)
      (totalDegree_eq_zero_iff_eq_C.1 this).symm)⟩
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (algebraMap R (quotientGrading I 0)))) :=
    IsClosedImmersion.spec_of_surjective _ this
  exact inferInstanceAs (IsProper (_ ≫ _))

end ComplementaryLemmas.ProjectiveScheme
