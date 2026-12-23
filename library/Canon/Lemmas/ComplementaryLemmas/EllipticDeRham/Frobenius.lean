import Canon.Lemmas.ComplementaryLemmas.Crystalline.StructureSheaf
import Canon.Lemmas.ComplementaryLemmas.EllipticDeRham.Cohomology

/-!
# The Frobenius on the first cohomology of the structure sheaf of an elliptic curve
-/

universe u

open CategoryTheory hiding Projective
open AlgebraicGeometry AbelianScheme
open WeierstrassCurve (Projective)
open FurtherNotions.WeierstrassScheme ComplementaryLemmas.DeRham

noncomputable section

namespace ComplementaryLemmas.EllipticDeRham

attribute [local instance] sectionsAlgebra

/-- The square of `x ^ 2 / y` is `a₁ x ^ 2 / y`, up to functions on the charts. -/
theorem exists_mixed_sq_eq {R : Type u} [CommRing R] (W : Projective R) :
    ∃ (a : ChartRing W 1) (a' : ChartRing W 2),
      mixed W ^ 2 = W.a₁ • mixed W + restrict W 0 a + restrict W 1 a' := by
  let s := chartCoord W 1 0
  let t := chartCoord W 1 2
  refine ⟨algebraMap R _ W.a₃ * s - algebraMap R _ W.a₂ * (1 + algebraMap R _ W.a₁ * s +
    algebraMap R _ W.a₃ * t - algebraMap R _ W.a₂ * s ^ 2 - algebraMap R _ W.a₄ * (s * t) -
      algebraMap R _ W.a₆ * t ^ 2) - algebraMap R _ W.a₄ * s ^ 2 - algebraMap R _ W.a₆ * (s * t),
    chartCoord W 2 0, ?_⟩
  have h := (equation_algebra_iff W _).1 (equation_overlapCoord W 2 1)
  have h0 := overlapCoord'_mul W 2 1 0
  have h2 := overlapCoord'_mul W 2 1 2
  rw [overlapCoord_self] at h2 h
  have hc (r : R) : restrict W 0 (algebraMap R (ChartRing W 1) r) = algebraMap R _ r :=
    (restrict W 0).commutes r
  simp only [s, t, map_sub, map_add, map_mul, map_pow, map_one, restrict_zero, restrict_one, hc,
    Algebra.smul_def, mixed]
  have h0 : overlapCoord' W 2 1 0 = overlapCoord W 2 1 0 * overlapCoord' W 2 1 2 := by
    rw [← h0]
    linear_combination -overlapCoord' W 2 1 0 * h2
  rw [h0]
  generalize overlapCoord W 2 1 0 = X, overlapCoord W 2 1 1 = Y, overlapCoord' W 2 1 2 = t at *
  generalize algebraMap R (OverlapRing W 2 1) W.a₁ = a₁, algebraMap R (OverlapRing W 2 1) W.a₂ = a₂,
    algebraMap R (OverlapRing W 2 1) W.a₃ = a₃, algebraMap R (OverlapRing W 2 1) W.a₄ = a₄,
    algebraMap R (OverlapRing W 2 1) W.a₆ = a₆ at *
  linear_combination (a₂ * t ^ 2 - X * t ^ 2) * h + (X * (Y * t + 1) + a₁ * X ^ 2 * t +
    a₃ * X * t - a₂ * (Y * t + 1) - a₂ * a₁ * X * t - a₂ * a₃ * t) * h2

/-- The square of `x ^ 2 / y` on the common part of the charts. -/
theorem exists_mixedSection_sq_eq {R : Type u} [CommRing R] (W : Projective R) :
    ∃ (g₀ : Γ((curve W).left, (chartOpen W 0).1)) (g₁ : Γ((curve W).left, (chartOpen W 1).1)),
      mixedSection W ^ 2 = W.a₁ • mixedSection W + restrictSections (curve W) inf_le_right g₁ -
        restrictSections (curve W) inf_le_left g₀ := by
  obtain ⟨a, a', h⟩ := exists_mixed_sq_eq W
  refine ⟨(chartFunctions W 0).symm (-a), (chartFunctions W 1).symm a',
    (overlapFunctions W).injective ?_⟩
  rw [map_sub, map_add, map_smul, overlapFunctions_restrictSections W 0,
    overlapFunctions_restrictSections W 1, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply,
    map_pow, mixedSection, AlgEquiv.apply_symm_apply, h, map_neg]
  abel

/-- **The Frobenius in characteristic two.** The first cohomology of the structure sheaf of a
Weierstrass curve has a basis `b` that the Frobenius takes to `a₁ b`. -/
theorem exists_powerOne_eq {k : Type u} [Field k] [CharP k 2] (W : Projective k) :
    ∃ b : CechCohomologyOne (curve W) fun V : (curve W).left.affineOpens => V.1,
      (Function.Bijective fun r : k => r • b) ∧
        Crystalline.powerOne (p := 2) (curve W) _ b = W.a₁ • b := by
  obtain ⟨f, hf, g₀, g₁, h⟩ := exists_cechOne_eq_zero
    (U := fun V : (curve W).left.affineOpens => V.1) (sup_chartOpen W) (fun V => V.2)
    (mixedSection W)
  let c : LinearMap.ker (cechOne (curve W) fun V : (curve W).left.affineOpens => V.1) :=
    ⟨f, LinearMap.mem_ker.2 hf⟩
  refine ⟨CechCohomologyOne.mk _ _ c, ?_, ?_⟩
  · obtain ⟨e⟩ := nonempty_linearEquiv_cechCohomologyOne W
    obtain ⟨r, hr⟩ := e.surjective (CechCohomologyOne.mk _ _ c)
    have hr0 : r ≠ 0 := by
      rintro rfl
      obtain ⟨g, hg⟩ := (CechCohomologyOne.mk_eq_zero _ _ c).1 (hr.symm.trans e.map_zero)
      have hg : restrictSections (curve W) inf_le_right (g (chartOpen W 1)) -
        restrictSections (curve W) inf_le_left (g (chartOpen W 0)) =
          f (chartOpen W 0) (chartOpen W 1) := congrFun (congrFun hg _) _
      refine one_ne_zero (eq_zero_of_smul_mixedSection (W := W) (r := 1)
        (g₀ := g (chartOpen W 0) - g₀) (g₁ := g (chartOpen W 1) - g₁) ?_)
      rw [one_smul, map_sub, map_sub, sub_sub_sub_comm, hg, h]
      abel
    convert e.bijective.comp (Equiv.mulRight₀ r hr0).bijective using 2 with s
    exact (congrArg (s • ·) hr.symm).trans (e.map_smul s r).symm
  · obtain ⟨a₀, a₁, ha⟩ := exists_mixedSection_sq_eq W
    let c' := Crystalline.powerCocycles (p := 2) _ _ c
    refine sub_eq_zero.1 ((CechCohomologyOne.mk_eq_zero _ _ (c' - W.a₁ • c)).2 ?_)
    obtain ⟨g, ⟨hg, -, -⟩, -⟩ := existsUnique_cechZero_eq
      (U := fun V : (curve W).left.affineOpens => V.1) (sup_chartOpen W)
      (LinearMap.mem_ker.1 (c' - W.a₁ • c).2)
      (g₀ := Crystalline.Thickening.powHom (k := k) 2 _ g₀ + a₀ - W.a₁ • g₀)
      (g₁ := Crystalline.Thickening.powHom (k := k) 2 _ g₁ + a₁ - W.a₁ • g₁) (by
        change _ = Crystalline.Thickening.powHom (k := k) 2 _ (f _ _) - W.a₁ • f _ _
        have hm : Crystalline.Thickening.powHom (k := k) 2 _ (mixedSection W) = _ := ha
        simp only [h, map_sub, map_add, hm, map_smul, Crystalline.restrictSections_powHom, smul_sub,
          smul_add]
        abel)
    exact ⟨g, hg⟩

end ComplementaryLemmas.EllipticDeRham
