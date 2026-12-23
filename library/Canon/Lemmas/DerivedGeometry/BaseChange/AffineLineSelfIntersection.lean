import Canon.Lemmas.DerivedGeometry.BaseChange.PointSelfIntersectionAlgebra
import Canon.Lemmas.DerivedGeometry.BaseChange.PointSelfIntersectionHomology
import Canon.Lemmas.DerivedGeometry.BaseChange.ResolvedPushout
import Mathlib.Algebra.Polynomial.Div

/-!
# The self-intersection of a point of the affine line

Over a field of characteristic zero the fibre product by paths with itself of a point of the affine
line is corepresented by a semifree algebra whose homology is an exterior algebra on one class of
degree one.

## Main results

* `DerivedGeometry.exists_homology_pushout_self_polynomial`: the homology.
* `DerivedGeometry.exists_isStronglyInitial_selfIntersection_affineLine`.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite InfinityCat CommDGAlgCat
open DerivedGeometry.CellExtension

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k] [Algebra ℚ k]

/-- If a semifree algebra `R` has no higher homology and `H₀` of `R` is a polynomial ring in one
variable, the pushout with itself of an extension of `R` resolving the ground field has for homology
an exterior algebra on one class of degree one. -/
theorem exists_homology_pushout_self_polynomial {R : (semifreeAlgebras k).Obj}
    (hR : ∀ n : ℤ, n ≠ 0 → homogeneousCycles R.1 n ≤ homogeneousBoundaries R.1 n)
    (e : R.1.zeroHomology ≃ₐ[k] Polynomial k) (E : CellExtension R.1)
    (q : E.total ⟶ (groundSemifree k).1) (hq : IsHomologyBijective q) :
    (∀ a ∈ homogeneousCycles (semifreePushout E E).1 0,
      a ∉ homogeneousBoundaries (semifreePushout E E).1 0 →
      ∃ a' ∈ homogeneousCycles (semifreePushout E E).1 0,
        a * a' - 1 ∈ homogeneousBoundaries (semifreePushout E E).1 0) ∧
    (∀ n : ℤ, n ≠ 0 → n ≠ 1 → homogeneousCycles (semifreePushout E E).1 n ≤
      homogeneousBoundaries (semifreePushout E E).1 n) ∧
    ∃ z ∈ homogeneousCycles (semifreePushout E E).1 1,
      z ∉ homogeneousBoundaries (semifreePushout E E).1 1 ∧
      ∀ x ∈ homogeneousCycles (semifreePushout E E).1 1,
        ∃ a ∈ homogeneousCycles (semifreePushout E E).1 0,
          x - z * a ∈ homogeneousBoundaries (semifreePushout E E).1 1 := by
  -- the point is the evaluation at a scalar
  let ψ : Polynomial k →ₐ[k] (groundSemifree k).1.zeroHomology :=
    ((zeroHomologyMap q).comp (zeroHomologyMap E.incl)).comp e.symm.toAlgHom
  obtain ⟨r, hr⟩ := algebraMap_zeroHomology_groundSemifree_surjective (ψ Polynomial.X)
  have hψ : ∀ p, ψ p = algebraMap k _ (p.eval r) := by
    intro p
    have h : ψ = (Algebra.ofId k _).comp (Polynomial.aeval r) :=
      Polynomial.algHom_ext (by simpa [Algebra.ofId_apply] using hr.symm)
    rw [h]
    simp [Algebra.ofId_apply]
  have : Nontrivial (groundSemifree k).1.zeroHomology :=
    ⟨⟨1, 0, one_ne_zero_zeroHomology_groundSemifree⟩⟩
  have hq₀ := (bijective_zeroHomologyMap_of_isHomologyBijective hq).1
  refine exists_homology_pushout_self_of_regular hR E q hq
    (t := e.symm (Polynomial.X - Polynomial.C r)) (fun a b hab => ?_) (hq₀ ?_) (fun a ha => ?_)
  · have hab' := congrArg e (show e.symm (Polynomial.X - Polynomial.C r) * a =
      e.symm (Polynomial.X - Polynomial.C r) * b from hab)
    rw [map_mul, map_mul, AlgEquiv.apply_symm_apply] at hab'
    exact e.injective (mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero r) hab')
  · rw [map_zero]
    refine (hψ (Polynomial.X - Polynomial.C r)).trans ?_
    simp
  · have h : ψ (e a) = 0 := by
      show zeroHomologyMap q (zeroHomologyMap E.incl (e.symm (e a))) = 0
      rw [AlgEquiv.symm_apply_apply, ha, map_zero]
    rw [hψ, map_eq_zero_iff _ (algebraMap k _).injective] at h
    obtain ⟨p, hp⟩ := Polynomial.dvd_iff_isRoot.2 h
    refine Ideal.mem_span_singleton'.2 ⟨e.symm p, e.injective ?_⟩
    rw [map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, hp, mul_comm]

/-- **The self-intersection of a point of the affine line.** -/
theorem exists_isStronglyInitial_selfIntersection_affineLine
    (hT : InfinityCat.IsEquivalence (toAnimated k))
    {V : Over (animatedAlgebras k : SSet.{u + 1})} (hV : SSet.leftFibrations V.hom)
    {x : V.left _⦋0⦌} (hx : IsStronglyInitial x)
    (hxB : V.hom.app _ x = (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (nerveEquiv.symm (CommAlgCat.of k (Polynomial k))))
    (o : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ V) :
    ∃ (P : (semifreeAlgebras k).Obj)
      (z : (InfinityCat.pathFibreProduct o o).left _⦋0⦌), IsStronglyInitial z ∧
      (InfinityCat.pathFibreProduct o o).hom.app _ z =
          (toAnimated k).app _ (CoherentNerve.vertexOf P) ∧
      (∀ a ∈ homogeneousCycles P.1 0, a ∉ homogeneousBoundaries P.1 0 →
        ∃ a' ∈ homogeneousCycles P.1 0, a * a' - 1 ∈ homogeneousBoundaries P.1 0) ∧
      (∀ n : ℤ, n ≠ 0 → n ≠ 1 → homogeneousCycles P.1 n ≤ homogeneousBoundaries P.1 n) ∧
      ∃ c ∈ homogeneousCycles P.1 1, c ∉ homogeneousBoundaries P.1 1 ∧
        ∀ b ∈ homogeneousCycles P.1 1, ∃ a ∈ homogeneousCycles P.1 0,
          b - c * a ∈ homogeneousBoundaries P.1 1 := by
  have := animatedAlgebras.quasicategory k
  let B := CommAlgCat.of k (Polynomial k)
  obtain ⟨H, h₀, h₁, hH⟩ := (areNaturallyEquivalent_resolvedPoints_toAnimated k).symm
  have hc : InfinityCat.IsInvertibleEdge (resolutionComponent h₀ h₁ B) :=
    isInvertibleEdge_of_edge_eq (f := SSet.Edge.mk' (SSet.yonedaEquiv
      (CartesianMonoidalCategory.lift (SSet.const (nerveEquiv.symm B :
        (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌)) (𝟙 Δ[1]) ≫ H)))
      (component_eq_app_σ H (nerveEquiv.symm B)) (hH _)
  obtain ⟨x₁, -, hx₁, hx₁p, -⟩ := SSet.leftFibrations.exists_isStronglyInitial_of_invertible hV
    hx hxB (resolutionComponent h₀ h₁ B) hc.nonempty_invStruct
  obtain ⟨E, q, hq, z, hz, hzP⟩ :=
    exists_cellExtension_isStronglyInitial_selfIntersection hT hV hx₁ hx₁p o
  exact ⟨semifreePushout E E, z, hz, hzP, exists_homology_pushout_self_polynomial
    (fun n hn z hz => mem_homogeneousBoundaries_resolvedObj B hn ⟨z, hz⟩)
    (AlgEquiv.ofBijective (resolvedZeroProj B) (bijective_resolvedZeroProj B)) E q hq⟩

end DerivedGeometry

end
