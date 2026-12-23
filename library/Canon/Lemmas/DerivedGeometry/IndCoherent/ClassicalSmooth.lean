import Canon.DerivedGeometry.SchemeAlmostFiniteType
import Canon.Lemmas.DerivedGeometry.CanonicalSheaf.SmoothScheme
import Canon.Lemmas.DerivedGeometry.ClassicalStacks.Charts
import Canon.Lemmas.DerivedGeometry.IndCoherent.AffineSmooth
import Canon.Lemmas.DerivedGeometry.IndCoherent.ChartHomology
import Canon.Lemmas.DerivedGeometry.UnderlyingScheme.Smooth

/-!
# Classical smooth schemes, read at the charts

A derived scheme almost of finite type over a field of characteristic zero is classical with
smooth underlying scheme exactly when every chart has an algebra with homology in degree zero only
and smooth `H₀`.  So every coherent module over a chart of such a scheme is perfect, and a scheme
with this property is one, if moreover the algebra of each chart is coherent.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.4, 1.3.

## Main results

* `DerivedGeometry.Prestack.isClassical_and_exists_smooth_iff`
* `DerivedGeometry.Prestack.AffineChart.isRetractOfFinite_of_isClassical_of_smooth`
* `DerivedGeometry.Prestack.isClassical_and_exists_smooth_of_forall_isRetractOfFinite`
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat

noncomputable section

namespace DerivedGeometry.Prestack

section

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Z : Prestack k}

/-- The algebra of a chart has smooth `H₀` exactly when `π₀` of its point is smooth. -/
theorem AffineChart.smooth_zeroHomology_iff (y : AffineChart Z) :
    Algebra.Smooth k y.algebra.1.zeroHomology ↔
      Algebra.Smooth k (pointRing (animatedAlgebras.piZero k) Z.proj y.1.1.1) :=
  ⟨fun _ => Algebra.Smooth.of_equiv y.piZeroEquiv,
    fun _ => Algebra.Smooth.of_equiv y.piZeroEquiv.symm⟩

variable {X₀ : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
  {e : (classicalPoints Z.obj).left ⟶ schemePointsNerve X₀}
  (hT : IsEquivalence (toAnimated k))
  (hcov : HasFiniteAffineOpenCover (animatedAlgebras.piZero k) Z.proj)

include hT hcov in
/-- A scheme underlying a derived scheme is smooth exactly when every chart has smooth `H₀`. -/
theorem smooth_iff_charts (he : IsUnderlyingScheme Z.obj X₀ e) :
    AlgebraicGeometry.Smooth X₀.hom ↔
      ∀ y : AffineChart Z, Algebra.Smooth k y.algebra.1.zeroHomology := by
  refine (smooth_iff_forall_isAffineOpenPoint he hcov).trans
    ⟨fun h y => y.smooth_zeroHomology_iff.2 (h _ y.2), fun h x hx => ?_⟩
  obtain ⟨y, a, ha⟩ := exists_chart_of_isAffineOpenPoint hT hx
  have := y.smooth_zeroHomology_iff.1 (h y)
  have : IsIso (pointMap (animatedAlgebras.piZero k) Z.proj a) :=
    isIso_homEquiv_of_isInvertibleEdge (ha.map _)
  exact Algebra.Smooth.of_equiv
    (CommAlgCat.algEquivOfIso (asIso (pointMap (animatedAlgebras.piZero k) Z.proj a))).symm

end

variable {k : Type u} [Field k] [CharZero k] {Z : Prestack k}
  (hT : IsEquivalence (toAnimated k)) (hZ : IsSchemeAlmostFiniteType Z)

include hT hZ in
/-- **Classical with smooth underlying scheme, chart by chart.** -/
theorem isClassical_and_exists_smooth_iff :
    (IsClassical Z ∧
      ∃ (X₀ : Over (AlgebraicGeometry.Spec (CommRingCat.of k)))
        (e : (classicalPoints Z.obj).left ⟶ schemePointsNerve X₀),
          IsUnderlyingScheme Z.obj X₀ e ∧ AlgebraicGeometry.Smooth X₀.hom) ↔
      ∀ y : AffineChart Z, (∀ n : ℤ, n ≠ 0 → (DGModule.self y.algebra.1.obj).HomologyVanishes n) ∧
        Algebra.Smooth k y.algebra.1.zeroHomology := by
  rw [isClassical_iff_charts hT hZ.1.1 (.of_finite hZ.1.2), forall_and]
  refine and_congr Iff.rfl ⟨fun ⟨X₀, e, he, hs⟩ => (smooth_iff_charts hT hZ.1.2 he).1 hs,
    fun h => ?_⟩
  obtain ⟨X₀, e, he, -⟩ := hZ.2.2
  exact ⟨X₀, e, he, (smooth_iff_charts hT hZ.1.2 he).2 h⟩

variable (hfin : ∀ y, IsAffineOpenPoint Z y →
  animatedAlgebras.IsAlmostFiniteType (Z.proj.app _ y))

include hT hZ hfin in
/-- **Over a classical smooth scheme the coherent modules at every chart are perfect.** -/
theorem AffineChart.isRetractOfFinite_of_isClassical_of_smooth
    (h : IsClassical Z ∧
      ∃ (X₀ : Over (AlgebraicGeometry.Spec (CommRingCat.of k)))
        (e : (classicalPoints Z.obj).left ⟶ schemePointsNerve X₀),
          IsUnderlyingScheme Z.obj X₀ e ∧ AlgebraicGeometry.Smooth X₀.hom)
    (y : AffineChart Z) {F : SemifreeModule y.algebra.1.obj} (hF : F.toDGModule.IsCoherent) :
    F.IsRetractOfFinite := by
  obtain ⟨hdisc, hsm⟩ := (isClassical_and_exists_smooth_iff hT hZ).1 h y
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree y.algebra.2
  have := y.finiteType_zeroHomology hfin
  exact isRetractOfFinite_of_isCoherent_of_smooth (fun e he a ha => G.eq_zero_of_neg he ha)
    (y.hasFiniteHomology_self hfin) hdisc hsm hF

include hT hZ hfin in
/-- **If the algebra of every chart is coherent and its coherent modules are perfect, the scheme is
classical and smooth.** -/
theorem isClassical_and_exists_smooth_of_forall_isRetractOfFinite
    (hperf : ∀ y : AffineChart Z, (DGModule.self y.algebra.1.obj).IsCoherent ∧
      ∀ F : SemifreeModule y.algebra.1.obj, F.toDGModule.IsCoherent → F.IsRetractOfFinite) :
    IsClassical Z ∧
      ∃ (X₀ : Over (AlgebraicGeometry.Spec (CommRingCat.of k)))
        (e : (classicalPoints Z.obj).left ⟶ schemePointsNerve X₀),
          IsUnderlyingScheme Z.obj X₀ e ∧ AlgebraicGeometry.Smooth X₀.hom := by
  refine (isClassical_and_exists_smooth_iff hT hZ).2 fun y => ?_
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree y.algebra.2
  have := y.finiteType_zeroHomology hfin
  exact homologyVanishes_and_smooth_of_forall_isRetractOfFinite
    (fun e he a ha => G.eq_zero_of_neg he ha)
    (y.hasFiniteHomology_self hfin) (hperf y).1 fun F hF _ _ => (hperf y).2 F hF

end DerivedGeometry.Prestack

end
