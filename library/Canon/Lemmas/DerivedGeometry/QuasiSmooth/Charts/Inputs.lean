import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.Comparison

/-!
# Quasi-smoothness of every chart from the basic opens of charts

Over a base where dg algebras model animated algebras, if every cycle of degree zero of a chart
cuts out a chart, then on a quasi-smooth derived scheme almost of finite type every chart is
quasi-smooth.

## Main results

* `DerivedGeometry.Prestack.AffineChart.isQuasiSmoothAlgebra_of_basicOpen`.
-/

universe u

open CategoryTheory Simplicial Opposite CommDGAlgCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Z : Prestack k}

/-- **Every chart of a quasi-smooth derived scheme almost of finite type is quasi-smooth**: the
charts through a point with values in a field agree near it, as `hbasic` gives their basic
opens. -/
theorem AffineChart.isQuasiSmoothAlgebra_of_basicOpen [IsNoetherianRing k]
    (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hfin : ∀ y, IsAffineOpenPoint Z y → animatedAlgebras.IsAlmostFiniteType (Z.proj.app _ y))
    (hbasic : ∀ (y : AffineChart Z) (a : y.algebra.1.zeroCycles),
      ∃ (z : AffineChart Z) (h : z.algebra.1 = Localisation.algebra a),
        IsChartMap y z (Localisation.incl a ≫ eqToHom h.symm) ∧
        ∀ p, Nonempty (SSet.Edge z.1.1.1 p) ↔ ∃ e : SSet.Edge y.1.1.1 p,
          IsUnit ((pointMap (animatedAlgebras.piZero k) Z.proj e).hom
            (y.piZeroEquiv (toZeroHomology _ a))))
    (hZ : IsQuasiSmooth Z) (y : AffineChart Z) : DG.IsQuasiSmoothAlgebra y.algebra :=
  y.isQuasiSmoothAlgebra hfin
    (fun y y' x e e' hx => exists_isHomologyBijective_localisations hT hbasic y y' x e e' hx) hZ.2

end DerivedGeometry.Prestack
