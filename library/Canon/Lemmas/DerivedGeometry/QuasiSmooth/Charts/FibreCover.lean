import Canon.DerivedGeometry.QuasiSmooth.Basic
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.Locality
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Fibre.Local
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Fibre.Presentation
import Mathlib.RingTheory.Smooth.Basic

/-!
# Quasi-smooth derived schemes are covered by derived fibres

A derived scheme almost of finite type is quasi-smooth exactly when every point with values in a
field lies in a chart whose algebra is the derived fibre over `0` of a map from a smooth affine
scheme to affine space, given basic opens of charts.

* `DerivedGeometry.Prestack.exists_fibre_chart`: a chart through a point;
* `DerivedGeometry.Prestack.isQuasiSmooth_iff_isCoveredByCharts`: the equivalence.
-/

universe u

open CategoryTheory Simplicial Opposite CommDGAlgCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] [IsNoetherianRing k] {Z : Prestack k}
  (hfin : ∀ y, IsAffineOpenPoint Z y → animatedAlgebras.IsAlmostFiniteType (Z.proj.app _ y))
  (hbasic : ∀ (y : AffineChart Z) (a : y.algebra.1.zeroCycles) (x : Z.points _⦋0⦌)
    (e : SSet.Edge y.1.1.1 x), IsField (pointRing (animatedAlgebras.piZero k) Z.proj x) →
      IsUnit ((pointMap (animatedAlgebras.piZero k) Z.proj e).hom
        (y.piZeroEquiv (y.algebra.1.toZeroHomology a))) →
      ∃ z : AffineChart Z,
        z.algebra = ⟨Localisation.algebra a, Localisation.isSemifree_algebra a y.algebra.2⟩ ∧
          Nonempty (SSet.Edge z.1.1.1 x))

include hfin hbasic in
/-- A point in a quasi-smooth chart lies in a chart presented as a derived fibre. -/
theorem exists_fibre_chart {x : Z.points _⦋0⦌}
    (hx : IsField (pointRing (animatedAlgebras.piZero k) Z.proj x)) (y : AffineChart Z)
    (hy : DG.IsQuasiSmoothAlgebra y.algebra) (e : SSet.Edge y.1.1.1 x) :
    ∃ (z : AffineChart Z) (R : Type u) (_ : CommRing R) (_ : Algebra k R) (m : ℕ)
      (φ : Fin m → R) (θ : R →ₐ[k] z.algebra.1.zeroHomology),
      Algebra.Smooth k R ∧ Nonempty (DerivedFibrePresentation φ z.algebra θ) ∧
        Nonempty (SSet.Edge z.1.1.1 x) := by
  let := hx.toField
  have := y.finiteType_zeroHomology hfin
  let g : y.algebra.1.zeroHomology →+* pointRing (animatedAlgebras.piZero k) Z.proj x :=
    (pointMap (animatedAlgebras.piZero k) Z.proj e).hom.toRingHom.comp
      y.piZeroEquiv.toAlgHom.toRingHom
  have : (RingHom.ker g).IsPrime := RingHom.ker_isPrime g
  obtain ⟨a, ha, n, m, f, θ, ⟨P⟩⟩ :=
    Localisation.exists_derivedFibrePresentation_near y.algebra hy (RingHom.ker g)
  obtain ⟨z, hz, hzx⟩ := hbasic y a x e hx (isUnit_iff_ne_zero.2 ha)
  refine ⟨z, MvPolynomial (Fin n) k, inferInstance, inferInstance, m, f, ?_⟩
  rw [hz]
  exact ⟨θ, ⟨inferInstance, inferInstance⟩, ⟨P⟩, hzx⟩

include hfin hbasic in
/-- **A derived scheme almost of finite type is quasi-smooth exactly when it is covered by charts
presented as derived fibres of maps from smooth affine schemes to affine spaces.** -/
theorem isQuasiSmooth_iff_isCoveredByCharts (hstack : IsDerivedStack Z.obj) :
    IsQuasiSmooth Z ↔
      IsCoveredByCharts Z {y | ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R) (m : ℕ)
        (φ : Fin m → R) (θ : R →ₐ[k] y.algebra.1.zeroHomology),
        Algebra.Smooth k R ∧ Nonempty (DerivedFibrePresentation φ y.algebra θ)} := by
  refine ⟨fun h x hx => ?_, fun h => ⟨hstack, fun x hx => ?_⟩⟩
  · obtain ⟨y, hy, ⟨e⟩⟩ := h.2 x hx
    obtain ⟨z, R, _, _, m, φ, θ, hR, hP, hzx⟩ := exists_fibre_chart hfin hbasic hx y hy e
    exact ⟨z, ⟨R, _, _, m, φ, θ, hR, hP⟩, hzx⟩
  · obtain ⟨y, ⟨R, _, _, m, φ, θ, _, ⟨P⟩⟩, hyx⟩ := h x hx
    exact ⟨y, P.isQuasiSmoothAlgebra, hyx⟩

end DerivedGeometry.Prestack
