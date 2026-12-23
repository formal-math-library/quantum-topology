import Canon.Lemmas.DerivedGeometry.AnimatedDG.DegreeSign
import Canon.Lemmas.DerivedGeometry.MappingPrestack.FieldPoints
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.PointRing
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Localisation.NearPrimes
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.PerfectCriterion.Iff
import Canon.Lemmas.InfinityCat.LeftFibrationLocality

/-!
# Quasi-smoothness does not depend on the charts

Every prime of `H₀` of a chart is seen by a point with values in a field. If two charts through
such a point agree near it up to a map bijective on homology, then on a prestack almost of finite
type that is covered by quasi-smooth charts every chart satisfies the amplitude conditions.

## Main results

* `DerivedGeometry.Prestack.AffineChart.exists_field_point`;
* `DerivedGeometry.Prestack.AffineChart.conditions_of_isCoveredByCharts`;
* `DerivedGeometry.Prestack.AffineChart.isQuasiSmoothAlgebra`.
-/

universe u

open CategoryTheory Simplicial Opposite CommDGAlgCat DirectSum

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The two conditions on the linear complex pass in both directions along a map bijective on
homology. -/
theorem Amplitude.conditions_iff_of_isHomologyBijective {A B : CommDGAlgCat.{u} k} {φ : B ⟶ A}
    (hφ : IsHomologyBijective φ) (GA : FreeGenerators A) (GB : FreeGenerators B) :
    IsExactAfterTensor GB ∧ IsFiniteDegreeOne GB ↔
      IsExactAfterTensor GA ∧ IsFiniteDegreeOne GA := by
  classical
  have hinj : ∀ (m : ℤ), ∀ b ∈ B.obj.deg m, B.obj.d b = 0 → ∀ a ∈ A.obj.deg (m + 1),
      φ.hom.toAlgHom b = A.obj.d a → ∃ c ∈ B.obj.deg (m + 1), B.obj.d c = b := by
    intro m b hb hdb a _ hba
    obtain ⟨c, hc⟩ := hφ.2 b hdb ⟨a, hba.symm⟩
    exact ⟨_, (decompose B.obj.deg c (m + 1)).2, by
      rw [d_decompose, hc, add_sub_cancel_right, decompose_of_mem_same _ hb]⟩
  have hsurj : ∀ (m : ℤ), ∀ a ∈ A.obj.deg m, A.obj.d a = 0 →
      ∃ b ∈ B.obj.deg m, B.obj.d b = 0 ∧ ∃ c ∈ A.obj.deg (m + 1),
        a = φ.hom.toAlgHom b + A.obj.d c := by
    intro m a ha hda
    obtain ⟨b, c, hb, hbc⟩ := hφ.1 a hda
    refine ⟨_, (decompose B.obj.deg b m).2, ?_, _, (decompose A.obj.deg c (m + 1)).2, ?_⟩
    · rw [d_decompose, hb, decompose_zero]
      rfl
    · rw [map_decompose, d_decompose, add_sub_cancel_right, ← Submodule.coe_add,
        ← DirectSum.add_apply, ← decompose_add, hbc, decompose_of_mem_same _ ha]
  exact and_congr (isExactAfterTensor_iff GA GB hinj hsurj)
    (isFiniteDegreeOne_iff GA GB hinj hsurj)

namespace Prestack.AffineChart

variable {Z : Prestack k}

/-- The components of the point of a chart are `H₀` of its algebra. -/
def piZeroEquiv (y : AffineChart Z) :
    y.algebra.1.zeroHomology ≃ₐ[k]
      pointRing (animatedAlgebras.piZero k) Z.proj y.1.1.1 :=
  dgPoints.piZeroEquiv y.1

/-- Every prime of `H₀` of a chart is seen by a point with values in a field: exactly the elements
outside it become invertible there. -/
theorem exists_field_point (y : AffineChart Z) (p : Ideal y.algebra.1.zeroHomology) [p.IsPrime] :
    ∃ (x : Z.points _⦋0⦌) (e : SSet.Edge y.1.1.1 x),
      IsField (pointRing (animatedAlgebras.piZero k) Z.proj x) ∧
        ∀ c, IsUnit ((pointMap (animatedAlgebras.piZero k) Z.proj e).hom (y.piZeroEquiv c)) ↔
          c ∉ p := by
  let q : PrimeSpectrum (pointRing (animatedAlgebras.piZero k) (𝟙 (animatedAlgebras k))
      (Z.proj.app _ y.1.1.1)) :=
    PrimeSpectrum.comap y.piZeroEquiv.symm.toAlgHom.toRingHom ⟨p, inferInstance⟩
  obtain ⟨t, f, hfield, hseen⟩ := exists_edge_field (Z.proj.app _ y.1.1.1) q
  obtain ⟨e, he, hef⟩ := SSet.leftFibrations.exists_lift_edge Z.2 y.1.1.1 f.edge f.src_eq
  let x : Z.points _⦋0⦌ := Z.points.δ 0 e
  let E : SSet.Edge y.1.1.1 x := SSet.Edge.mk e he rfl
  obtain rfl : t = Z.proj.app _ x :=
    f.tgt_eq.symm.trans ((congrArg ((animatedAlgebras k).δ 0) hef.symm).trans
      (SSet.δ_naturality_apply Z.proj (0 : Fin 2) e).symm)
  refine ⟨x, E, hfield, fun c => ?_⟩
  let K := pointRing (animatedAlgebras.piZero k) Z.proj x
  have hK : IsField K := hfield
  let := hK.toField
  let := hfield.toField
  let φ := edgeMap (animatedAlgebras.piZero k) (E.map Z.proj)
  have hφ : φ = pointMap (animatedAlgebras.piZero k) Z.proj E := rfl
  rw [seenPrimes_congr (animatedAlgebras.piZero k) f (E.map Z.proj) hef.symm] at hseen
  have hq : PrimeSpectrum.comap φ.hom.toRingHom ⟨⊥, Ideal.isPrime_bot⟩ = q := hseen ⟨_, rfl⟩
  rw [← hφ, isUnit_iff_ne_zero, not_iff_not]
  have := SetLike.ext_iff.1 (congrArg PrimeSpectrum.asIdeal hq) (y.piZeroEquiv c)
  refine (Iff.trans (Iff.symm ?_) this).trans ?_
  · exact Ideal.mem_comap.trans Ideal.mem_bot
  · exact Ideal.mem_comap.trans
      (Iff.of_eq (congrArg (fun z => z ∈ p) (y.piZeroEquiv.symm_apply_apply c)))

/-- **If quasi-smooth charts cover, every chart satisfies the amplitude conditions**, provided that
two charts through a point with values in a field agree near it up to a map bijective on homology:
`hcompare`, the comparison of charts. -/
theorem conditions_of_isCoveredByCharts [IsNoetherianRing k]
    (hfin : ∀ y, IsAffineOpenPoint Z y → animatedAlgebras.IsAlmostFiniteType (Z.proj.app _ y))
    (hcompare : ∀ (y y' : AffineChart Z) (x : Z.points _⦋0⦌) (e : SSet.Edge y.1.1.1 x)
      (_ : SSet.Edge y'.1.1.1 x),
      IsField (pointRing (animatedAlgebras.piZero k) Z.proj x) →
        ∃ (a : y.algebra.1.zeroCycles) (b : y'.algebra.1.zeroCycles)
          (φ : Localisation.algebra b ⟶ Localisation.algebra a),
          IsUnit ((pointMap (animatedAlgebras.piZero k) Z.proj e).hom
              (y.piZeroEquiv (y.algebra.1.toZeroHomology a))) ∧
            IsHomologyBijective φ)
    (hZ : IsCoveredByCharts Z {y | DG.IsQuasiSmoothAlgebra y.algebra}) (y : AffineChart Z)
    (G : FreeGenerators y.algebra.1) :
    Amplitude.IsExactAfterTensor G ∧ Amplitude.IsFiniteDegreeOne G := by
  refine Localisation.conditions_of_forall_prime G fun p hp => ?_
  obtain ⟨x, e, hx, hunit⟩ := y.exists_field_point p
  obtain ⟨y', hy', ⟨e'⟩⟩ := hZ x hx
  obtain ⟨a, b, φ, ha, hφ⟩ := hcompare y y' x e e' hx
  refine ⟨a, (hunit _).1 ha, ?_⟩
  obtain ⟨G'⟩ := FreeGenerators.nonempty_of_isSemifree y'.algebra.2
  have := y'.finiteType_zeroHomology hfin
  obtain ⟨hexact, hfinite⟩ := (isQuasiSmoothAlgebra_iff G').1 hy'
  exact (Amplitude.conditions_iff_of_isHomologyBijective hφ (Localisation.generators a G)
    (Localisation.generators b G')).1
      ⟨Localisation.isExactAfterTensor_generators b G' hexact,
        Localisation.isFiniteDegreeOne_generators b G' hfinite⟩

/-- **If quasi-smooth charts cover, every chart is quasi-smooth**, given the comparison of
charts. -/
theorem isQuasiSmoothAlgebra [IsNoetherianRing k]
    (hfin : ∀ y, IsAffineOpenPoint Z y → animatedAlgebras.IsAlmostFiniteType (Z.proj.app _ y))
    (hcompare : ∀ (y y' : AffineChart Z) (x : Z.points _⦋0⦌) (e : SSet.Edge y.1.1.1 x)
      (_ : SSet.Edge y'.1.1.1 x),
      IsField (pointRing (animatedAlgebras.piZero k) Z.proj x) →
        ∃ (a : y.algebra.1.zeroCycles) (b : y'.algebra.1.zeroCycles)
          (φ : Localisation.algebra b ⟶ Localisation.algebra a),
          IsUnit ((pointMap (animatedAlgebras.piZero k) Z.proj e).hom
              (y.piZeroEquiv (y.algebra.1.toZeroHomology a))) ∧
            IsHomologyBijective φ)
    (hZ : IsCoveredByCharts Z {y | DG.IsQuasiSmoothAlgebra y.algebra}) (y : AffineChart Z) :
    DG.IsQuasiSmoothAlgebra y.algebra := by
  have := y.finiteType_zeroHomology hfin
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree y.algebra.2
  exact (isQuasiSmoothAlgebra_iff G).2 (y.conditions_of_isCoveredByCharts hfin hcompare hZ G)

end Prestack.AffineChart

end DerivedGeometry
