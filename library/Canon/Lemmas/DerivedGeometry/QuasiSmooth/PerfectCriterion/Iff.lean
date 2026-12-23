import Canon.DerivedGeometry.QuasiSmooth.Basic
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Amplitude.Perfect
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Invariance.QuasiIsomorphism
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.PerfectCriterion.Perfect
import Mathlib.RingTheory.FiniteType

/-!
# Quasi-smooth algebras through their linear complex

A semifree algebra whose `H₀` is of finite type over a Noetherian ring is quasi-smooth exactly
when its linear complex stays exact above degree one after every tensor product and has finitely
generated homology in degree one. So quasi-smoothness is invariant under quasi-isomorphisms of
semifree algebras.

* `DerivedGeometry.isQuasiSmoothAlgebra_iff`: the criterion;
* `DerivedGeometry.isQuasiSmoothAlgebra_iff_of_quasiIso`: invariance.
-/

universe u

open CategoryTheory CommDGAlgCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A B : CommDGAlgCat.{u} k}

omit [Algebra ℚ k] in
/-- If `H₀` is of finite type, the classes of finitely many cycles generate it. -/
theorem exists_surjective_classMap [hft : Algebra.FiniteType k A.zeroHomology] :
    ∃ (n : ℕ) (x : Fin n → A.zeroCycles), Function.Surjective (Presentation.classMap x) := by
  obtain ⟨n, π, hπ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 hft
  choose x hx using fun i =>
    Ideal.Quotient.mk_surjective (I := A.zeroBoundaries) (π (MvPolynomial.X i))
  refine ⟨n, x, ?_⟩
  rw [show Presentation.classMap x = π from MvPolynomial.algHom_ext fun i => by
    simp [Presentation.classMap, ← hx]
    rfl]
  exact hπ

/-- **The criterion.** A semifree algebra with `H₀` of finite type over a Noetherian ring is
quasi-smooth exactly when its linear complex is exact above degree one after every tensor product
and has finitely generated homology in degree one. -/
theorem isQuasiSmoothAlgebra_iff [IsNoetherianRing k] [Algebra.FiniteType k A.zeroHomology]
    {hA : IsSemifree A} (G : FreeGenerators A) :
    DG.IsQuasiSmoothAlgebra ⟨A, hA⟩ ↔
      Amplitude.IsExactAfterTensor G ∧ Amplitude.IsFiniteDegreeOne G := by
  have : IsNoetherianRing A.zeroHomology := Algebra.FiniteType.isNoetherianRing k _
  refine ⟨fun h => ⟨Amplitude.isExactAfterTensor_of_isPerfectOfTorAmplitude G h,
    Amplitude.isFiniteDegreeOne_of_isPerfectOfTorAmplitude G h⟩, fun h => ?_⟩
  obtain ⟨n, x, hx⟩ := exists_surjective_classMap (A := A)
  exact Amplitude.isPerfectOfTorAmplitude_differentials G x hx h.1 h.2

omit [Algebra ℚ k] in
/-- A map onto on homology in degree zero is onto on `H₀`. -/
theorem surjective_mapZeroHomology_of_surjective {φ : B ⟶ A}
    (hsurj : ∀ a ∈ A.obj.deg 0, A.obj.d a = 0 →
      ∃ b ∈ B.obj.deg 0, B.obj.d b = 0 ∧ ∃ c ∈ A.obj.deg 1, a = φ.hom.toAlgHom b + A.obj.d c) :
    Function.Surjective (mapZeroHomology φ) := fun x => by
  obtain ⟨⟨a, ha, hda⟩, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, hb, hdb, c, hc, e⟩ := hsurj a ha hda
  refine ⟨B.toZeroHomology ⟨b, hb, hdb⟩, Ideal.Quotient.eq.2 ⟨-c, neg_mem hc, ?_⟩⟩
  show A.obj.d (-c) = φ.hom.toAlgHom b - a
  rw [map_neg, e]
  abel

omit [Algebra ℚ k] in
/-- A map injective on homology in degree zero is injective on `H₀`. -/
theorem injective_mapZeroHomology_of_injective {φ : B ⟶ A}
    (hinj : ∀ b ∈ B.obj.deg 0, B.obj.d b = 0 → ∀ a ∈ A.obj.deg 1,
      φ.hom.toAlgHom b = A.obj.d a → ∃ c ∈ B.obj.deg 1, B.obj.d c = b) :
    Function.Injective (mapZeroHomology φ) := by
  refine (injective_iff_map_eq_zero (mapZeroHomology φ)).2 fun x hx => ?_
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨a, ha, e⟩ := Ideal.Quotient.eq_zero_iff_mem.1 hx
  exact Ideal.Quotient.eq_zero_iff_mem.2 (hinj b.1 b.2.1 b.2.2 a ha e.symm)

/-- **Invariance of quasi-smoothness.** Semifree algebras related by a map that is bijective on
homology are quasi-smooth together, when `H₀` of one of them is of finite type. -/
theorem isQuasiSmoothAlgebra_iff_of_quasiIso [IsNoetherianRing k]
    [Algebra.FiniteType k B.zeroHomology] {hA : IsSemifree A} {hB : IsSemifree B}
    (GA : FreeGenerators A) (GB : FreeGenerators B)
    {φ : B ⟶ A}
    (hinj : ∀ (m : ℤ), ∀ b ∈ B.obj.deg m, B.obj.d b = 0 → ∀ a ∈ A.obj.deg (m + 1),
      φ.hom.toAlgHom b = A.obj.d a → ∃ c ∈ B.obj.deg (m + 1), B.obj.d c = b)
    (hsurj : ∀ (m : ℤ), ∀ a ∈ A.obj.deg m, A.obj.d a = 0 →
      ∃ b ∈ B.obj.deg m, B.obj.d b = 0 ∧ ∃ c ∈ A.obj.deg (m + 1),
        a = φ.hom.toAlgHom b + A.obj.d c) :
    DG.IsQuasiSmoothAlgebra ⟨B, hB⟩ ↔ DG.IsQuasiSmoothAlgebra ⟨A, hA⟩ := by
  have : Algebra.FiniteType k A.zeroHomology :=
    Algebra.FiniteType.of_surjective (mapZeroHomology φ)
      (surjective_mapZeroHomology_of_surjective (hsurj 0))
  rw [isQuasiSmoothAlgebra_iff GA, isQuasiSmoothAlgebra_iff GB,
    isFiniteDegreeOne_iff GA GB hinj hsurj]
  refine and_congr_left' ⟨fun h => ?_, fun h => ?_⟩
  · exact Amplitude.isExactAfterTensor GA ((linearDWith_exact_iff GA GB hinj hsurj).1
      fun N _ _ _ hd z hz hzd => h.exists_linearDWith N hd z hz hzd)
  · exact Amplitude.isExactAfterTensor GB ((linearDWith_exact_iff GA GB hinj hsurj).2
      fun N _ _ _ hd z hz hzd => h.exists_linearDWith N hd z hz hzd)

end DerivedGeometry
