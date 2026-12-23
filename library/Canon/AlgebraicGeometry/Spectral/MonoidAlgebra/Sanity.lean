import Canon.AlgebraicGeometry.Spectral.MonoidAlgebra
import Canon.Lemmas.ComplementaryLemmas.SpectralScheme.FlatComposition
import Canon.Lemmas.ComplementaryLemmas.SpectralScheme.LinearCompletion
import Canon.Lemmas.ComplementaryLemmas.SpectralScheme.LinearMonoidAlgebra
import Canon.Lemmas.ComplementaryLemmas.SpectralScheme.PowerSeries

/-!
# Tests for monoid algebras over ring spectra

The ring `π₀(R[M])` is the monoid algebra of `M` over `π₀R`. The Eilenberg-MacLane ring spectrum of
a monoid algebra `A[M]` is a monoid algebra. A ring spectrum is its own monoid algebra for the
trivial monoid, and the completion along `0` of the monoid algebra of `{0, 1}`. The ring `π₀R⟦q⟧` is
the ring of power series over `π₀R`, and the Eilenberg-MacLane ring spectrum of `A⟦X⟧` is a ring
spectrum of power series.
-/

namespace ComplementaryLemmas.SpectralScheme

open CategoryTheory DirectSum FurtherNotions FurtherTheory HomotopyPiece StableConjugation

variable {R B : CommutativeRingSpectrum} {φ : R ⟶ B} {M : Type*} [CommMonoid M]
  {χ : M →* strictPoints.obj B}

/-- The classes of the points of `A₀`, as a homomorphism to the multiplicative monoid of `π₀A`. -/
noncomputable def pointHom (A : CommutativeRingSpectrum) :
    strictPoints.obj A →* HomotopyPiece A.obj 0 where
  toFun := pointClass
  map_one' := pointClass_one
  map_mul' := pointClass_mul

/-- The ring `π₀(R[M])` is the monoid algebra of `M` over `π₀R`. -/
theorem IsMonoidAlgebra.bijective (h : IsMonoidAlgebra φ χ) :
    Function.Bijective (MonoidAlgebra.liftNCRingHom (pi0Map φ) ((pointHom B).comp χ)
      fun _ _ => Commute.all _ _) := by
  refine (congrArg Function.Bijective (funext fun a => ?_)).mpr
    ((h 0).comp MonoidAlgebra.coeffEquiv.bijective)
  show a.coeff.sum (fun m x => pi0Map φ x * pointClass (χ m)) = a.coeff.sum fun m x =>
    pointClass (χ m) * pi0Map φ x
  exact Finsupp.sum_congr fun m _ => mul_comm _ _

theorem monoidSum_single (k : ℤ) (m : M) (x : HomotopyPiece R.obj k) :
    monoidSum φ χ k (Finsupp.single m x) = pointClass (χ m) • homotopyPieceMap φ k x :=
  Finsupp.sum_single_index (by rw [map_zero, smul_zero])

/-- Different elements of `M` are different points of `R[M]`. -/
theorem injective_of_isMonoidAlgebra {R B : CommutativeRingSpectrum}
    [Nontrivial (HomotopyPiece R.obj 0)] {φ : R ⟶ B} {M : Type} [CommMonoid M]
    {χ : M →* strictPoints.obj B} (h : IsMonoidAlgebra φ χ) : Function.Injective χ :=
  fun m m' e => by
    refine Finsupp.single_left_injective (one_ne_zero (α := HomotopyPiece R.obj 0)) ((h 0).1 ?_)
    rw [monoidSum_single, monoidSum_single, e]

/-- Example: the Eilenberg-MacLane ring spectrum of `A[M]` is the monoid algebra of `M` over that of
`A`. -/
theorem isMonoidAlgebra_linear (A M : Type) [CommRing A] [CommMonoid M] :
    IsMonoidAlgebra (LinearSphereRing.ringMap (algebraMap A (MonoidAlgebra A M)))
      (LinearSphereRing.basisPoint A M) :=
  LinearSphereRing.isMonoidAlgebra A M

/-- Example: a ring spectrum `R` is the monoid algebra over `R` of the trivial monoid. -/
theorem isMonoidAlgebra_id (R : CommutativeRingSpectrum) :
    IsMonoidAlgebra (𝟙 R) (1 : PUnit →* strictPoints.obj R) := fun k => by
  have h (a) : monoidSum (𝟙 R) (1 : PUnit →* strictPoints.obj R) k a = a PUnit.unit := by
    rw [Finsupp.unique_single a, monoidSum_single, homotopyPieceMap_id, Finsupp.single_eq_same]
    exact one_smul _ _
  exact ⟨fun a b e => Finsupp.ext fun _ => (h a).symm.trans (e.trans (h b)),
    fun x => ⟨Finsupp.single PUnit.unit x, (h _).trans Finsupp.single_eq_same⟩⟩

/-- The base point of `A₀`. -/
def basePoint (A : CommutativeRingSpectrum) : strictPoints.obj A :=
  A.obj.base 0

theorem basePoint_mul {A : CommutativeRingSpectrum} (x : strictPoints.obj A) :
    basePoint A * x = basePoint A :=
  (A.obj.μ_base 0 0 0 rfl (A.obj.base 0) x).1

/-- The class of the base point is zero. -/
theorem pointClass_basePoint (A : CommutativeRingSpectrum) : pointClass (basePoint A) = 0 := by
  refine Eq.trans (congrArg (OrthogonalSpectrum.naiveClass _ 0 _ _ ⟦·⟧)
    (GenLoop.ext _ _ fun t => ?_))
    (naiveClass_const A.obj.toMatrixGroupSpectrum (zero_add _).symm le_rfl)
  exact (congrArg (A.obj.σ 1 1 2 rfl · _) (A.obj.σ_base 0 1 1 rfl _)).trans
    (A.obj.σ_base 1 1 2 rfl _)

/-- The homomorphism from `{0, 1}` to the points of `A₀` that sends `0` to the base point. -/
def zeroOne (A : CommutativeRingSpectrum) : ZMod 2 →* strictPoints.obj A where
  toFun m := if m = 1 then 1 else basePoint A
  map_one' := if_pos rfl
  map_mul' m m' := by
    fin_cases m <;> fin_cases m'
    · exact (basePoint_mul _).symm
    · exact (basePoint_mul _).symm
    · exact ((mul_comm _ _).trans (basePoint_mul _)).symm
    · exact (one_mul _).symm

/-- Example: a ring spectrum `R` is the completion along `0` of the monoid algebra of `{0, 1}`. -/
theorem isCompletedMonoidAlgebra_zeroOne (R : CommutativeRingSpectrum) :
    IsCompletedMonoidAlgebra (𝟙 R) (zeroOne R) 0 := fun k => by
  have h0 : pointClass (zeroOne R 0) = 0 := pointClass_basePoint R
  have h1 : pointClass (zeroOne R 1) = 1 := (congrArg pointClass (map_one _)).trans pointClass_one
  have h (a) : monoidSum (𝟙 R) (zeroOne R) k a = a 1 := by
    refine (Finsupp.sum_fintype a _ fun _ => by rw [map_zero, smul_zero]).trans ?_
    refine (Fin.sum_univ_two _).trans ?_
    show pointClass (zeroOne R 0) • _ + pointClass (zeroOne R 1) • _ = _
    rw [h0, h1, zero_smul, zero_add, one_smul]
    exact homotopyPieceMap_id k _
  rw [h0, Ideal.span_singleton_zero]
  refine ⟨inferInstance, fun n => ⟨fun y => ?_, fun a z e m hm => ?_⟩⟩
  · exact ⟨Finsupp.single 1 y, 0, by rw [smul_zero, add_zero, h, Finsupp.single_eq_same]⟩
  · rcases n with _ | n
    · exact ⟨m, by rw [pow_zero, one_mul]⟩
    · rw [h, zero_pow n.succ_ne_zero, zero_smul] at e
      rw [zero_pow n.succ_ne_zero]
      have h2 : m ≠ 1 := fun h2 => Finsupp.mem_support_iff.1 hm (h2 ▸ e)
      have h3 : ∀ m : ZMod 2, m ≠ 1 → m = 0 := by decide
      rw [h3 m h2]

/-- But `R` is not the monoid algebra of `{0, 1}` itself: there the element `0` is not zero. -/
theorem not_isMonoidAlgebra_zeroOne (R : CommutativeRingSpectrum)
    [Nontrivial (HomotopyPiece R.obj 0)] : ¬ IsMonoidAlgebra (𝟙 R) (zeroOne R) := fun h => by
  have h1 : monoidSum (𝟙 R) (zeroOne R) 0 (Finsupp.single 0 1) = 0 := by
    rw [monoidSum_single]
    exact (congrArg (· • _) (pointClass_basePoint R)).trans (zero_smul _ _)
  have h2 : monoidSum (𝟙 R) (zeroOne R) 0 0 = 0 := Finsupp.sum_zero_index
  exact Finsupp.single_ne_zero.2 one_ne_zero ((h 0).1 (h1.trans h2.symm))

/-- The completion along the unit of `M` is zero. -/
theorem subsingleton_of_isCompletedMonoidAlgebra {R B : CommutativeRingSpectrum} {φ : R ⟶ B}
    {M : Type} [CommMonoid M] {χ : M →* strictPoints.obj B}
    (h : IsCompletedMonoidAlgebra φ χ 1) (k : ℤ) : Subsingleton (HomotopyPiece B.obj k) := by
  have h1 := (h k).1.toIsHausdorff
  rw [map_one, pointClass_one, Ideal.span_singleton_one] at h1
  exact IsHausdorff.subsingleton h1

/-- Example: the Eilenberg-MacLane ring spectrum of `A⟦X⟧` is the ring spectrum of power series over
that of `A`. -/
theorem exists_powerSeriesRing (A : Type) [CommRing A] :
    ∃ D : PowerSeriesRing (linearSphereRing A), D.ring = linearSphereRing (PowerSeries A) := by
  let χ : Multiplicative ℕ →* PowerSeries A := powersHom _ PowerSeries.X
  have hχ (m : Multiplicative ℕ) : χ m = PowerSeries.X ^ m.toAdd := powersHom_apply _ _
  have key (a : Multiplicative ℕ →₀ A) (j : ℕ) : PowerSeries.coeff j
      (a.sum fun m x => χ m * algebraMap A (PowerSeries A) x) = a (Multiplicative.ofAdd j) := by
    rw [map_finsuppSum]
    refine (Finsupp.sum_congr (g2 := fun m x => if Multiplicative.ofAdd j = m then x else 0)
      fun m _ => ?_).trans (Finsupp.sum_ite_self_eq a _)
    rw [hχ, ← PowerSeries.C_eq_algebraMap, mul_comm, ← PowerSeries.monomial_eq_C_mul_X_pow,
      PowerSeries.coeff_monomial]
    rfl
  have h : IsCompletedMonoidAlgebra (LinearSphereRing.ringMap (algebraMap A (PowerSeries A)))
      (LinearSphereRing.pointsHom χ) (Multiplicative.ofAdd 1) := by
    have h1 : χ (Multiplicative.ofAdd 1) = PowerSeries.X := (hχ _).trans (pow_one _)
    refine LinearSphereRing.isCompletedMonoidAlgebra _ χ (h1 ▸ inferInstance) (fun n y => ?_)
      fun n a h m hm => ?_
    · refine ⟨.onFinset ((Finset.range n).map Multiplicative.ofAdd.toEmbedding)
        (fun m => if m.toAdd < n then PowerSeries.coeff m.toAdd y else 0) fun m hm => ?_, ?_⟩
      · exact Finset.mem_map_of_mem _ (Finset.mem_range.2 (ite_ne_right_iff.1 hm).1)
      · rw [h1, PowerSeries.X_pow_dvd_iff]
        intro j hj
        rw [map_sub, key, sub_eq_zero]
        exact (if_pos hj).symm
    · rw [h1, PowerSeries.X_pow_dvd_iff] at h
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (not_lt.1 fun hlt =>
        Finsupp.mem_support_iff.1 hm ((key a _).symm.trans (h m.toAdd hlt)))
      exact ⟨Multiplicative.ofAdd k, hk.trans (congrArg (· + k) (mul_one n).symm)⟩
  exact ⟨⟨_, _, LinearSphereRing.pointsHom χ (Multiplicative.ofAdd 1),
    ((powersHom _).apply_symm_apply (LinearSphereRing.pointsHom χ)).symm ▸ h⟩, rfl⟩

/-- The ring `π₀R⟦q⟧` is the ring of power series in the class of `q` over `π₀R`. -/
theorem PowerSeriesRing.exists_ringEquiv {R : CommutativeRingSpectrum} (D : PowerSeriesRing R) :
    ∃ e : PowerSeries (HomotopyPiece R.obj 0) ≃+* HomotopyPiece D.ring.obj 0,
      e PowerSeries.X = pointClass D.parameter ∧
      ∀ a, e (PowerSeries.C a) = homotopyPieceMap D.ofBase 0 a :=
  exists_powerSeries_ringEquiv D

/-- The powers of `q` are not zero in `π₀R⟦q⟧`. -/
theorem PowerSeriesRing.pow_ne_zero {R : CommutativeRingSpectrum}
    [Nontrivial (HomotopyPiece R.obj 0)] (D : PowerSeriesRing R) (n : ℕ) :
    pointClass D.parameter ^ n ≠ 0 := fun h => by
  have h1 : pointClass (powersHom _ D.parameter (Multiplicative.ofAdd n)) = 0 :=
    ((congrArg pointClass (powersHom_apply _ _)).trans
      (map_pow (pointHom D.ring) D.parameter n)).trans h
  have h2 := (D.isCompletedMonoidAlgebra 0).2 (n + 1)
  have h3 := h2.2 (Finsupp.single (Multiplicative.ofAdd n) 1) 0
    (by rw [monoidSum_single, h1, zero_smul, smul_zero]) (Multiplicative.ofAdd n)
    (Finsupp.mem_support_iff.2 (by rw [Finsupp.single_eq_same]; exact one_ne_zero))
  obtain ⟨m, hm⟩ := h3
  have h4 : n = (n + 1) * 1 + Multiplicative.toAdd m := congrArg Multiplicative.toAdd hm
  omega

end ComplementaryLemmas.SpectralScheme
