import Canon.RingTheory.FormalGroup.FormalAModule.Frobenius
import Canon.Lemmas.ComplementaryLemmas.FormalGroup.CurveOperators
import Canon.Lemmas.ComplementaryLemmas.FormalGroup.GhostSeries
import Canon.Lemmas.ComplementaryLemmas.FormalGroup.UniversalModule

/-!
# The Frobenius and the `q`-typification of the universal curve

Let `A` be a discrete valuation ring with finite residue field of `q` elements, contained in a field
`K`. The curves `f_π(γ_C(t))` and `e^q(γ_C(t))` of the universal formal `A`-module, formed over
`K[S; C]`, have their coefficients in `A[S; C]`.
-/

noncomputable section

open MvPowerSeries IsLocalRing

namespace ComplementaryLemmas.FunctionalEquation

open FormalAModule

attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- Coefficients of power series in one variable as those for a set of one variable. -/
theorem coeff_unit_smul {R : Type*} [CommRing R] (f : PowerSeries R) (k : ℕ) (n : Unit →₀ ℕ) :
    PowerSeries.coeff (k * n ()) f = coeff (k • n) f :=
  congrArg (fun e ↦ coeff e f) (Finsupp.unique_ext (Finsupp.single_eq_same ..))

section Logarithm

variable {A : Type*} (K : Type*) [CommRing A] [Field K] [Algebra A K] (π : A) {q : ℕ} (hq : 2 ≤ q)
  (m : ℕ)

/-- The logarithm `f^{S#}` over `K[S; C]`. -/
abbrev logSC (j : Fin m) : MvPowerSeries (Fin m) (MvPolynomial (SCIdx m) K) :=
  MvPowerSeries.map (MvPolynomial.rename Sum.inl).toRingHom (logSSharp A K π hq m j)

/-- The matrices of the functional equation of `logSC`. -/
def typeSC (i : ℕ+) : Matrix (Fin m) (Fin m) (MvPolynomial (SCIdx m) K) :=
  (sharpType K π hq m i).map (MvPolynomial.rename Sum.inl).toRingHom

/-- `f^{S#}(X) ≡ X` modulo degree `2` over `K[S; C]`. -/
theorem modEqDegree_two_logSC (j : Fin m) : ModEqDegree 2 (logSC K π hq m j) (X j) := by
  intro n hn
  rw [coeff_map, modEqDegree_two_logSSharp K π hq m j n hn, ← coeff_map, map_X]

end Logarithm

variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Finite (ResidueField A)] (K : Type*) [Field K] [Algebra A K] [FaithfulSMul A K] {π : A} {q : ℕ}
  (hπ : Irreducible π) (hcard : Nat.card (ResidueField A) = q) (hq : 2 ≤ q) (m : ℕ)

include hπ in
/-- `π⁻¹ S_{qⁱ} 𝔪 A[S; C] ⊂ A[S; C]`. -/
theorem typeSC_mul_mem (i : ℕ+) (j k : Fin m) (a : MvPolynomial (SCIdx m) A)
    (ha : a ∈ (polynomialResidueData A K (SCIdx m)).𝔞) :
    typeSC K π hq m i j k * algebraMap _ _ a ∈
      (algebraMap (MvPolynomial (SCIdx m) A) (MvPolynomial (SCIdx m) K)).range := by
  have h (x : MvPolynomial (SIdx m) K) : (MvPolynomial.rename Sum.inl).toRingHom
      (MvPolynomial.C (algebraMap A K π)⁻¹ * x) = (MvPolynomial.C (algebraMap A K π)⁻¹ *
        MvPolynomial.rename Sum.inl x : MvPolynomial (SCIdx m) K) := by
    change MvPolynomial.rename Sum.inl _ = _
    rw [map_mul, MvPolynomial.rename_C]
  rw [typeSC, Matrix.map_apply, sharpType, Matrix.smul_apply, smul_eq_mul, h, Matrix.of_apply,
    MvPolynomial.rename_X]
  exact C_inv_mul_mul_mem K hπ ⟨MvPolynomial.X _, MvPolynomial.map_X _ _⟩ ha

include hπ hcard in
/-- `f^{S#}` satisfies a functional equation over `K[S; C]`. -/
theorem isOfType_logSC :
    IsOfType (polynomialResidueData A K (SCIdx m)) (typeSC K π hq m) (logSC K π hq m) := by
  refine (isOfType_logSSharp K hπ hcard hq m).map rfl (fun x ↦ ?_) fun x hx ↦ ?_
  · rw [σ_polynomialResidueData K hcard, σ_polynomialResidueData K hcard]
    exact (MvPolynomial.rename_expand _ Sum.inl x).symm
  · obtain ⟨y, rfl⟩ := hx
    exact ⟨MvPolynomial.rename Sum.inl y, MvPolynomial.map_rename _ _ _⟩

include hπ hcard in
/-- `f^{S#}(γ_C(t))` satisfies the functional equation of `f^{S#}`. -/
theorem isOfType_logSC_subst : IsOfType (polynomialResidueData A K (SCIdx m)) (typeSC K π hq m)
    fun j ↦ (logSC K π hq m j).subst (universalCurve K m) := by
  have hγ (j : Fin m) : MvPowerSeries.map (algebraMap _ _) (universalCurve A m j) =
      universalCurve K m j := by
    refine PowerSeries.ext fun n ↦ ?_
    change PowerSeries.coeff n (PowerSeries.map _ _) = _
    rw [PowerSeries.coeff_map, universalCurve, universalCurve, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk, apply_dite (algebraMap _ _)]
    simp only [algebraMap_mvPolynomial, MvPolynomial.map_X, map_zero]
  have h0 (j : Fin m) : constantCoeff (universalCurve A m j) = 0 := by
    change PowerSeries.constantCoeff _ = 0
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, universalCurve, PowerSeries.coeff_mk]
    exact dif_neg (lt_irrefl 0)
  have := (isOfType_logSC K hπ hcard hq m).subst (typeSC_mul_mem K hπ hq m) h0
  simpa only [hγ] using this

include hπ hcard in
/-- `f_π(γ_C(t))` has its coefficients in `A[S; C]`. -/
theorem exists_map_eq_frobeniusOfLog (i : Fin m) : ∃ w : PowerSeries (MvPolynomial (SCIdx m) A),
    PowerSeries.map (MvPolynomial.map (algebraMap A K)) w = frobeniusOfLog (logSC K π hq m)
      (algebraMap A (MvPolynomial (SCIdx m) K) π) q (universalCurve K m) i := by
  have hf := isOfType_logSC K hπ hcard hq m
  have hmem : MvPolynomial.C π ∈ (polynomialResidueData A K (SCIdx m)).𝔞 :=
    Ideal.mem_map_of_mem _ ((mem_maximalIdeal π).2 hπ.not_isUnit)
  have hg := (isOfType_logSC_subst K hπ hcard hq m).mul_coeff_smul (typeSC_mul_mem K hπ hq m) hmem
    (σ_C K _ π) (y := fun j ↦ PowerSeries.mk fun n ↦ algebraMap A (MvPolynomial (SCIdx m) K) π *
      PowerSeries.coeff (q * n) ((logSC K π hq m j).subst (universalCurve K m))) fun j n ↦ by
        subst hcard
        rw [algebraMap_C]
        exact congrArg (algebraMap A (MvPolynomial (SCIdx m) K) π * ·) (coeff_unit_smul _ _ n)
  have h := hf.coeff_compInv_subst_mem (typeSC_mul_mem K hπ hq m)
    (modEqDegree_two_logSC K π hq m) hg i
  rw [frobeniusOfLog_def]
  exact ⟨fun n ↦ (h n).choose, MvPowerSeries.ext fun n ↦ (h n).choose_spec⟩

include hπ hcard in
/-- `e^q(γ_C(t))` has its coefficients in `A[S; C]`. -/
theorem exists_map_eq_typificationOfLog (i : Fin m) : ∃ w : PowerSeries (MvPolynomial (SCIdx m) A),
    PowerSeries.map (MvPolynomial.map (algebraMap A K)) w =
      typificationOfLog (logSC K π hq m) q (universalCurve K m) i := by
  have hf := isOfType_logSC K hπ hcard hq m
  have hg := (isOfType_logSC_subst K hπ hcard hq m).restrict
    (P := fun n ↦ q ^ Nat.log q (n ()) = n ())
    (y := fun j ↦ PowerSeries.mk fun n ↦ if q ^ Nat.log q n = n then
      PowerSeries.coeff n ((logSC K π hq m j).subst (universalCurve K m)) else 0) (fun n ↦ by
        subst hcard
        exact pow_log_mul_eq_iff hq (n ())) fun j n ↦ by
        have := coeff_unit_smul ((logSC K π hq m j).subst (universalCurve K m)) 1 n
        rw [one_mul, one_smul] at this
        rw [← this]
        rfl
  have h := hf.coeff_compInv_subst_mem (typeSC_mul_mem K hπ hq m)
    (modEqDegree_two_logSC K π hq m) hg i
  rw [typificationOfLog_def]
  exact ⟨fun n ↦ (h n).choose, MvPowerSeries.ext fun n ↦ (h n).choose_spec⟩

end ComplementaryLemmas.FunctionalEquation
