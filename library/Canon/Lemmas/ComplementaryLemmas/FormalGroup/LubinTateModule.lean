import Canon.Lemmas.ComplementaryLemmas.FormalGroup.GhostSeries
import Canon.Lemmas.ComplementaryLemmas.FormalGroup.OperatorComparison
import Canon.Lemmas.ComplementaryLemmas.RamifiedWitt.Functor

/-!
# The Lubin–Tate formal `A`-module and the ghost components of its curves

Let `A` be a discrete valuation ring with finite residue field of `q` elements, uniformizer `π` and
field of fractions `K`. There is a formal `A`-module over `A` of dimension `1` with logarithm
`Σ π⁻ⁿ X^{qⁿ}`. Over every ring of polynomials over `A` and for every sequence `c` in it, there is a
curve whose image under the logarithm is `Σ π⁻ⁿ wₙ(c) t^{qⁿ}`, where the `wₙ(c)` are the ghost
components of `c`.
-/

noncomputable section

open MvPowerSeries IsLocalRing

namespace ComplementaryLemmas.FunctionalEquation

open FormalAModule RamifiedWitt

attribute [local instance] MvPolynomial.algebraMvPolynomial

variable {A : Type*} [CommRing A] (K : Type*) [Field K] [Algebra A K] (π : A) (q : ℕ)

/-- The logarithm `Σ π⁻ⁿ X^{qⁿ}`. -/
def lubinTateLog (_ : Fin 1) : MvPowerSeries (Fin 1) K :=
  ghostSeries (Fin 1) (algebraMap A K π)⁻¹ q fun _ ↦ 1

/-- The logarithm `Σ π⁻ⁿ X^{qⁿ}` over a `K`-algebra. -/
abbrev lubinTateLogMap (L : Type*) [CommRing L] [Algebra K L] (j : Fin 1) :
    MvPowerSeries (Fin 1) L :=
  MvPowerSeries.map (algebraMap K L) (lubinTateLog K π q j)

variable {q}

/-- `Σ π⁻ⁿ X^{qⁿ} ≡ X` modulo degree `2`. -/
theorem modEqDegree_two_lubinTateLog (hq : 2 ≤ q) (j : Fin 1) :
    ModEqDegree 2 (lubinTateLog K π q j) (X j) := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = Finsupp.single default k := ⟨n default, Finsupp.unique_single n⟩
  rw [Finsupp.degree_single] at hn
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · rw [Finsupp.single_zero, coeff_zero_X, coeff_zero_eq_constantCoeff_apply]
    exact constantCoeff_ghostSeries _ (by omega) _
  · rw [Subsingleton.elim j default, coeff_index_single_self_X]
    refine (coeff_ghostSeries_pow _ hq _ (k := 0) ?_).trans (by rw [pow_zero, one_mul])
    rw [Finsupp.single_eq_same, pow_zero]

/-- The functional equation of the logarithm. -/
theorem isOfType_lubinTateLogMap {B L : Type*} [CommRing B] [CommRing L] [Algebra B L] [Algebra K L]
    {D : FunctionalEquationData B L} (hD : D.q = q)
    (hσ : D.σ (algebraMap K L (algebraMap A K π)⁻¹) = algebraMap K L (algebraMap A K π)⁻¹) :
    IsOfType D (singleType (algebraMap K L (algebraMap A K π)⁻¹)) (lubinTateLogMap K π q L) := by
  subst hD
  have e : lubinTateLogMap K π D.q L = fun _ ↦
      ghostSeries (Fin 1) (algebraMap K L (algebraMap A K π)⁻¹) D.q fun _ ↦ 1 := by
    funext j
    refine (map_ghostSeries _ _ _ _).trans ?_
    simp only [map_one]
  rw [e]
  exact isOfType_ghostSeries hσ (one_mem _) fun n ↦ by
    rw [map_one, sub_self, mul_zero]
    exact zero_mem _

variable [IsDomain A] [IsDiscreteValuationRing A] [Finite (ResidueField A)] [FaithfulSMul A K]
  {π} (hπ : Irreducible π) (hcard : Nat.card (ResidueField A) = q) (hq : 2 ≤ q)

omit [IsDomain A] [IsDiscreteValuationRing A] [Finite (ResidueField A)] [FaithfulSMul A K] in
/-- A formal `A`-module whose law and `A`-endomorphisms are given by `f` has the logarithm `f`. -/
theorem isLogarithm_of_lawOfLog {B L : Type*} [CommRing B] [Algebra A B] [CommRing L] [Algebra A L]
    [Algebra B L] [IsScalarTower A B L] {m : ℕ} {f : Fin m → MvPowerSeries (Fin m) L}
    (hf : ∀ j, ModEqDegree 2 (f j) (X j)) {M : MvFormalAModule A B m}
    (hlaw : ∀ i, MvPowerSeries.map (algebraMap B L) (M.law.toFun i) = lawOfLog f i)
    (hsmul : ∀ a i, MvPowerSeries.map (algebraMap B L) (M.smul a i) =
      smulOfLog f (algebraMap B L (algebraMap A B a)) i) :
    M.toInfiniteDimFormalAModule.IsLogarithm f := by
  refine ⟨hasSubst_of_constantCoeff_zero (constantCoeff_of_modEqDegree hf), fun i e he ↦ hf i e he,
    fun i ↦ ?_, fun a i ↦ ?_⟩
  · exact (congrArg (fun u ↦ (f i).subst u) (funext hlaw)).trans (subst_lawOfLog hf i)
  · refine (congrArg (fun u ↦ (f i).subst u) (funext (hsmul a))).trans ?_
    rw [subst_smulOfLog hf, ← IsScalarTower.algebraMap_apply]

include hπ hcard hq in
/-- The Lubin–Tate formal `A`-module, with logarithm `Σ π⁻ⁿ X^{qⁿ}`. -/
theorem exists_lubinTateModule :
    ∃ G : MvFormalAModule A A 1, G.toInfiniteDimFormalAModule.IsLogarithm (lubinTateLog K π q) := by
  have hlin := modEqDegree_two_lubinTateLog K π hq
  have hf : IsOfType (residueData A K) (singleType (algebraMap A K π)⁻¹) (lubinTateLog K π q) :=
    isOfType_lubinTateLogMap K π (D := residueData A K) hcard rfl
  have hS (i : ℕ+) (j k : Fin 1) (a : A) (ha : a ∈ (residueData A K).𝔞) :
      singleType (algebraMap A K π)⁻¹ i j k * algebraMap A K a ∈ (algebraMap A K).range := by
    refine singleType_mul_mem (D := residueData A K) (fun a ha ↦ ?_) i j k a ha
    change a ∈ maximalIdeal A at ha
    rw [hπ.maximalIdeal_eq] at ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 ha
    refine ⟨b, ?_⟩
    rw [map_mul, inv_mul_cancel_left₀]
    rw [Ne, FaithfulSMul.algebraMap_eq_zero_iff]
    exact hπ.ne_zero
  have hsmul (a : A) (i : Fin 1) (e : Fin 1 →₀ ℕ) :
      coeff e (smulOfLog (lubinTateLog K π q) (algebraMap A K a) i) ∈ (algebraMap A K).range := by
    have hg := hf.C_mul (a := a) rfl
    simp only [← smul_eq_C_mul] at hg
    exact hf.coeff_compInv_subst_mem hS hlin hg i e
  obtain ⟨G, h1, h2⟩ := exists_mvFormalAModule (A := A) (FaithfulSMul.algebraMap_injective A K)
    hlin (hf.coeff_lawOfLog_mem hS hlin) hsmul
  exact ⟨G, isLogarithm_of_lawOfLog hlin h1 h2⟩

section Polynomial

variable (σ : Type*)

/-- `σ(π⁻¹) = π⁻¹` over a ring of polynomials. -/
theorem σ_inv : (polynomialResidueData A K σ).σ (algebraMap K _ (algebraMap A K π)⁻¹) =
    algebraMap K _ (algebraMap A K π)⁻¹ := by
  rw [σ_polynomialResidueData K rfl]
  exact MvPolynomial.expand_C _ _

include hcard in
/-- The functional equation of the logarithm over a ring of polynomials. -/
theorem isOfType_lubinTateLog_polynomial : IsOfType (polynomialResidueData A K σ)
    (singleType (algebraMap K (MvPolynomial σ K) (algebraMap A K π)⁻¹))
    (lubinTateLogMap K π q (MvPolynomial σ K)) :=
  isOfType_lubinTateLogMap K π hcard (σ_inv K σ)

include hπ in
/-- `π⁻¹ 𝔪 A[σ] ⊂ A[σ]`. -/
theorem singleType_inv_mul_mem (i : ℕ+) (j k : Fin 1) (a : MvPolynomial σ A)
    (ha : a ∈ (polynomialResidueData A K σ).𝔞) :
    singleType (algebraMap K (MvPolynomial σ K) (algebraMap A K π)⁻¹) i j k * algebraMap _ _ a ∈
      (algebraMap (MvPolynomial σ A) (MvPolynomial σ K)).range := by
  refine singleType_mul_mem (D := polynomialResidueData A K σ) (fun a ha ↦ ?_) i j k a ha
  have := C_inv_mul_mul_mem K hπ (one_mem _) ha
  rwa [mul_one] at this

omit [IsDomain A] [IsDiscreteValuationRing A] [Finite (ResidueField A)] in
include hπ in
/-- `π⁻¹ π = 1` over a ring of polynomials. -/
theorem algebraMap_inv_mul : algebraMap K (MvPolynomial σ K) (algebraMap A K π)⁻¹ *
    algebraMap (MvPolynomial σ A) (MvPolynomial σ K) (MvPolynomial.C π) = 1 := by
  have hπ0 : algebraMap A K π ≠ 0 := by
    rw [Ne, FaithfulSMul.algebraMap_eq_zero_iff]
    exact hπ.ne_zero
  rw [algebraMap_C, IsScalarTower.algebraMap_apply A K (MvPolynomial σ K), ← map_mul,
    inv_mul_cancel₀ hπ0, map_one]

end Polynomial

include hπ hcard hq in
/-- A sequence over a ring of polynomials has a curve with its ghost components. -/
theorem exists_wittCurve {σ : Type*} (c : ℕ → MvPolynomial σ A) :
    ∃ γ : PowerSeries (MvPolynomial σ A), PowerSeries.constantCoeff γ = 0 ∧
      ∀ j, (lubinTateLogMap K π q (MvPolynomial σ K) j).subst
        (fun _ : Fin 1 ↦ PowerSeries.map (algebraMap _ (MvPolynomial σ K)) γ) =
          ghostSeries Unit (algebraMap K _ (algebraMap A K π)⁻¹) q fun n ↦
            algebraMap _ (MvPolynomial σ K) (ghost (MvPolynomial.C π) q c n) := by
  have hlin (j : Fin 1) : ModEqDegree 2 (lubinTateLogMap K π q (MvPolynomial σ K) j) (X j) :=
    modEqDegree_map_X _ (modEqDegree_two_lubinTateLog K π hq j)
  have hf := isOfType_lubinTateLog_polynomial K (π := π) hcard σ
  have hS := singleType_inv_mul_mem K hπ σ
  have hx : IsOfType (polynomialResidueData A K σ)
      (singleType (algebraMap K (MvPolynomial σ K) (algebraMap A K π)⁻¹)) fun _ : Fin 1 ↦
        ghostSeries Unit (algebraMap K _ (algebraMap A K π)⁻¹) q fun n ↦
          algebraMap _ (MvPolynomial σ K) (ghost (MvPolynomial.C π) q c n) := by
    subst hcard
    refine isOfType_ghostSeries (D := polynomialResidueData A K σ) (σ_inv K σ) ⟨_, rfl⟩ fun n ↦ ?_
    obtain ⟨y, hy⟩ := (isBase_of_irreducible hπ).ghost_mem c n
    refine ⟨y, ?_⟩
    have h2 : (polynomialResidueData A K σ).σ
        (algebraMap _ _ (ghost (MvPolynomial.C π) (Nat.card (ResidueField A)) c n)) =
          algebraMap _ (MvPolynomial σ K) (MvPolynomial.expand (Nat.card (ResidueField A))
            (ghost (MvPolynomial.C π) (Nat.card (ResidueField A)) c n)) := by
      rw [σ_polynomialResidueData K rfl]
      exact (MvPolynomial.map_expand _ _ _).symm
    rw [h2, ← map_sub, hy, map_mul, map_pow, ← mul_assoc, ← mul_pow, algebraMap_inv_mul K hπ,
      one_pow, one_mul]
  have h := hf.coeff_compInv_subst_mem hS hlin hx
  obtain ⟨w, hmap⟩ : ∃ w : PowerSeries (MvPolynomial σ A), ∀ i : Fin 1,
      PowerSeries.map (algebraMap _ (MvPolynomial σ K)) w =
        (compInv (lubinTateLogMap K π q (MvPolynomial σ K)) i).subst fun _ : Fin 1 ↦
          ghostSeries Unit (algebraMap K _ (algebraMap A K π)⁻¹) q fun n ↦
            algebraMap _ (MvPolynomial σ K) (ghost (MvPolynomial.C π) q c n) :=
    ⟨fun e ↦ (h 0 e).choose, fun i ↦ by
      rw [Subsingleton.elim i 0]
      exact MvPowerSeries.ext fun e ↦ (h 0 e).choose_spec⟩
  refine ⟨w, (polynomialResidueData A K σ).injective ?_, fun j ↦ ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_map, hmap 0, map_zero,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact constantCoeff_compInv_subst hlin hx.constantCoeff_eq_zero 0
  · rw [funext hmap]
    exact subst_compInv_subst hlin hx.constantCoeff_eq_zero j

end ComplementaryLemmas.FunctionalEquation
