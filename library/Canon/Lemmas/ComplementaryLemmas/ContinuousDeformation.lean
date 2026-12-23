/-
The universal deformation of a continuous character of `ℤ_pⁿ`.
-/
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.MahlerBasis
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.MvPowerSeries.PiTopology
import Mathlib.RingTheory.PowerSeries.Binomial

/-!
# The universal deformation of a continuous character of `ℤ_pⁿ`

Let `K` be a topological field that contains `ℤ_p` continuously, for example the algebraic closure
of `ℚ_p`, and let `ρ` be a continuous character of the profinite group `ℤ_pⁿ` with values in `Kˣ`.
A continuous deformation of `ρ` to an Artinian local `K`-algebra `A` is a homomorphism `ψ` to `Aˣ`
whose coordinates are continuous and which is `ρ` modulo the maximal ideal.  The universal one has
values in the power series in `n` variables: it is `z ↦ ρ(z) ∏ᵢ (1 + xᵢ) ^ zᵢ`.

The continuity is essential: `ℤ_p` has too many homomorphisms of abstract groups to the dual numbers
for a universal deformation to exist.

## Main results

All names are in `ComplementaryLemmas.ContinuousDeformation`.

* `evalNilpotent`, `eq_evalNilpotent`: the maps of algebras from the ring of power series to a ring
  in which the values of the variables generate a nilpotent ideal.
* `maximalIdeal_mvPowerSeries`, `isAdicComplete_mvPowerSeries`, `residue_surjective_mvPowerSeries`:
  the ring of power series over a field is a complete local ring with that residue field.
* `universalCharacter`: the universal deformation; `continuous_binomialCharacter`: continuity.
* `existsUnique_algHom`: the universal property.
-/

noncomputable section

open IsLocalRing

namespace ComplementaryLemmas.ContinuousDeformation

section Evaluation

open MvPolynomial

variable {σ k A : Type*} [Field k] [CommRing A] [Algebra k A]

/-- A polynomial in the `N`-th power of the ideal of the variables vanishes at elements that
generate an ideal with vanishing `N`-th power. -/
theorem aeval_eq_zero {a : σ → A} {N : ℕ} (ha : Ideal.span (Set.range a) ^ N = ⊥)
    {p : MvPolynomial σ k} (hp : p ∈ idealOfVars σ k ^ N) : aeval a p = 0 := by
  have h : Ideal.map (aeval a : MvPolynomial σ k →ₐ[k] A) (idealOfVars σ k ^ N) = ⊥ := by
    rw [Ideal.map_pow, Ideal.map_span, ← Set.range_comp, ← ha]
    congr 3
    ext i
    simp
  simpa [h] using Ideal.mem_map_of_mem (aeval a : MvPolynomial σ k →ₐ[k] A) hp

variable [Finite σ]

/-- The value of a power series at elements that generate a nilpotent ideal. -/
def evalNilpotent (a : σ → A) (N : ℕ) (ha : Ideal.span (Set.range a) ^ N = ⊥) :
    MvPowerSeries σ k →ₐ[k] A :=
  (Ideal.Quotient.liftₐ (idealOfVars σ k ^ N) (aeval a) fun _ hp ↦ aeval_eq_zero ha hp).comp
    ((MvPowerSeries.truncTotalAlgHom σ k N).restrictScalars k)

/-- The value of a power series is the value of its truncation. -/
theorem evalNilpotent_apply (a : σ → A) (N : ℕ) (ha : Ideal.span (Set.range a) ^ N = ⊥)
    (f : MvPowerSeries σ k) : evalNilpotent a N ha f = aeval a (f.truncTotal N) :=
  rfl

/-- The value of a polynomial. -/
theorem evalNilpotent_coe (a : σ → A) (N : ℕ) (ha : Ideal.span (Set.range a) ^ N = ⊥)
    (p : MvPolynomial σ k) : evalNilpotent a N ha (p : MvPowerSeries σ k) = aeval a p := by
  rw [evalNilpotent_apply, ← sub_eq_zero, ← map_sub]
  refine aeval_eq_zero ha ((mem_pow_idealOfVars_iff' ..).mpr fun x hx ↦ ?_)
  rw [coeff_sub, MvPowerSeries.coeff_truncTotal _ hx, coeff_coe, sub_self]

/-- A power series without terms of degree less than `N` lies in the `N`-th power of the ideal of
the variables. -/
theorem mem_smul_top_of_truncTotal_eq_zero {N : ℕ} {f : MvPowerSeries σ k}
    (hf : f.truncTotal N = 0) :
    f ∈ (idealOfVars σ k ^ N • ⊤ : Submodule (MvPolynomial σ k) (MvPowerSeries σ k)) := by
  let e := (MvPowerSeries.toAdicCompletionAlgEquiv σ k).toLinearEquiv
  have he : e f ∈ (idealOfVars σ k ^ N • ⊤ :
      Submodule (MvPolynomial σ k) (AdicCompletion (idealOfVars σ k) (MvPolynomial σ k))) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval (idealOfVars_fg σ k), LinearMap.mem_ker]
    change Submodule.Quotient.mk (f.truncTotal N) = 0
    rw [hf, Submodule.Quotient.mk_zero]
  have := Submodule.mem_map_of_mem (f := e.symm.toLinearMap) he
  rw [Submodule.map_smul''] at this
  simpa using this

omit [Finite σ] in
/-- A polynomial as a power series. -/
theorem algebraMap_mvPolynomial (p : MvPolynomial σ k) :
    algebraMap (MvPolynomial σ k) (MvPowerSeries σ k) p = p := by
  simp [MvPowerSeries.algebraMap_apply']

/-- A map out of the ring of power series that sends the variables to elements that generate a
nilpotent ideal is the evaluation at these elements. -/
theorem eq_evalNilpotent {φ : MvPowerSeries σ k →ₐ[k] A} {a : σ → A} {N : ℕ}
    (ha : Ideal.span (Set.range a) ^ N = ⊥) (hφ : ∀ i, φ (MvPowerSeries.X i) = a i) :
    φ = evalNilpotent a N ha := by
  have hpoly : ∀ p : MvPolynomial σ k, φ (p : MvPowerSeries σ k) = aeval a p := fun p ↦ by
    have : φ.comp (MvPolynomial.coeToMvPowerSeries.algHom k) = aeval a := by
      ext i
      simp [hφ]
    have h := DFunLike.congr_fun this p
    simpa using h
  refine AlgHom.ext fun f ↦ ?_
  rw [evalNilpotent_apply, ← hpoly, ← sub_eq_zero, ← map_sub]
  have hmem := mem_smul_top_of_truncTotal_eq_zero (N := N)
    (f := f - (f.truncTotal N : MvPowerSeries σ k)) (by
      ext d
      rw [MvPowerSeries.coeff_truncTotal_eq_ite, map_sub, MvPolynomial.coeff_coe,
        MvPowerSeries.coeff_truncTotal_eq_ite, coeff_zero]
      split_ifs <;> simp)
  refine Submodule.smul_induction_on hmem (fun p hp h _ ↦ ?_) fun x y hx hy ↦ by
    rw [map_add, hx, hy, add_zero]
  rw [Algebra.smul_def, map_mul, algebraMap_mvPolynomial, hpoly, aeval_eq_zero ha hp, zero_mul]

/-- The value of a power series at fixed elements is a linear function of finitely many
coefficients. -/
theorem evalNilpotent_eq_sum (a : σ → A) (N : ℕ) (ha : Ideal.span (Set.range a) ^ N = ⊥)
    (f : MvPowerSeries σ k) : evalNilpotent a N ha f =
      ∑ d ∈ (Finsupp.finite_of_degree_lt N).toFinset,
        MvPowerSeries.coeff d f • aeval a (monomial d (1 : k)) := by
  rw [evalNilpotent_apply, MvPowerSeries.truncTotal, MvPowerSeries.truncFinset_apply, map_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]

/-- A map out of the ring of power series that sends the variables to elements of the maximal ideal
with nilpotent span is local. -/
theorem isLocalHom_evalNilpotent [IsLocalRing A] (a : σ → A) (N : ℕ)
    (ha : Ideal.span (Set.range a) ^ N = ⊥) (hm : ∀ i, a i ∈ maximalIdeal A) :
    IsLocalHom (evalNilpotent (k := k) a N ha) := by
  refine ⟨fun f hf ↦ ?_⟩
  by_contra h
  have h0 : MvPowerSeries.constantCoeff f = 0 := by
    by_contra h0
    exact h (MvPowerSeries.isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 h0))
  have hmem : f.truncTotal N ∈ idealOfVars σ k ^ 1 := by
    refine (mem_pow_idealOfVars_iff' ..).mpr fun x hx ↦ ?_
    obtain rfl : x = 0 := (Finsupp.degree_eq_zero_iff x).1 (by simpa using hx)
    rw [MvPowerSeries.coeff_truncTotal_eq_ite, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, h0,
      ite_self]
  have hle : Ideal.map (aeval a : MvPolynomial σ k →ₐ[k] A) (idealOfVars σ k ^ 1) ≤
      maximalIdeal A := by
    rw [pow_one, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    simpa using hm i
  exact (mem_maximalIdeal _).1 (hle (Ideal.mem_map_of_mem _ hmem)) hf

open scoped MvPowerSeries.WithPiTopology in
/-- The coordinates of the value of a power series are continuous functions of its coefficients. -/
theorem continuous_dual_evalNilpotent [TopologicalSpace k] [IsTopologicalRing k] (a : σ → A) (N : ℕ)
    (ha : Ideal.span (Set.range a) ^ N = ⊥) (l : Module.Dual k A) :
    Continuous fun f : MvPowerSeries σ k ↦ l (evalNilpotent a N ha f) := by
  simp only [evalNilpotent_eq_sum, map_sum, map_smul, smul_eq_mul]
  exact continuous_finsetSum _ fun d _ ↦
    (MvPowerSeries.WithPiTopology.continuous_coeff k d).mul continuous_const

end Evaluation

section Ring

variable (σ k : Type*) [Finite σ] [Field k]

/-- The maximal ideal of the ring of power series is generated by the variables. -/
theorem maximalIdeal_mvPowerSeries : maximalIdeal (MvPowerSeries σ k) =
    Ideal.span (Set.range MvPowerSeries.X) := by
  refine le_antisymm (fun f hf ↦ ?_) (Ideal.span_le.2 ?_)
  · have h0 : MvPowerSeries.constantCoeff f = 0 := by
      by_contra h0
      exact (mem_maximalIdeal _).1 hf
        (MvPowerSeries.isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 h0))
    have hmem := mem_smul_top_of_truncTotal_eq_zero (N := 1) (f := f) (by
      ext d
      rw [MvPowerSeries.coeff_truncTotal_eq_ite, MvPolynomial.coeff_zero]
      split_ifs with h
      · obtain rfl : d = 0 := (Finsupp.degree_eq_zero_iff d).1 (Nat.lt_one_iff.1 h)
        rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, h0]
      · rfl)
    refine Submodule.smul_induction_on hmem (fun p hp h _ ↦ ?_) fun x y ↦ add_mem
    rw [Algebra.smul_def]
    refine Ideal.mul_mem_right _ _ ?_
    have hX : (algebraMap (MvPolynomial σ k) (MvPowerSeries σ k) ∘ MvPolynomial.X) =
        MvPowerSeries.X := funext fun i ↦ by simp [algebraMap_mvPolynomial]
    have := Ideal.mem_map_of_mem (algebraMap (MvPolynomial σ k) (MvPowerSeries σ k)) hp
    rwa [pow_one, Ideal.map_span, ← Set.range_comp, hX] at this
  · rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff]
    simp

/-- The ring of power series is complete. -/
theorem isAdicComplete_mvPowerSeries :
    IsAdicComplete (maximalIdeal (MvPowerSeries σ k)) (MvPowerSeries σ k) := by
  rw [maximalIdeal_mvPowerSeries]
  infer_instance

omit [Finite σ] in
/-- The residue field of the ring of power series is the field of coefficients. -/
theorem residue_surjective_mvPowerSeries : Function.Surjective
    ((residue (MvPowerSeries σ k)).comp (algebraMap k (MvPowerSeries σ k))) := by
  intro x
  obtain ⟨f, rfl⟩ := residue_surjective x
  refine ⟨MvPowerSeries.constantCoeff f, ?_⟩
  rw [RingHom.comp_apply, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, mem_maximalIdeal,
    mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff]
  simp [MvPowerSeries.algebraMap_apply]

end Ring

section Binomial

variable (R σ K : Type*) [CommRing R] [BinomialRing R] [Fintype σ] [Field K] [Algebra R K]

/-- The character `z ↦ ∏ᵢ (1 + xᵢ) ^ zᵢ` of `Rⁿ` with values in the power series over `K`, for a
ring `R` with binomial coefficients. -/
def binomialCharacter : Multiplicative (σ → R) →* (MvPowerSeries σ K)ˣ :=
  MonoidHom.toHomUnits
    { toFun z := ∏ i, (PowerSeries.binomialSeries K (z.toAdd i)).toMvPowerSeries i
      map_one' := by simp
      map_mul' z w := by simp [Finset.prod_mul_distrib] }

variable {R σ}

/-- The value of the character. -/
theorem coe_binomialCharacter (z : Multiplicative (σ → R)) :
    (binomialCharacter R σ K z : MvPowerSeries σ K) =
      ∏ i, (PowerSeries.binomialSeries K (z.toAdd i)).toMvPowerSeries i :=
  rfl

variable (R) in
/-- The character at a vector of natural numbers. -/
theorem binomialCharacter_natCast (n : σ → ℕ) :
    (binomialCharacter R σ K (.ofAdd fun i ↦ (n i : R)) : MvPowerSeries σ K) =
      ∏ i, (1 + MvPowerSeries.X i) ^ n i := by
  simp [coe_binomialCharacter]

variable (R) in
/-- The character at a unit vector. -/
theorem binomialCharacter_single [DecidableEq σ] (i : σ) :
    (binomialCharacter R σ K (.ofAdd (Pi.single i 1)) : MvPowerSeries σ K) =
      1 + MvPowerSeries.X i := by
  have h : (fun j ↦ ((Pi.single i 1 : σ → ℕ) j : R)) = Pi.single i 1 :=
    funext fun j ↦ by simp [Pi.single_apply]
  rw [← h, binomialCharacter_natCast, Finset.prod_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp),
    Pi.single_eq_same, pow_one]

/-- The character `z ↦ ρ(z) ∏ᵢ (1 + xᵢ) ^ zᵢ` that deforms the character `ρ`. -/
def universalCharacter (ρ : Multiplicative (σ → R) →* Kˣ) :
    Multiplicative (σ → R) →* (MvPowerSeries σ K)ˣ :=
  (Units.map (algebraMap K (MvPowerSeries σ K)).toMonoidHom).comp ρ * binomialCharacter R σ K

variable {K}

/-- The value of the deformation. -/
theorem coe_universalCharacter (ρ : Multiplicative (σ → R) →* Kˣ)
    (z : Multiplicative (σ → R)) : (universalCharacter K ρ z : MvPowerSeries σ K) =
      algebraMap K (MvPowerSeries σ K) (ρ z) * binomialCharacter R σ K z :=
  rfl

/-- The universal character reduces to `ρ`. -/
theorem constantCoeff_universalCharacter (ρ : Multiplicative (σ → R) →* Kˣ)
    (z : Multiplicative (σ → R)) :
    MvPowerSeries.constantCoeff (universalCharacter K ρ z : MvPowerSeries σ K) = ρ z := by
  rw [coe_universalCharacter, coe_binomialCharacter, map_mul, map_prod]
  have h : ∀ w : R, MvPowerSeries.constantCoeff (PowerSeries.binomialSeries K w) = 1 :=
    PowerSeries.binomialSeries_constantCoeff
  simp [PowerSeries.toMvPowerSeries_apply, h, MvPowerSeries.algebraMap_apply]

end Binomial

section Character

open scoped MvPowerSeries.WithPiTopology

variable {p : ℕ} [Fact p.Prime] {σ : Type*} [Fintype σ] (K : Type*) [Field K] [Algebra ℤ_[p] K]

/-- The character is continuous for the topology of the coefficients. -/
theorem continuous_binomialCharacter [TopologicalSpace K] [IsTopologicalRing K]
    (hK : Continuous (algebraMap ℤ_[p] K)) :
    Continuous fun z : σ → ℤ_[p] ↦
      (binomialCharacter ℤ_[p] σ K (.ofAdd z) : MvPowerSeries σ K) := by
  simp only [coe_binomialCharacter, toAdd_ofAdd]
  refine continuous_finsetProd _ fun i _ ↦ continuous_pi fun d ↦ ?_
  change Continuous fun z : σ → ℤ_[p] ↦ MvPowerSeries.coeff d
    ((PowerSeries.binomialSeries K (z i)).toMvPowerSeries i)
  simp only [PowerSeries.toMvPowerSeries_apply, MvPowerSeries.coeff_rename]
  refine continuous_finsetSum _ fun e _ ↦ ?_
  have h : ∀ w : ℤ_[p], MvPowerSeries.coeff e (PowerSeries.binomialSeries K w) =
      algebraMap ℤ_[p] K (Ring.choose w (e ())) := fun w ↦ by
    rw [← PowerSeries.coeff_def (s := e) rfl, PowerSeries.binomialSeries_coeff,
      Algebra.algebraMap_eq_smul_one]
  simp only [h]
  exact hK.comp ((PadicInt.continuous_choose _).comp (continuous_apply i))

variable {K} {A : Type*} [CommRing A] [Algebra K A] [IsLocalRing A] [IsArtinianRing A]

/-- **The universal property**: a continuous homomorphism from `ℤ_pⁿ` to the units of an Artinian
local algebra that is trivial modulo the maximal ideal comes from exactly one map of algebras out of
the ring of power series, and this map is local. -/
theorem exists_algHom [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]
    (hK : Continuous (algebraMap ℤ_[p] K)) (ψ : Multiplicative (σ → ℤ_[p]) →* Aˣ)
    (hψ : ∀ l : Module.Dual K A, Continuous fun z : σ → ℤ_[p] ↦ l (ψ (.ofAdd z) : A))
    (hres : ∀ z, (ψ z : A) - 1 ∈ maximalIdeal A) :
    ∃ φ : MvPowerSeries σ K →ₐ[K] A, IsLocalHom φ ∧
      (∀ z, φ (binomialCharacter ℤ_[p] σ K z) = ψ z) ∧ ∀ φ' : MvPowerSeries σ K →ₐ[K] A,
        (∀ z, φ' (binomialCharacter ℤ_[p] σ K z) = ψ z) → φ' = φ := by
  classical
  obtain ⟨N, hN⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := A)
  let a : σ → A := fun i ↦ (ψ (.ofAdd (Pi.single i 1)) : A) - 1
  have ha : Ideal.span (Set.range a) ^ N = ⊥ := by
    refine le_bot_iff.1 ((Ideal.pow_right_mono (Ideal.span_le.2 ?_) N).trans_eq hN)
    rintro _ ⟨i, rfl⟩
    rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    exact hres _
  have hval : ∀ φ : MvPowerSeries σ K →ₐ[K] A, (∀ i, φ (MvPowerSeries.X i) = a i) →
      ∀ n : σ → ℕ, φ (binomialCharacter ℤ_[p] σ K (.ofAdd fun i ↦ (n i : ℤ_[p]))) =
        ψ (.ofAdd fun i ↦ (n i : ℤ_[p])) := fun φ hφ n ↦ by
    have hn : Multiplicative.ofAdd (fun i ↦ (n i : ℤ_[p])) =
        ∏ i, (Multiplicative.ofAdd (Pi.single i (1 : ℤ_[p]))) ^ n i := by
      refine Multiplicative.toAdd.injective (funext fun j ↦ ?_)
      simp [Pi.single_apply]
    rw [binomialCharacter_natCast, hn, map_prod, map_prod]
    simp [hφ, a]
  have hX : ∀ i, evalNilpotent (k := K) a N ha (MvPowerSeries.X i) = a i := fun i ↦ by
    rw [← MvPolynomial.coe_X, evalNilpotent_coe, MvPolynomial.aeval_X]
  have hdense : DenseRange fun n : σ → ℕ ↦ fun i ↦ (n i : ℤ_[p]) :=
    DenseRange.piMap fun _ ↦ PadicInt.denseRange_natCast
  have key : ∀ (l : Module.Dual K A) (z : σ → ℤ_[p]),
      l (evalNilpotent (k := K) a N ha (binomialCharacter ℤ_[p] σ K (.ofAdd z))) =
        l (ψ (.ofAdd z) : A) := fun l ↦ congrFun <| hdense.equalizer
    ((continuous_dual_evalNilpotent a N ha l).comp (continuous_binomialCharacter K hK)) (hψ l)
      (funext fun n ↦ congrArg l (hval _ hX n))
  refine ⟨evalNilpotent a N ha, isLocalHom_evalNilpotent a N ha fun i ↦ hres _, fun z ↦ ?_,
    fun φ hφ ↦ eq_evalNilpotent ha fun i ↦ ?_⟩
  · rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
    intro l
    rw [map_sub, sub_eq_zero]
    exact key l z.toAdd
  · have h := hφ (.ofAdd (Pi.single i 1))
    rw [binomialCharacter_single, map_add, map_one] at h
    exact eq_sub_of_add_eq' h

/-- **The universal deformation of a continuous character of `ℤ_pⁿ`**: every continuous deformation
`ψ` of `ρ` to an Artinian local algebra comes from exactly one local map of algebras out of the ring
of power series in `n` variables. -/
theorem existsUnique_algHom [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]
    [ContinuousInv₀ K] (hK : Continuous (algebraMap ℤ_[p] K))
    {ρ : Multiplicative (σ → ℤ_[p]) →* Kˣ}
    (hρ : Continuous fun z : σ → ℤ_[p] ↦ (ρ (.ofAdd z) : K)) (ψ : Multiplicative (σ → ℤ_[p]) →* Aˣ)
    (hψ : ∀ l : Module.Dual K A, Continuous fun z : σ → ℤ_[p] ↦ l (ψ (.ofAdd z) : A))
    (hres : ∀ z, (ψ z : A) - algebraMap K A (ρ z) ∈ maximalIdeal A) :
    ∃! φ : MvPowerSeries σ K →ₐ[K] A, IsLocalHom φ ∧ ∀ z, φ (universalCharacter K ρ z) = ψ z := by
  let c : Multiplicative (σ → ℤ_[p]) →* Aˣ := (Units.map (algebraMap K A).toMonoidHom).comp ρ
  have hc : ∀ z, ((c⁻¹ * ψ) z : A) = (ρ z : K)⁻¹ • (ψ z : A) := fun z ↦ by
    have h : ((c z)⁻¹ : Aˣ) = Units.map (algebraMap K A).toMonoidHom (ρ z)⁻¹ := by simp [c]
    rw [MonoidHom.mul_apply, MonoidHom.inv_apply, Units.val_mul, h, Algebra.smul_def]
    simp
  have hcont : ∀ l : Module.Dual K A,
      Continuous fun z : σ → ℤ_[p] ↦ l ((c⁻¹ * ψ) (.ofAdd z) : A) := fun l ↦ by
    simp only [hc, map_smul]
    exact (hρ.inv₀ fun z ↦ (ρ (.ofAdd z)).ne_zero).smul (hψ l)
  have hres' : ∀ z, ((c⁻¹ * ψ) z : A) - 1 ∈ maximalIdeal A := fun z ↦ by
    have h : ((c⁻¹ * ψ) z : A) - 1 = (ρ z : K)⁻¹ • ((ψ z : A) - algebraMap K A (ρ z)) := by
      rw [hc, smul_sub, Algebra.algebraMap_eq_smul_one, smul_smul,
        inv_mul_cancel₀ (ρ z).ne_zero, one_smul]
    rw [h]
    exact Submodule.smul_of_tower_mem _ _ (hres z)
  obtain ⟨φ, hloc, hφ, huniq⟩ := exists_algHom hK (c⁻¹ * ψ) hcont hres'
  refine ⟨φ, ⟨hloc, fun z ↦ ?_⟩, fun φ' h ↦ huniq φ' fun z ↦ ?_⟩
  · rw [coe_universalCharacter, map_mul, AlgHom.commutes, hφ, hc, ← Algebra.smul_def, smul_smul,
      mul_inv_cancel₀ (ρ z).ne_zero, one_smul]
  · rw [hc, ← h.2 z, coe_universalCharacter, map_mul, AlgHom.commutes, ← Algebra.smul_def,
      smul_smul, inv_mul_cancel₀ (ρ z).ne_zero, one_smul]

variable (p)

/-- The `p`-adic integers lie continuously in the `p`-adic numbers. -/
theorem continuous_algebraMap_padic : Continuous (algebraMap ℤ_[p] ℚ_[p]) :=
  continuous_subtype_val

/-- The `p`-adic integers lie continuously in the algebraic closure of the `p`-adic numbers. -/
theorem continuous_algebraMap_padicAlgCl : Continuous (algebraMap ℤ_[p] (PadicAlgCl p)) := by
  rw [IsScalarTower.algebraMap_eq ℤ_[p] ℚ_[p] (PadicAlgCl p)]
  exact (continuous_algebraMap ℚ_[p] (PadicAlgCl p)).comp (continuous_algebraMap_padic p)

end Character

end ComplementaryLemmas.ContinuousDeformation
