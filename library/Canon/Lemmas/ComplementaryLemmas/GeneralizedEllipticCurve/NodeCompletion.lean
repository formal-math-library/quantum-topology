import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.RingHom
import Mathlib.RingTheory.MvPowerSeries.Equiv

/-!
# The completed local ring of an ordinary double point
-/

noncomputable section

namespace ComplementaryLemmas

section PowerSeries

variable {σ L S : Type*} [CommRing L] [CommRing S] (I : Ideal S) (u : MvPolynomial σ L →+* S)

theorem map_mem_pow (hu : ∀ i, u (.X i) ∈ I) (n : ℕ) {p : MvPolynomial σ L}
    (hp : p ∈ MvPolynomial.idealOfVars σ L ^ n) : u p ∈ I ^ n := by
  have h : (MvPolynomial.idealOfVars σ L).map u ≤ I := by
    rw [Ideal.map_le_iff_le_comap, MvPolynomial.idealOfVars, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hu i
  have h' := Ideal.mem_map_of_mem u hp
  rw [Ideal.map_pow] at h'
  exact Ideal.pow_right_mono h n h'

variable [Finite σ]

/-- A homomorphism on polynomials extends to power series with values in a completion. -/
theorem exists_powerSeries_lift (hu : ∀ i, u (.X i) ∈ I) :
    ∃ θ : MvPowerSeries σ L →+* AdicCompletion I S, ∀ n f,
      AdicCompletion.evalₐ I n (θ f) = Ideal.Quotient.mk _ (u (f.truncTotal n)) := by
  let φ (n : ℕ) : MvPowerSeries σ L →+* S ⧸ I ^ n :=
    (Ideal.quotientMap (I ^ n) u fun _ => map_mem_pow I u hu n).comp
      (MvPowerSeries.truncTotalAlgHom σ L n).toRingHom
  have hφ (n f) : φ n f = Ideal.Quotient.mk _ (u (f.truncTotal n)) := rfl
  refine ⟨AdicCompletion.liftRingHom I φ fun {m n} h => RingHom.ext fun f => ?_, fun n f =>
    AdicCompletion.evalₐ_liftRingHom I φ _ n f⟩
  change Ideal.Quotient.factorPow I h (φ n f) = φ m f
  rw [hφ, hφ]
  refine Ideal.Quotient.eq.2 ?_
  rw [← map_sub]
  exact map_mem_pow I u hu m
    (MvPowerSeries.truncTotal_sub_truncTotal_mem_pow_idealOfVars h le_rfl f)

variable {I u}

theorem powerSeries_lift_coe (hu : ∀ i, u (.X i) ∈ I) {θ : MvPowerSeries σ L →+* AdicCompletion I S}
    (hθ : ∀ n f, AdicCompletion.evalₐ I n (θ f) = Ideal.Quotient.mk _ (u (f.truncTotal n)))
    (p : MvPolynomial σ L) : θ p = algebraMap S _ (u p) := by
  refine AdicCompletion.ext_evalₐ fun n => ?_
  rw [hθ]
  refine Eq.trans ?_ (AdicCompletion.evalₐ_of I n (u p)).symm
  refine Ideal.Quotient.eq.2 ?_
  rw [← map_sub]
  exact map_mem_pow I u hu n ((MvPolynomial.mem_pow_idealOfVars_iff' ..).mpr fun x hx => by
    rw [MvPolynomial.coeff_sub, sub_eq_zero, MvPowerSeries.coeff_truncTotal _ hx,
      MvPolynomial.coeff_coe])

/-- If the values of the variables generate the ideal and the constants fill the quotient, every
element of the completion is a power series in the values. -/
theorem surjective_powerSeries_lift (hu : Ideal.span (Set.range fun i => u (.X i)) = I)
    (hs : ∀ s, ∃ c, s - u (.C c) ∈ I) {θ : MvPowerSeries σ L →+* AdicCompletion I S}
    (hθ : ∀ n f, AdicCompletion.evalₐ I n (θ f) = Ideal.Quotient.mk _ (u (f.truncTotal n))) :
    Function.Surjective θ := by
  have hu' (i) : u (.X i) ∈ I := hu.le (Ideal.subset_span ⟨i, rfl⟩)
  have hfg : I.FG := ⟨(Set.finite_range fun i => u (.X i)).toFinset, by simpa using hu⟩
  have hI : (Ideal.span (Set.range MvPowerSeries.X)).map θ = I.map (algebraMap S _) := by
    refine Eq.trans ?_ (congrArg (Ideal.map (algebraMap S (AdicCompletion I S))) hu)
    rw [Ideal.map_span, Ideal.map_span, ← Set.range_comp, ← Set.range_comp]
    congr 2
    funext i
    rw [Function.comp_apply, Function.comp_apply, ← powerSeries_lift_coe hu' hθ, MvPolynomial.coe_X]
  have : IsHausdorff ((Ideal.span (Set.range MvPowerSeries.X)).map θ) (AdicCompletion I S) := by
    rw [hI]
    exact (AdicCompletion.isAdicComplete_self I hfg).toIsHausdorff
  refine surjective_of_mk_map_comp_surjective (I := Ideal.span (Set.range MvPowerSeries.X)) θ
    fun x => ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨s, hx⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalOneₐ I x)
  obtain ⟨c, hc⟩ := hs s
  refine ⟨MvPowerSeries.C c, Ideal.Quotient.eq.2 ?_⟩
  rw [hI, ← AdicCompletion.ker_evalOneₐ_eq_map I hfg]
  change AdicCompletion.evalOneₐ I _ = 0
  rw [map_sub, ← hx, ← MvPolynomial.coe_C, powerSeries_lift_coe hu' hθ, sub_eq_zero]
  exact (Ideal.Quotient.eq.2 hc).symm

end PowerSeries

section Node

variable {L S : Type*} [CommRing L] [CommRing S]

/-- The restriction of a polynomial in two variables to a coordinate axis, as a power series. -/
def axis (L : Type*) [CommRing L] (b : Fin 2) : MvPolynomial (Fin 2) L →+* PowerSeries L :=
  MvPolynomial.eval₂Hom PowerSeries.C (Pi.single b PowerSeries.X)

theorem coeff_axis (b : Fin 2) (p : MvPolynomial (Fin 2) L) (i : ℕ) :
    PowerSeries.coeff i (axis L b p) = p.coeff (Finsupp.single b i) := by
  induction p using MvPolynomial.induction_on' with
  | monomial s c =>
    rw [axis, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial, MvPolynomial.coeff_monomial,
      Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fin.prod_univ_two, PowerSeries.coeff_C_mul]
    have hs : s = Finsupp.single b i ↔ s b = i ∧ s (1 - b) = 0 := by
      refine ⟨?_, fun h => Finsupp.ext fun j => ?_⟩
      · rintro rfl
        fin_cases b <;> simp
      · fin_cases b <;> fin_cases j <;> simp_all
    rw [if_congr hs rfl rfl]
    fin_cases b
    · by_cases h : s 1 = 0 <;> simp [h, PowerSeries.coeff_X_pow, eq_comm]
    · by_cases h : s 0 = 0 <;> simp [h, PowerSeries.coeff_X_pow, eq_comm]
  | add p q hp hq => rw [map_add, map_add, hp, hq, MvPolynomial.coeff_add]

/-- A power series that vanishes on both axes is a multiple of the product of the variables. -/
theorem X_mul_X_dvd {f : MvPowerSeries (Fin 2) L}
    (h : ∀ b i, MvPowerSeries.coeff (Finsupp.single b i) f = 0) :
    MvPowerSeries.X 0 * MvPowerSeries.X 1 ∣ f := by
  have hm (m : Fin 2 →₀ ℕ) : m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) := by
    ext i
    fin_cases i <;> simp
  obtain ⟨g, rfl⟩ := (MvPowerSeries.X_dvd_iff (s := (0 : Fin 2)) (φ := f)).2 fun m h0 => by
    rw [hm m, h0, Finsupp.single_zero, zero_add]
    exact h 1 _
  refine mul_dvd_mul_left _ (MvPowerSeries.X_dvd_iff.2 fun m h1 => ?_)
  have := h 0 (m 0 + 1)
  rw [add_comm, Finsupp.single_add, MvPowerSeries.X_def, MvPowerSeries.coeff_add_monomial_mul,
    one_mul] at this
  rw [hm m, h1, Finsupp.single_zero, add_zero]
  exact this

/-- **The completed local ring of an ordinary double point**: a ring generated by two elements with
product zero, on which both axes can be recognised. -/
theorem nonempty_completion_equiv {I : Ideal S} {u : MvPolynomial (Fin 2) L →+* S}
    (hu : Ideal.span (Set.range fun i => u (.X i)) = I) (hs : ∀ s, ∃ c, s - u (.C c) ∈ I)
    (h0 : u (.X 0 * .X 1) = 0) (r : Fin 2 → S →+* PowerSeries L)
    (hr : ∀ b, (r b).comp u = axis L b) :
    Nonempty (AdicCompletion I S ≃+* MvPowerSeries (Fin 2) L ⧸
      Ideal.span {(MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) L)}) := by
  have hu' (i) : u (.X i) ∈ I := hu.le (Ideal.subset_span ⟨i, rfl⟩)
  obtain ⟨θ, hθ⟩ := exists_powerSeries_lift I u hu'
  have hI (b) : I ≤ (Ideal.span {PowerSeries.X}).comap (r b) := by
    rw [← hu, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    refine Ideal.mem_span_singleton.2 (PowerSeries.X_dvd_iff.2 ?_)
    have h := RingHom.congr_fun (hr b) (.X i)
    rw [RingHom.comp_apply] at h
    rw [h, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_axis, Finsupp.single_zero,
      MvPolynomial.coeff_zero_X]
  have hker : RingHom.ker θ = Ideal.span {MvPowerSeries.X 0 * MvPowerSeries.X 1} := by
    refine le_antisymm (fun f hf => Ideal.mem_span_singleton.2 (X_mul_X_dvd fun b i => ?_)) ?_
    · have h1 : u (f.truncTotal (i + 1)) ∈ I ^ (i + 1) := by
        refine Ideal.Quotient.eq_zero_iff_mem.1 ?_
        rw [← hθ, (RingHom.mem_ker).1 hf, map_zero]
      have h2 := Ideal.mem_map_of_mem (r b) h1
      rw [Ideal.map_pow] at h2
      have h3 := Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 (hI b)) (i + 1) h2
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff] at h3
      have h4 := h3 i i.lt_succ_self
      rw [← RingHom.comp_apply, hr, coeff_axis, MvPowerSeries.coeff_truncTotal] at h4
      · exact h4
      · rw [Finsupp.degree_single]
        exact i.lt_succ_self
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      have := powerSeries_lift_coe hu' hθ (.X 0 * .X 1)
      rwa [h0, map_zero, MvPolynomial.coe_mul, MvPolynomial.coe_X, MvPolynomial.coe_X] at this
  exact ⟨((Ideal.quotEquivOfEq hker).symm.trans
    (RingHom.quotientKerEquivOfSurjective (surjective_powerSeries_lift hu hs hθ))).symm⟩

end Node

end ComplementaryLemmas
