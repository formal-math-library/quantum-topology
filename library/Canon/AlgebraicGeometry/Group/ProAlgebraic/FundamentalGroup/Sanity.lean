import Canon.AlgebraicGeometry.Group.ProAlgebraic.FundamentalGroup
import Canon.NumberTheory.ClassFieldTheory.SplitPrime
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Topology.Algebra.Polynomial

open WithConv Polynomial HopfAlgebra Filter Topology

/-- The factorial-base number `∑_{i < n, b i} (i + 1)!` with digits `b`. -/
def factorialDigits (b : ℕ → Bool) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, if b i then (i + 1).factorial else 0

private theorem factorialDigits_cast {b : ℕ → Bool} {d m n : ℕ} (hmn : m ≤ n)
    (hd : ∀ i, m ≤ i → d ∣ (i + 1).factorial) :
    (factorialDigits b n : ZMod d) = factorialDigits b m := by
  have h0 : ((∑ i ∈ Finset.Ico m n, if b i then (i + 1).factorial else 0 : ℕ) : ZMod d) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    refine Finset.dvd_sum fun i hi => ?_
    split_ifs
    · exact hd i (Finset.mem_Ico.1 hi).1
    · exact dvd_zero _
  unfold factorialDigits
  rw [← Finset.sum_range_add_sum_Ico _ hmn, Nat.cast_add, h0, add_zero]

private theorem factorialDigits_lt (b : ℕ → Bool) (m : ℕ) :
    factorialDigits b m < (m + 1).factorial := by
  induction m with
  | zero => simp [factorialDigits]
  | succ m ih =>
    simp only [factorialDigits] at ih ⊢
    rw [Finset.sum_range_succ, Nat.factorial_succ (m + 1)]
    have h1 : (if b m then (m + 1).factorial else 0) ≤ (m + 1).factorial := by
      split_ifs <;> simp
    have h2 : 2 * (m + 1).factorial ≤ (m + 1 + 1) * (m + 1).factorial :=
      Nat.mul_le_mul_right _ (by omega)
    linarith

/-- The profinite integer with factorial digits `b`: its residue mod `N` is
`∑_{i<N, b i} (i+1)!`. -/
def digitElement (b : ℕ → Bool) : profiniteIntegers :=
  ⟨fun N => (factorialDigits b N : ZMod N), by
    show ∀ (M N : ℕ+) (h : (M : ℕ) ∣ N), _
    intro M N h
    simp only [ZMod.castHom_apply, ZMod.cast_natCast h]
    exact factorialDigits_cast (Nat.le_of_dvd N.pos h) fun i hi =>
      Nat.dvd_factorial M.pos (by omega)⟩

private theorem digitElement_injective : Function.Injective digitElement := by
  intro b c hbc
  by_contra hne
  have hex : ∃ j, b j ≠ c j := by
    by_contra h
    exact hne (funext fun i => by_contra fun hi => h ⟨i, hi⟩)
  classical
  obtain ⟨hj, hlt⟩ : b (Nat.find hex) ≠ c (Nat.find hex) ∧ ∀ i < Nat.find hex, b i = c i :=
    ⟨Nat.find_spec hex, fun i hi => by_contra fun h => Nat.find_min hex hi h⟩
  set j := Nat.find hex
  have hN : j + 1 ≤ (j + 1 + 1).factorial := le_trans (by omega) (Nat.self_le_factorial _)
  have hd : ∀ i, j + 1 ≤ i → (j + 1 + 1).factorial ∣ (i + 1).factorial :=
    fun i hi => Nat.factorial_dvd_factorial (by omega)
  have h : (factorialDigits b (j + 1 + 1).factorial : ZMod (j + 1 + 1).factorial) =
      factorialDigits c (j + 1 + 1).factorial :=
    congrArg (fun x : profiniteIntegers =>
      (x : ∀ N : ℕ+, ZMod N) ⟨(j + 1 + 1).factorial, Nat.factorial_pos _⟩) hbc
  rw [factorialDigits_cast hN hd, factorialDigits_cast hN hd, ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt (factorialDigits_lt b _), Nat.mod_eq_of_lt (factorialDigits_lt c _)] at h
  simp only [factorialDigits, Finset.sum_range_succ] at h
  have hpre : (∑ i ∈ Finset.range j, if b i then (i + 1).factorial else 0) =
      ∑ i ∈ Finset.range j, if c i then (i + 1).factorial else 0 :=
    Finset.sum_congr rfl fun i hi => by rw [hlt i (Finset.mem_range.1 hi)]
  rw [hpre, add_right_inj] at h
  cases h1 : b j <;> cases h2 : c j <;> simp [h1, h2, Nat.factorial_ne_zero] at h hj
  exact Nat.factorial_ne_zero _ h.symm

/-- `Ẑ` is uncountable (the family of factorial-digit elements is injective). The
inverse limit taken over all `N ∈ ℕ`, including `ℤ/0 = ℤ`, would collapse to `ℤ`.
Catalogue: rt-def-profinite-completion-integers. -/
theorem profiniteIntegers_uncountable : Uncountable profiniteIntegers := by
  refine ⟨fun hc => ?_⟩
  have : Countable (ℕ → Bool) := digitElement_injective.countable
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hf fun n => !(f n n)
  simpa using congrFun hn n

/-- `ℤ` embeds into `Ẑ`: a nonzero integer `n` is nonzero mod `|n| + 1`.
Catalogue: rt-def-profinite-completion-integers. -/
theorem intCast_injective_profiniteIntegers :
    Function.Injective (Int.castRingHom profiniteIntegers) := by
  rw [injective_iff_map_eq_zero]
  intro n hn
  have h : ((n.natAbs + 1 : ℕ) : ℤ) ∣ n := by
    have h0 := congrArg (fun x : profiniteIntegers =>
      (x : ∀ N : ℕ+, ZMod N) ⟨n.natAbs + 1, n.natAbs.succ_pos⟩) hn
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact h0
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by simp only [Int.natAbs_natCast]; omega)

/-- `ℤ` is dense in `Ẑ` (Chinese remainder: finitely many compatible residues are those of
one integer). Without the compatibility condition the product `∏ ℤ/N` would not contain `ℤ`
densely.
Catalogue: rt-def-profinite-completion-integers. -/
theorem denseRange_intCast_profiniteIntegers :
    Dense (Set.range (Int.castRingHom profiniteIntegers)) := by
  rw [dense_iff_inter_open]
  rintro U hU ⟨x, hx⟩
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
  obtain ⟨I, u, hu, hIu⟩ := isOpen_pi_iff.1 hV _ hx
  let L : ℕ+ := ⟨∏ a ∈ I, (a : ℕ), Finset.prod_pos fun a _ => a.pos⟩
  have hc : ∀ (M N : ℕ+) (h : (M : ℕ) ∣ N),
      ZMod.castHom h (ZMod M) ((x : ∀ N : ℕ+, ZMod N) N) = (x : ∀ N : ℕ+, ZMod N) M := x.2
  refine ⟨Int.castRingHom profiniteIntegers ((x : ∀ N : ℕ+, ZMod N) L).val, ?_,
    ((x : ∀ N : ℕ+, ZMod N) L).val, rfl⟩
  apply hIu
  intro a ha
  have hdvd : (a : ℕ) ∣ L := Finset.dvd_prod_of_mem (fun a : ℕ+ => (a : ℕ)) ha
  have key : ((Int.castRingHom profiniteIntegers ((x : ∀ N : ℕ+, ZMod N) L).val :
      profiniteIntegers) : ∀ N : ℕ+, ZMod N) a = (x : ∀ N : ℕ+, ZMod N) a := by
    have e1 : ((Int.castRingHom profiniteIntegers ((x : ∀ N : ℕ+, ZMod N) L).val :
        profiniteIntegers) : ∀ N : ℕ+, ZMod N) a =
        ((((x : ∀ N : ℕ+, ZMod N) L).val : ℤ) : ZMod a) := by
      rfl
    rw [e1, Int.cast_natCast, ← hc a L hdvd, ZMod.castHom_apply, ZMod.natCast_val]
  rw [key]
  exact (hu a ha).2

/-- On `𝔸¹`, the projective limit topology is discrete: `{0}` is open. It is not the topology of
pointwise convergence for the analytic (or any non-discrete) topology of `ℂ`.
Catalogue: rt-def-projective-limit-topology-pro-algebraic-fundamental-group. -/
theorem isOpen_singleton_projectiveLimitTopology :
    IsOpen[HopfAlgebra.projectiveLimitTopology ℂ ℂ[X]] {Polynomial.aeval (0 : ℂ)} := by
  let _ : TopologicalSpace ℂ := ⊥
  have : DiscreteTopology ℂ := ⟨rfl⟩
  refine isOpen_induced_iff.2 ⟨{f : ℂ[X] → ℂ | f X = 0},
    (isOpen_discrete ({0} : Set ℂ)).preimage (continuous_apply (A := fun _ : ℂ[X] => ℂ) X), ?_⟩
  refine Set.ext fun g => ⟨fun h => Polynomial.algHom_ext (by simpa using h), fun h => ?_⟩
  rw [Set.mem_singleton_iff.1 h]
  simp

/-- For the infinite-type `𝔾_a^ℕ`, the projective limit topology is not discrete: `{0}` is not
open, the points `eₙ` converge to `0` coordinatewise.
Catalogue: rt-def-projective-limit-topology-pro-algebraic-fundamental-group. -/
theorem not_isOpen_singleton_projectiveLimitTopology :
    ¬ IsOpen[HopfAlgebra.projectiveLimitTopology (ZMod 2) (MvPolynomial ℕ (ZMod 2))]
      {MvPolynomial.aeval (0 : ℕ → ZMod 2)} := by
  intro hO
  let g : ℕ → (MvPolynomial ℕ (ZMod 2) →ₐ[ZMod 2] ZMod 2) :=
    fun n => MvPolynomial.aeval (Pi.single n 1)
  have hev : ∀ p : MvPolynomial ℕ (ZMod 2),
      ∀ᶠ n in atTop, g n p = MvPolynomial.aeval (0 : ℕ → ZMod 2) p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => exact Eventually.of_forall fun n => by simp [g]
    | add p q hp hq =>
      filter_upwards [hp, hq] with n h1 h2
      rw [map_add, map_add, h1, h2]
    | mul_X p m hp =>
      filter_upwards [hp, eventually_gt_atTop m] with n h1 h2
      rw [map_mul, map_mul, h1]
      simp [g, Pi.single_eq_of_ne h2.ne]
  obtain ⟨t, ht, hpre⟩ := isOpen_induced_iff.1 hO
  have h0 : ((MvPolynomial.aeval (0 : ℕ → ZMod 2) : MvPolynomial ℕ (ZMod 2) →ₐ[ZMod 2] ZMod 2) :
      MvPolynomial ℕ (ZMod 2) → ZMod 2) ∈ t := by
    have : MvPolynomial.aeval (0 : ℕ → ZMod 2) ∈
        (fun φ : MvPolynomial ℕ (ZMod 2) →ₐ[ZMod 2] ZMod 2 =>
          (φ : MvPolynomial ℕ (ZMod 2) → ZMod 2)) ⁻¹' t := by
      rw [hpre]
      exact Set.mem_singleton _
    exact this
  obtain ⟨I, u, hu, hIu⟩ := isOpen_pi_iff.1 ht _ h0
  obtain ⟨n, hn⟩ := ((eventually_all_finset I).2 fun p _ => hev p).exists
  have hmem : g n ∈ (fun φ : MvPolynomial ℕ (ZMod 2) →ₐ[ZMod 2] ZMod 2 =>
      (φ : MvPolynomial ℕ (ZMod 2) → ZMod 2)) ⁻¹' t := by
    apply hIu
    intro p hp
    show (g n : MvPolynomial ℕ (ZMod 2) → ZMod 2) p ∈ u p
    rw [show (g n : MvPolynomial ℕ (ZMod 2) → ZMod 2) p = _ from hn p hp]
    exact (hu p hp).2
  rw [hpre] at hmem
  have := congrArg (fun φ : MvPolynomial ℕ (ZMod 2) →ₐ[ZMod 2] ZMod 2 => φ (MvPolynomial.X n))
    (Set.mem_singleton_iff.1 hmem)
  simp [g] at this

/-- On `𝔸¹(ℂ)`, the real line is not closed in the pro-algebraic (Zariski) topology: a polynomial
vanishing on all of `ℕ` is zero.
Catalogue: rt-def-pro-algebraic-topology-pro-algebraic-fundamental-group. -/
theorem realLine_not_isClosed_proAlgebraicTopology :
    ¬ IsClosed[HopfAlgebra.proAlgebraicTopology ℂ ℂ[X]] {g : ℂ[X] →ₐ[ℂ] ℂ | (g X).im = 0} := by
  intro hC
  obtain ⟨t, ht, hpre⟩ := isClosed_induced_iff.1 hC
  obtain ⟨s, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus t).1 ht
  have hmem : ∀ g : ℂ[X] →ₐ[ℂ] ℂ, (g X).im = 0 ↔ ∀ f ∈ s, g f = 0 := fun g => by
    simpa [PrimeSpectrum.mem_zeroLocus, Set.subset_def, RingHom.mem_ker] using
      (Set.ext_iff.1 hpre g).symm
  obtain ⟨f, hfs, hf⟩ : ∃ f ∈ s, Polynomial.aeval Complex.I f ≠ 0 := by
    by_contra h
    have h' : ∀ f ∈ s, Polynomial.aeval Complex.I f = 0 := fun f hf =>
      by_contra fun hne => h ⟨f, hf, hne⟩
    simpa using (hmem (Polynomial.aeval Complex.I)).2 h'
  apply hf
  have h0 : f = 0 := Polynomial.eq_zero_of_infinite_isRoot f
    (Set.infinite_of_injective_forall_mem Nat.cast_injective fun n : ℕ => by
      simpa [Polynomial.IsRoot.def, Polynomial.coe_aeval_eq_eval] using
        (hmem (Polynomial.aeval (n : ℂ))).1 (by simp) f hfs)
  rw [h0, map_zero]

/-- The zero locus `{g | g(X) = 0}` is closed in the pro-algebraic topology.
Catalogue: rt-def-pro-algebraic-topology-pro-algebraic-fundamental-group. -/
theorem zeroLocus_isClosed_proAlgebraicTopology :
    IsClosed[HopfAlgebra.proAlgebraicTopology ℂ ℂ[X]] {g : ℂ[X] →ₐ[ℂ] ℂ | g X = 0} :=
  isClosed_induced_iff.2 ⟨PrimeSpectrum.zeroLocus {X}, PrimeSpectrum.isClosed_zeroLocus _, by
    ext g
    simp [PrimeSpectrum.mem_zeroLocus, RingHom.mem_ker]⟩

/-- On `𝔸¹(ℂ)`, the real line is closed in the pro-analytic topology.
Catalogue: rt-def-pro-analytic-topology-pro-algebraic-fundamental-group. -/
theorem realLine_isClosed_proAnalyticTopology :
    IsClosed[HopfAlgebra.proAnalyticTopology ℂ ℂ[X]] {g : ℂ[X] →ₐ[ℂ] ℂ | (g X).im = 0} :=
  isClosed_induced_iff.2 ⟨{f : ℂ[X] → ℂ | (f X).im = 0},
    isClosed_eq (Complex.continuous_im.comp (continuous_apply X)) continuous_const, rfl⟩

/-- On `𝔸¹(ℂ)`, the pro-analytic topology is not discrete: `{0}` is not open, since
`z ↦ aeval z` is continuous from `ℂ`.
Catalogue: rt-def-pro-analytic-topology-pro-algebraic-fundamental-group. -/
theorem not_isOpen_singleton_proAnalyticTopology :
    ¬ IsOpen[HopfAlgebra.proAnalyticTopology ℂ ℂ[X]] {Polynomial.aeval (0 : ℂ)} := by
  intro hO
  obtain ⟨t, ht, hpre⟩ := isOpen_induced_iff.1 hO
  have hc : Continuous fun z : ℂ => ((Polynomial.aeval z : ℂ[X] →ₐ[ℂ] ℂ) : ℂ[X] → ℂ) :=
    continuous_pi fun p => Polynomial.continuous_aeval p
  have hpre' : (fun z : ℂ => ((Polynomial.aeval z : ℂ[X] →ₐ[ℂ] ℂ) : ℂ[X] → ℂ)) ⁻¹' t = {0} := by
    ext z
    have := Set.ext_iff.1 hpre (Polynomial.aeval z)
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at this ⊢
    rw [this]
    constructor
    · intro h
      simpa using congrArg (fun g : ℂ[X] →ₐ[ℂ] ℂ => g X) h
    · rintro rfl
      rfl
  exact not_isOpen_singleton (0 : ℂ) (by rw [← hpre']; exact ht.preimage hc)

/-- The coordinate ring `K[t^±]` of `𝔾_m`. -/
abbrev GmRing (K : Type) [Field K] : Type := MonoidAlgebra K (Multiplicative ℤ)

private theorem points_mul_single {K : Type} [Field K] (g h : Points K (GmRing K) K)
    (m : Multiplicative ℤ) :
    ((g * h : Points K (GmRing K) K) : WithConv (GmRing K →ₐ[K] K)).ofConv
        (MonoidAlgebra.single m 1) =
      (g : WithConv (GmRing K →ₐ[K] K)).ofConv (MonoidAlgebra.single m 1) *
        (h : WithConv (GmRing K →ₐ[K] K)).ofConv (MonoidAlgebra.single m 1) := by
  simp [AlgHom.convMul_apply]

private theorem points_one_single {K : Type} [Field K] (m : Multiplicative ℤ) :
    ((1 : Points K (GmRing K) K) : WithConv (GmRing K →ₐ[K] K)).ofConv
      (MonoidAlgebra.single m 1) = 1 := by
  simp

/-- The point `2 ∈ 𝔾_m(K)`. -/
noncomputable def pointTwo (K : Type) [Field K] [CharZero K] : Points K (GmRing K) K :=
  Points.ofAlgHom K (GmRing K) (MonoidAlgebra.lift K K (Multiplicative ℤ)
    ((Units.coeHom K).comp (zpowersHom Kˣ (Units.mk0 2 two_ne_zero))))

private theorem pointTwo_single (K : Type) [Field K] [CharZero K] (m : Multiplicative ℤ) :
    ((pointTwo K : Points K (GmRing K) K) : WithConv (GmRing K →ₐ[K] K)).ofConv
        (MonoidAlgebra.single m 1) =
      (2 : K) ^ m.toAdd := by
  simp [pointTwo, Points.ofAlgHom, pointsMap, universalPoint]

private theorem pointTwo_pow_single (k : ℕ) (m : Multiplicative ℤ) :
    ((pointTwo ℚ ^ k : Points ℚ (GmRing ℚ) ℚ) : WithConv (GmRing ℚ →ₐ[ℚ] ℚ)).ofConv
        (MonoidAlgebra.single m 1) =
      ((2 : ℚ) ^ m.toAdd) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, points_mul_single, ih, pointTwo_single, pow_succ]

/-- `2` topologically generates `𝔾_m` over `ℚ`: a Laurent polynomial vanishing at every
`2ᵏ` is zero (Dedekind independence of the characters `k ↦ (2ᵐ)ᵏ`). The set `{2}` as a
Zariski-closed subset, or the abstract group `2^ℤ ≠ ℚˣ`, would not do.
Catalogue: rt-def-topological-generation-pro-algebraic-group. -/
theorem pointTwo_isTopologicallyGenerating :
    IsTopologicallyGenerating (fun _ : Fin 1 => pointTwo ℚ) := by
  intro h hh
  have hk : ∀ k : ℕ,
      ((pointTwo ℚ ^ k : Points ℚ (GmRing ℚ) ℚ) : WithConv (GmRing ℚ →ₐ[ℚ] ℚ)).ofConv h = 0 :=
    fun k => hh _ (Subgroup.pow_mem _ (Subgroup.subset_closure
      (Set.mem_range_self (f := fun _ : Fin 1 => pointTwo ℚ) 0)) k)
  let χ : ℕ → (Multiplicative ℤ →* ℚ) := fun k =>
    { toFun := fun m => ((2 : ℚ) ^ m.toAdd) ^ k
      map_one' := by simp
      map_mul' := fun a b => by simp [toAdd_mul, zpow_add₀ (two_ne_zero : (2 : ℚ) ≠ 0), mul_pow] }
  have hlift : ∀ k : ℕ,
      ((pointTwo ℚ ^ k : Points ℚ (GmRing ℚ) ℚ) : WithConv (GmRing ℚ →ₐ[ℚ] ℚ)).ofConv =
        MonoidAlgebra.lift ℚ ℚ (Multiplicative ℤ) (χ k) := fun k => by
    apply MonoidAlgebra.algHom_ext
    · intro m
      rw [pointTwo_pow_single, MonoidAlgebra.lift_single]
      simp [χ]
    · exact Subsingleton.elim _ _
  have hli : LinearIndependent ℚ (fun m : Multiplicative ℤ =>
      ((powersHom ℚ ((2 : ℚ) ^ m.toAdd) : Multiplicative ℕ →* ℚ) : Multiplicative ℕ → ℚ)) :=
    (linearIndependent_monoidHom (Multiplicative ℕ) ℚ).comp
      (fun m : Multiplicative ℤ => powersHom ℚ ((2 : ℚ) ^ m.toAdd))
      ((powersHom ℚ).injective.comp
        ((zpow_right_strictMono₀ one_lt_two).injective.comp Multiplicative.toAdd.injective))
  have hc : h.coeff = 0 := by
    rw [linearIndependent_iff] at hli
    apply hli
    ext n
    have := hk n.toAdd
    rw [hlift, MonoidAlgebra.lift_apply] at this
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, χ] using this
  exact MonoidAlgebra.coeff_injective (by simp [hc])

/-- Non-instance: the identity point does not topologically generate `𝔾_m` (`t - 1` vanishes on
the trivial subgroup).
Catalogue: rt-def-topological-generation-pro-algebraic-group. -/
theorem one_not_isTopologicallyGenerating :
    ¬ IsTopologicallyGenerating (fun _ : Fin 1 => (1 : Points ℚ (GmRing ℚ) ℚ)) := by
  intro hg
  have h := hg (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) 1 - 1) fun γ hγ => by
    rw [Set.range_const, Subgroup.closure_singleton_one, Subgroup.mem_bot] at hγ
    subst hγ
    simp
  rw [sub_eq_zero, MonoidAlgebra.one_def, MonoidAlgebra.single_left_inj one_ne_zero] at h
  simp at h

/-- Degenerate case: the empty tuple topologically generates the trivial group `Spec ℚ`.
Catalogue: rt-def-topological-generation-pro-algebraic-group. -/
theorem isTopologicallyGenerating_trivial :
    IsTopologicallyGenerating (e := ℚ) (H' := ℚ) (Fin.elim0 : Fin 0 → Points ℚ ℚ ℚ) := by
  intro h hh
  simpa using hh 1 (Subgroup.one_mem _)

/-- Test instance: `𝔾_m` over `ℚ` is topologically finitely generated (by `2`), though `ℚˣ` is
not finitely generated.
Catalogue: rt-def-topologically-finitely-generated-group. -/
theorem gm_isTopologicallyFinitelyGenerated :
    IsTopologicallyFinitelyGenerated ℚ (GmRing ℚ) :=
  ⟨1, fun _ => pointTwo ℚ, pointTwo_isTopologicallyGenerating⟩

/-- Non-instance: `𝔾_m` over `𝔽₂` is not topologically finitely generated. Its only point is `1`,
so `t - 1` vanishes on every subgroup; density of points in the Zariski topology would hold.
Catalogue: rt-def-topologically-finitely-generated-group. -/
theorem gm_zmod_two_not_isTopologicallyFinitelyGenerated :
    ¬ IsTopologicallyFinitelyGenerated (ZMod 2) (GmRing (ZMod 2)) := by
  rintro ⟨n, g, hg⟩
  have h1 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  have h := hg (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) 1 - 1) fun γ _ => by
    have hu : IsUnit ((γ : WithConv (GmRing (ZMod 2) →ₐ[ZMod 2] ZMod 2)).ofConv
        (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) 1)) :=
      (IsUnit.of_mul_eq_one (a := MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) (1 : ZMod 2))
        (MonoidAlgebra.single (Multiplicative.ofAdd (-1 : ℤ)) 1) (by
          rw [MonoidAlgebra.single_mul_single, ← ofAdd_add, add_neg_cancel, ofAdd_zero, mul_one,
            MonoidAlgebra.one_def])).map _
    rw [map_sub, h1 _ hu.ne_zero,
      map_one (γ : WithConv (GmRing (ZMod 2) →ₐ[ZMod 2] ZMod 2)).ofConv, sub_self]
  rw [sub_eq_zero, MonoidAlgebra.one_def, MonoidAlgebra.single_left_inj one_ne_zero] at h
  simp at h

/-- Degenerate case: the trivial group `Spec ℚ` is topologically finitely generated, by the empty
tuple (`n = 0`).
Catalogue: rt-def-topologically-finitely-generated-group. -/
theorem isTopologicallyFinitelyGenerated_trivial : IsTopologicallyFinitelyGenerated ℚ ℚ :=
  ⟨0, Fin.elim0, isTopologicallyGenerating_trivial⟩

/-- `σ` fixes `π₁` pointwise: every `γ` is a real point, `γ(σ f) = conj (γ f)`.
Catalogue: rt-def-real-structure-pro-algebraic-fundamental-group. -/
theorem proalgebraicCompletionConj_apply (Γ : Type) [Group Γ]
    (f : Representation.proalgebraicCompletionRing ℂ Γ) (γ : Γ) :
    (Representation.proalgebraicCompletionConj Γ f : Γ → ℂ) γ = starRingEnd ℂ ((f : Γ → ℂ) γ) :=
  rfl

/-- `σ` is antilinear: `σ (c f) = c̄ σ f`.
Catalogue: rt-def-real-structure-pro-algebraic-fundamental-group. -/
theorem proalgebraicCompletionConj_smul (Γ : Type) [Group Γ] (c : ℂ)
    (f : Representation.proalgebraicCompletionRing ℂ Γ) :
    Representation.proalgebraicCompletionConj Γ (c • f) =
      starRingEnd ℂ c • Representation.proalgebraicCompletionConj Γ f :=
  Subtype.ext (star_smul c (f : Γ → ℂ))

/-- `σ` is an involution.
Catalogue: rt-def-real-structure-pro-algebraic-fundamental-group. -/
theorem proalgebraicCompletionConj_involutive (Γ : Type) [Group Γ]
    (f : Representation.proalgebraicCompletionRing ℂ Γ) :
    Representation.proalgebraicCompletionConj Γ (Representation.proalgebraicCompletionConj Γ f) =
      f :=
  Subtype.ext (star_star (f : Γ → ℂ))

/-- Test (uniqueness): `σ` is the only ring automorphism of `O(𝔊₁)` whose real points contain
every `γ ∈ Γ`, i.e. with `(σ' f)(γ) = conj (f γ)` for all `f` and `γ`.
Catalogue: rt-def-real-structure-pro-algebraic-fundamental-group. -/
theorem proalgebraicCompletionConj_unique (Γ : Type) [Group Γ]
    (σ' : Representation.proalgebraicCompletionRing ℂ Γ ≃+*
      Representation.proalgebraicCompletionRing ℂ Γ)
    (hσ' : ∀ f γ, (σ' f : Γ → ℂ) γ = starRingEnd ℂ ((f : Γ → ℂ) γ)) :
    σ' = Representation.proalgebraicCompletionConj Γ :=
  RingEquiv.ext fun f => Subtype.ext (funext fun γ => hσ' f γ)

/-- Degenerate case `Γ = 1`: `𝔊₁ = Spec ℂ`, and `σ` is complex conjugation of `ℂ`, not the identity
(it moves the constant function `i`).
Catalogue: rt-def-real-structure-pro-algebraic-fundamental-group. -/
theorem proalgebraicCompletionConj_unit_ne_refl :
    Representation.proalgebraicCompletionConj Unit ≠ RingEquiv.refl _ := by
  intro h
  have h1 := congrArg (fun σ => ((σ (algebraMap ℂ _ Complex.I) :
    Representation.proalgebraicCompletionRing ℂ Unit) : Unit → ℂ) ()) h
  have h2 : starRingEnd ℂ Complex.I = Complex.I := h1
  rw [Complex.conj_I] at h2
  exact Complex.I_ne_zero (by linear_combination (-1 / 2 : ℂ) * h2)

/-- Characterisation: the real Zariski closure is real Zariski closed (not merely the image).
Catalogue: rt-def-real-zariski-closure. -/
theorem isRealZariskiClosed_realZariskiClosure {A : Type*} [CommRing A] [HopfAlgebra ℂ A]
    {Γ : Type*} [Group Γ] (ρ : Γ →* Points ℂ A ℂ) :
    IsRealZariskiClosed (realZariskiClosure ρ : Set (Points ℂ A ℂ)) := by
  classical
  choose T hT hK using fun K : {K : Subgroup (Points ℂ A ℂ) //
    ρ.range ≤ K ∧ IsRealZariskiClosed (K : Set (Points ℂ A ℂ))} => K.2.2
  refine ⟨⋃ K, T K, Set.iUnion_subset hT, ?_⟩
  ext g
  simp only [SetLike.mem_coe, HopfAlgebra.realZariskiClosure, Set.mem_ofPred_eq]
  constructor
  · intro hg F hF
    obtain ⟨K, hFK⟩ := Set.mem_iUnion.1 hF
    have hgK : g ∈ (K.1 : Set (Points ℂ A ℂ)) := (Subgroup.mem_sInf.1 hg) K.1 K.2
    rw [hK K] at hgK
    exact hgK F hFK
  · intro hg
    refine Subgroup.mem_sInf.2 fun K hKS => ?_
    have : g ∈ ((⟨K, hKS⟩ : {K : Subgroup (Points ℂ A ℂ) //
        ρ.range ≤ K ∧ IsRealZariskiClosed (K : Set (Points ℂ A ℂ))}).1 : Set (Points ℂ A ℂ)) := by
      rw [hK ⟨K, hKS⟩]
      exact fun F hF => hg F (Set.mem_iUnion.2 ⟨⟨K, hKS⟩, hF⟩)
    exact this

/-- Degenerate case: the real Zariski closure of the trivial representation is trivial.
Catalogue: rt-def-real-zariski-closure. -/
theorem realZariskiClosure_one {A : Type*} [CommRing A] [HopfAlgebra ℂ A] (Γ : Type*)
    [Group Γ] : realZariskiClosure (1 : Γ →* Points ℂ A ℂ) = ⊥ := by
  have key : ∀ g : Points ℂ A ℂ,
      g = 1 ↔ ∀ a, (g : WithConv (A →ₐ[ℂ] ℂ)).ofConv a = Coalgebra.counit (R := ℂ) a :=
    fun g => ⟨by rintro rfl a; simp,
      fun h => Units.ext (WithConv.ext (AlgHom.ext fun a => by simpa using h a))⟩
  refine le_antisymm (sInf_le ⟨?_, ?_⟩) bot_le
  · rintro _ ⟨γ, rfl⟩
    exact Subgroup.mem_bot.2 (MonoidHom.one_apply γ)
  refine ⟨Set.range fun a : A => (fun g : Points ℂ A ℂ => (g : WithConv (A →ₐ[ℂ] ℂ)).ofConv a) -
    algebraMap ℂ (Points ℂ A ℂ → ℂ) (Coalgebra.counit (R := ℂ) a), ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact sub_mem (Algebra.subset_adjoin (Or.inl ⟨a, rfl⟩)) (Subalgebra.algebraMap_mem _ _)
  · ext g
    simpa [sub_eq_zero] using key g

/-- For `ρ : ℤ → 𝔾_m(ℂ)`, `n ↦ 2ⁿ`, the real Zariski closure lies in the real points
`conj (g t) = g t`: the function `conj t - t` is real polynomial. The complex Zariski closure is
all of `𝔾_m`.
Catalogue: rt-def-real-zariski-closure. -/
theorem realZariskiClosure_pointTwo_le_real :
    ∀ g ∈ realZariskiClosure (zpowersHom (Points ℂ (GmRing ℂ) ℂ) (pointTwo ℂ)),
      starRingEnd ℂ ((g : WithConv (GmRing ℂ →ₐ[ℂ] ℂ)).ofConv
          (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) 1)) =
        (g : WithConv (GmRing ℂ →ₐ[ℂ] ℂ)).ofConv
          (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) 1) := by
  set T : GmRing ℂ := MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) 1
  have hinv : ∀ a : Points ℂ (GmRing ℂ) ℂ,
      ((a⁻¹ : Points ℂ (GmRing ℂ) ℂ) : WithConv (GmRing ℂ →ₐ[ℂ] ℂ)).ofConv T =
        ((a : WithConv (GmRing ℂ →ₐ[ℂ] ℂ)).ofConv T)⁻¹ := fun a =>
    eq_inv_of_mul_eq_one_right (by rw [← points_mul_single, mul_inv_cancel, points_one_single])
  let K : Subgroup (Points ℂ (GmRing ℂ) ℂ) :=
    { carrier := {g | starRingEnd ℂ ((g : WithConv (GmRing ℂ →ₐ[ℂ] ℂ)).ofConv T) =
        (g : WithConv (GmRing ℂ →ₐ[ℂ] ℂ)).ofConv T}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [points_mul_single, map_mul, ha, hb]
      one_mem' := by
        simp only [Set.mem_ofPred_eq]
        rw [points_one_single, map_one]
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        rw [hinv, map_inv₀, ha] }
  intro g hg
  refine (Subgroup.mem_sInf.1 hg K ⟨?_, ?_⟩ : g ∈ K)
  · show Subgroup.zpowers (pointTwo ℂ) ≤ K
    refine Subgroup.zpowers_le.2 ?_
    show starRingEnd ℂ _ = _
    rw [pointTwo_single]
    simp only [toAdd_ofAdd, zpow_one]
    exact map_ofNat (starRingEnd ℂ) 2
  · refine ⟨{(fun g : Points ℂ (GmRing ℂ) ℂ =>
        starRingEnd ℂ ((g : WithConv (GmRing ℂ →ₐ[ℂ] ℂ)).ofConv T)) -
      fun g : Points ℂ (GmRing ℂ) ℂ => (g : WithConv (GmRing ℂ →ₐ[ℂ] ℂ)).ofConv T}, ?_, ?_⟩
    · rintro _ rfl
      exact sub_mem (Algebra.subset_adjoin (Or.inr ⟨T, rfl⟩))
        (Algebra.subset_adjoin (Or.inl ⟨T, rfl⟩))
    · ext g
      simp [K, sub_eq_zero]
