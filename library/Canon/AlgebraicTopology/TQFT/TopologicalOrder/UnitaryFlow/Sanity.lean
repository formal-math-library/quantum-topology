import Canon.AlgebraicTopology.TQFT.TopologicalOrder.UnitaryFlow

open scoped InnerProductSpace

open Unitary InnerProductSpace Complex

noncomputable section

namespace UnitaryFlowSanity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The Hilbert basis `i ↦ b (i - s)`. -/
def shiftedBasis (b : HilbertBasis ℤ ℂ H) (s : ℤ) : HilbertBasis ℤ ℂ H :=
  HilbertBasis.mk (v := fun i => b (i - s))
    (b.orthonormal.comp (fun i => i - s) (Equiv.subRight s).injective)
    (by
      rw [show (Set.range fun i => b (i - s)) = Set.range b from
        (Equiv.subRight s).surjective.range_comp b]
      exact b.dense_span.ge)

/-- The shift `U (b k) = b (k + s)`, with matrix `U_{jk} = δ_{j, k+s}`. -/
def shift (b : HilbertBasis ℤ ℂ H) (s : ℤ) : unitary (H →L[ℂ] H) :=
  Unitary.linearIsometryEquiv.symm ((shiftedBasis b s).repr.trans b.repr.symm)

lemma shift_apply (b : HilbertBasis ℤ ℂ H) (s k : ℤ) :
    (shift b s : H →L[ℂ] H) (b k) = b (k + s) := by
  have h : b k = shiftedBasis b s (k + s) := by simp [shiftedBasis]
  rw [h, shift, Unitary.coe_symm_linearIsometryEquiv_apply]
  simp [HilbertBasis.repr_self]

lemma norm_inner_shift_sq (b : HilbertBasis ℤ ℂ H) (s j k : ℤ) :
    ‖⟪b j, (shift b s : H →L[ℂ] H) (b k)⟫_ℂ‖ ^ 2 = if j = k + s then 1 else 0 := by
  rw [shift_apply, orthonormal_iff_ite.mp b.orthonormal]
  split_ifs <;> simp

/-- The unit shift carries current `1` from site `0` to site `1` (not `-1`). -/
theorem current_shift_one (b : HilbertBasis ℤ ℂ H) : current b (shift b 1) 1 0 = 1 := by
  norm_num [current, norm_inner_shift_sq]

/-- Conservation of the current at every site, for every unitary and every Hilbert basis:
`∑_j f_{jk} = 0`. -/
theorem tsum_current_eq_zero {ι : Type*} (b : HilbertBasis ι ℂ H) (U : unitary (H →L[ℂ] H))
    (k : ι) : ∑' j, current b U j k = 0 := by
  have parseval : ∀ x : H, HasSum (fun i => ‖⟪b i, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
    intro x
    have := lp.hasSum_norm (p := 2) (by norm_num) (b.repr x)
    simpa [HilbertBasis.repr_apply_apply, Real.rpow_two] using this
  have h1 : HasSum (fun j => ‖⟪b j, (U : H →L[ℂ] H) (b k)⟫_ℂ‖ ^ 2) 1 := by
    simpa [Unitary.norm_map, b.orthonormal.1 k] using parseval ((U : H →L[ℂ] H) (b k))
  have h2 : HasSum (fun j => ‖⟪b k, (U : H →L[ℂ] H) (b j)⟫_ℂ‖ ^ 2) 1 := by
    have := parseval (((star U : unitary (H →L[ℂ] H)) : H →L[ℂ] H) (b k))
    rw [Unitary.norm_map, b.orthonormal.1 k, one_pow] at this
    convert this using 1
    funext j
    rw [Unitary.coe_star, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, norm_inner_symm]
  have := (h1.sub h2).tsum_eq
  rw [sub_self] at this
  exact this

/-- At `s = 1`: the unit shift has flow `1`. -/
theorem flow_shift_one (b : HilbertBasis ℤ ℂ H) : flow b (shift b 1) = 1 := by
  unfold flow flowAt
  rw [tsum_eq_single (⟨(0, -1), by simp⟩ : {p : ℤ × ℤ | (0 : ℤ) ≤ p.1 ∧ p.2 < 0})]
  · norm_num [current, norm_inner_shift_sq]
  · rintro ⟨⟨j, k⟩, hjk⟩ hne
    simp only [Set.mem_ofPred_eq] at hjk
    obtain ⟨hj, hk⟩ := hjk
    have h1 : ¬ j = k + 1 := by
      intro h
      exact hne (Subtype.ext (Prod.ext (by dsimp only; omega) (by dsimp only; omega)))
    have h2 : ¬ k = j + 1 := by omega
    simp [current, norm_inner_shift_sq, h1, h2]

/-- Kitaev's example at `s = -1`: the inverse unit shift has flow `-1`. -/
theorem flow_shift_neg_one (b : HilbertBasis ℤ ℂ H) : flow b (shift b (-1)) = -1 := by
  unfold flow flowAt
  rw [tsum_eq_single (⟨(0, -1), by simp⟩ : {p : ℤ × ℤ | (0 : ℤ) ≤ p.1 ∧ p.2 < 0})]
  · norm_num [current, norm_inner_shift_sq]
  · rintro ⟨⟨j, k⟩, hjk⟩ hne
    simp only [Set.mem_ofPred_eq] at hjk
    obtain ⟨hj, hk⟩ := hjk
    have h1 : ¬ j = k + -1 := by omega
    have h2 : ¬ k = j + -1 := by
      intro h
      exact hne (Subtype.ext (Prod.ext (by dsimp only; omega) (by dsimp only; omega)))
    simp [current, norm_inner_shift_sq, h1, h2]

/-- At `s = 2`: the double shift has flow `2`, carried by the two pairs
`(0, -2)` and `(1, -1)` across the cross section. -/
theorem flow_shift_two (b : HilbertBasis ℤ ℂ H) : flow b (shift b 2) = 2 := by
  unfold flow flowAt
  rw [tsum_eq_sum (s := {(⟨(0, -2), by simp⟩ : {p : ℤ × ℤ | (0 : ℤ) ≤ p.1 ∧ p.2 < 0}),
    ⟨(1, -1), by simp⟩}) ?_]
  · rw [Finset.sum_pair (by simp)]
    norm_num [current, norm_inner_shift_sq]
  · rintro ⟨⟨j, k⟩, hjk⟩ hp
    simp only [Set.mem_ofPred_eq] at hjk
    obtain ⟨hj, hk⟩ := hjk
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, Prod.mk.injEq,
      not_or] at hp
    have h1 : ¬ j = k + 2 := by omega
    have h2 : ¬ k = j + 2 := by omega
    simp [current, norm_inner_shift_sq, h1, h2]

/-- The current of the shift by `s`. -/
lemma current_shift (b : HilbertBasis ℤ ℂ H) (s j k : ℤ) :
    current b (shift b s) j k = (if j = k + s then 1 else 0) - (if k = j + s then 1 else 0) := by
  rw [current, norm_inner_shift_sq, norm_inner_shift_sq]

/-- Kitaev's example in full: the shift `U_{jk} = δ_{j, k+s}` has flow `s` through every cross
section `η`, for every `s ∈ ℤ`. -/
theorem flowAt_shift (b : HilbertBasis ℤ ℂ H) (s η : ℤ) : flowAt b (shift b s) η = s := by
  unfold flowAt
  rcases le_or_gt 0 s with hs | hs
  · let g : Set.Ico (η - s) η → {p : ℤ × ℤ | η ≤ p.1 ∧ p.2 < η} :=
      fun k => ⟨(k.1 + s, k.1), by obtain ⟨k, hk1, hk2⟩ := k; constructor <;> simp <;> omega⟩
    have hg : Function.Injective g := by
      rintro ⟨k, _⟩ ⟨l, _⟩ h
      exact Subtype.ext (congrArg (fun p => p.1.2) h)
    rw [← hg.tsum_eq]
    · have hc : ∀ c, current b (shift b s) (g c).1.1 (g c).1.2 = 1 := by
        rintro ⟨k, hk1, hk2⟩
        show current b (shift b s) (k + s) k = 1
        rw [current_shift, if_pos rfl, if_neg (by omega)]
        norm_num
      simp only [hc, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      have := Int.card_fintype_Ico_of_le (η - s) η (by omega)
      rw [show η - (η - s) = s by ring] at this
      exact_mod_cast this
    · rintro ⟨⟨j, k⟩, hj, hk⟩ hne
      rw [Function.mem_support] at hne
      change current b (shift b s) j k ≠ 0 at hne
      rw [current_shift] at hne
      have h2 : ¬ k = j + s := by omega
      by_cases h1 : j = k + s
      · exact ⟨⟨k, by simp; omega, hk⟩, Subtype.ext (Prod.ext (by simp [g, h1]) rfl)⟩
      · simp [h1, h2] at hne
  · let g : Set.Ico η (η - s) → {p : ℤ × ℤ | η ≤ p.1 ∧ p.2 < η} :=
      fun k => ⟨(k.1, k.1 + s), by obtain ⟨k, hk1, hk2⟩ := k; constructor <;> simp <;> omega⟩
    have hg : Function.Injective g := by
      rintro ⟨k, _⟩ ⟨l, _⟩ h
      exact Subtype.ext (congrArg (fun p => p.1.1) h)
    rw [← hg.tsum_eq]
    · have hc : ∀ c, current b (shift b s) (g c).1.1 (g c).1.2 = -1 := by
        rintro ⟨k, hk1, hk2⟩
        show current b (shift b s) k (k + s) = -1
        rw [current_shift, if_neg (by omega), if_pos (by ring)]
        norm_num
      simp only [hc, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_neg,
        mul_one]
      have := Int.card_fintype_Ico_of_le η (η - s) (by omega)
      rw [show η - s - η = -s by ring] at this
      have h' : ((Fintype.card (Set.Ico η (η - s)) : ℤ) : ℝ) = ((-s : ℤ) : ℝ) := by
        rw [this]
      push_cast at h'
      linarith
    · rintro ⟨⟨j, k⟩, hj, hk⟩ hne
      rw [Function.mem_support] at hne
      change current b (shift b s) j k ≠ 0 at hne
      rw [current_shift] at hne
      have h1 : ¬ j = k + s := by omega
      by_cases h2 : k = j + s
      · exact ⟨⟨j, hj, by omega⟩, Subtype.ext (Prod.ext rfl (by simp [g, h2]))⟩
      · simp [h1, h2] at hne

/-- The identity carries no current, so its flow through every cross section `η` is `0`. -/
theorem flowAt_one (b : HilbertBasis ℤ ℂ H) (η : ℤ) : flowAt b 1 η = 0 := by
  unfold flowAt
  convert tsum_zero with p
  change ‖⟪b _, b _⟫_ℂ‖ ^ 2 - ‖⟪b _, b _⟫_ℂ‖ ^ 2 = 0
  rw [norm_inner_symm, sub_self]

end UnitaryFlowSanity

namespace UnitaryFlowSanity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The whole space as a single site is a coarse-graining. -/
theorem nonempty_coarseGraining_unit : Nonempty (CoarseGraining Unit H) :=
  ⟨{ site := fun _ => ⊤
     isClosed_site := fun _ => by simp
     orthogonalFamily := fun i j hij => absurd (Subsingleton.elim i j) hij
     top_le_iSup := le_trans (by simp) (Submodule.le_topologicalClosure _) }⟩

/-- The source's single-state case: the lines `ℂ ∙ b i` of a Hilbert basis form a coarse-graining
(in infinite dimensions only their closure, not their sum, is the whole space). -/
theorem exists_coarseGraining_hilbertBasis {ι : Type*} (b : HilbertBasis ι ℂ H) :
    ∃ c : CoarseGraining ι H, ∀ i, c.site i = ℂ ∙ b i :=
  ⟨{ site := fun i => ℂ ∙ b i
     isClosed_site := fun i => Submodule.closed_of_finiteDimensional _
     orthogonalFamily := fun i j hij v w => by
       obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp v.2
       obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp w.2
       show ⟪(v : H), (w : H)⟫_ℂ = 0
       rw [← ha, ← hc, inner_smul_left, inner_smul_right, b.orthonormal.2 hij, mul_zero,
         mul_zero]
     top_le_iSup := by
       rw [Submodule.iSup_span, Set.iUnion_singleton_eq_range]
       exact b.dense_span.ge }, fun _ => rfl⟩

/-- Two sites that are both the whole (nonzero) space are not a coarse-graining: sites are
orthogonal. -/
theorem not_coarseGraining_top_top [Nontrivial H] :
    ¬ ∃ c : CoarseGraining Bool H, ∀ i, c.site i = ⊤ := by
  rintro ⟨c, hc⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have hmem : ∀ i, x ∈ c.site i := fun i => by rw [hc i]; trivial
  have := c.orthogonalFamily (show true ≠ false by decide) ⟨x, hmem true⟩ ⟨x, hmem false⟩
  simp at this
  exact hx this

/-- Zero sites do not coarse-grain a nonzero space: the sites must span a dense subspace. -/
theorem not_coarseGraining_bot [Nontrivial H] (ι : Type*) :
    ¬ ∃ c : CoarseGraining ι H, ∀ i, c.site i = ⊥ := by
  rintro ⟨c, hc⟩
  have h := c.top_le_iSup
  simp only [hc, iSup_bot] at h
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have hx' : x ∈ ((⊥ : Submodule ℂ H).topologicalClosure : Set H) := h trivial
  rw [Submodule.topologicalClosure_coe, Submodule.bot_coe, closure_singleton] at hx'
  exact hx hx'

/-- Every site of a coarse-graining of a Hilbert space has an orthogonal projection `P_j`. -/
theorem hasOrthogonalProjection_site [CompleteSpace H] {ι : Type*} (c : CoarseGraining ι H)
    (i : ι) : (c.site i).HasOrthogonalProjection := by
  have : CompleteSpace (c.site i) := (c.isClosed_site i).isComplete.completeSpace_coe
  infer_instance

/-- `C_5` contains the square roots of `5` (`5 ≡ 1 mod 4`, so `√5`, not `√-5`). -/
theorem sqrt_five_mem_sqrtPrimeSubgroup (x : ℂˣ) (hx : (x : ℂ) ^ 2 = 5) :
    x ∈ sqrtPrimeSubgroup ℂ ⟨5, Nat.prime_five⟩ := by
  unfold sqrtPrimeSubgroup
  rw [if_neg (by decide)]
  refine Subgroup.subset_closure (Or.inr ?_)
  simp only [Set.mem_ofPred_eq]
  rw [hx, if_pos (by decide)]
  norm_num

/-- `C_3` contains the square roots of `-3` (`3 ≡ 3 mod 4`, so `√-3`, not `√3`). -/
theorem sqrt_neg_three_mem_sqrtPrimeSubgroup (x : ℂˣ) (hx : (x : ℂ) ^ 2 = -3) :
    x ∈ sqrtPrimeSubgroup ℂ ⟨3, Nat.prime_three⟩ := by
  unfold sqrtPrimeSubgroup
  rw [if_neg (by decide)]
  refine Subgroup.subset_closure (Or.inr ?_)
  simp only [Set.mem_ofPred_eq]
  rw [hx, if_neg (by decide)]
  norm_num

/-- DGNO's alternative description of `C_2`: it contains `1 + i` (= `√2 · e^{iπ/4}`). -/
theorem one_add_I_mem_sqrtPrimeSubgroup_two :
    ∃ u ∈ sqrtPrimeSubgroup ℂ ⟨2, Nat.prime_two⟩, (u : ℂ) = 1 + I := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (2 : ℂ) two_pos
  have hr0 : r ≠ 0 := by rintro rfl; norm_num at hr
  have hI : (1 + I : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  have hsq : ((1 + I) / r) ^ 2 = I := by
    have h1 : (1 + I : ℂ) ^ 2 = 2 * I := by ring_nf; rw [I_sq]; ring
    rw [div_pow, hr, h1]
    field_simp
  refine ⟨Units.mk0 r hr0 * Units.mk0 ((1 + I) / r) (div_ne_zero hI hr0), ?_, ?_⟩
  · unfold sqrtPrimeSubgroup
    rw [if_pos rfl]
    refine Subgroup.mul_mem _ (Subgroup.subset_closure (Or.inr ?_))
      (Subgroup.subset_closure (Or.inl ?_))
    · simp [hr]
    · rw [SetLike.mem_coe, mem_rootsOfUnity']
      calc ((Units.mk0 ((1 + I) / r) (div_ne_zero hI hr0) : ℂˣ) : ℂ) ^ 8
          = (((1 + I) / r) ^ 2) ^ 4 := by rw [Units.val_mk0]; ring
        _ = 1 := by rw [hsq, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, I_sq]; norm_num
  · simp only [Units.val_mul, Units.val_mk0]
    field_simp

/-- `C_3` excludes `√3` over `ℝ` (`3 ≡ 3 mod 4`, so `C_3` is generated by `-1` and `√-3`, and
`ℝ` has no `√-3`): `C_3` over `ℝ` is `{±1}`, not all of `ℝˣ`. -/
theorem sqrt_three_not_mem_sqrtPrimeSubgroup :
    Units.mk0 (Real.sqrt 3) (by positivity) ∉ sqrtPrimeSubgroup ℝ ⟨3, Nat.prime_three⟩ := by
  unfold sqrtPrimeSubgroup
  rw [if_neg (by decide)]
  intro h
  have hle : Subgroup.closure ({-1} ∪ {x : ℝˣ | (x : ℝ) ^ 2 =
      if ((⟨3, Nat.prime_three⟩ : Nat.Primes) : ℕ) % 4 = 1 then
        (((⟨3, Nat.prime_three⟩ : Nat.Primes) : ℕ) : ℝ)
      else -(((⟨3, Nat.prime_three⟩ : Nat.Primes) : ℕ) : ℝ)}) ≤
      (powMonoidHom 2 : ℝˣ →* ℝˣ).ker := by
    rw [Subgroup.closure_le]
    rintro x (hx | hx)
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      simp
    · exfalso
      simp only [Set.mem_ofPred_eq] at hx
      norm_num at hx
      nlinarith [sq_nonneg (x : ℝ)]
  have h3 := hle h
  rw [MonoidHom.mem_ker, powMonoidHom_apply, Units.ext_iff] at h3
  norm_num at h3

/-- The lines `ℂ ∙ b i` of an orthonormal basis of a finite-dimensional space form a
coarse-graining with one state per site (the source's single-state case, finite version). -/
def linesOfBasis {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b : OrthonormalBasis ι ℂ E) : CoarseGraining ι E where
  site i := ℂ ∙ b i
  isClosed_site i := Submodule.closed_of_finiteDimensional _
  orthogonalFamily i j hij v w := by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp v.2
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp w.2
    show ⟪(v : E), (w : E)⟫_ℂ = 0
    rw [← ha, ← hc, inner_smul_left, inner_smul_right, b.orthonormal.2 hij, mul_zero, mul_zero]
  top_le_iSup := by
    have h : (⨆ i, ℂ ∙ b i) = ⊤ := by
      rw [Submodule.iSup_span, Set.iUnion_singleton_eq_range]
      exact b.toBasis.span_eq
    rw [h]
    exact Submodule.le_topologicalClosure ⊤

/-- Model (Kitaev App. C.2, the single-state case on the qubit pair): the two basis lines
`ℂ e₀`, `ℂ e₁` of `ℂ²` as two sites. Each site is one-dimensional (`finrank_twoSiteQubit_site`),
the two sites are distinct (`twoSiteQubit_site_zero_ne_one`) and neither is the whole space
(`twoSiteQubit_site_ne_top`), so this is not the one-site graining. -/
def twoSiteQubit : CoarseGraining (Fin 2) (EuclideanSpace ℂ (Fin 2)) :=
  linesOfBasis (EuclideanSpace.basisFun (Fin 2) ℂ)

theorem twoSiteQubit_site (i : Fin 2) :
    twoSiteQubit.site i = ℂ ∙ EuclideanSpace.single i (1 : ℂ) := by
  rw [← EuclideanSpace.basisFun_apply]
  rfl

/-- Each site of `twoSiteQubit` holds exactly one state. -/
theorem finrank_twoSiteQubit_site (i : Fin 2) :
    Module.finrank ℂ (twoSiteQubit.site i) = 1 := by
  rw [twoSiteQubit_site]
  exact finrank_span_singleton (by simp)

/-- No site of `twoSiteQubit` is the whole space (it is not the one-site graining). -/
theorem twoSiteQubit_site_ne_top (i : Fin 2) : twoSiteQubit.site i ≠ ⊤ :=
  (Submodule.lt_top_of_finrank_lt_finrank
    (by rw [finrank_twoSiteQubit_site, finrank_euclideanSpace_fin]; norm_num)).ne

/-- The two sites of `twoSiteQubit` are distinct. -/
theorem twoSiteQubit_site_zero_ne_one : twoSiteQubit.site 0 ≠ twoSiteQubit.site 1 := by
  intro h
  have hmem : EuclideanSpace.single (0 : Fin 2) (1 : ℂ) ∈ twoSiteQubit.site 0 := by
    rw [twoSiteQubit_site]
    exact Submodule.mem_span_singleton_self _
  have hmem1 : EuclideanSpace.single (0 : Fin 2) (1 : ℂ) ∈ twoSiteQubit.site 1 := h ▸ hmem
  have h0 := twoSiteQubit.orthogonalFamily (show (0 : Fin 2) ≠ 1 by decide) ⟨_, hmem⟩ ⟨_, hmem1⟩
  change ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℂ),
    EuclideanSpace.single (0 : Fin 2) (1 : ℂ)⟫_ℂ = 0 at h0
  rw [inner_self_eq_zero] at h0
  simp at h0

/-- The one-site coarse-graining of the qubit pair: all of `ℂ²` as a single site, indexed by
`Unit` (the `H = ℂ²` case of `nonempty_coarseGraining_unit`). It is the
trivial graining, with no second site to be orthogonal to. -/
def oneSiteQubit : CoarseGraining Unit (EuclideanSpace ℂ (Fin 2)) where
  site _ := ⊤
  isClosed_site _ := by simp
  orthogonalFamily i j hij := absurd (Subsingleton.elim i j) hij
  top_le_iSup := le_trans (by simp) (Submodule.le_topologicalClosure _)

/-- A coarse-graining of a finite-dimensional space from an orthonormal basis `b` and an
assignment `π` of basis vectors to sites: the site `i` is spanned by the basis vectors over `i`
(Kitaev's columns over the points of a line, several states per site). -/
def columnsOfBasis {κ ι E : Type*} [Fintype κ] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (b : OrthonormalBasis κ ℂ E) (π : κ → ι) : CoarseGraining ι E where
  site i := Submodule.span ℂ (b '' (π ⁻¹' {i}))
  isClosed_site i := Submodule.closed_of_finiteDimensional _
  orthogonalFamily i j hij v w := by
    show ⟪(v : E), (w : E)⟫_ℂ = 0
    refine (Submodule.isOrtho_span.mpr ?_).inner_eq v.2 w.2
    rintro _ ⟨k, hk, rfl⟩ _ ⟨l, hl, rfl⟩
    have hk' : π k = i := hk
    have hl' : π l = j := hl
    exact b.orthonormal.2 fun hkl => hij (by subst hkl; exact hk'.symm.trans hl')
  top_le_iSup := by
    have h : (⨆ i, Submodule.span ℂ (b '' (π ⁻¹' {i}))) = ⊤ := by
      rw [Submodule.iSup_span, ← Set.image_iUnion, ← Set.preimage_iUnion,
        Set.iUnion_of_singleton, Set.preimage_univ, Set.image_univ]
      exact b.toBasis.span_eq
    rw [h]
    exact Submodule.le_topologicalClosure ⊤

/-- The site of the basis vector `e_k` of `ℂ⁴`: `e₀, e₁ ↦ 0` and `e₂, e₃ ↦ 1`. -/
def column (k : Fin 4) : Fin 2 := ⟨(k : ℕ) / 2, by have := k.2; omega⟩

/-- Model (Kitaev App. C.2, several states per site): `ℂ⁴` as the two columns `span {e₀, e₁}`
and `span {e₂, e₃}`, a two-dimensional system treated as one-dimensional. Each site holds two
states (`finrank_twoColumnQubits_site_zero`) and is not the whole space. -/
def twoColumnQubits : CoarseGraining (Fin 2) (EuclideanSpace ℂ (Fin 4)) :=
  columnsOfBasis (EuclideanSpace.basisFun (Fin 4) ℂ) column

theorem column_preimage_zero :
    column ⁻¹' {0} = Set.range (Fin.castLE (by norm_num : 2 ≤ 4)) := by
  ext k
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_range]
  fin_cases k <;> decide

/-- The first column of `twoColumnQubits` holds two states. -/
theorem finrank_twoColumnQubits_site_zero :
    Module.finrank ℂ (twoColumnQubits.site 0) = 2 := by
  have hli : LinearIndependent ℂ
      (EuclideanSpace.basisFun (Fin 4) ℂ ∘ Fin.castLE (by norm_num : 2 ≤ 4)) :=
    (EuclideanSpace.basisFun (Fin 4) ℂ).orthonormal.linearIndependent.comp _
      (Fin.castLE_injective _)
  show Module.finrank ℂ
    (Submodule.span ℂ (EuclideanSpace.basisFun (Fin 4) ℂ '' (column ⁻¹' {0}))) = 2
  rw [column_preimage_zero, ← Set.range_comp, finrank_span_eq_card hli, Fintype.card_fin]

/-- The first column of `twoColumnQubits` is not the whole space. -/
theorem twoColumnQubits_site_zero_ne_top : twoColumnQubits.site 0 ≠ ⊤ :=
  (Submodule.lt_top_of_finrank_lt_finrank
    (by rw [finrank_twoColumnQubits_site_zero, finrank_euclideanSpace_fin]; norm_num)).ne

/-- The standard Hilbert basis `e_i` of `ℓ²(ℤ)` (the identity identification of `ℓ²(ℤ)` with
itself). Catalogue: qt-def-flow-of-a-unitary-matrix. -/
def stdBasisZ : HilbertBasis ℤ ℂ (lp (fun _ : ℤ => ℂ) 2) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)

/-- The unit shift on `ℓ²(ℤ)` carries current `1` from site `0` to site `1` and `-1` back, so
`current` is neither its junk value `0` nor symmetric in `j, k`.
Catalogue: qt-def-current-associated-to-a-unitary-matrix. -/
theorem current_test_stdBasisZ :
    current stdBasisZ (shift stdBasisZ 1) 1 0 = 1 ∧
      current stdBasisZ (shift stdBasisZ 1) 0 1 = -1 := by
  refine ⟨current_shift_one _, ?_⟩
  rw [current_shift]
  norm_num

/-- Kitaev's shift example through the cross section `η = 5`: the double shift on `ℓ²(ℤ)` has
`flowAt … 5 = 2` and the inverse triple shift has `flowAt … (-7) = -3`; the `tsum` junk value `0`
is ruled out. Catalogue: qt-def-flow-of-a-unitary-matrix. -/
theorem flowAt_test_stdBasisZ :
    flowAt stdBasisZ (shift stdBasisZ 2) 5 = 2 ∧
      flowAt stdBasisZ (shift stdBasisZ (-3)) (-7) = -3 := by
  constructor
  · exact_mod_cast flowAt_shift stdBasisZ 2 5
  · exact_mod_cast flowAt_shift stdBasisZ (-3) (-7)

/-- Kitaev's shift example, on `ℓ²(ℤ)`: the triple shift has flow `3` and the inverse double shift
has flow `-2`; the `tsum` junk value `0` is ruled out.
Catalogue: qt-def-flow-of-a-unitary-matrix. -/
theorem flow_test_stdBasisZ :
    flow stdBasisZ (shift stdBasisZ 3) = 3 ∧ flow stdBasisZ (shift stdBasisZ (-2)) = -2 := by
  constructor
  · exact_mod_cast flowAt_shift stdBasisZ 3 0
  · exact_mod_cast flowAt_shift stdBasisZ (-2) 0

/-- Over `ℝ`, `C_3` contains `-1` (so it is not `⊥`) but not `√3` (so it is not `⊤`), and `C_5`
contains `√5` (`5 ≡ 1 mod 4`). Catalogue: qt-not-the-subgroups-n-and-cp-of-k. -/
theorem sqrtPrimeSubgroup_test_real :
    (-1 : ℝˣ) ∈ sqrtPrimeSubgroup ℝ ⟨3, Nat.prime_three⟩ ∧
      Units.mk0 (Real.sqrt 3) (by positivity) ∉ sqrtPrimeSubgroup ℝ ⟨3, Nat.prime_three⟩ ∧
      Units.mk0 (Real.sqrt 5) (by positivity) ∈ sqrtPrimeSubgroup ℝ ⟨5, Nat.prime_five⟩ := by
  refine ⟨?_, sqrt_three_not_mem_sqrtPrimeSubgroup, ?_⟩
  · unfold sqrtPrimeSubgroup
    rw [if_neg (by decide)]
    exact Subgroup.subset_closure (Or.inl rfl)
  · unfold sqrtPrimeSubgroup
    rw [if_neg (by decide)]
    refine Subgroup.subset_closure (Or.inr ?_)
    simp only [Set.mem_ofPred_eq]
    rw [if_pos (by decide), Units.val_mk0, Real.sq_sqrt (by norm_num)]
    norm_num

end UnitaryFlowSanity
