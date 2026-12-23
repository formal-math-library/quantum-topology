import Canon.AlgebraicGeometry.FlagVariety.PartialFlagCohomology

open Module NStepFlag

noncomputable section

/-- A line has a complete flag, `0 ⊂ K`. -/
theorem completeFlag_self_nonempty (K : Type*) [DivisionRing K] :
    Nonempty (CompleteFlag K K) := by
  refine ⟨⟨fun i => if (i : ℕ) = 0 then ⊥ else ⊤, ?_, ?_, ?_⟩⟩
  · intro i j hij
    dsimp only
    split_ifs with hi hj hj
    · exact le_rfl
    · exact bot_le
    · exfalso; have := Fin.le_def.1 hij; omega
    · exact le_rfl
  · intro i
    have hi : (i : ℕ) < 2 := by
      have h1 := i.isLt
      have h2 : finrank K K = 1 := finrank_self K
      omega
    dsimp only
    by_cases h : (i : ℕ) = 0
    · simp [h]
    · have h1 : (i : ℕ) = 1 := by omega
      have key : ∀ S : Submodule K K, S = ⊤ → Module.rank K S = 1 := fun S hS => by
        subst hS; simp
      exact (key _ (if_neg h)).trans (by rw [h1, Nat.cast_one])
  · dsimp only
    rw [if_neg (by simp [finrank_self])]

/-- A line has only one complete flag (in a `1`-dimensional space the only flag is
`0 ⊂ V`). -/
theorem completeFlag_self_subsingleton (K : Type*) [DivisionRing K] :
    Subsingleton (CompleteFlag K K) := by
  refine ⟨fun L L' => Subtype.ext (funext fun i => ?_)⟩
  have h := (L.2.2.1 i).trans (L'.2.2.1 i).symm
  rcases Ideal.eq_bot_or_top (L.1 i) with h1 | h1 <;>
    rcases Ideal.eq_bot_or_top (L'.1 i) with h2 | h2
  · exact h1.trans h2.symm
  · rw [h1, h2, rank_bot, rank_top, rank_self] at h; exact absurd h zero_ne_one
  · rw [h1, h2, rank_bot, rank_top, rank_self] at h; exact absurd h one_ne_zero
  · exact h1.trans h2.symm

/-- An infinite-dimensional space has no complete flag. -/
theorem completeFlag_isEmpty_of_not_finite (K V : Type*) [DivisionRing K] [AddCommGroup V]
    [Module K V] (h : ¬ Module.Finite K V) : IsEmpty (CompleteFlag K V) := by
  refine ⟨fun L => h (Module.finite_of_rank_eq_zero ?_)⟩
  have h1 := L.2.2.1 (Fin.last _)
  rw [L.2.2.2, rank_top, Fin.val_last, finrank_of_not_finite h, Nat.cast_zero] at h1
  exact h1

/-- The chain `0, ⟨e₀⟩, ⟨e₁, e₂⟩, ℚ³`, with the right dimensions but not nested. -/
def skewChain (i : Fin (finrank ℚ (Fin 3 → ℚ) + 1)) : Submodule ℚ (Fin 3 → ℚ) :=
  if (i : ℕ) = 0 then ⊥ else if (i : ℕ) = 1 then Submodule.span ℚ {Pi.single 0 1}
  else if (i : ℕ) = 2 then Submodule.span ℚ {Pi.single 1 1, Pi.single 2 1} else ⊤

/-- `0 ⊂ ⟨e₀⟩, ⟨e₁, e₂⟩ ⊂ ℚ³` is not a complete flag (`⟨e₀⟩ ⊄ ⟨e₁, e₂⟩`). -/
theorem completeFlag_ne_skewChain (L : CompleteFlag ℚ (Fin 3 → ℚ)) : L.1 ≠ skewChain := by
  intro hL
  have hn : finrank ℚ (Fin 3 → ℚ) = 3 := Module.finrank_fin_fun ℚ
  have h := L.2.1 (show (⟨1, by omega⟩ : Fin (finrank ℚ (Fin 3 → ℚ) + 1)) ≤ ⟨2, by omega⟩ from
    Fin.mk_le_mk.2 (by norm_num))
  rw [hL] at h
  simp only [skewChain, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, if_false,
    if_true] at h
  obtain ⟨c, d, hcd⟩ := Submodule.mem_span_pair.1 (h (Submodule.mem_span_singleton_self _))
  have := congrFun hcd 0
  simp at this

/-- The flag `0 ⊂ ⟨e_l⟩ ⊂ ℂ²` in `Fl(0, 1, 2)`. -/
def lineFlag (l : Fin 2) : Component 2 (![0, 1, 2] : DimSeq 1) :=
  ⟨fun j => ⟨if (j : ℕ) = 0 then ⊥ else if (j : ℕ) = 1 then ℂ ∙ Pi.single l 1 else ⊤, by
    fin_cases j
    · simp
    · change Module.rank ℂ (ℂ ∙ (Pi.single l 1 : Fin 2 → ℂ)) = ((1 : ℕ) : Cardinal)
      rw [← Module.finrank_eq_rank,
        finrank_span_singleton (by simp : (Pi.single l 1 : Fin 2 → ℂ) ≠ 0)]
    · simp [rank_top]⟩,
    fun j => by fin_cases j <;> simp, by simp, by simp⟩

/-- `Fl(0, 1, 2) = ℙ¹` has more than one point (the carrier is the flags, not their type). -/
theorem component_not_subsingleton :
    ¬ Subsingleton (Component 2 (![0, 1, 2] : DimSeq 1)) := by
  intro h
  have h1 := congrArg (fun F : Component 2 (![0, 1, 2] : DimSeq 1) => (F.1 1).1)
    (h.elim (lineFlag 0) (lineFlag 1))
  simp only [lineFlag, Fin.val_one, one_ne_zero, if_false, if_true] at h1
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1
    (h1 ▸ Submodule.mem_span_singleton_self (Pi.single 1 1 : Fin 2 → ℂ))
  have := congrFun ha 1
  simp at this

/-- `Fl(0, 2, 1, 2) = ∅`: the terms of a flag are nested, so `dim F₁ ≤ dim F₂`. -/
theorem component_isEmpty_of_not_monotone :
    IsEmpty (Component 2 (![0, 2, 1, 2] : DimSeq 2)) := by
  refine ⟨fun F => ?_⟩
  have h := Submodule.rank_mono (F.2.1 1)
  rw [(F.1 (Fin.castSucc 1)).2, (F.1 (Fin.succ 1)).2] at h
  exact absurd (Nat.cast_le.1 h) (by decide)

/-- `Fl(0, 1) = ∅` in `ℂ²`: the last term of a flag is `ℂ^N`, so `k_n = N`. -/
theorem component_isEmpty_of_last_ne : IsEmpty (Component 2 (![0, 1] : DimSeq 0)) := by
  refine ⟨fun F => ?_⟩
  have h := (F.1 (Fin.last (0 + 1))).2
  rw [F.2.2.2, rank_top, rank_fin_fun] at h
  exact absurd (Nat.cast_injective h) (by decide)

/-- Every `n`-step flag of `ℂ^N` starts at dimension `0` and ends at dimension `N`. -/
theorem Variety.dimVector_zero_last {r N : ℕ} (F : Variety r N) :
    F.dimVector 0 = 0 ∧ F.dimVector (Fin.last _) = N := by
  have h0 := (F.2.1 0).2
  have hN := (F.2.1 (Fin.last _)).2
  rw [F.2.2.2.1, rank_bot] at h0
  rw [F.2.2.2.2, rank_top, rank_fin_fun] at hN
  exact ⟨(Nat.cast_injective h0).symm, (Nat.cast_injective hN).symm⟩

/-- The dimension vector records `dim F_j`. -/
theorem Variety.rank_eq_dimVector {r N : ℕ} (F : Variety r N) (j : Fin (r + 2)) :
    Module.rank ℂ (F.2.1 j).1 = F.dimVector j :=
  (F.2.1 j).2

/-- `Fl(2)` of `ℂ²` has more than one point. -/
theorem variety_not_subsingleton : ¬ Subsingleton (Variety 1 2) := fun h =>
  component_not_subsingleton ⟨fun F F' => sigma_mk_injective (h.elim ⟨_, F⟩ ⟨_, F'⟩)⟩

/-- `s_2 (1, 2, 3, 4) = (1, 3, 2, 4)` (source index `2`, our `1`). -/
theorem swapAdjacent_example : Fin.swapAdjacent ![1, 2, 3, 4] 1 = ![1, 3, 2, 4] := by
  decide

/-- `s_i n` has the same total as `n`, so `X(n)` and `X(s_i n)` live in the same `ℂ^N`. -/
theorem swapAdjacent_sum {m : ℕ} (n : Fin (m + 1) → ℕ) (i : Fin m) :
    ∑ j, Fin.swapAdjacent n i j = ∑ j, n j :=
  Equiv.sum_comp (Equiv.Perm.coxeterGen m i) n

/-- `k = (0, 1, 3, 4, 7)` (`n = 4`, `N = 7`). -/
def k01347 : DimSeq 3 := ![0, 1, 3, 4, 7]

/-- The source's example (5.6): `x̄(k)_{2,0} = 1`. -/
theorem dualGen_example_zero : dualGen k01347 1 0 = 1 := by
  simp only [dualGen, blockChern, Polynomial.coeff_zero_prod, Polynomial.coeff_add,
    Polynomial.coeff_one_zero, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Nat.zero_ne_add_one, if_false, mul_zero, Finset.sum_const_zero,
    add_zero, Finset.prod_const_one, map_one]

/-- The source's example (5.6): `x̄(k)_{2,1} = x(k)_{1,1} + x(k)_{3,1} + x(k)_{4,1}`. -/
theorem dualGen_example_one :
    dualGen k01347 1 1 = gen k01347 0 1 + gen k01347 2 1 + gen k01347 3 1 := by
  simp only [dualGen, gen, one_ne_zero, if_false, Nat.sub_self]
  rw [← map_add, ← map_add]
  congr 1
  have he : Finset.univ.erase (1 : Fin 4) = {0, 2, 3} := by decide
  have hs : ∀ j, blockSize k01347 j = ![1, 2, 1, 3] j := by decide
  rw [he, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_singleton]
  simp [Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ, blockChern, hs,
    Polynomial.finsetSum_coeff, Polynomial.coeff_one]
  ring

/-- The source's example (5.6): `x̄(k)_{2,α} = 0` for `α > 5`. -/
theorem dualGen_example_vanish (α : ℕ) (hα : 5 < α) : dualGen k01347 1 α = 0 := by
  have hdeg : ∀ j, (blockChern k01347 j).natDegree ≤ blockSize k01347 j := fun b =>
    Polynomial.natDegree_add_le_of_degree_le (by simp only [Polynomial.natDegree_one, zero_le])
      (Polynomial.natDegree_sum_le_of_forall_le _ _ fun a ha =>
        (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
          (Nat.succ_le_of_lt (Finset.mem_range.1 ha)))
  have hsum : ∑ j ∈ Finset.univ.erase (1 : Fin 4), blockSize k01347 j = 5 := by decide
  rw [dualGen, Polynomial.coeff_eq_zero_of_natDegree_lt, map_zero]
  exact (Polynomial.natDegree_prod_le _ _).trans_lt
    ((Finset.sum_le_sum fun j _ => hdeg j).trans_lt (hsum ▸ hα))

/-- The image in `H_k` of the Chern polynomial of block `j` is
`∑_{f ≤ k_j - k_{j-1}} x(k)_{j,f} t^f`. -/
theorem blockChern_map_mk {r : ℕ} (k : DimSeq r) (j : Fin (r + 1)) :
    (blockChern k j).map (Ideal.Quotient.mk (relations k)) =
      ∑ f ∈ Finset.range (blockSize k j + 1), Polynomial.C (gen k j f) * Polynomial.X ^ f := by
  rw [Finset.sum_range_succ', blockChern]
  simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, gen, Nat.add_one_ne_zero,
    ↓reduceIte, Nat.add_sub_cancel, map_one, pow_zero, mul_one]
  exact add_comm _ _

/-- For a dimension sequence `k`, the homogeneous terms of positive degree of
`∏_j x_j(t)` vanish in `H_k`. -/
theorem mk_coeff_prod_blockChern {r : ℕ} {k : DimSeq r} (hk : IsValid k) {α : ℕ}
    (hα : 0 < α) : Ideal.Quotient.mk (relations k) ((∏ j, blockChern k j).coeff α) = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, relations, if_pos hk]
  refine Ideal.mem_sup_left ?_
  unfold Grassmannian.whitneyIdeal
  exact Ideal.subset_span ⟨α, hα, rfl⟩

/-- For a dimension sequence `k`, `x(k)_{j,α} = 0` in `H_k` when
`α > k_j - k_{j-1}`. -/
theorem gen_eq_zero_of_blockSize_lt {r : ℕ} {k : DimSeq r} (hk : IsValid k)
    {j : Fin (r + 1)} {α : ℕ} (hα : blockSize k j < α) : gen k j α = 0 := by
  rw [gen, if_neg (by omega), Ideal.Quotient.eq_zero_iff_mem, relations, if_pos hk]
  exact Ideal.mem_sup_right (Ideal.subset_span ⟨j, α - 1, by omega, rfl⟩)

/-- Agreement of `NStepFlag.Cohomology` and `NStepFlag.gen` with the Borel presentation of
`H_k = H*(Fl(k))` (Khovanov–Lauda III, §5.1, (5.2)–(5.4)): for a dimension sequence `k` the
generators `x(k)_{j,α} = gen k j α` of `H_k` obey the conventions `x(k)_{j,0} = 1` and
`x(k)_{j,α} = 0` for `α > k_j - k_{j-1}`, and the relations `I_{k,N}`: every homogeneous term of
positive degree of `∏_j (1 + x(k)_{j,1} t + ⋯ + x(k)_{j,k_j-k_{j-1}} t^{k_j-k_{j-1}})` is zero.
Catalogue: qt-def-cohomology-ring-of-a-partial-flag-variety-borel-presentation. -/
theorem cohomology_borel_agreement {r : ℕ} (k : DimSeq r) (hk : IsValid k) :
    (∀ j, gen k j 0 = 1) ∧ (∀ j α, blockSize k j < α → gen k j α = 0) ∧
      ∀ α, 0 < α → (∏ j, ∑ f ∈ Finset.range (blockSize k j + 1),
        Polynomial.C (gen k j f) * Polynomial.X ^ f : Polynomial (Cohomology k)).coeff α = 0 := by
  refine ⟨fun j => by simp [gen], fun j α hα => gen_eq_zero_of_blockSize_lt hk hα,
    fun α hα => ?_⟩
  simp_rw [← blockChern_map_mk, ← Polynomial.map_prod, Polynomial.coeff_map]
  exact mk_coeff_prod_blockChern hk hα

/-- Agreement of `NStepFlag.Cohomology`, `NStepFlag.plusSeq` and `NStepFlag.xi` with the Borel
presentation of `H_{k^{+i}}` (Khovanov–Lauda III, §5.1.1, (5.13)–(5.14)): the step inserted in
`k^{+i}` is a block of size one whose generator is `ξ_i`, and when `k^{+i}` is a dimension
sequence every homogeneous term of positive degree of `(1 + ξ_i t) ∏_{j ≠ i+1} x(k^{+i})_j(t)`
vanishes in `H_{k^{+i}}`.
Catalogue: qt-def-borel-presentation-of-the-cohomology-ring-of-a-partial-flag. -/
theorem plusSeq_borel_agreement {r : ℕ} (k : DimSeq r) (i : Fin r)
    (hk : IsValid (plusSeq k i)) :
    blockSize (plusSeq k i) i.succ.castSucc = 1 ∧
      gen (plusSeq k i) i.succ.castSucc 1 = xi k i ∧
      ∀ α, 0 < α → ((1 + Polynomial.C (xi k i) * Polynomial.X) *
        ∏ j ∈ Finset.univ.erase i.succ.castSucc,
          ∑ f ∈ Finset.range (blockSize (plusSeq k i) j + 1),
            Polynomial.C (gen (plusSeq k i) j f) * Polynomial.X ^ f :
              Polynomial (Cohomology (plusSeq k i))).coeff α = 0 := by
  have hv : ∀ (u : Fin (r + 3)) (j : Fin (r + 2)),
      (j : ℕ) = (if (u : ℕ) ≤ i + 1 then (u : ℕ) else u - 1) →
        plusSeq k i u = k j + if (u : ℕ) = i + 2 then 1 else 0 := fun u j h => by
    simp only [plusSeq]; congr 2; exact Fin.ext h.symm
  have hb : blockSize (plusSeq k i) i.succ.castSucc = 1 := by
    rw [blockSize, hv i.succ.castSucc.succ i.succ.castSucc (by
        simp only [Fin.val_succ, Fin.val_castSucc]; split_ifs <;> omega),
      hv i.succ.castSucc.castSucc i.succ.castSucc (by
        simp only [Fin.val_succ, Fin.val_castSucc]; split_ifs <;> omega)]
    simp only [Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> omega
  have hg : gen (plusSeq k i) i.succ.castSucc 1 = xi k i := by
    simp only [gen, xi, one_ne_zero, ↓reduceIte, Nat.sub_self]
  have h0 : gen (plusSeq k i) i.succ.castSucc 0 = 1 := (cohomology_borel_agreement _ hk).1 _
  refine ⟨hb, hg, fun α hα => ?_⟩
  have h := (cohomology_borel_agreement _ hk).2.2 α hα
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i.succ.castSucc)] at h
  convert h using 3
  simp only [hb, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hg, h0, map_one,
    pow_zero, mul_one, pow_one]

/-- Agreement of `NStepFlag.dualGen` with the source's equivalent characterisation of the dual
generators (Khovanov–Lauda III, §5.1, (5.5)–(5.7)): for a dimension sequence `k`, every block
`j` and every `α`, `∑_{f=0}^{α} x(k)_{j,f} x̄(k)_{j,α-f} = δ_{α,0}` in `H_k`.
Catalogue: qt-def-dual-generators-x-k-i. -/
theorem dualGen_kronecker_agreement {r : ℕ} (k : DimSeq r) (hk : IsValid k) (j : Fin (r + 1))
    (α : ℕ) :
    ∑ f ∈ Finset.range (α + 1), gen k j f * dualGen k j (α - f) =
      if α = 0 then 1 else 0 := by
  have hc : ∀ f, ((blockChern k j).map (Ideal.Quotient.mk (relations k))).coeff f =
      gen k j f := by
    intro f
    rw [blockChern_map_mk]
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
    by_cases h : f < blockSize k j + 1
    · rw [if_pos h]
    · rw [if_neg h]; exact (gen_eq_zero_of_blockSize_lt hk (by omega)).symm
  have hd : ∀ β, ((∏ j' ∈ Finset.univ.erase j, blockChern k j').map
      (Ideal.Quotient.mk (relations k))).coeff β = dualGen k j β := fun β => by
    rw [Polynomial.coeff_map]; rfl
  have key := congrArg (fun p => (p.map (Ideal.Quotient.mk (relations k))).coeff α)
    (Finset.mul_prod_erase Finset.univ (blockChern k) (Finset.mem_univ j))
  simp only [Polynomial.map_mul, Polynomial.coeff_mul, hc, hd,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at key
  refine key.trans ?_
  rw [Polynomial.coeff_map]
  split_ifs with hα
  · subst hα
    simp only [Polynomial.coeff_zero_prod, blockChern, Polynomial.coeff_add,
      Polynomial.coeff_one_zero, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Nat.zero_ne_add_one, if_false, mul_zero, Finset.sum_const_zero,
      add_zero, Finset.prod_const_one, map_one]
  · exact mk_coeff_prod_blockChern hk (Nat.pos_of_ne_zero hα)

