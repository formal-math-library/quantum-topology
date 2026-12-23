import Canon.Lemmas.ComplementaryLemmas.NStepFlag.Steps
import Canon.RepresentationTheory.Categorification.QuantumSLn.FlagCohomology

/-!
# The cohomology rings of partial flag varieties classify flags of bundles
-/

noncomputable section

namespace ComplementaryLemmas.NStepFlag

open MvPolynomial _root_.NStepFlag

variable {m : ℕ}

/-- The total Chern class of the block `b`, in a quotient of the polynomial ring in the Chern
classes of the blocks. -/
def series (I : Ideal (MvPolynomial (Fin (m + 1) × ℕ) ℚ)) (b : Fin (m + 1)) :
    PowerSeries (MvPolynomial (Fin (m + 1) × ℕ) ℚ ⧸ I) :=
  PowerSeries.mk fun α => if α = 0 then 1 else Ideal.Quotient.mk I (X (b, α - 1))

/-- The coefficients of the total Chern class of a block. -/
theorem coeff_blockChern (K : DimSeq m) (b : Fin (m + 1)) (α : ℕ) :
    (blockChern K b).coeff α =
      if α = 0 then 1 else if α ≤ blockSize K b then X (b, α - 1) else 0 := by
  rw [blockChern, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  rcases α with _ | α
  · simp
  · simp [Finset.sum_ite_eq]

/-- Two homomorphisms from a quotient of the polynomial ring that agree on the classes agree. -/
theorem ringHom_ext_series {I : Ideal (MvPolynomial (Fin (m + 1) × ℕ) ℚ)} {R : Type} [CommRing R]
    {φ ψ : MvPolynomial (Fin (m + 1) × ℕ) ℚ ⧸ I →+* R}
    (h : ∀ b, (series I b).map φ = (series I b).map ψ) : φ = ψ := by
  refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun q => ?_) fun v => ?_)
  · exact RingHom.congr_fun (RingHom.ext_rat ((φ.comp (Ideal.Quotient.mk I)).comp C)
      ((ψ.comp (Ideal.Quotient.mk I)).comp C)) q
  · have := congrArg (PowerSeries.coeff (v.2 + 1)) (h v.1)
    simpa [series] using this

/-- A quotient of the polynomial ring in the Chern classes classifies flags, if it satisfies the
relations among them and no others. -/
theorem isFlagRing_series {W : ∀ (R : Type) [CommRing R], PowerSeries R → Prop} (K : DimSeq m)
    {I : Ideal (MvPolynomial (Fin (m + 1) × ℕ) ℚ)}
    (h₁ : ∀ b a, blockSize K b ≤ a → X (b, a) ∈ I)
    (h₂ : ∀ {R : Type} [CommRing R] (φ : MvPolynomial (Fin (m + 1) × ℕ) ℚ ⧸ I →+* R),
      W R (∏ b, (series I b).map φ))
    (h₃ : ∀ {R : Type} [CommRing R] (φ : MvPolynomial (Fin (m + 1) × ℕ) ℚ →+* R)
      (d : Fin (m + 1) → PowerSeries R), (∀ b, (blockChern K b).map φ = d b) →
        (∀ b a, blockSize K b ≤ a → φ (X (b, a)) = 0) → W R (∏ b, d b) → ∀ p ∈ I, φ p = 0) :
    IsFlagRing W (blockSize K) (series I) where
  rat := ⟨(Ideal.Quotient.mk I).comp C⟩
  const b := by simp [series, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  below b a ha := by
    rw [series, PowerSeries.coeff_mk, if_neg (by omega), Ideal.Quotient.eq_zero_iff_mem]
    exact h₁ b _ (by omega)
  whitney φ := h₂ φ
  lift κ d hc hb hW := by
    let φ := eval₂Hom κ fun v : Fin (m + 1) × ℕ => PowerSeries.coeff (v.2 + 1) (d v.1)
    have hφ (v : Fin (m + 1) × ℕ) : φ (X v) = PowerSeries.coeff (v.2 + 1) (d v.1) :=
      eval₂Hom_X' ..
    have hker := h₃ φ d (fun b => by
      ext α
      rw [Polynomial.coeff_coe, Polynomial.coeff_map, coeff_blockChern]
      rcases α with _ | α
      · rw [if_pos rfl, map_one, PowerSeries.coeff_zero_eq_constantCoeff_apply, hc]
      · rw [if_neg (by omega)]
        split_ifs with h
        · exact hφ _
        · rw [map_zero, hb b _ (by omega)])
      (fun b a ha => by rw [hφ, hb b _ (by simpa using ha)]) hW
    refine ⟨Ideal.Quotient.lift I φ hker, fun b => ?_⟩
    ext α
    rw [PowerSeries.coeff_map, series, PowerSeries.coeff_mk]
    rcases α with _ | α
    · rw [if_pos rfl, map_one, PowerSeries.coeff_zero_eq_constantCoeff_apply, hc]
    · rw [if_neg (by omega), Ideal.Quotient.lift_mk]
      exact hφ _
  ext φ ψ h := ringHom_ext_series h

/-- The cohomology ring of a partial flag variety classifies flags of bundles whose sum is
trivial. -/
theorem isFlagRing_cohomology (K : DimSeq m) (hK : IsValid K) :
    IsFlagRing (fun _ _ c => c = 1) (blockSize K) (series (relations K)) := by
  have hI : relations K = Grassmannian.whitneyIdeal (∏ j, blockChern K j) ⊔
      Ideal.span {p | ∃ j a, blockSize K j ≤ a ∧ p = X (j, a)} := if_pos hK
  have h₁ (b : Fin (m + 1)) (a : ℕ) (h : blockSize K b ≤ a) : X (b, a) ∈ relations K := by
    rw [hI]
    exact Ideal.mem_sup_right (Ideal.subset_span ⟨b, a, h, rfl⟩)
  refine isFlagRing_series K h₁ (fun φ => ?_) fun φ d hd hu hW => ?_
  · have h (b : Fin (m + 1)) : (series (relations K) b).map φ =
        Polynomial.coeToPowerSeries.ringHom
          ((blockChern K b).map (φ.comp (Ideal.Quotient.mk _))) := by
      ext α
      rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe, Polynomial.coeff_map,
        coeff_blockChern, PowerSeries.coeff_map, series, PowerSeries.coeff_mk]
      split_ifs with h₀ h₂
      · rw [map_one, map_one]
      · rfl
      · rw [map_zero, Ideal.Quotient.eq_zero_iff_mem.2 (h₁ b _ (by omega)), map_zero]
    rw [Finset.prod_congr rfl fun b _ => h b, ← map_prod, ← Polynomial.map_prod]
    ext α
    rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe, Polynomial.coeff_map]
    rcases α with _ | α
    · rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod,
        Finset.prod_eq_one fun b _ => ?_, map_one, PowerSeries.coeff_zero_one]
      rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_blockChern, if_pos rfl]
    · rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2, map_zero, PowerSeries.coeff_one,
        if_neg (by omega)]
      rw [hI]
      exact Ideal.mem_sup_left (Ideal.subset_span ⟨α + 1, by omega, rfl⟩)
  · refine fun p hp => (show relations K ≤ RingHom.ker φ from ?_) hp
    rw [hI]
    refine sup_le (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
    · rintro _ ⟨g, hg, rfl⟩
      change φ ((∏ j, blockChern K j).coeff g) = 0
      rw [← Polynomial.coeff_map, ← Polynomial.coeff_coe,
        ← Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.map_prod, map_prod]
      simp only [Polynomial.coeToPowerSeries.ringHom_apply]
      rw [Finset.prod_congr rfl fun b _ => hd b, hW, PowerSeries.coeff_one, if_neg (by omega)]
    · rintro _ ⟨b, a, h, rfl⟩
      exact hu b a h

/-- The total Chern class of a block as a polynomial. -/
theorem series_eq_coe (K : DimSeq m) {J : Ideal (MvPolynomial (Fin (m + 1) × ℕ) ℚ)}
    (h : ∀ b a, blockSize K b ≤ a → X (b, a) ∈ J) (b : Fin (m + 1)) :
    series J b = ((blockChern K b).map (Ideal.Quotient.mk J) : PowerSeries _) := by
  ext α
  rw [Polynomial.coeff_coe, Polynomial.coeff_map, coeff_blockChern, series, PowerSeries.coeff_mk]
  split_ifs with h₀ h₂
  · rw [map_one]
  · rfl
  · rw [map_zero, Ideal.Quotient.eq_zero_iff_mem.2 (h b _ (by omega))]

variable {r : ℕ}

/-- Merging the blocks `c` and `c + 1` on the total Chern classes. -/
theorem map_series_forget (K : DimSeq (r + 1)) {I : Ideal (MvPolynomial (Fin (r + 1) × ℕ) ℚ)}
    {J : Ideal (MvPolynomial (Fin (r + 2) × ℕ) ℚ)} (h : ∀ b a, blockSize K b ≤ a → X (b, a) ∈ J)
    (c : Fin (r + 1))
    {ρ : MvPolynomial (Fin (r + 1) × ℕ) ℚ ⧸ I →+* MvPolynomial (Fin (r + 2) × ℕ) ℚ ⧸ J}
    (hρ : ∀ v, ρ (Ideal.Quotient.mk I (X v)) = Ideal.Quotient.mk J (forgetVar K c v))
    (b : Fin (r + 1)) : (series I b).map ρ =
      if b = c then series J c.castSucc * series J c.succ
      else series J (c.castSucc.succAbove b) := by
  have hprod : series J c.castSucc * series J c.succ =
      ((blockChern K c.castSucc * blockChern K c.succ).map (Ideal.Quotient.mk J) :
        PowerSeries _) := by
    rw [series_eq_coe K h, series_eq_coe K h, Polynomial.map_mul, Polynomial.coe_mul]
  ext α
  rw [PowerSeries.coeff_map, series, PowerSeries.coeff_mk]
  rcases α with _ | α
  · rw [if_pos rfl, map_one]
    split_ifs with hb
    · rw [hprod, Polynomial.coeff_coe, Polynomial.coeff_map, Polynomial.mul_coeff_zero,
        coeff_blockChern, coeff_blockChern, if_pos rfl, if_pos rfl, one_mul, map_one]
    · rw [series, PowerSeries.coeff_mk, if_pos rfl]
  · rw [if_neg (by omega), hρ, forgetVar]
    split_ifs with hb
    · rw [hprod, Polynomial.coeff_coe, Polynomial.coeff_map]
      rfl
    · rw [series, PowerSeries.coeff_mk, if_neg (by omega)]

/-- A flag `K` with a line between the blocks `i` and `i + 2` and the flags in which the line is
merged with one of them. -/
structure IsLine (K : DimSeq (r + 1)) (i : Fin r) (k₁ k₂ : DimSeq r) : Prop where
  valid : IsValid K
  line : K i.succ.succ.castSucc = K i.succ.castSucc.castSucc + 1
  lower (j : Fin (r + 2)) : k₁ j = K (i.castSucc.succ.castSucc.succAbove j)
  upper (j : Fin (r + 2)) : k₂ j = K (i.succ.succ.castSucc.succAbove j)

/-- The value of the embedding that leaves out one index. -/
theorem val_succAbove {n : ℕ} (q : Fin (n + 1)) (x : Fin n) :
    ((q.succAbove x : Fin (n + 1)) : ℕ) = if (x : ℕ) < q then (x : ℕ) else (x : ℕ) + 1 := by
  unfold Fin.succAbove
  split_ifs <;> simp_all [Fin.lt_def]

/-- The entries of a sequence as a function of natural numbers. -/
def entry {n : ℕ} (K : Fin n → ℕ) (a : ℕ) : ℕ := if h : a < n then K ⟨a, h⟩ else 0

/-- The entry at an index is the value there. -/
theorem entry_val {n : ℕ} (K : Fin n → ℕ) (x : Fin n) : K x = entry K x := by
  rw [entry, dif_pos x.2]

/-- The dimensions after the line is merged with the block below it. -/
theorem IsLine.blockSize_lower {K : DimSeq (r + 1)} {i : Fin r} {k₁ k₂ : DimSeq r}
    (h : IsLine K i k₁ k₂) (b : Fin (r + 1)) : blockSize k₁ b =
      blockSize K (i.succ.castSucc.succAbove b) + if b = i.castSucc then 1 else 0 := by
  have hl := h.line
  have hv (j : Fin (r + 2)) : entry K j ≤ entry K (j + 1) := by
    have := h.valid.2 j
    rwa [entry_val K, entry_val K] at this
  rw [blockSize, blockSize, h.lower, h.lower]
  simp only [entry_val K, val_succAbove, Fin.val_succ, Fin.val_castSucc, Fin.ext_iff] at hl ⊢
  have h₁ := hv i.castSucc.castSucc
  simp only [Fin.val_castSucc] at h₁
  rcases lt_trichotomy (b : ℕ) i with hb | hb | hb
  · rw [if_pos (by omega), if_pos (by omega), if_neg (by omega), add_zero]
  · rw [if_neg (by omega), if_pos (by omega), if_pos hb, hb, hl]
    omega
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), add_zero]

/-- The dimensions after the line is merged with the block above it. -/
theorem IsLine.blockSize_upper {K : DimSeq (r + 1)} {i : Fin r} {k₁ k₂ : DimSeq r}
    (h : IsLine K i k₁ k₂) (b : Fin (r + 1)) : blockSize k₂ b =
      blockSize K (i.succ.castSucc.succAbove b) + if b = i.succ then 1 else 0 := by
  have hl := h.line
  have hv (j : Fin (r + 2)) : entry K j ≤ entry K (j + 1) := by
    have := h.valid.2 j
    rwa [entry_val K, entry_val K] at this
  rw [blockSize, blockSize, h.upper, h.upper]
  simp only [entry_val K, val_succAbove, Fin.val_succ, Fin.val_castSucc, Fin.ext_iff] at hl ⊢
  have h₁ := hv i.succ.succ
  simp only [Fin.val_succ] at h₁
  rcases lt_trichotomy (b : ℕ) (i + 1) with hb | hb | hb
  · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_neg (by omega), add_zero]
  · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos hb, hb]
    omega
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), add_zero]

section Step

variable {K : DimSeq (r + 1)} {i : Fin r} {k₁ k₂ : DimSeq r}
  {I₁ I₂ : Ideal (MvPolynomial (Fin (r + 1) × ℕ) ℚ)}
  {J : Ideal (MvPolynomial (Fin (r + 2) × ℕ) ℚ)}

/-- The block between the two ends of the line is a line. -/
theorem series_line (h : IsLine K i k₁ k₂) (hJ : ∀ b a, blockSize K b ≤ a → X (b, a) ∈ J) :
    series J i.succ.castSucc = lin (Ideal.Quotient.mk J (X (i.succ.castSucc, 0))) := by
  have hN : blockSize K i.succ.castSucc = 1 := by
    have := h.line
    rw [blockSize, Fin.succ_castSucc, this]
    omega
  ext α
  rw [series, PowerSeries.coeff_mk, lin, map_add, PowerSeries.coeff_one]
  match α with
  | 0 => simp
  | 1 => simp
  | α + 2 =>
    rw [if_neg (by omega), if_neg (by omega), Ideal.Quotient.eq_zero_iff_mem.2 (hJ _ _ (by omega)),
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X, if_neg (by omega), mul_zero, add_zero]

/-- Merging the line with the block below it. -/
theorem map_series_lower (h : IsLine K i k₁ k₂) (hJ : ∀ b a, blockSize K b ≤ a → X (b, a) ∈ J)
    {ρ : MvPolynomial (Fin (r + 1) × ℕ) ℚ ⧸ I₁ →+* MvPolynomial (Fin (r + 2) × ℕ) ℚ ⧸ J}
    (hρ : ∀ v, ρ (Ideal.Quotient.mk I₁ (X v)) = Ideal.Quotient.mk J (forgetVar K i.castSucc v))
    (b : Fin (r + 1)) : (series I₁ b).map ρ = series J (i.succ.castSucc.succAbove b) *
      if b = i.castSucc then lin (Ideal.Quotient.mk J (X (i.succ.castSucc, 0))) else 1 := by
  rw [map_series_forget K hJ _ hρ]
  split_ifs with hb
  · rw [Fin.succ_castSucc, series_line h hJ, hb]
    congr 2
    refine Fin.ext ?_
    rw [val_succAbove]
    simp
  · rw [mul_one]
    congr 1
    refine Fin.ext ?_
    rw [Fin.ext_iff] at hb
    simp only [val_succAbove, Fin.val_succ, Fin.val_castSucc] at hb ⊢
    split_ifs <;> omega

/-- Merging the line with the block above it. -/
theorem map_series_upper (h : IsLine K i k₁ k₂) (hJ : ∀ b a, blockSize K b ≤ a → X (b, a) ∈ J)
    {ρ : MvPolynomial (Fin (r + 1) × ℕ) ℚ ⧸ I₂ →+* MvPolynomial (Fin (r + 2) × ℕ) ℚ ⧸ J}
    (hρ : ∀ v, ρ (Ideal.Quotient.mk I₂ (X v)) = Ideal.Quotient.mk J (forgetVar K i.succ v))
    (b : Fin (r + 1)) : (series I₂ b).map ρ = series J (i.succ.castSucc.succAbove b) *
      if b = i.succ then lin (Ideal.Quotient.mk J (X (i.succ.castSucc, 0))) else 1 := by
  rw [map_series_forget K hJ _ hρ]
  split_ifs with hb
  · rw [series_line h hJ, hb, mul_comm, Fin.succAbove_castSucc_self]
  · rw [mul_one]

variable {W : ∀ (R : Type) [CommRing R], PowerSeries R → Prop}

/-- The classes above the rank of a block vanish. -/
theorem IsFlagRing.mem (hH : IsFlagRing W (blockSize K) (series J)) (b : Fin (r + 2)) (a : ℕ)
    (h : blockSize K b ≤ a) : X (b, a) ∈ J := by
  have := hH.below b (a + 1) (by omega)
  rwa [series, PowerSeries.coeff_mk, if_neg (by omega), Ideal.Quotient.eq_zero_iff_mem] at this

/-- The line moves from the upper block to the lower one. -/
theorem IsLine.isStep_up (h : IsLine K i k₁ k₂)
    (hH : IsFlagRing W (blockSize K) (series J)) (hB : IsFlagRing W (blockSize k₂) (series I₂))
    {l : MvPolynomial (Fin (r + 1) × ℕ) ℚ ⧸ I₁ →+* MvPolynomial (Fin (r + 2) × ℕ) ℚ ⧸ J}
    (hl : ∀ v, l (Ideal.Quotient.mk I₁ (X v)) = Ideal.Quotient.mk J (forgetVar K i.castSucc v))
    {ρ : MvPolynomial (Fin (r + 1) × ℕ) ℚ ⧸ I₂ →+* MvPolynomial (Fin (r + 2) × ℕ) ℚ ⧸ J}
    (hρ : ∀ v, ρ (Ideal.Quotient.mk I₂ (X v)) = Ideal.Quotient.mk J (forgetVar K i.succ v)) :
    IsStep (series I₁) (blockSize k₂) (series I₂) i.succ i.castSucc l ρ
      (Ideal.Quotient.mk J (X (i.succ.castSucc, 0))) :=
  hH.isStep hB (fun hi => by simp [Fin.ext_iff] at hi) (series_line h hH.mem)
    (map_series_upper h hH.mem hρ) (map_series_lower h hH.mem hl) (by
      have := h.line
      rw [blockSize, Fin.succ_castSucc, this]
      omega) h.blockSize_upper

/-- The line moves from the lower block to the upper one. -/
theorem IsLine.isStep_down (h : IsLine K i k₁ k₂)
    (hH : IsFlagRing W (blockSize K) (series J)) (hB : IsFlagRing W (blockSize k₁) (series I₁))
    {l : MvPolynomial (Fin (r + 1) × ℕ) ℚ ⧸ I₂ →+* MvPolynomial (Fin (r + 2) × ℕ) ℚ ⧸ J}
    (hl : ∀ v, l (Ideal.Quotient.mk I₂ (X v)) = Ideal.Quotient.mk J (forgetVar K i.succ v))
    {ρ : MvPolynomial (Fin (r + 1) × ℕ) ℚ ⧸ I₁ →+* MvPolynomial (Fin (r + 2) × ℕ) ℚ ⧸ J}
    (hρ : ∀ v, ρ (Ideal.Quotient.mk I₁ (X v)) = Ideal.Quotient.mk J (forgetVar K i.castSucc v)) :
    IsStep (series I₂) (blockSize k₁) (series I₁) i.castSucc i.succ l ρ
      (Ideal.Quotient.mk J (X (i.succ.castSucc, 0))) :=
  hH.isStep hB (fun hi => by simp [Fin.ext_iff] at hi) (series_line h hH.mem)
    (map_series_lower h hH.mem hρ) (map_series_upper h hH.mem hl) (by
      have := h.line
      rw [blockSize, Fin.succ_castSucc, this]
      omega) h.blockSize_lower

end Step

end ComplementaryLemmas.NStepFlag
