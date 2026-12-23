import Canon.Lemmas.ComplementaryLemmas.NStepFlag.FlagRing

/-!
# The crossing maps between the bimodules of partial flag varieties
-/

noncomputable section

namespace ComplementaryLemmas.NStepFlag

open MvPolynomial _root_.NStepFlag
open scoped TensorProduct

variable {r : ℕ}

/-- The forgetful map on the Chern classes of the blocks. -/
theorem forget_mk_X (K : DimSeq (r + 1)) (c : Fin (r + 1)) (k : DimSeq r)
    (hk : IsValid K → ∀ j, k j = K (c.succ.castSucc.succAbove j)) (v : Fin (r + 1) × ℕ) :
    forget K c k hk (Ideal.Quotient.mk _ (X v)) = Ideal.Quotient.mk _ (forgetVar K c v) := by
  rw [forget, Ideal.Quotient.lift_mk]
  simp

/-- The block from which the line of a letter comes. -/
def source (s : ℤˣ × Fin r) : Fin (r + 1) := if s.1 = 1 then s.2.succ else s.2.castSucc

/-- The block to which the line of a letter goes. -/
def target (s : ℤˣ × Fin r) : Fin (r + 1) := if s.1 = 1 then s.2.castSucc else s.2.succ

/-- The entries of the sequence with one more step. -/
theorem entry_plusSeq (k : DimSeq r) (i : Fin r) (u : ℕ) (hu : u < r + 3) :
    entry (plusSeq k i) u =
      entry k (if u ≤ i + 1 then u else u - 1) + if u = i + 2 then 1 else 0 := by
  rw [entry, dif_pos hu, plusSeq, entry_val k]

/-- Leaving out the upper end of the line gives the sequence back. -/
theorem plusSeq_upper (k : DimSeq r) (i : Fin r) (j : Fin (r + 2)) :
    k j = plusSeq k i (i.succ.succ.castSucc.succAbove j) := by
  have := j.2
  rw [entry_val (plusSeq k i), entry_plusSeq _ _ _ (Fin.is_lt _), entry_val k]
  simp only [val_succAbove, Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> first | omega | simp

/-- Leaving out the lower end of the line gives the sequence after the step. -/
theorem plusSeq_lower (k : DimSeq r) (i : Fin r) (j : Fin (r + 2)) :
    Function.update k i.succ.castSucc (k i.succ.castSucc + 1) j =
      plusSeq k i (i.castSucc.succ.castSucc.succAbove j) := by
  have := j.2
  rw [entry_val (plusSeq k i), entry_plusSeq _ _ _ (Fin.is_lt _)]
  simp only [val_succAbove, Fin.val_succ, Fin.val_castSucc]
  by_cases h : j = i.succ.castSucc
  · subst h
    rw [Function.update_self, entry_val k]
    simp
  · rw [Function.update_of_ne h, entry_val k]
    simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h
    split_ifs <;> first | omega | simp

/-- A step upwards that is defined gives a flag with a line. -/
theorem isLine_plusSeq {k : DimSeq r} (hk : IsValid k) {i : Fin r}
    (h : k i.succ.castSucc < k i.succ.succ) : IsLine (plusSeq k i) i
      (Function.update k i.succ.castSucc (k i.succ.castSucc + 1)) k where
  valid := by
    have hv (j : ℕ) (hj : j < r + 1) : entry k j ≤ entry k (j + 1) := by
      have := hk.2 ⟨j, hj⟩
      rwa [entry_val k, entry_val k] at this
    rw [entry_val k, entry_val k] at h
    simp only [Fin.val_castSucc, Fin.val_succ] at h
    refine ⟨?_, fun j => ?_⟩
    · have := hk.1
      rw [entry_val k] at this
      rw [entry_val (plusSeq k i), entry_plusSeq _ _ _ (Fin.is_lt _)]
      simpa using this
    · have := j.2
      rw [entry_val (plusSeq k i), entry_plusSeq _ _ _ (Fin.is_lt _), entry_val (plusSeq k i),
        entry_plusSeq _ _ _ (Fin.is_lt _)]
      simp only [Fin.val_castSucc, Fin.val_succ]
      rcases lt_trichotomy (j : ℕ) (i + 1) with hj | hj | hj
      · rw [if_pos (show (j : ℕ) ≤ i + 1 by omega), if_pos (show (j : ℕ) + 1 ≤ i + 1 by omega),
          if_neg (show ¬(j : ℕ) = i + 2 by omega), if_neg (show ¬(j : ℕ) + 1 = i + 2 by omega)]
        exact hv j (by omega)
      · simp [hj]
      · rw [if_neg (show ¬(j : ℕ) ≤ i + 1 by omega), if_neg (show ¬(j : ℕ) + 1 ≤ i + 1 by omega),
          if_neg (show ¬(j : ℕ) + 1 = i + 2 by omega), Nat.add_sub_cancel, add_zero]
        have := hv (j - 1) (by omega)
        rw [Nat.sub_add_cancel (by omega)] at this
        split_ifs with h₂
        · rw [h₂]
          exact h
        · exact this
  line := by
    rw [entry_val (plusSeq k i), entry_plusSeq _ _ _ (Fin.is_lt _), entry_val (plusSeq k i),
      entry_plusSeq _ _ _ (Fin.is_lt _)]
    simp
  lower := plusSeq_lower k i
  upper := plusSeq_upper k i

/-- When a step upwards is defined, and its result. -/
theorem signedStep_up {k : DimSeq r} {i : Fin r} (h : (signedStep (1, i) (some k)).isSome) :
    k i.succ.castSucc < k i.succ.succ ∧ signedStep (1, i) (some k) =
      some (Function.update k i.succ.castSucc (k i.succ.castSucc + 1)) := by
  rw [signedStep, Option.bind_some, if_pos rfl] at h ⊢
  by_cases h' : k i.succ.castSucc < k i.succ.succ
  · exact ⟨h', if_pos h'⟩
  · rw [if_neg h'] at h
    exact absurd h Bool.false_ne_true

/-- When a step downwards is defined, and its result. -/
theorem signedStep_down {k : DimSeq r} {i : Fin r} (h : (signedStep (-1, i) (some k)).isSome) :
    k i.castSucc.castSucc < k i.succ.castSucc ∧ signedStep (-1, i) (some k) =
      some (Function.update k i.succ.castSucc (k i.succ.castSucc - 1)) := by
  rw [signedStep, Option.bind_some, if_neg (show (-1 : ℤˣ) ≠ 1 by decide)] at h ⊢
  by_cases h' : k i.castSucc.castSucc < k i.succ.castSucc
  · exact ⟨h', if_pos h'⟩
  · rw [if_neg h'] at h
    exact absurd h Bool.false_ne_true

/-- A step downwards that is defined gives a flag with a line. -/
theorem isLine_plusSeq_lower {k : DimSeq r} (hk : IsValid k) {i : Fin r}
    (h : k i.castSucc.castSucc < k i.succ.castSucc) :
    IsLine (plusSeq (Function.update k i.succ.castSucc (k i.succ.castSucc - 1)) i) i k
      (Function.update k i.succ.castSucc (k i.succ.castSucc - 1)) := by
  set k' := Function.update k i.succ.castSucc (k i.succ.castSucc - 1) with hk'
  have h₀ : k' i.succ.castSucc + 1 = k i.succ.castSucc := by
    rw [hk', Function.update_self]
    omega
  have hne (j : Fin (r + 2)) (hj : (j : ℕ) ≠ i + 1) : k' j = k j :=
    Function.update_of_ne (fun e => hj (by rw [e]; simp)) _ _
  have h₁ : Function.update k' i.succ.castSucc (k' i.succ.castSucc + 1) = k := by
    rw [h₀, hk', Function.update_idem, Function.update_eq_self]
  have h₂ := hk.2 i.succ
  have h₃ : k' i.succ.castSucc < k' i.succ.succ := by
    rw [hne i.succ.succ (by simp)]
    omega
  have h₄ : IsValid k' := by
    refine ⟨(hne 0 (by simp)).trans hk.1, fun j => ?_⟩
    have hj := hk.2 j
    rcases lt_trichotomy (j : ℕ) i with hlt | heq | hgt
    · rw [hne _ (by simp; omega), hne _ (by simp; omega)]
      exact hj
    · obtain rfl : j = i.castSucc := Fin.ext heq
      rw [hne _ (by simp), Fin.succ_castSucc]
      omega
    · by_cases hj' : (j : ℕ) = i + 1
      · obtain rfl : j = i.succ := Fin.ext (by simpa using hj')
        exact h₃.le
      · rw [hne _ (by simp; omega), hne _ (by simp; omega)]
        exact hj
  have := isLine_plusSeq h₄ h₃
  rwa [h₁] at this

/-- The flag in which the line is merged with the block below it is a flag. -/
theorem IsLine.valid_lower {K : DimSeq (r + 1)} {i : Fin r} {k₁ k₂ : DimSeq r}
    (h : IsLine K i k₁ k₂) : IsValid k₁ := by
  have hK : Monotone K := Fin.monotone_iff_le_succ.2 h.valid.2
  refine ⟨?_, fun j => ?_⟩
  · rw [h.lower, Fin.succAbove_ne_zero_zero (by simp [Fin.ext_iff])]
    exact h.valid.1
  · rw [h.lower, h.lower]
    exact hK ((Fin.strictMono_succAbove _).monotone Fin.castSucc_lt_succ.le)

/-- The flag in which the line is merged with the block above it is a flag. -/
theorem IsLine.valid_upper {K : DimSeq (r + 1)} {i : Fin r} {k₁ k₂ : DimSeq r}
    (h : IsLine K i k₁ k₂) : IsValid k₂ := by
  have hK : Monotone K := Fin.monotone_iff_le_succ.2 h.valid.2
  refine ⟨?_, fun j => ?_⟩
  · rw [h.upper, Fin.succAbove_ne_zero_zero (by simp [Fin.ext_iff])]
    exact h.valid.1
  · rw [h.upper, h.upper]
    exact hK ((Fin.strictMono_succAbove _).monotone Fin.castSucc_lt_succ.le)

/-- A step that is defined, as a flag with a line. -/
theorem exists_isLine {s : ℤˣ × Fin r} {k : DimSeq r} (hk : IsValid k)
    (h : (signedStep s (some k)).isSome) :
    ∃ K, s.1 = 1 ∧ IsLine K s.2 ((signedStep s (some k)).getD emptySeq) k ∨
      s.1 = -1 ∧ IsLine K s.2 k ((signedStep s (some k)).getD emptySeq) := by
  obtain ⟨ε, i⟩ := s
  rcases Int.units_eq_one_or ε with rfl | rfl
  · obtain ⟨h₁, h₂⟩ := signedStep_up h
    rw [h₂]
    exact ⟨_, Or.inl ⟨rfl, isLine_plusSeq hk h₁⟩⟩
  · obtain ⟨h₁, h₂⟩ := signedStep_down h
    rw [h₂]
    exact ⟨_, Or.inr ⟨rfl, isLine_plusSeq_lower hk h₁⟩⟩

/-- A step that is defined leads from a flag to a flag. -/
theorem isValid_signedStep {s : ℤˣ × Fin r} {k : DimSeq r} (hk : IsValid k)
    (h : (signedStep s (some k)).isSome) : IsValid ((signedStep s (some k)).getD emptySeq) := by
  obtain ⟨K, ⟨-, hK⟩ | ⟨-, hK⟩⟩ := exists_isLine hk h
  · exact hK.valid_lower
  · exact hK.valid_upper

/-- A step moves one dimension from its source to its target. -/
theorem blockSize_signedStep {s : ℤˣ × Fin r} {k : DimSeq r} (hk : IsValid k)
    (h : (signedStep s (some k)).isSome) (b : Fin (r + 1)) :
    blockSize ((signedStep s (some k)).getD emptySeq) b = if b = target s then blockSize k b + 1
      else if b = source s then blockSize k b - 1 else blockSize k b := by
  have hne : s.2.castSucc ≠ s.2.succ := fun hi => by simp [Fin.ext_iff] at hi
  have h₁ : (-1 : ℤˣ) ≠ 1 := by decide
  obtain ⟨K, ⟨hs, hK⟩ | ⟨hs, hK⟩⟩ := exists_isLine hk h
  · rw [target, source, hs, if_pos rfl, if_pos rfl, hK.blockSize_lower, hK.blockSize_upper]
    split_ifs <;> simp_all
  · rw [target, source, hs, if_neg h₁, if_neg h₁, hK.blockSize_lower, hK.blockSize_upper]
    split_ifs <;> simp_all

/-- The bimodule of a letter classifies the line that its step moves. -/
theorem isStep_twoStep {s : ℤˣ × Fin r} {k : DimSeq r} (hk : IsValid k)
    (h : (signedStep s (some k)).isSome) :
    IsStep (series (relations ((signedStep s (some k)).getD emptySeq))) (blockSize k)
      (series (relations k)) (source s) (target s) (twoStep s (some k)).2.1 (twoStep s (some k)).2.2
      (letterXi s (some k)) := by
  obtain ⟨ε, i⟩ := s
  rcases Int.units_eq_one_or ε with rfl | rfl
  · obtain ⟨h₁, h₂⟩ := signedStep_up h
    have hL : IsLine (plusSeq k i) i ((signedStep (1, i) (some k)).getD emptySeq) k := by
      rw [h₂]
      exact isLine_plusSeq hk h₁
    have hF := isFlagRing_cohomology _ hL.valid
    exact hL.isStep_up hF (isFlagRing_cohomology k hk)
      (forget_mk_X (plusSeq k i) i.castSucc _ fun _ => hL.lower)
      (forget_mk_X (plusSeq k i) i.succ _ fun _ => hL.upper)
  · obtain ⟨h₁, h₂⟩ := signedStep_down h
    have hL : IsLine (plusSeq ((signedStep (-1, i) (some k)).getD emptySeq) i) i k
        ((signedStep (-1, i) (some k)).getD emptySeq) := by
      rw [h₂]
      exact isLine_plusSeq_lower hk h₁
    have hF := isFlagRing_cohomology _ hL.valid
    exact hL.isStep_down hF (isFlagRing_cohomology k hk)
      (forget_mk_X (plusSeq ((signedStep (-1, i) (some k)).getD emptySeq) i) i.succ _
        fun _ => hL.upper)
      (forget_mk_X (plusSeq ((signedStep (-1, i) (some k)).getD emptySeq) i) i.castSucc _
        fun _ => hL.lower)

/-- The classes of the blocks in the polynomial ring. -/
def polySeries (b : Fin (r + 1)) : PowerSeries (MvPolynomial (Fin (r + 1) × ℕ) ℚ) :=
  PowerSeries.mk fun α => if α = 0 then 1 else X (b, α - 1)

/-- The classes of the blocks in a quotient are the images of the variables. -/
theorem map_polySeries (I : Ideal (MvPolynomial (Fin (r + 1) × ℕ) ℚ)) (b : Fin (r + 1)) :
    (polySeries b).map (Ideal.Quotient.mk I) = series I b := by
  ext α
  rw [PowerSeries.coeff_map, polySeries, series, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  split_ifs
  · exact map_one _
  · rfl

/-- Two homomorphisms from the polynomial ring that agree on the classes agree. -/
theorem ringHom_ext_polySeries {R : Type} [CommRing R]
    (φ ψ : MvPolynomial (Fin (r + 1) × ℕ) ℚ →+* R)
    (h : ∀ b, (polySeries b).map φ = (polySeries b).map ψ) : φ = ψ := by
  refine MvPolynomial.ringHom_ext (fun q => ?_) fun v => ?_
  · exact RingHom.congr_fun (RingHom.ext_rat (φ.comp C) (ψ.comp C)) q
  · have := congrArg (PowerSeries.coeff (v.2 + 1)) (h v.1)
    simpa [polySeries] using this

/-- The line of the first letter in the bimodule of a word of two letters. -/
def line₁ (k : DimSeq r) (s s' : ℤˣ × Fin r) : (iterated k [s, s']).1 :=
  strandDiagram k [s, s'] [(1, 1), (0, 1)]

/-- The line of the second letter in the bimodule of a word of two letters. -/
def line₂ (k : DimSeq r) (s s' : ℤˣ × Fin r) : (iterated k [s, s']).1 :=
  strandDiagram k [s, s'] [(0, 1), (1, 1)]

/-- A strand without bubbles is a power of the class of its line. -/
theorem letterDiagram_eq (s : ℤˣ × Fin r) (o : Option (DimSeq r)) (a : ℕ) :
    letterDiagram s o (a, 1) = letterXi s o ^ a := by
  rw [letterDiagram, map_one, map_one, mul_one]

/-- Products of powers of the two lines in a tensor product. -/
theorem tmul_pow_mul_tmul_pow {M A B : Type*} [CommRing M] [CommRing A] [CommRing B] [Algebra M A]
    [Algebra M B] (x : A) (y : B) (a b : ℕ) :
    ((x ^ 1) ⊗ₜ[M] (y ^ 0)) ^ a * ((x ^ 0) ⊗ₜ[M] (y ^ 1)) ^ b = (x ^ a) ⊗ₜ[M] (y ^ b) := by
  simp [Algebra.TensorProduct.tmul_pow]

/-- A diagram of two strands is a tensor of powers of the classes of the two lines. -/
theorem strandDiagram_eq_tmul (k : DimSeq r) (s s' : ℤˣ × Fin r) (a b : ℕ) :
    letI := (twoStep s (signedAction [s'] k)).2.2.toAlgebra
    letI := (iterated k [s']).2.1.toAlgebra
    strandDiagram k [s, s'] [(a, 1), (b, 1)] =
      ((letterXi s (signedAction [s'] k) ^ a) ⊗ₜ[RingOf (signedAction [s'] k)]
        (letterXi s' (some k) ^ b : (twoStep s' (some k)).1) :
        (twoStep s (signedAction [s'] k)).1 ⊗[RingOf (signedAction [s'] k)]
          (iterated k [s']).1) := by
  rw [← letterDiagram_eq, ← letterDiagram_eq]
  rfl

/-- A diagram of two strands is a monomial in the classes of the two lines. -/
theorem strandDiagram_eq (k : DimSeq r) (s s' : ℤˣ × Fin r) (a b : ℕ) :
    strandDiagram k [s, s'] [(a, 1), (b, 1)] = line₁ k s s' ^ a * line₂ k s s' ^ b := by
  let _ := (twoStep s (signedAction [s'] k)).2.2.toAlgebra
  let _ := (iterated k [s']).2.1.toAlgebra
  rw [line₁, line₂, strandDiagram_eq_tmul, strandDiagram_eq_tmul, strandDiagram_eq_tmul]
  exact (tmul_pow_mul_tmul_pow ..).symm

/-- The bimodule of a letter after another one classifies the line that its step moves. -/
theorem isStep_twoStep' {s : ℤˣ × Fin r} {o : Option (DimSeq r)} {k : DimSeq r} (ho : o = some k)
    (hk : IsValid k) (h : (signedStep s o).isSome) :
    IsStep (series (relations ((signedStep s o).getD emptySeq))) (blockSize (o.getD emptySeq))
      (series (relations (o.getD emptySeq))) (source s) (target s) (twoStep s o).2.1
      (twoStep s o).2.2 (letterXi s o) := by
  subst ho
  exact isStep_twoStep hk h

/-- If a word of two letters can be applied, so can its second letter. -/
theorem isSome_signedStep {s s' : ℤˣ × Fin r} {k : DimSeq r}
    (h : (signedAction [s, s'] k).isSome) : (signedStep s' (some k)).isSome := by
  change (signedStep s (signedStep s' (some k))).isSome at h
  by_contra hn
  rw [Option.not_isSome_iff_eq_none.1 hn] at h
  exact Bool.false_ne_true h

/-- The bimodule of two successive steps. -/
theorem isComposite_iterated {k : DimSeq r} (hk : IsValid k) {s s' : ℤˣ × Fin r}
    (h : (signedAction [s, s'] k).isSome) :
    IsComposite polySeries (blockSize k) (series (relations k)) (source s) (target s) (source s')
      (target s') ((iterated k [s, s']).2.1.comp (Ideal.Quotient.mk _)) (iterated k [s, s']).2.2
      (line₁ k s s') (line₂ k s s') := by
  have h' := isSome_signedStep h
  obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.1 h'
  let _ := (twoStep s (signedAction [s'] k)).2.2.toAlgebra
  let _ := (iterated k [s']).2.1.toAlgebra
  have h₁ := isStep_twoStep' hk' (by simpa [hk'] using isValid_signedStep hk h') h
  have h₂ := isStep_twoStep hk h'
  have := IsStep.isComposite (M := RingOf (signedAction [s'] k))
    (S₁ := (twoStep s (signedAction [s'] k)).1) (S₂ := (iterated k [s']).1)
    (r₂ := (iterated k [s']).2.2) h₁ h₂ (map_polySeries _)
    (blockSize_signedStep hk h')
  have hz (a : ℕ) : (show (iterated k [s']).1 from letterDiagram s' (some k) (a, 1)) =
      (show (iterated k [s']).1 from letterXi s' (some k)) ^ a := letterDiagram_eq ..
  have e₁ : line₁ k s s' = (letterXi s (signedAction [s'] k) ⊗ₜ[RingOf (signedAction [s'] k)]
      (1 : (iterated k [s']).1) :
        (twoStep s (signedAction [s'] k)).1 ⊗[RingOf (signedAction [s'] k)]
          (iterated k [s']).1) := by
    change letterDiagram s (signedAction [s'] k) (1, 1) ⊗ₜ[RingOf (signedAction [s'] k)]
      (show (iterated k [s']).1 from letterDiagram s' (some k) (0, 1)) = _
    rw [letterDiagram_eq, hz, pow_one, pow_zero]
  have e₂ : line₂ k s s' = ((1 : (twoStep s (signedAction [s'] k)).1) ⊗ₜ[RingOf
      (signedAction [s'] k)] (show (iterated k [s']).1 from letterXi s' (some k)) :
        (twoStep s (signedAction [s'] k)).1 ⊗[RingOf (signedAction [s'] k)]
          (iterated k [s']).1) := by
    change letterDiagram s (signedAction [s'] k) (0, 1) ⊗ₜ[RingOf (signedAction [s'] k)]
      (show (iterated k [s']).1 from letterDiagram s' (some k) (1, 1)) = _
    rw [letterDiagram_eq, hz, pow_one, pow_zero]
  rw [e₁, e₂]
  exact this

/-- The ring of a sequence that is not a flag is zero. -/
theorem subsingleton_cohomology {k : DimSeq r} (hk : ¬IsValid k) : Subsingleton (Cohomology k) :=
  Ideal.Quotient.subsingleton_iff.2 (if_neg hk)

/-- The bimodule of a word that leads out of the flags is zero. -/
theorem subsingleton_iterated {k : DimSeq r} {w : QuantumGroup.SignedSequence (Fin r)}
    (h : ¬IsValid k ∨ ¬(signedAction w k).isSome) : Subsingleton (iterated k w).1 := by
  rcases h with h | h
  · have := subsingleton_cohomology h
    exact (iterated k w).2.2.codomain_trivial
  · rw [Option.not_isSome_iff_eq_none] at h
    have : Subsingleton (RingOf (signedAction w k)) := by
      rw [h]
      exact subsingleton_cohomology fun h' => one_ne_zero h'.1
    exact (iterated k w).2.1.codomain_trivial

/-- A map of bimodules of words of two letters with the values `v a b` on the monomials in the
lines. -/
def HasCrossing (k : DimSeq r) (s s' : ℤˣ × Fin r) (v : ℕ → ℕ → (iterated k [s', s]).1) : Prop :=
  ∃ f : (iterated k [s, s']).1 →+ (iterated k [s', s]).1,
    (∀ (p : MvPolynomial (Fin (r + 1) × ℕ) ℚ) x,
      f ((iterated k [s, s']).2.1 (Ideal.Quotient.mk _ p) * x) =
        (iterated k [s', s]).2.1 (Ideal.Quotient.mk _ p) * f x) ∧
    (∀ b x, f ((iterated k [s, s']).2.2 b * x) = (iterated k [s', s]).2.2 b * f x) ∧
    ((signedAction [s, s'] k).isSome → ∀ a b,
      f (strandDiagram k [s, s'] [(a, 1), (b, 1)]) = v a b)

/-- It is enough to find the crossing where both bimodules are defined. -/
theorem hasCrossing_of {k : DimSeq r} {s s' : ℤˣ × Fin r} {v : ℕ → ℕ → (iterated k [s', s]).1}
    (h : IsValid k → (signedAction [s, s'] k).isSome → (signedAction [s', s] k).isSome →
      HasCrossing k s s' v) : HasCrossing k s s' v := by
  by_cases h₁ : (signedAction [s, s'] k).isSome
  · by_cases h₂ : IsValid k ∧ (signedAction [s', s] k).isSome
    · exact h h₂.1 h₁ h₂.2
    · have := subsingleton_iterated (not_and_or.1 h₂)
      exact ⟨0, fun _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _,
        fun _ _ _ => Subsingleton.elim _ _⟩
  · exact ⟨0, fun _ _ => (mul_zero _).symm, fun _ _ => (mul_zero _).symm, fun h => absurd h h₁⟩

/-- Two lines whose blocks do not disturb each other, or the first of which comes from the block to
which the second one goes, change places. -/
theorem hasCrossing_swap (k : DimSeq r) {s s' : ℤˣ × Fin r} (h₁ : source s' ≠ target s)
    (h₂ : source s' ≠ source s) :
    HasCrossing k s s' fun a b => strandDiagram k [s', s] [(b, 1), (a, 1)] := by
  refine hasCrossing_of fun hk hS hT => ?_
  obtain ⟨ψ, hr, hl, hx₁, hx₂⟩ := (isComposite_iterated hk hS).exists_ringHom
    ringHom_ext_polySeries (isComposite_iterated hk hT) h₁ h₂
  refine ⟨ψ.toAddMonoidHom, fun p x => ?_, fun b x => ?_, fun _ a b => ?_⟩
  · exact (map_mul ψ _ _).trans (congrArg (· * ψ x) (RingHom.congr_fun hl p))
  · exact (map_mul ψ _ _).trans (congrArg (· * ψ x) (RingHom.congr_fun hr b))
  · change ψ _ = strandDiagram k [s', s] [(b, 1), (a, 1)]
    rw [strandDiagram_eq, strandDiagram_eq, map_mul, map_pow, map_pow, hx₁, hx₂, mul_comm]

/-- Two lines, the second of which comes from the block to which the first one goes. -/
theorem hasCrossing_mul (k : DimSeq r) {s s' : ℤˣ × Fin r} (h₁ : source s' = target s)
    (h₂ : source s ≠ source s') (h₃ : source s ≠ target s') :
    HasCrossing k s s' fun a b => strandDiagram k [s', s] [(b, 1), (a + 1, 1)] -
      strandDiagram k [s', s] [(b + 1, 1), (a, 1)] := by
  refine hasCrossing_of fun hk hS hT => ?_
  obtain ⟨g, hl, hr, hg⟩ := (isComposite_iterated hk hS).exists_mul ringHom_ext_polySeries
    (isComposite_iterated hk hT) h₁ h₂ h₃ ((isFlagRing_cohomology k hk).below _)
  refine ⟨g, hl, hr, fun _ a b => ?_⟩
  beta_reduce
  rw [strandDiagram_eq, hg, strandDiagram_eq, strandDiagram_eq]
  ring

/-- A step goes to a different block. -/
theorem source_ne_target (s : ℤˣ × Fin r) : source s ≠ target s := by
  unfold source target
  split_ifs <;> simp [Fin.ext_iff]

/-- Two equal letters: the divided difference. -/
theorem hasCrossing_self (k : DimSeq r) (s : ℤˣ × Fin r) :
    HasCrossing k s s fun a b =>
      ∑ f ∈ Finset.range a, strandDiagram k [s, s] [(a + b - 1 - f, 1), (f, 1)] -
        ∑ g ∈ Finset.range b, strandDiagram k [s, s] [(a + b - 1 - g, 1), (g, 1)] := by
  refine hasCrossing_of fun hk hS _ => ?_
  obtain ⟨g, hl, hr, hg⟩ := (isComposite_iterated hk hS).exists_dividedDifference
    ringHom_ext_polySeries (source_ne_target s)
  refine ⟨g, hl, hr, fun _ a b => ?_⟩
  rw [strandDiagram_eq, hg, divDiff]
  simp only [strandDiagram_eq]

/-- The negative of a crossing. -/
theorem HasCrossing.neg {k : DimSeq r} {s s' : ℤˣ × Fin r} {v : ℕ → ℕ → (iterated k [s', s]).1}
    (h : HasCrossing k s s' v) : HasCrossing k s s' fun a b => -v a b := by
  obtain ⟨f, hl, hr, hf⟩ := h
  refine ⟨-f, fun p x => ?_, fun b x => ?_, fun hs a b => ?_⟩
  · rw [AddMonoidHom.neg_apply, AddMonoidHom.neg_apply, hl, mul_neg]
  · rw [AddMonoidHom.neg_apply, AddMonoidHom.neg_apply, hr, mul_neg]
  · rw [AddMonoidHom.neg_apply, hf hs]

/-- **The upward crossing exists**: for every dimension sequence and every two colours there is a
map of bimodules with the values (6.8) of Khovanov and Lauda, for the orientation `1 → 2 → ⋯` of the
Dynkin diagram. -/
theorem hasCrossing_up (k : DimSeq r) (i j : Fin r) :
    HasCrossing k (1, i) (1, j) fun a b =>
      if i = j then
        ∑ f ∈ Finset.range a, strandDiagram k [(1, j), (1, i)] [(a + b - 1 - f, 1), (f, 1)] -
          ∑ g ∈ Finset.range b, strandDiagram k [(1, j), (1, i)] [(a + b - 1 - g, 1), (g, 1)]
      else if (j : ℕ) + 1 = i then
        strandDiagram k [(1, j), (1, i)] [(b, 1), (a + 1, 1)] -
          strandDiagram k [(1, j), (1, i)] [(b + 1, 1), (a, 1)]
      else strandDiagram k [(1, j), (1, i)] [(b, 1), (a, 1)] := by
  by_cases hij : i = j
  · subst hij
    simp only [if_pos]
    exact hasCrossing_self k _
  · simp only [if_neg hij]
    rw [Fin.ext_iff] at hij
    split_ifs with h
    · exact hasCrossing_mul k (by simpa [source, target, Fin.ext_iff] using h)
        (by simpa [source, Fin.ext_iff] using hij)
        (by simp [source, target, Fin.ext_iff]; omega)
    · exact hasCrossing_swap k (by simpa [source, target, Fin.ext_iff] using h)
        (by simpa [source, Fin.ext_iff, eq_comm] using hij)

/-- **The downward crossing exists**: for every dimension sequence and every two colours there is a
map of bimodules with the values (6.9) of Khovanov and Lauda, for the orientation `1 → 2 → ⋯` of the
Dynkin diagram. -/
theorem hasCrossing_down (k : DimSeq r) (i j : Fin r) :
    HasCrossing k (-1, i) (-1, j) fun a b =>
      if i = j then
        ∑ f ∈ Finset.range b, strandDiagram k [(-1, j), (-1, i)] [(a + b - 1 - f, 1), (f, 1)] -
          ∑ g ∈ Finset.range a, strandDiagram k [(-1, j), (-1, i)] [(a + b - 1 - g, 1), (g, 1)]
      else if (i : ℕ) + 1 = j then
        strandDiagram k [(-1, j), (-1, i)] [(b + 1, 1), (a, 1)] -
          strandDiagram k [(-1, j), (-1, i)] [(b, 1), (a + 1, 1)]
      else strandDiagram k [(-1, j), (-1, i)] [(b, 1), (a, 1)] := by
  have h₁ : (-1 : ℤˣ) ≠ 1 := by decide
  by_cases hij : i = j
  · subst hij
    simp only [if_pos]
    simpa only [neg_sub] using (hasCrossing_self k (-1, i)).neg
  · simp only [if_neg hij]
    rw [Fin.ext_iff] at hij
    split_ifs with h
    · simpa only [neg_sub] using (hasCrossing_mul k (s := (-1, i)) (s' := (-1, j))
        (by simpa [source, target, h₁, Fin.ext_iff, eq_comm] using h)
        (by simpa [source, h₁, Fin.ext_iff] using hij)
        (by simp [source, target, h₁, Fin.ext_iff]; omega)).neg
    · exact hasCrossing_swap k (by simpa [source, target, h₁, Fin.ext_iff, eq_comm] using h)
        (by simpa [source, h₁, Fin.ext_iff, eq_comm] using hij)

end ComplementaryLemmas.NStepFlag
