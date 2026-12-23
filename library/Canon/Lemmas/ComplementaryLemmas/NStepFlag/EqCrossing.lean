import Canon.Lemmas.ComplementaryLemmas.NStepFlag.Crossing
import Canon.RepresentationTheory.Categorification.QuantumSLn.EquivariantFlag

/-!
# The crossing maps between the equivariant bimodules of partial flag varieties
-/

noncomputable section

namespace ComplementaryLemmas.NStepFlag

open MvPolynomial _root_.NStepFlag
open scoped TensorProduct

variable {r : ℕ}

/-- The equivariant cohomology ring of a partial flag variety classifies flags of bundles. -/
theorem isFlagRing_eqCohomology {m : ℕ} (K : DimSeq m) (hK : IsValid K) :
    IsFlagRing (fun _ _ _ => True) (blockSize K) (series (eqRelations K)) := by
  have hI : eqRelations K = Ideal.span {p | ∃ j a, blockSize K j ≤ a ∧ p = X (j, a)} := if_pos hK
  refine isFlagRing_series K (fun b a h => ?_) (fun _ => trivial) fun φ d _ hu _ p hp => ?_
  · rw [hI]
    exact Ideal.subset_span ⟨b, a, h, rfl⟩
  · refine (show eqRelations K ≤ RingHom.ker φ from ?_) hp
    rw [hI, Ideal.span_le]
    rintro _ ⟨b, a, h, rfl⟩
    exact hu b a h

/-- The equivariant forgetful map on the Chern classes of the blocks. -/
theorem eqForget_mk_X (K : DimSeq (r + 1)) (c : Fin (r + 1)) (k : DimSeq r)
    (hk : IsValid K → ∀ j, k j = K (c.succ.castSucc.succAbove j)) (v : Fin (r + 1) × ℕ) :
    eqForget K c k hk (Ideal.Quotient.mk _ (X v)) = Ideal.Quotient.mk _ (forgetVar K c v) := by
  rw [eqForget, Ideal.Quotient.lift_mk]
  simp

/-- The equivariant bimodule of a letter classifies the line that its step moves. -/
theorem isStep_eqTwoStep {s : ℤˣ × Fin r} {o : Option (DimSeq r)} {k : DimSeq r} (ho : o = some k)
    (hk : IsValid k) (h : (signedStep s o).isSome) :
    IsStep (series (eqRelations ((signedStep s o).getD emptySeq))) (blockSize (o.getD emptySeq))
      (series (eqRelations (o.getD emptySeq))) (source s) (target s) (eqTwoStep s o).2.1
      (eqTwoStep s o).2.2 (eqLetterXi s o) := by
  subst ho
  obtain ⟨ε, i⟩ := s
  rcases Int.units_eq_one_or ε with rfl | rfl
  · obtain ⟨h₁, h₂⟩ := signedStep_up h
    have hL : IsLine (plusSeq k i) i ((signedStep (1, i) (some k)).getD emptySeq) k := by
      rw [h₂]
      exact isLine_plusSeq hk h₁
    exact hL.isStep_up (isFlagRing_eqCohomology _ hL.valid) (isFlagRing_eqCohomology k hk)
      (eqForget_mk_X (plusSeq k i) i.castSucc _ fun _ => hL.lower)
      (eqForget_mk_X (plusSeq k i) i.succ _ fun _ => hL.upper)
  · obtain ⟨h₁, h₂⟩ := signedStep_down h
    have hL : IsLine (plusSeq ((signedStep (-1, i) (some k)).getD emptySeq) i) i k
        ((signedStep (-1, i) (some k)).getD emptySeq) := by
      rw [h₂]
      exact isLine_plusSeq_lower hk h₁
    exact hL.isStep_down (isFlagRing_eqCohomology _ hL.valid) (isFlagRing_eqCohomology k hk)
      (eqForget_mk_X (plusSeq ((signedStep (-1, i) (some k)).getD emptySeq) i) i.succ _
        fun _ => hL.upper)
      (eqForget_mk_X (plusSeq ((signedStep (-1, i) (some k)).getD emptySeq) i) i.castSucc _
        fun _ => hL.lower)

/-- The line of the first letter in the equivariant bimodule of a word of two letters. -/
def eqLine₁ (k : DimSeq r) (s s' : ℤˣ × Fin r) : (eqIterated k [s, s']).1 :=
  eqStrandDiagram k [s, s'] [(1, 1), (0, 1)]

/-- The line of the second letter in the equivariant bimodule of a word of two letters. -/
def eqLine₂ (k : DimSeq r) (s s' : ℤˣ × Fin r) : (eqIterated k [s, s']).1 :=
  eqStrandDiagram k [s, s'] [(0, 1), (1, 1)]

/-- An equivariant strand without bubbles is a power of the class of its line. -/
theorem eqLetterDiagram_eq (s : ℤˣ × Fin r) (o : Option (DimSeq r)) (a : ℕ) :
    eqLetterDiagram s o (a, 1) = eqLetterXi s o ^ a := by
  rw [eqLetterDiagram, map_one, map_one, mul_one]

/-- An equivariant diagram of two strands is a tensor of powers of the classes of the two lines. -/
theorem eqStrandDiagram_eq_tmul (k : DimSeq r) (s s' : ℤˣ × Fin r) (a b : ℕ) :
    letI := (eqTwoStep s (signedAction [s'] k)).2.2.toAlgebra
    letI := (eqIterated k [s']).2.1.toAlgebra
    eqStrandDiagram k [s, s'] [(a, 1), (b, 1)] =
      ((eqLetterXi s (signedAction [s'] k) ^ a) ⊗ₜ[EqRingOf (signedAction [s'] k)]
        (eqLetterXi s' (some k) ^ b : (eqTwoStep s' (some k)).1) :
        (eqTwoStep s (signedAction [s'] k)).1 ⊗[EqRingOf (signedAction [s'] k)]
          (eqIterated k [s']).1) := by
  rw [← eqLetterDiagram_eq, ← eqLetterDiagram_eq]
  rfl

/-- An equivariant diagram of two strands is a monomial in the classes of the two lines. -/
theorem eqStrandDiagram_eq (k : DimSeq r) (s s' : ℤˣ × Fin r) (a b : ℕ) :
    eqStrandDiagram k [s, s'] [(a, 1), (b, 1)] = eqLine₁ k s s' ^ a * eqLine₂ k s s' ^ b := by
  let _ := (eqTwoStep s (signedAction [s'] k)).2.2.toAlgebra
  let _ := (eqIterated k [s']).2.1.toAlgebra
  rw [eqLine₁, eqLine₂, eqStrandDiagram_eq_tmul, eqStrandDiagram_eq_tmul, eqStrandDiagram_eq_tmul]
  exact (tmul_pow_mul_tmul_pow ..).symm

/-- The equivariant bimodule of two successive steps. -/
theorem isComposite_eqIterated {k : DimSeq r} (hk : IsValid k) {s s' : ℤˣ × Fin r}
    (h : (signedAction [s, s'] k).isSome) :
    IsComposite polySeries (blockSize k) (series (eqRelations k)) (source s) (target s) (source s')
      (target s') ((eqIterated k [s, s']).2.1.comp (Ideal.Quotient.mk _))
      (eqIterated k [s, s']).2.2 (eqLine₁ k s s') (eqLine₂ k s s') := by
  have h' := isSome_signedStep h
  obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.1 h'
  let _ := (eqTwoStep s (signedAction [s'] k)).2.2.toAlgebra
  let _ := (eqIterated k [s']).2.1.toAlgebra
  have h₁ := isStep_eqTwoStep hk' (by simpa [hk'] using isValid_signedStep hk h') h
  have h₂ := isStep_eqTwoStep rfl hk h'
  have := IsStep.isComposite (M := EqRingOf (signedAction [s'] k))
    (S₁ := (eqTwoStep s (signedAction [s'] k)).1) (S₂ := (eqIterated k [s']).1)
    (r₂ := (eqIterated k [s']).2.2) h₁ h₂ (map_polySeries _)
    (blockSize_signedStep hk h')
  have hz (a : ℕ) : (show (eqIterated k [s']).1 from eqLetterDiagram s' (some k) (a, 1)) =
      (show (eqIterated k [s']).1 from eqLetterXi s' (some k)) ^ a := eqLetterDiagram_eq ..
  have e₁ : eqLine₁ k s s' = (eqLetterXi s (signedAction [s'] k) ⊗ₜ[EqRingOf
      (signedAction [s'] k)] (1 : (eqIterated k [s']).1) :
        (eqTwoStep s (signedAction [s'] k)).1 ⊗[EqRingOf (signedAction [s'] k)]
          (eqIterated k [s']).1) := by
    change eqLetterDiagram s (signedAction [s'] k) (1, 1) ⊗ₜ[EqRingOf (signedAction [s'] k)]
      (show (eqIterated k [s']).1 from eqLetterDiagram s' (some k) (0, 1)) = _
    rw [eqLetterDiagram_eq, hz, pow_one, pow_zero]
  have e₂ : eqLine₂ k s s' = ((1 : (eqTwoStep s (signedAction [s'] k)).1) ⊗ₜ[EqRingOf
      (signedAction [s'] k)] (show (eqIterated k [s']).1 from eqLetterXi s' (some k)) :
        (eqTwoStep s (signedAction [s'] k)).1 ⊗[EqRingOf (signedAction [s'] k)]
          (eqIterated k [s']).1) := by
    change eqLetterDiagram s (signedAction [s'] k) (0, 1) ⊗ₜ[EqRingOf (signedAction [s'] k)]
      (show (eqIterated k [s']).1 from eqLetterDiagram s' (some k) (1, 1)) = _
    rw [eqLetterDiagram_eq, hz, pow_one, pow_zero]
  rw [e₁, e₂]
  exact this

/-- The equivariant ring of a sequence that is not a flag is zero. -/
theorem subsingleton_eqCohomology {k : DimSeq r} (hk : ¬IsValid k) :
    Subsingleton (EqCohomology k) :=
  Ideal.Quotient.subsingleton_iff.2 (if_neg hk)

/-- The equivariant bimodule of a word that leads out of the flags is zero. -/
theorem subsingleton_eqIterated {k : DimSeq r} {w : QuantumGroup.SignedSequence (Fin r)}
    (h : ¬IsValid k ∨ ¬(signedAction w k).isSome) : Subsingleton (eqIterated k w).1 := by
  rcases h with h | h
  · have := subsingleton_eqCohomology h
    exact (eqIterated k w).2.2.codomain_trivial
  · rw [Option.not_isSome_iff_eq_none] at h
    have : Subsingleton (EqRingOf (signedAction w k)) := by
      rw [h]
      exact subsingleton_eqCohomology fun h' => one_ne_zero h'.1
    exact (eqIterated k w).2.1.codomain_trivial

/-- A map of equivariant bimodules of words of two letters with the values `v a b` on the monomials
in the lines. -/
def HasEqCrossing (k : DimSeq r) (s s' : ℤˣ × Fin r) (v : ℕ → ℕ → (eqIterated k [s', s]).1) :
    Prop :=
  ∃ f : (eqIterated k [s, s']).1 →+ (eqIterated k [s', s]).1, IsEqBimodHom k f ∧
    ((signedAction [s, s'] k).isSome → ∀ a b,
      f (eqStrandDiagram k [s, s'] [(a, 1), (b, 1)]) = v a b)

/-- It is enough to find the equivariant crossing where both bimodules are defined. -/
theorem hasEqCrossing_of {k : DimSeq r} {s s' : ℤˣ × Fin r}
    {v : ℕ → ℕ → (eqIterated k [s', s]).1}
    (h : IsValid k → (signedAction [s, s'] k).isSome → (signedAction [s', s] k).isSome →
      HasEqCrossing k s s' v) : HasEqCrossing k s s' v := by
  by_cases h₁ : (signedAction [s, s'] k).isSome
  · by_cases h₂ : IsValid k ∧ (signedAction [s', s] k).isSome
    · exact h h₂.1 h₁ h₂.2
    · have := subsingleton_eqIterated (not_and_or.1 h₂)
      exact ⟨0, ⟨fun _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩,
        fun _ _ _ => Subsingleton.elim _ _⟩
  · exact ⟨0, ⟨fun _ _ => (mul_zero _).symm, fun _ _ => (mul_zero _).symm⟩, fun h => absurd h h₁⟩

/-- Two lines whose blocks do not disturb each other, or the first of which comes from the block to
which the second one goes, change places in the equivariant bimodules. -/
theorem hasEqCrossing_swap (k : DimSeq r) {s s' : ℤˣ × Fin r} (h₁ : source s' ≠ target s)
    (h₂ : source s' ≠ source s) :
    HasEqCrossing k s s' fun a b => eqStrandDiagram k [s', s] [(b, 1), (a, 1)] := by
  refine hasEqCrossing_of fun hk hS hT => ?_
  obtain ⟨ψ, hr, hl, hx₁, hx₂⟩ := (isComposite_eqIterated hk hS).exists_ringHom
    ringHom_ext_polySeries (isComposite_eqIterated hk hT) h₁ h₂
  refine ⟨ψ.toAddMonoidHom, ⟨fun p x => ?_, fun b x => ?_⟩, fun _ a b => ?_⟩
  · exact (map_mul ψ _ _).trans (congrArg (· * ψ x) (RingHom.congr_fun hl p))
  · exact (map_mul ψ _ _).trans (congrArg (· * ψ x) (RingHom.congr_fun hr b))
  · change ψ _ = eqStrandDiagram k [s', s] [(b, 1), (a, 1)]
    rw [eqStrandDiagram_eq, eqStrandDiagram_eq, map_mul, map_pow, map_pow, hx₁, hx₂, mul_comm]

/-- Two lines in the equivariant bimodules, the second of which comes from the block to which the
first one goes. -/
theorem hasEqCrossing_mul (k : DimSeq r) {s s' : ℤˣ × Fin r} (h₁ : source s' = target s)
    (h₂ : source s ≠ source s') (h₃ : source s ≠ target s') :
    HasEqCrossing k s s' fun a b => eqStrandDiagram k [s', s] [(b, 1), (a + 1, 1)] -
      eqStrandDiagram k [s', s] [(b + 1, 1), (a, 1)] := by
  refine hasEqCrossing_of fun hk hS hT => ?_
  obtain ⟨g, hl, hr, hg⟩ := (isComposite_eqIterated hk hS).exists_mul ringHom_ext_polySeries
    (isComposite_eqIterated hk hT) h₁ h₂ h₃ ((isFlagRing_eqCohomology k hk).below _)
  refine ⟨g, ⟨hl, hr⟩, fun _ a b => ?_⟩
  beta_reduce
  rw [eqStrandDiagram_eq, hg, eqStrandDiagram_eq, eqStrandDiagram_eq]
  ring

/-- Two equal letters: the divided difference on the equivariant bimodule. -/
theorem hasEqCrossing_self (k : DimSeq r) (s : ℤˣ × Fin r) :
    HasEqCrossing k s s fun a b =>
      ∑ f ∈ Finset.range a, eqStrandDiagram k [s, s] [(a + b - 1 - f, 1), (f, 1)] -
        ∑ g ∈ Finset.range b, eqStrandDiagram k [s, s] [(a + b - 1 - g, 1), (g, 1)] := by
  refine hasEqCrossing_of fun hk hS _ => ?_
  obtain ⟨g, hl, hr, hg⟩ := (isComposite_eqIterated hk hS).exists_dividedDifference
    ringHom_ext_polySeries (source_ne_target s)
  refine ⟨g, ⟨hl, hr⟩, fun _ a b => ?_⟩
  rw [eqStrandDiagram_eq, hg, divDiff]
  simp only [eqStrandDiagram_eq]

/-- The negative of an equivariant crossing. -/
theorem HasEqCrossing.neg {k : DimSeq r} {s s' : ℤˣ × Fin r}
    {v : ℕ → ℕ → (eqIterated k [s', s]).1} (h : HasEqCrossing k s s' v) :
    HasEqCrossing k s s' fun a b => -v a b := by
  obtain ⟨f, ⟨hl, hr⟩, hf⟩ := h
  refine ⟨-f, ⟨fun p x => ?_, fun b x => ?_⟩, fun hs a b => ?_⟩
  · rw [AddMonoidHom.neg_apply, AddMonoidHom.neg_apply, hl, mul_neg]
  · rw [AddMonoidHom.neg_apply, AddMonoidHom.neg_apply, hr, mul_neg]
  · rw [AddMonoidHom.neg_apply, hf hs]

/-- **The equivariant upward crossing exists**: for every dimension sequence and every two colours
there is a map of equivariant bimodules with the values (6.8) of Khovanov and Lauda, for the
orientation `1 → 2 → ⋯` of the Dynkin diagram. -/
theorem hasEqCrossing_up (k : DimSeq r) (i j : Fin r) :
    HasEqCrossing k (1, i) (1, j) fun a b =>
      if i = j then
        ∑ f ∈ Finset.range a, eqStrandDiagram k [(1, j), (1, i)] [(a + b - 1 - f, 1), (f, 1)] -
          ∑ g ∈ Finset.range b, eqStrandDiagram k [(1, j), (1, i)] [(a + b - 1 - g, 1), (g, 1)]
      else if (j : ℕ) + 1 = i then
        eqStrandDiagram k [(1, j), (1, i)] [(b, 1), (a + 1, 1)] -
          eqStrandDiagram k [(1, j), (1, i)] [(b + 1, 1), (a, 1)]
      else eqStrandDiagram k [(1, j), (1, i)] [(b, 1), (a, 1)] := by
  by_cases hij : i = j
  · subst hij
    simp only [if_pos]
    exact hasEqCrossing_self k _
  · simp only [if_neg hij]
    rw [Fin.ext_iff] at hij
    split_ifs with h
    · exact hasEqCrossing_mul k (by simpa [source, target, Fin.ext_iff] using h)
        (by simpa [source, Fin.ext_iff] using hij)
        (by simp [source, target, Fin.ext_iff]; omega)
    · exact hasEqCrossing_swap k (by simpa [source, target, Fin.ext_iff] using h)
        (by simpa [source, Fin.ext_iff, eq_comm] using hij)

/-- **The equivariant downward crossing exists**: for every dimension sequence and every two colours
there is a map of equivariant bimodules with the values (6.9) of Khovanov and Lauda, for the
orientation `1 → 2 → ⋯` of the Dynkin diagram. -/
theorem hasEqCrossing_down (k : DimSeq r) (i j : Fin r) :
    HasEqCrossing k (-1, i) (-1, j) fun a b =>
      if i = j then
        ∑ f ∈ Finset.range b, eqStrandDiagram k [(-1, j), (-1, i)] [(a + b - 1 - f, 1), (f, 1)] -
          ∑ g ∈ Finset.range a, eqStrandDiagram k [(-1, j), (-1, i)] [(a + b - 1 - g, 1), (g, 1)]
      else if (i : ℕ) + 1 = j then
        eqStrandDiagram k [(-1, j), (-1, i)] [(b + 1, 1), (a, 1)] -
          eqStrandDiagram k [(-1, j), (-1, i)] [(b, 1), (a + 1, 1)]
      else eqStrandDiagram k [(-1, j), (-1, i)] [(b, 1), (a, 1)] := by
  have h₁ : (-1 : ℤˣ) ≠ 1 := by decide
  by_cases hij : i = j
  · subst hij
    simp only [if_pos]
    simpa only [neg_sub] using (hasEqCrossing_self k (-1, i)).neg
  · simp only [if_neg hij]
    rw [Fin.ext_iff] at hij
    split_ifs with h
    · simpa only [neg_sub] using (hasEqCrossing_mul k (s := (-1, i)) (s' := (-1, j))
        (by simpa [source, target, h₁, Fin.ext_iff, eq_comm] using h)
        (by simpa [source, h₁, Fin.ext_iff] using hij)
        (by simp [source, target, h₁, Fin.ext_iff]; omega)).neg
    · exact hasEqCrossing_swap k (by simpa [source, target, h₁, Fin.ext_iff, eq_comm] using h)
        (by simpa [source, h₁, Fin.ext_iff, eq_comm] using hij)

end ComplementaryLemmas.NStepFlag
