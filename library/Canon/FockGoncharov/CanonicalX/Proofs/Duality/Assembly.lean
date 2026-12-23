import Canon.FockGoncharov.CanonicalX
import Canon.FockGoncharov.ExtendedAtlas
import Canon.FockGoncharov.PositiveSpace
import Canon.Lemmas.FockGoncharov.PositiveAtlas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Duality from positivity, spanning and coefficient functionals

A family of functions on a positive space is a basis of the good Laurent polynomials, an additive
basis of the positive ones and the set of the extremal elements as soon as its members are good
positive, span the good Laurent polynomials over the integers and have dual integer functionals
that are additive on good functions and non-negative on positive ones.

## Main definitions

* `ConjectureProofs.FGDuality.Extraction`: these three hypotheses for a family `φ`.

## Main results

* `Extraction.bijOn_nat`, `Extraction.bijOn_int`, `Extraction.bijOn_extremal`,
  `Extraction.existsUnique`, `Extraction.coeff_nonneg_of_mem`,
  `Extraction.sub_notMem_goodPositive`: the six clauses of the duality for one space.
* `ConjectureProofs.FGDuality.duality_clauses`: the twelve clauses for a pair of spaces.
-/

namespace ConjectureProofs.FGDuality

open FockGoncharov

variable {ι E K P : Type*} [Field K] {T : ι → E → K}

/-- Positive good Laurent polynomials are good Laurent polynomials. -/
theorem mem_goodLaurent_of_mem_goodPositive {f : K} (hf : f ∈ goodPositive T) :
    f ∈ goodLaurent T := by
  by_cases hT : IsPositiveAtlas T
  · rw [goodPositive_eq hT, Subsemiring.mem_iInf] at hf
    rw [goodLaurent_eq hT, Subring.mem_iInf]
    intro i
    exact (Subsemiring.closure_le (t := (Subring.closure _).toSubsemiring)).2
      Subring.subset_closure (hf i)
  · rw [goodLaurent_of_not hT]
    exact Subring.mem_top f

/-- A family `φ` of functions on a positive space with the atlas `T` that is good positive and
spans the good Laurent polynomials over the integers, together with integer functionals `coeff`
dual to it, additive on good Laurent polynomials and non-negative on the positive ones. -/
structure Extraction (T : ι → E → K) (φ : P → K) (coeff : P → K → ℤ) : Prop where
  /-- The functions of the family are good positive Laurent polynomials. -/
  mem : ∀ p, φ p ∈ goodPositive T
  /-- Every good Laurent polynomial is an integer combination of the family. -/
  span : ∀ f ∈ goodLaurent T, ∃ c : P →₀ ℤ, Finsupp.linearCombination ℤ φ c = f
  /-- The functionals are additive on good Laurent polynomials. -/
  map_add : ∀ p, ∀ f ∈ goodLaurent T, ∀ g ∈ goodLaurent T,
    coeff p (f + g) = coeff p f + coeff p g
  /-- The functionals are non-negative on good positive Laurent polynomials. -/
  nonneg : ∀ p, ∀ f ∈ goodPositive T, 0 ≤ coeff p f
  /-- A functional takes the value one on its own function. -/
  coeff_self : ∀ p, coeff p (φ p) = 1
  /-- A functional vanishes on the other functions. -/
  coeff_ne : ∀ p q, p ≠ q → coeff p (φ q) = 0

namespace Extraction

variable {φ : P → K} {coeff : P → K → ℤ} (h : Extraction T φ coeff)
include h

/-- The members of the family are good Laurent polynomials. -/
theorem mem_laurent (p : P) : φ p ∈ goodLaurent T :=
  mem_goodLaurent_of_mem_goodPositive (h.mem p)

/-- Integer combinations of the family are good Laurent polynomials. -/
theorem linearCombination_mem (c : P →₀ ℤ) :
    Finsupp.linearCombination ℤ φ c ∈ goodLaurent T := by
  rw [Finsupp.linearCombination_apply]
  exact Subring.sum_mem _ fun p _ => Subring.zsmul_mem _ (h.mem_laurent p) _

/-- Combinations of the family with natural coefficients are good positive. -/
theorem linearCombination_nat_mem (c : P →₀ ℕ) :
    Finsupp.linearCombination ℕ φ c ∈ goodPositive T := by
  rw [Finsupp.linearCombination_apply]
  exact Subsemiring.sum_mem _ fun p _ => Subsemiring.nsmul_mem _ (h.mem p) _

/-- A functional as an additive map on the good Laurent polynomials. -/
noncomputable def functional (p : P) : goodLaurent T →+ ℤ :=
  AddMonoidHom.mk' (fun f => coeff p f) fun f g => h.map_add p f f.2 g g.2

/-- The functional of `p` reads off the coefficient at `p` of an integer combination. -/
theorem coeff_linearCombination (p : P) (c : P →₀ ℤ) :
    coeff p (Finsupp.linearCombination ℤ φ c) = c p := by
  classical
  set ψ : P → goodLaurent T := fun q => ⟨φ q, h.mem_laurent q⟩
  have hψ : Finsupp.linearCombination ℤ φ c = (Finsupp.linearCombination ℤ ψ c : K) := by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, zsmul_eq_mul]
    simp [ψ]
  have hsum : h.functional p (Finsupp.linearCombination ℤ ψ c) = c p := by
    rw [Finsupp.linearCombination_apply, map_finsuppSum,
      Finsupp.sum, Finset.sum_eq_single p]
    · rw [map_zsmul, show h.functional p (ψ p) = 1 from h.coeff_self p, smul_eq_mul, mul_one]
    · intro q _ hq
      rw [map_zsmul, show h.functional p (ψ q) = 0 from h.coeff_ne p q hq.symm, smul_zero]
    · intro hp
      simp [Finsupp.notMem_support_iff.1 hp]
  rw [hψ]
  exact hsum

/-- The linear extension of the family is injective. -/
theorem linearCombination_injective :
    Function.Injective (Finsupp.linearCombination ℤ φ) := fun c d hcd =>
  Finsupp.ext fun p => by
    rw [← h.coeff_linearCombination p c, hcd, h.coeff_linearCombination]

/-- The integer combinations with a good positive value have non-negative coefficients. -/
theorem coeff_nonneg_of_mem (c : P →₀ ℤ)
    (hc : Finsupp.linearCombination ℤ φ c ∈ goodPositive T) (p : P) : 0 ≤ c p :=
  h.coeff_linearCombination p c ▸ h.nonneg p _ hc

/-- Every good Laurent polynomial is an integer combination in exactly one way. -/
theorem existsUnique (f : K) (hf : f ∈ goodLaurent T) :
    ∃! c : P →₀ ℤ, Finsupp.linearCombination ℤ φ c = f := by
  obtain ⟨c, hc⟩ := h.span f hf
  exact ⟨c, hc, fun d hd => h.linearCombination_injective (hd.trans hc.symm)⟩

/-- The linear extension is a bijection onto the good Laurent polynomials. -/
theorem bijOn_int :
    Set.BijOn (Finsupp.linearCombination ℤ φ) Set.univ (goodLaurent T) :=
  ⟨fun c _ => h.linearCombination_mem c, h.linearCombination_injective.injOn,
    fun f hf => (h.span f hf).imp fun _ hc => ⟨trivial, hc⟩⟩

omit h in
/-- A natural combination is the integer combination with the same coefficients. -/
theorem linearCombination_mapRange (c : P →₀ ℕ) :
    Finsupp.linearCombination ℤ φ (c.mapRange Nat.cast Nat.cast_zero) =
      Finsupp.linearCombination ℕ φ c := by
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
    Finsupp.sum_mapRange_index (by simp)]
  simp

/-- The additive extension is a bijection onto the good positive Laurent polynomials. -/
theorem bijOn_nat :
    Set.BijOn (Finsupp.linearCombination ℕ φ) Set.univ (goodPositive T) := by
  refine ⟨fun c _ => h.linearCombination_nat_mem c, fun c _ d _ hcd => ?_, fun f hf => ?_⟩
  · rw [← linearCombination_mapRange, ← linearCombination_mapRange] at hcd
    exact Finsupp.mapRange_injective _ _ Nat.cast_injective (h.linearCombination_injective hcd)
  · obtain ⟨c, hc⟩ := h.span f (mem_goodLaurent_of_mem_goodPositive hf)
    refine ⟨c.mapRange Int.toNat rfl, trivial, ?_⟩
    rw [← linearCombination_mapRange, ← hc]
    congr 1
    ext p
    simp [Int.toNat_of_nonneg (h.coeff_nonneg_of_mem c (hc ▸ hf) p)]

/-- The functions of two different members differ by a function that is not good positive. -/
theorem sub_notMem_goodPositive (p q : P) (hpq : p ≠ q) : φ p - φ q ∉ goodPositive T := by
  intro hmem
  have := h.nonneg q _ hmem
  have hadd := h.map_add q _ (mem_goodLaurent_of_mem_goodPositive hmem) _ (h.mem_laurent q)
  rw [sub_add_cancel, h.coeff_ne q p hpq.symm, h.coeff_self] at hadd
  omega

/-- A member of the family is not zero. -/
theorem ne_zero (p : P) : φ p ≠ 0 := by
  intro hp
  have := h.coeff_linearCombination p 0
  rw [map_zero, ← hp, h.coeff_self] at this
  simp at this

/-- The family is a bijection onto the extremal elements. -/
theorem bijOn_extremal : Set.BijOn φ Set.univ (extremal T) := by
  classical
  have hsingle : ∀ p, Finsupp.linearCombination ℕ φ (Finsupp.single p 1) = φ p := fun p => by
    simp
  refine ⟨fun p _ => ?_, fun p _ q _ hpq => ?_, fun f hf => ?_⟩
  · refine ⟨h.mem p, h.ne_zero p, fun g hg k hk hgk => ?_⟩
    obtain ⟨a, -, rfl⟩ := h.bijOn_nat.surjOn hg
    obtain ⟨b, -, rfl⟩ := h.bijOn_nat.surjOn hk
    have hab : Finsupp.single p 1 = a + b :=
      h.bijOn_nat.injOn trivial trivial (by rw [hsingle, _root_.map_add, hgk])
    have hp := congrArg (fun c : P →₀ ℕ => c p) hab
    simp only [Finsupp.single_eq_same, Finsupp.add_apply] at hp
    have hq : ∀ q, q ≠ p → a q = 0 ∧ b q = 0 := fun q hqp => by
      have := congrArg (fun c : P →₀ ℕ => c q) hab
      simp [hqp] at this
      omega
    rcases Nat.eq_zero_or_pos (a p) with ha | ha
    · left
      have : a = 0 := Finsupp.ext fun q =>
        if hqp : q = p then hqp ▸ ha else (hq q hqp).1
      simp [this]
    · right
      have : b = 0 := Finsupp.ext fun q =>
        if hqp : q = p then by subst hqp; simp only [Finsupp.zero_apply]; omega
        else (hq q hqp).2
      simp [this]
  · by_contra hne
    have := h.coeff_self p
    rw [hpq, h.coeff_ne p q hne] at this
    exact zero_ne_one this
  · obtain ⟨hfm, hf0, hirr⟩ := hf
    obtain ⟨c, -, rfl⟩ := h.bijOn_nat.surjOn hfm
    have hc0 : c ≠ 0 := fun hc => hf0 (by simp [hc])
    obtain ⟨p, hp⟩ := Finsupp.support_nonempty_iff.2 hc0
    have hp1 : 1 ≤ c p := Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hp)
    have hsplit : c = Finsupp.single p 1 + (c - Finsupp.single p 1) := by
      ext q
      by_cases hqp : q = p
      · subst hqp
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega
      · simp [hqp]
    refine ⟨p, trivial, ?_⟩
    rcases hirr _ (h.mem p) _ (h.linearCombination_nat_mem (c - Finsupp.single p 1))
      (by conv_lhs => rw [hsplit, _root_.map_add, hsingle]) with h0 | h0
    · exact absurd h0 (h.ne_zero p)
    · rw [hsplit, _root_.map_add, hsingle, h0, add_zero]

end Extraction

/-- Extraction data for the `X`-space and for the extended `A`-space of a ribbon graph give all
twelve clauses of the duality. -/
theorem duality_clauses {E : Type*} [Fintype E] [DecidableEq E] (Γ : TrivalentRibbonGraph E)
    {cA : ATropicalPoint Γ → FractionRing (MvPolynomial E ℤ) → ℤ}
    {cX : XTropicalPoint Γ → FractionRing (MvPolynomial E ℤ) → ℤ}
    (hA : Extraction (xAtlas Γ) (canonicalA Γ) cA)
    (hX : Extraction (extendedAAtlas Γ) (canonicalX Γ) cX) :
    Set.BijOn (Finsupp.linearCombination ℕ (canonicalA Γ)) Set.univ (goodPositive (xAtlas Γ)) ∧
    Set.BijOn (Finsupp.linearCombination ℕ (canonicalX Γ)) Set.univ
      (goodPositive (extendedAAtlas Γ)) ∧
    Set.BijOn (Finsupp.linearCombination ℤ (canonicalA Γ)) Set.univ (goodLaurent (xAtlas Γ)) ∧
    Set.BijOn (Finsupp.linearCombination ℤ (canonicalX Γ)) Set.univ
      (goodLaurent (extendedAAtlas Γ)) ∧
    Set.BijOn (canonicalA Γ) Set.univ (extremal (xAtlas Γ)) ∧
    Set.BijOn (canonicalX Γ) Set.univ (extremal (extendedAAtlas Γ)) ∧
    (∀ f ∈ goodLaurent (xAtlas Γ),
      ∃! c : ATropicalPoint Γ →₀ ℤ, Finsupp.linearCombination ℤ (canonicalA Γ) c = f) ∧
    (∀ f ∈ goodLaurent (extendedAAtlas Γ),
      ∃! c : XTropicalPoint Γ →₀ ℤ, Finsupp.linearCombination ℤ (canonicalX Γ) c = f) ∧
    (∀ c : ATropicalPoint Γ →₀ ℤ,
      Finsupp.linearCombination ℤ (canonicalA Γ) c ∈ goodPositive (xAtlas Γ) → ∀ l, 0 ≤ c l) ∧
    (∀ c : XTropicalPoint Γ →₀ ℤ,
      Finsupp.linearCombination ℤ (canonicalX Γ) c ∈ goodPositive (extendedAAtlas Γ) →
        ∀ l, 0 ≤ c l) ∧
    (∀ l l' : ATropicalPoint Γ, l ≠ l' →
      canonicalA Γ l - canonicalA Γ l' ∉ goodPositive (xAtlas Γ)) ∧
    ∀ l l' : XTropicalPoint Γ, l ≠ l' →
      canonicalX Γ l - canonicalX Γ l' ∉ goodPositive (extendedAAtlas Γ) :=
  ⟨hA.bijOn_nat, hX.bijOn_nat, hA.bijOn_int, hX.bijOn_int, hA.bijOn_extremal,
    hX.bijOn_extremal, hA.existsUnique, hX.existsUnique, hA.coeff_nonneg_of_mem,
    hX.coeff_nonneg_of_mem, hA.sub_notMem_goodPositive, hX.sub_notMem_goodPositive⟩

end ConjectureProofs.FGDuality
