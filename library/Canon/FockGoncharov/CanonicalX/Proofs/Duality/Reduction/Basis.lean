import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Assembly
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Module.NatInt

/-!
# Extraction data from duals of finite families

A family of good positive functions has extraction data as soon as some positive multiple of
every good Laurent polynomial is an integer combination of the family and every member of a
finite part of the family has an integer functional, additive on good functions and non-negative
on positive ones, that is one on it and zero on the other members of that part.

## Main definitions

* `HasDuals`: the functionals for the finite parts.

## Main statements

* `exists_extraction`: the extraction data.
-/

namespace ConjectureProofs.FGDuality

open FockGoncharov

variable {ι E K P : Type*} [Field K]

/-- In every finite part of the family `φ` every member has an integer functional that is
additive on good Laurent polynomials, non-negative on positive ones, one on the member and zero
on the others. -/
def HasDuals (T : ι → E → K) (φ : P → K) : Prop :=
  ∀ S : Finset P, ∀ b ∈ S, ∃ L : K → ℤ,
    (∀ f ∈ goodLaurent T, ∀ g ∈ goodLaurent T, L (f + g) = L f + L g) ∧
      (∀ f ∈ goodPositive T, 0 ≤ L f) ∧ L (φ b) = 1 ∧ ∀ a ∈ S, a ≠ b → L (φ a) = 0

variable {T : ι → E → K} {φ : P → K}

/-- An additive functional on the good Laurent polynomials reads a dual coefficient. -/
theorem HasDuals.apply_linearCombination (L : K → ℤ)
    (hadd : ∀ f ∈ goodLaurent T, ∀ g ∈ goodLaurent T, L (f + g) = L f + L g)
    (hmem : ∀ p, φ p ∈ goodLaurent T) (c : P →₀ ℤ) :
    L (Finsupp.linearCombination ℤ φ c) = c.sum fun p z => z * L (φ p) := by
  classical
  let ψ : goodLaurent T →+ ℤ :=
    AddMonoidHom.mk' (fun f => L f) fun f g => hadd f f.2 g g.2
  have h : Finsupp.linearCombination ℤ φ c =
      ((c.sum fun p z => z • (⟨φ p, hmem p⟩ : goodLaurent T) : goodLaurent T) : K) := by
    simp [Finsupp.linearCombination_apply, Finsupp.sum, zsmul_eq_mul]
  rw [h]
  show ψ _ = _
  rw [map_finsuppSum]
  exact Finset.sum_congr rfl fun p _ => (map_zsmul ψ _ _).trans (smul_eq_mul _ _)

/-- A functional reads the coefficient of its member in a combination of the finite part. -/
theorem HasDuals.exists_reading (h : HasDuals T φ) (hmem : ∀ p, φ p ∈ goodLaurent T)
    (c : P →₀ ℤ) (b : P) :
    ∃ L : K → ℤ, (∀ f ∈ goodLaurent T, ∀ g ∈ goodLaurent T, L (f + g) = L f + L g) ∧
      (∀ f ∈ goodPositive T, 0 ≤ L f) ∧ L (Finsupp.linearCombination ℤ φ c) = c b := by
  classical
  obtain ⟨L, hadd, hpos, hb, hS⟩ := h (insert b c.support) b (Finset.mem_insert_self _ _)
  refine ⟨L, hadd, hpos, ?_⟩
  rw [apply_linearCombination L hadd hmem, Finsupp.sum, Finset.sum_eq_single b]
  · rw [hb, mul_one]
  · intro a ha hab
    rw [hS a (Finset.mem_insert_of_mem ha) hab, mul_zero]
  · intro hb'
    rw [Finsupp.notMem_support_iff.1 hb', zero_mul]

/-- With duals the family is linearly independent over the integers. -/
theorem HasDuals.linearCombination_injective (h : HasDuals T φ)
    (hmem : ∀ p, φ p ∈ goodLaurent T) : Function.Injective (Finsupp.linearCombination ℤ φ) := by
  intro c d hcd
  refine sub_eq_zero.1 (Finsupp.ext fun b => ?_)
  obtain ⟨L, hadd, -, hL⟩ := h.exists_reading hmem (c - d) b
  rw [map_sub, hcd, sub_self] at hL
  have h0 := hadd 0 (zero_mem _) 0 (zero_mem _)
  rw [add_zero] at h0
  rw [← hL, Finsupp.zero_apply]
  omega

/-- A good function of which a positive multiple is an integer combination of the family is
itself one. -/
theorem HasDuals.span (h : HasDuals T φ) (hmem : ∀ p, φ p ∈ goodLaurent T) [CharZero K] {f : K}
    (hf : f ∈ goodLaurent T) {N : ℕ} (hN : 0 < N) {c : P →₀ ℤ}
    (hc : Finsupp.linearCombination ℤ φ c = (N : K) * f) :
    ∃ c' : P →₀ ℤ, Finsupp.linearCombination ℤ φ c' = f := by
  have hdiv : ∀ b, (N : ℤ) ∣ c b := fun b => by
    obtain ⟨L, hadd, -, hL⟩ := h.exists_reading hmem c b
    refine ⟨L f, ?_⟩
    let ψ : goodLaurent T →+ ℤ := AddMonoidHom.mk' (fun g => L g) fun g g' => hadd g g.2 g' g'.2
    have e : ψ (N • ⟨f, hf⟩) = N • ψ ⟨f, hf⟩ := map_nsmul ψ N _
    rw [← hL, hc, ← nsmul_eq_mul, ← nsmul_eq_mul]
    exact e
  refine ⟨c.mapRange (fun z => z / (N : ℤ)) (by simp), ?_⟩
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 hN.ne' : (N : K) ≠ 0) (Eq.trans ?_ hc)
  rw [← nsmul_eq_mul, ← map_nsmul]
  congr 1
  ext b
  rw [Finsupp.smul_apply, Finsupp.mapRange_apply, nsmul_eq_mul]
  exact Int.mul_ediv_cancel' (hdiv b)

open Classical in
/-- The coefficient at `p` of the combination of the family equal to `f`; zero if there is
none. -/
noncomputable def coefficient (φ : P → K) (p : P) (f : K) : ℤ :=
  if h : ∃ c : P →₀ ℤ, Finsupp.linearCombination ℤ φ c = f then h.choose p else 0

/-- The coefficient of a combination of an independent family. -/
theorem coefficient_linearCombination
    (hinj : Function.Injective (Finsupp.linearCombination ℤ φ)) (c : P →₀ ℤ) (p : P) :
    coefficient φ p (Finsupp.linearCombination ℤ φ c) = c p := by
  have h : ∃ d : P →₀ ℤ, Finsupp.linearCombination ℤ φ d = Finsupp.linearCombination ℤ φ c :=
    ⟨c, rfl⟩
  rw [coefficient, dif_pos h]
  exact congrArg (fun d : P →₀ ℤ => d p) (hinj h.choose_spec)

/-- **Extraction data from duals and rational spanning.** -/
theorem exists_extraction [CharZero K] (hmem : ∀ p, φ p ∈ goodPositive T)
    (hspan : ∀ f ∈ goodLaurent T, ∃ N : ℕ, 0 < N ∧
      ∃ c : P →₀ ℤ, Finsupp.linearCombination ℤ φ c = (N : K) * f)
    (hdual : HasDuals T φ) : Extraction T φ (coefficient φ) := by
  classical
  have hmem' : ∀ p, φ p ∈ goodLaurent T := fun p => mem_goodLaurent_of_mem_goodPositive (hmem p)
  have hinj := hdual.linearCombination_injective hmem'
  have span : ∀ f ∈ goodLaurent T, ∃ c : P →₀ ℤ, Finsupp.linearCombination ℤ φ c = f := by
    intro f hf
    obtain ⟨N, hN, c, hc⟩ := hspan f hf
    exact hdual.span hmem' hf hN hc
  have hsingle : ∀ q, φ q = Finsupp.linearCombination ℤ φ (Finsupp.single q 1) := fun q => by simp
  refine ⟨hmem, span, fun p f hf g hg => ?_, fun p f hf => ?_, fun p => ?_, fun p q hpq => ?_⟩
  · obtain ⟨c, rfl⟩ := span f hf
    obtain ⟨d, rfl⟩ := span g hg
    rw [← map_add, coefficient_linearCombination hinj, coefficient_linearCombination hinj,
      coefficient_linearCombination hinj, Finsupp.add_apply]
  · obtain ⟨c, rfl⟩ := span f (mem_goodLaurent_of_mem_goodPositive hf)
    obtain ⟨L, -, hpos, hL⟩ := hdual.exists_reading hmem' c p
    rw [coefficient_linearCombination hinj, ← hL]
    exact hpos _ hf
  · rw [hsingle p, coefficient_linearCombination hinj, Finsupp.single_eq_same]
  · rw [hsingle q, coefficient_linearCombination hinj, Finsupp.single_eq_of_ne hpq]

end ConjectureProofs.FGDuality
