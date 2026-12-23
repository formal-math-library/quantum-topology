/-
The extension of the p-adic numbers by the roots of unity of p-power order.
-/
import Canon.Lemmas.ComplementaryLemmas.UpperNumbering.CyclotomicTower
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# The extension of the `p`-adic numbers by the roots of unity of `p`-power order

The extension `ℚ_p(μ_{p^∞})` of `ℚ_p` is infinite and Galois, and all its upper ramification groups
are open: it is an infinite arithmetically profinite extension.
-/

open IsLocalRing

namespace ComplementaryLemmas.UpperNumbering

/-- The extension by all roots of unity of `p`-power order is infinite. -/
theorem not_finiteDimensional {p : ℕ} [hp : Fact p.Prime] {A K E : Type*} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Field K] [Algebra A K] [IsFractionRing A K] [Field E] [Algebra K E]
    [Algebra A E] [IsScalarTower A K E] (hA : maximalIdeal A = Ideal.span {(p : A)})
    [IsCyclotomicExtension (Set.range fun n : ℕ => p ^ n) K E] : ¬FiniteDimensional K E := by
  intro hfin
  have hroot (n : ℕ) : ∃ r : E, IsPrimitiveRoot r (p ^ (n + 1)) :=
    IsCyclotomicExtension.exists_isPrimitiveRoot (S := Set.range fun n : ℕ => p ^ n) K E
      ⟨n + 1, rfl⟩ (pow_pos hp.out.pos _).ne'
  choose ζ hζ using hroot
  obtain ⟨n, -, hn⟩ := exists_le_adjoin hζ (⊤ : IntermediateField K E) 0
  have hcyc (m : ℕ) (hm : n ≤ m) : IsCyclotomicExtension {p ^ (m + 1)} K E := by
    have : NeZero (p ^ (m + 1)) := ⟨(pow_pos hp.out.pos _).ne'⟩
    have h1 := (hζ m).intermediateField_adjoin_isCyclotomicExtension K
    rw [show IntermediateField.adjoin K {ζ m} = ⊤ from
      top_le_iff.1 (hn.trans (adjoin_mono hζ hm))] at h1
    exact IsCyclotomicExtension.equiv _ _ _ IntermediateField.topEquiv
  have h1 := hcyc n le_rfl
  obtain ⟨z, hz, hztop⟩ := exists_root_adjoin K E n hA
  have h2 := hcyc (n + 1) n.le_succ
  obtain ⟨w, hw, hwtop⟩ := exists_root_adjoin K E (n + 1) hA
  have := faithfulSMul_integralClosure A K E
  have := isLocalRing_of_root hA hz hztop
  have : IsGalois K E := IsCyclotomicExtension.isGalois {p ^ (n + 1)} K E
  have := isDiscreteValuationRing_integralClosure A K E
  have hirr : Irreducible (z - 1) := (IsDiscreteValuationRing.irreducible_iff_uniformizer _).2
    (eq_span hA hz hztop _)
  have hw1 : w - 1 ∈ maximalIdeal (integralClosure A E) := by
    rw [eq_span hA hw hwtop (maximalIdeal _)]
    exact Ideal.mem_span_singleton_self _
  have h3 := le_addVal_pow_sub_one hw hw1 (j := 1) (Nat.le_add_left 1 (n + 1))
  have hwp : IsPrimitiveRoot (w ^ p ^ 1) (p ^ (n + 1)) :=
    hw.pow (pow_pos hp.out.pos _) (by rw [← pow_add, add_comm 1])
  have : NeZero (p ^ (n + 1)) := ⟨(pow_pos hp.out.pos _).ne'⟩
  obtain ⟨i, -, rfl⟩ := hwp.eq_pow_of_pow_eq_one hz.pow_eq_one
  have h4 := h3.trans (IsDiscreteValuationRing.addVal_le_iff_dvd.2 (sub_one_dvd_pow_sub_one _ i))
  rw [IsDiscreteValuationRing.addVal_uniformizer hirr, pow_one, Nat.cast_le_one] at h4
  exact hp.out.one_lt.not_ge h4

variable (p : ℕ) [Fact p.Prime]

section

variable (q : ℕ)

/-- The extension of `ℚ_p` by all roots of unity of `q`-power order. -/
noncomputable def padicCyclotomic : IntermediateField ℚ_[p] (PadicAlgCl p) :=
  IntermediateField.adjoin ℚ_[p] {x | ∃ n ∈ Set.range fun n : ℕ => q ^ n, n ≠ 0 ∧ x ^ n = 1}

instance : IsCyclotomicExtension (Set.range fun n : ℕ => q ^ n) ℚ_[p] (padicCyclotomic p q) :=
  IntermediateField.isCyclotomicExtension_adjoin_of_exists_isPrimitiveRoot _ _ _ fun _ hn hn0 =>
    IsCyclotomicExtension.exists_isPrimitiveRoot (PadicAlgCl p) (PadicAlgCl p) hn hn0

instance : IsGalois ℚ_[p] (padicCyclotomic p q) :=
  IsCyclotomicExtension.isGalois (Set.range fun n : ℕ => q ^ n) _ _

end

/-- `ℚ_p(μ_{p^∞})` is an infinite extension of `ℚ_p`. -/
theorem not_finiteDimensional_padicCyclotomic : ¬FiniteDimensional ℚ_[p] (padicCyclotomic p p) :=
  not_finiteDimensional (A := ℤ_[p]) PadicInt.maximalIdeal_eq_span_p

/-- **The upper ramification groups of `ℚ_p(μ_{p^∞})` are open.** -/
theorem isOpen_upperRamificationGroup_padicCyclotomic (v : ℝ) : IsOpen
    (InfiniteGalois.upperRamificationGroup ℤ_[p] ℚ_[p] (padicCyclotomic p p) v :
      Set Gal(padicCyclotomic p p/ℚ_[p])) :=
  have : PerfectField (ResidueField ℤ_[p]) := .of_ringEquiv (PadicInt.residueField (p := p)).symm
  isOpen_upperRamificationGroup PadicInt.maximalIdeal_eq_span_p v

end ComplementaryLemmas.UpperNumbering
