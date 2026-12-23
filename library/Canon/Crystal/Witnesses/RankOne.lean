/-
The crystal basis of the negative part of the quantum group in rank one.
-/
import Canon.Crystal.Infinity
import Canon.Lemmas.Crystal.Infinity
import Canon.Lemmas.Crystal.MonomialSpan
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.Crystal.InfinityImage

/-!
# Rank one: the crystal basis of `U_q^-(𝔰𝔩₂)`

Let the index set have exactly one element, so that the Cartan datum is that of `𝔰𝔩₂` (for
instance `CartanDatum.typeA 1`).  Then Lusztig's algebra `f` has the `ℚ(q)`-basis of the divided
powers `θ^(n)`, `n ≥ 0`; the lattice `L(∞)` is their `A₀`-span, `B(∞)` is the set of their classes
modulo `q L(∞)`, and `(L(∞), B(∞))` is a crystal basis for Kashiwara's operators, which act by
`f̃ θ^(n) = θ^(n+1)` and `ẽ θ^(n) = θ^(n-1)`.

## Main results

* `QuantumGroup.LusztigAlgebraB.RankOne.linearIndependent_dividedPower`,
  `QuantumGroup.LusztigAlgebraB.RankOne.span_dividedPower`: the basis `θ^(n)` of `f`.
* `QuantumGroup.LusztigAlgebraB.RankOne.crystalLattice_eq`,
  `QuantumGroup.LusztigAlgebraB.RankOne.crystalImage_eq`: the shape of `L(∞)` and `B(∞)`.
* `QuantumGroup.LusztigAlgebraB.RankOne.isCrystalBasis`: `(L(∞), B(∞))` is a crystal basis.
* `QuantumGroup.LusztigAlgebraB.RankOne.eq_zero_of_form_one_kashiwaraE_pow_eq_zero`: an element
  of `f` is zero as soon as all its coefficients `(1, ẽ^k x)` on the divided powers vanish.
-/

namespace QuantumGroup

namespace LusztigAlgebraB

namespace RankOne

open scoped Pointwise

variable {I : Type*} [Unique I] (C : CartanDatum I)

/-- In rank one every word is a power of the one letter. -/
theorem list_eq_replicate (l : List I) : l = List.replicate l.length default :=
  List.eq_replicate_iff.mpr ⟨rfl, fun _ _ => Subsingleton.elim _ _⟩

/-- In rank one the monomial `f̃ ⋯ f̃ 1` with `r` factors is the divided power `θ^(r)`. -/
theorem monomial_eq (l : List I) :
    (l.map (kashiwaraF C)).prod 1 =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
        (theta C default) l.length := by
  conv_lhs => rw [list_eq_replicate l]
  exact kashiwaraF_monomial_replicate C default l.length

/-- In rank one the class of a monomial of the free algebra is a power of `θ`. -/
theorem mk_word (w : List I) : mk C (LusztigFree.word w) = theta C default ^ w.length := by
  induction w with
  | nil => rw [LusztigFree.word_nil, map_one, List.length_nil, pow_zero]
  | cons j w ih =>
    rw [LusztigFree.word_cons, map_mul, ih, mk_ι, Subsingleton.elim j default, List.length_cons,
      pow_succ']

/-- The functional `x ↦ (1, ẽ^n x)` is `1` on `θ^(n)` and `0` on the other divided powers. -/
theorem form_one_kashiwaraE_pow_dividedPower_eq (m n : ℕ) :
    form C 1 ((kashiwaraE C default ^ n)
      (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
        (theta C default) m)) = if m = n then 1 else 0 := by
  classical
  rw [← kashiwaraF_monomial_replicate, form_one_kashiwaraE_pow_kashiwaraF_monomial]
  by_cases h : m = n
  · subst h
    rw [if_pos rfl, if_pos rfl]
  · rw [if_neg h, if_neg]
    intro h3
    exact h (by simpa using congrArg List.length h3)

/-- In rank one the divided powers `θ^(n)` are linearly independent over `ℚ(q)`. -/
theorem linearIndependent_dividedPower :
    LinearIndependent (RatFunc ℚ) (fun n : ℕ =>
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
        (theta C default) n) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc n hn
  have h := congrArg (fun x => form C 1 ((kashiwaraE C default ^ n) x)) hc
  simp only [map_sum, map_smul, map_zero, form_one_kashiwaraE_pow_dividedPower_eq, smul_eq_mul,
    mul_ite, mul_one, mul_zero] at h
  rwa [Finset.sum_ite_eq' s n, if_pos hn] at h

/-- In rank one the divided powers `θ^(n)` span `f` over `ℚ(q)`. -/
theorem span_dividedPower :
    Submodule.span (RatFunc ℚ) (Set.range fun n : ℕ =>
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
        (theta C default) n) = ⊤ := by
  have key : ∀ x : LusztigAlgebraB C, x ∈ Submodule.span (RatFunc ℚ) (Set.range fun n : ℕ =>
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
        (theta C default) n) := by
    intro x
    induction x using induction_on with
    | h a =>
      induction a using LusztigFree.induction_word with
      | hw w =>
        rw [mk_word, theta_pow_eq_smul_dividedPower]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w.length, rfl⟩)
      | hadd a b ha hb =>
        rw [map_add]
        exact add_mem ha hb
      | hsmul c a ha =>
        rw [map_smul]
        exact Submodule.smul_mem _ c ha
  exact eq_top_iff.mpr fun x _ => key x

/-- In rank one `L(∞)` is the `A₀`-span of the divided powers `θ^(n)`. -/
theorem crystalLattice_eq :
    crystalLattice C = Submodule.span Crystal.regularAtZero (Set.range fun n : ℕ =>
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
        (theta C default) n) := by
  have e : (Set.range fun l : List I => (l.map (kashiwaraF C)).prod 1) =
      Set.range fun n : ℕ =>
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
          (theta C default) n := by
    ext x
    constructor
    · rintro ⟨l, rfl⟩
      exact ⟨l.length, (monomial_eq C l).symm⟩
    · rintro ⟨n, rfl⟩
      exact ⟨List.replicate n default, kashiwaraF_monomial_replicate C default n⟩
  rw [crystalLattice, e]

/-- In rank one `B(∞)` is the set of the classes of the divided powers `θ^(n)`. -/
theorem crystalImage_eq :
    crystalImage C = Set.range fun n : ℕ =>
      (Submodule.Quotient.mk
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
          (theta C default) n) :
        LusztigAlgebraB C ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C) := by
  ext b
  constructor
  · rintro ⟨-, l, rfl⟩
    exact ⟨l.length, congrArg _ (monomial_eq C l).symm⟩
  · rintro ⟨n, rfl⟩
    exact mk_dividedPower_theta_mem_monomialResidues C default n

/-- In rank one `L(∞)` is stable under `ẽ`. -/
theorem kashiwaraE_mem_crystalLattice (i : I) {x : LusztigAlgebraB C}
    (hx : x ∈ crystalLattice C) : kashiwaraE C i x ∈ crystalLattice C := by
  rw [Subsingleton.elim i default]
  rw [crystalLattice_eq] at hx
  refine Submodule.span_induction (p := fun x _ => kashiwaraE C default x ∈ crystalLattice C)
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨n, rfl⟩
    dsimp only
    rcases n with _ | n
    · rw [dividedPower_zero, kashiwaraE_one]
      exact zero_mem _
    · rw [kashiwaraE_dividedPower_succ]
      exact dividedPower_theta_mem_monomialSpan C default n
  · rw [map_zero]
    exact zero_mem _
  · intro a b _ _ ha hb
    rw [map_add]
    exact add_mem ha hb
  · intro a b _ hb
    rw [LinearMap.map_smul_of_tower]
    exact Submodule.smul_mem _ a hb

/-- In rank one the classes of the divided powers `θ^(n)` modulo `q L(∞)` are linearly
independent over `ℚ`. -/
theorem linearIndependent_mk_dividedPower :
    LinearIndependent ℚ (fun n : ℕ =>
      (Submodule.Quotient.mk
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
          (theta C default) n) :
        LusztigAlgebraB C ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C)) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc n hn
  have hc' : ∑ m ∈ s, c m •
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
        (theta C default) m ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum]
    simpa only [Submodule.mkQ_apply, Submodule.Quotient.mk_smul] using hc
  obtain ⟨y, hy, hxy⟩ := form_one_kashiwaraE_pow_of_mem_smul C default n hc'
  have h1 : ∀ m ∈ s, form C 1 ((kashiwaraE C default ^ n) (c m •
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
        (theta C default) m)) = if m = n then algebraMap ℚ (RatFunc ℚ) (c m) else 0 := by
    intro m _
    rw [← algebraMap_smul (RatFunc ℚ) (c m), map_smul, map_smul,
      form_one_kashiwaraE_pow_dividedPower_eq, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [map_sum, map_sum, Finset.sum_congr rfl h1, Finset.sum_ite_eq' s n, if_pos hn] at hxy
  exact Crystal.rat_eq_zero_of_eq_X_mul hy hxy

/-- In rank one, if the class of `x` modulo `q L(∞)` belongs to `B(∞)`, then `x` is congruent to
a divided power `θ^(n)`. -/
theorem exists_sub_mem_of_mk_mem_crystalImage {x : LusztigAlgebraB C}
    (hx : (Submodule.Quotient.mk x :
      LusztigAlgebraB C ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C) ∈ crystalImage C) :
    ∃ n : ℕ, x - dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
      (theta C default) n ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C := by
  rw [crystalImage_eq] at hx
  obtain ⟨n, hn⟩ := hx
  exact ⟨n, (Submodule.Quotient.eq _).mp hn.symm⟩

/-- **The crystal basis of `U_q^-(𝔰𝔩₂)`.** In rank one `(L(∞), B(∞))` is a crystal basis of
Lusztig's algebra `f` for Kashiwara's operators `ẽ`, `f̃`, with no weight condition. -/
theorem isCrystalBasis :
    Crystal.IsCrystalBasis (fun _ : Unit => (⊤ : Submodule (RatFunc ℚ) (LusztigAlgebraB C)))
      (kashiwaraE C) (kashiwaraF C) (crystalLattice C) (crystalImage C) where
  lattice := ⟨_, LinearIndependent.linearIndepOn_id (linearIndependent_dividedPower C),
    span_dividedPower C, crystalLattice_eq C⟩
  stable_e := fun i _ hx => kashiwaraE_mem_crystalLattice C i hx
  stable_f := fun i _ hx => Crystal.apply_mem_monomialSpan (kashiwaraF C) 1 i hx
  weight_sum := by
    rw [Submodule.restrictScalars_top, inf_top_eq, ciSup_const]
  basis_mem := fun b hb => by
    obtain ⟨x, hx, rfl⟩ := Crystal.exists_mem_of_mem_monomialResidues (kashiwaraF C) 1 hb
    exact ⟨(), x, hx, Submodule.mem_top, rfl⟩
  basis_indep :=
    LinearIndependent.linearIndepOn_id' (linearIndependent_mk_dividedPower C)
      (crystalImage_eq C).symm
  basis_span := fun _ hx => Crystal.mk_mem_span_monomialResidues (kashiwaraF C) 1 hx
  e_basis := fun i x _ hxB => by
    rw [Subsingleton.elim i default]
    obtain ⟨n, hn⟩ := exists_sub_mem_of_mk_mem_crystalImage C hxB
    have h1 := Crystal.apply_mem_X_smul (kashiwaraE C default)
      (fun z hz => kashiwaraE_mem_crystalLattice C default hz) hn
    rw [map_sub] at h1
    rcases n with _ | n
    · rw [dividedPower_zero, kashiwaraE_one, sub_zero] at h1
      exact Or.inr ((Submodule.Quotient.mk_eq_zero _).mpr h1)
    · rw [kashiwaraE_dividedPower_succ] at h1
      rw [(Submodule.Quotient.eq _).mpr h1]
      exact Or.inl (mk_dividedPower_theta_mem_monomialResidues C default n)
  f_basis := fun i x _ hxB => by
    rw [Subsingleton.elim i default]
    obtain ⟨n, hn⟩ := exists_sub_mem_of_mk_mem_crystalImage C hxB
    have h1 := Crystal.apply_mem_X_smul (L := crystalLattice C) (kashiwaraF C default)
      (fun z hz => Crystal.apply_mem_monomialSpan (kashiwaraF C) 1 default hz) hn
    rw [map_sub, kashiwaraF_dividedPower] at h1
    rw [(Submodule.Quotient.eq _).mpr h1]
    exact Or.inl (mk_dividedPower_theta_mem_monomialResidues C default (n + 1))
  f_eq_iff := fun i x _ y _ hxB hyB => by
    rw [Subsingleton.elim i default]
    obtain ⟨n, hn⟩ := exists_sub_mem_of_mk_mem_crystalImage C hxB
    obtain ⟨m, hm⟩ := exists_sub_mem_of_mk_mem_crystalImage C hyB
    have hf := Crystal.apply_mem_X_smul (L := crystalLattice C) (kashiwaraF C default)
      (fun z hz => Crystal.apply_mem_monomialSpan (kashiwaraF C) 1 default hz) hn
    rw [map_sub, kashiwaraF_dividedPower] at hf
    have he := Crystal.apply_mem_X_smul (kashiwaraE C default)
      (fun z hz => kashiwaraE_mem_crystalLattice C default hz) hm
    rw [map_sub] at he
    rw [(Submodule.Quotient.eq _).mpr hf, (Submodule.Quotient.eq _).mpr hn,
      (Submodule.Quotient.eq _).mpr hm]
    constructor
    · intro h
      have hmn : m = n + 1 := by
        by_contra hne
        exact mk_dividedPower_theta_ne C default (fun h' => hne h'.symm) h
      subst hmn
      rw [kashiwaraE_dividedPower_succ] at he
      exact (Submodule.Quotient.eq _).mpr he
    · intro h
      rcases m with _ | m
      · rw [dividedPower_zero, kashiwaraE_one, sub_zero] at he
        rw [(Submodule.Quotient.mk_eq_zero _).mpr he] at h
        exact absurd ((Submodule.Quotient.mk_eq_zero _).mp h.symm)
          (dividedPower_theta_not_mem_smul_monomialSpan C default n)
      · rw [kashiwaraE_dividedPower_succ] at he
        rw [(Submodule.Quotient.eq _).mpr he] at h
        have hmn : m = n := by
          by_contra hne
          exact mk_dividedPower_theta_ne C default hne h
        rw [hmn]

/-- In rank one an element of `f` all of whose coefficients `(1, ẽ^k x)` vanish is zero. -/
theorem eq_zero_of_form_one_kashiwaraE_pow_eq_zero {x : LusztigAlgebraB C}
    (h : ∀ k : ℕ, form C 1 ((kashiwaraE C default ^ k) x) = 0) : x = 0 := by
  classical
  have hx : x ∈ Submodule.span (RatFunc ℚ) (Set.range fun n : ℕ =>
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
        (theta C default) n) := by
    rw [span_dividedPower]
    exact Submodule.mem_top
  obtain ⟨c, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hx
  have hc : c = 0 := by
    ext k
    have hk := h k
    rw [Finsupp.sum, map_sum, map_sum] at hk
    simp only [map_smul, form_one_kashiwaraE_pow_dividedPower_eq, smul_eq_mul, mul_ite, mul_one,
      mul_zero] at hk
    rw [Finset.sum_ite_eq' c.support k] at hk
    split_ifs at hk with hk'
    · exact hk
    · exact Finsupp.notMem_support_iff.mp hk'
  rw [hc, Finsupp.sum_zero_index]

/-- In rank one the coefficients `(1, ẽ^k x)` with `k ≤ n` vanish on the left ideal
`θ^(n+1) f`. -/
theorem form_one_kashiwaraE_pow_theta_pow_mul {k n : ℕ} (hk : k ≤ n) (y : LusztigAlgebraB C) :
    form C 1 ((kashiwaraE C default ^ k) (theta C default ^ (n + 1) * y)) = 0 := by
  have hy : y ∈ Submodule.span (RatFunc ℚ) (Set.range fun n : ℕ =>
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
        (theta C default) n) := by
    rw [span_dividedPower]
    exact Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨m, rfl⟩ := hy
    refine form_one_kashiwaraE_pow_eq_zero C default k ?_
      (mul_mem_weightSpace C (theta_pow_mem_weightSpace C default (n + 1))
        (dividedPower_theta_mem_weightSpace C _ default m))
    rw [← Finsupp.single_add]
    intro h
    have h1 := Finsupp.single_injective default h
    omega
  | zero => rw [mul_zero, map_zero, map_zero]
  | add y z _ _ hy hz => rw [mul_add, map_add, map_add, hy, hz, add_zero]
  | smul a y _ hy => rw [mul_smul_comm, map_smul, map_smul, hy, smul_zero]

end RankOne

end LusztigAlgebraB

end QuantumGroup
