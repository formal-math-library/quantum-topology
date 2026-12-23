/-
Tests for the global bases of the negative part of a quantum group and of its integrable modules.
-/
import Canon.Crystal.GlobalBasis
import Canon.Crystal.WeightLattice.Sanity
import Canon.Crystal.Witnesses.RankOneCanonical
import Canon.Crystal.Witnesses.RootFormGlobal
import Canon.Lemmas.Crystal.CrystalImage
import Canon.Lemmas.Crystal.GlobalBasis
import Canon.Lemmas.Crystal.Global.Comparison
import Canon.Lemmas.Crystal.Global.Final
import Canon.Lemmas.Crystal.Global.Step
import Canon.Lemmas.Crystal.Global.TypeATwo
import Canon.Lemmas.Crystal.Loop.Output
import Canon.Lemmas.Crystal.TorusGlobal
import Canon.Lemmas.Crystal.WeightLatticeExamples
import Canon.Lemmas.QuantumGroup.Integrality
import Canon.Lemmas.QuantumGroup.LusztigCanonicalBasis.Existence
import Canon.Lemmas.QuantumGroup.LusztigPBW.Integral
import Mathlib.Tactic.LinearCombination
import Canon.Lemmas.Crystal.GlobalImage
import Canon.Lemmas.Crystal.IntegralGlobalBasis

/-!
# Tests for the global bases

Here `f` is the negative part of the quantum group of a Cartan datum `C`, and
`V(lam) = IntegrableModule W lam hlam` is the integrable highest weight module of a dominant
weight `lam` of a weight lattice `W`, with highest weight vector `u_lam = vector W lam hlam`.

* Members of the lower global basis of the negative part `f`: the unit `1`, the generators `θ_i`
  and all their divided powers `θ_i^(k)`.
* Non-members: `0`, `-1`, and the scalar multiples `a • 1` with `a ≠ 1`.  Four scalars show
  that each of the four conditions is needed: `q • 1` (class zero modulo `q`), `2 • 1` (class not
  in `B(∞)`), `(1 + q) • 1` (not fixed by the bar involution) and
  `((1 + q + q²) / (1 + q²)) • 1` (not in the form over `ℚ[q, q⁻¹]`).
* The same for the lower global basis of `V(lam)`: the members `u_lam` and `θ_i^(k) • u_lam` for
  `k ≤ ⟨h_i, lam⟩`, the non-members `0`, `-u_lam` and `a • u_lam` with `a ≠ 1`; when all
  `⟨h_i, lam⟩` vanish the global basis is `{u_lam}`.
* Lusztig's canonical basis of `V(lam)`: the members `u_lam` and `θ_i^(k) • u_lam` for
  `k ≤ ⟨h_i, lam⟩`; `0` is not a member, although `θ_i • u_lam = 0` when `⟨h_i, lam⟩ = 0`; the
  members are fixed by the bar involution and lie in the form over `ℤ[q, q⁻¹]`; among the scalar
  multiples of `u_lam` only `u_lam` is a member.
* For `𝔰𝔩₂` (a Cartan datum on a one-element index set) the lower global basis of the negative
  part is the set of all divided powers `θ^(k)`, and that of `V(lam)` is the set of the vectors
  `θ^(k) • u_lam` with `k ≤ ⟨h, lam⟩`, which has `⟨h, lam⟩ + 1` elements: `m + 1` elements for the
  weight `m` of the weight lattice `ℤ`.  The members form a basis over `ℚ(q)`.  For `𝔰𝔩₂` the
  canonical basis of `V(lam)` is the same set, and so the canonical bases and the lower global
  bases coincide.
* Rank two.  For two different indices `i`, `j` of any Cartan datum the products
  `θ_i^(a) θ_j^(b)` of divided powers are members of the lower global basis of the negative part.
  In type `A₂` the members `θ_0^(2) θ_1` and `θ_1 θ_0^(2)` have different classes in `B(∞)`, and
  their sum `θ_0 θ_1 θ_0` (the quantum Serre relation) is not a member, although it lies in the
  form over `ℚ[q, q⁻¹]` and in `L(∞)` and is fixed by the bar involution.  The monomial
  `f̃_0 f̃_1 f̃_0 1` has the class of the member `θ_1 θ_0^(2)` without being equal to it.
* Every Cartan datum.  Membership in the lower global bases through the crystals `B(∞)` and
  `B(lam)`, sets of classes in `L(∞) / q L(∞)` and `L(lam) / q L(lam)`; each member of `B(∞)` and
  of `B(lam)` is the class of exactly one member.  Lusztig's canonical bases of the negative part
  and of `V(lam)` are the lower global bases; the lower global basis of the negative part is a
  basis of Lusztig's integral form over `ℤ[q, q⁻¹]`, almost orthonormal, with fixed signs, and in
  finite type its members are congruent modulo `q` to the PBW monomials of a longest word; the
  lower global basis of `V(lam)` is the set of the nonzero vectors `G • u_lam`.  The lower global
  bases are bases over `ℚ(q)` of the negative part and of `V(lam)`, and Lusztig's canonical basis
  of `V(lam)` is a basis of `V(lam)` over `ℚ(q)`.
* Finite type.  The lower global basis of `V(lam)`, which is its canonical basis, contains a
  lowest weight vector: a member killed by every `F_j`.
* The form over `ℤ[q, q⁻¹]`.  The members of the lower global basis of the negative part lie in
  Lusztig's integral form `A_f`, and the lower global basis is the set obtained with `A_f` in the
  place of the form over `ℚ[q, q⁻¹]`: the global crystal basis of `A_f`.
* The root lattice form.  The lower global basis and the canonical basis of `V(lam)` are those of
  its root lattice form `IntegrableModule.RootForm C n`, `n i = ⟨h_i, lam⟩`, and every family `n`
  arises from a dominant weight of the standard weight lattice.
-/

namespace QuantumGroup

namespace GlobalBasisSanity

open scoped Pointwise

variable {I : Type*} (C : CartanDatum I)

/-- The unit `1` belongs to the lower global basis of the negative part. -/
theorem one_mem_globalBasis : (1 : LusztigAlgebraB C) ∈ LusztigAlgebraB.globalBasis C :=
  (LusztigAlgebraB.mem_globalBasis_iff C).mpr
    ⟨one_mem _, Crystal.mem_monomialSpan_self (LusztigAlgebraB.kashiwaraF C) 1, map_one _,
      LusztigAlgebraB.mk_one_mem_monomialResidues C⟩

/-- Every divided power `θ_i^(k) = θ_i^k / [k]_{q_i}!` belongs to the lower global basis of the
negative part. -/
theorem dividedPower_theta_mem_globalBasis (i : I) (k : ℕ) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (LusztigAlgebraB.theta C i) k ∈ LusztigAlgebraB.globalBasis C :=
  (LusztigAlgebraB.mem_globalBasis_iff C).mpr
    ⟨Algebra.subset_adjoin ⟨i, k, rfl⟩, LusztigAlgebraB.dividedPower_theta_mem_monomialSpan C i k,
      LusztigAlgebraB.bar_dividedPower_theta C i k,
      LusztigAlgebraB.mk_dividedPower_theta_mem_monomialResidues C i k⟩

/-- Every generator `θ_i` belongs to the lower global basis of the negative part. -/
theorem theta_mem_globalBasis (i : I) :
    LusztigAlgebraB.theta C i ∈ LusztigAlgebraB.globalBasis C := by
  have h := dividedPower_theta_mem_globalBasis C i 1
  rwa [dividedPower_one] at h

/-- `0` does not belong to the lower global basis. -/
theorem zero_not_mem_globalBasis : (0 : LusztigAlgebraB C) ∉ LusztigAlgebraB.globalBasis C :=
  fun h => Crystal.zero_not_mem_monomialResidues (LusztigAlgebraB.kashiwaraF C) 1
    (LusztigAlgebraB.mk_mem_crystalImage_of_mem_globalBasis h)

/-- Among the scalar multiples of `1` only `1` itself belongs to the lower global basis. -/
theorem smul_one_mem_globalBasis_iff (a : RatFunc ℚ) :
    a • (1 : LusztigAlgebraB C) ∈ LusztigAlgebraB.globalBasis C ↔ a = 1 := by
  constructor
  · intro h
    obtain ⟨h1, -, h3, h4⟩ := (LusztigAlgebraB.mem_globalBasis_iff C).mp h
    obtain ⟨y, hy, hay⟩ := (LusztigAlgebraB.mk_smul_one_mem_crystalImage_iff C a).mp h4
    have h5 := eq_rat_of_mem_laurentSubalgebra
      ((LusztigAlgebraB.smul_one_mem_integralForm_iff C _ a).mp h1)
      ((LusztigAlgebraB.bar_smul_one_eq_iff C a).mp h3) (c := 1) hy (by rw [map_one, hay])
    rw [h5, map_one]
  · rintro rfl
    rw [one_smul]
    exact one_mem_globalBasis C

/-- `-1` does not belong to the lower global basis: the signs of its members are fixed. -/
theorem neg_one_not_mem_globalBasis : (-1 : LusztigAlgebraB C) ∉ LusztigAlgebraB.globalBasis C := by
  intro h
  have h1 : (-1 : RatFunc ℚ) • (1 : LusztigAlgebraB C) ∈ LusztigAlgebraB.globalBasis C := by
    rwa [neg_smul, one_smul]
  have h2 := (smul_one_mem_globalBasis_iff C (-1)).mp h1
  norm_num at h2

/-- `q • 1` does not belong to the lower global basis: its class modulo `q L(∞)` is zero. -/
theorem X_smul_one_not_mem_globalBasis :
    (RatFunc.X : RatFunc ℚ) • (1 : LusztigAlgebraB C) ∉ LusztigAlgebraB.globalBasis C := by
  intro h
  have h2 := (smul_one_mem_globalBasis_iff C _).mp h
  exact ratFunc_X_pow_ne_one (n := 1) one_ne_zero (by rw [pow_one, h2])

/-- `2 • 1` does not belong to the lower global basis: its class modulo `q L(∞)` is not in
`B(∞)`. -/
theorem two_smul_one_not_mem_globalBasis :
    (2 : RatFunc ℚ) • (1 : LusztigAlgebraB C) ∉ LusztigAlgebraB.globalBasis C := by
  intro h
  have h2 := (smul_one_mem_globalBasis_iff C _).mp h
  norm_num at h2

/-- `(1 + q) • 1` does not belong to the lower global basis: it lies in the form over
`ℚ[q, q⁻¹]` and has the class of `1` modulo `q L(∞)`, but the bar involution sends it to
`(1 + q⁻¹) • 1`. -/
theorem one_add_X_smul_one_not_mem_globalBasis :
    (1 + RatFunc.X : RatFunc ℚ) • (1 : LusztigAlgebraB C) ∉ LusztigAlgebraB.globalBasis C := by
  intro h
  have h2 := (smul_one_mem_globalBasis_iff C _).mp h
  exact RatFunc.X_ne_zero (add_eq_left.mp h2)

/-- `((1 + q + q²) / (1 + q²)) • 1` does not belong to the lower global basis: it is fixed by
the bar involution and has the class of `1` modulo `q L(∞)`, but its coefficient is not a Laurent
polynomial in `q`. -/
theorem symmetric_quotient_smul_one_not_mem_globalBasis :
    ((1 + RatFunc.X + RatFunc.X ^ 2) / (1 + RatFunc.X ^ 2) : RatFunc ℚ) •
      (1 : LusztigAlgebraB C) ∉ LusztigAlgebraB.globalBasis C :=
  fun h => symmetricQuotient_ne_one ((smul_one_mem_globalBasis_iff C _).mp h)

/-! ### The lower global basis of `V(lam)` -/

section Module

open IntegrableModule

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P]
variable (W : WeightLattice C P) (lam : P) (hlam : W.IsDominant lam)

/-- The highest weight vector `u_lam` belongs to the lower global basis of `V(lam)`. -/
theorem vector_mem_globalBasis : vector W lam hlam ∈ globalBasis W lam hlam := by
  rw [globalBasis_eq]
  exact RootFormGlobal.vector_mem_globalBasis C (labels W lam)

/-- The vectors `θ_i^(k) • u_lam` with `k ≤ ⟨h_i, lam⟩` belong to the lower global basis of
`V(lam)`. -/
theorem dividedPower_smul_vector_mem_globalBasis (i : I) {k : ℕ}
    (hk : (k : ℤ) ≤ W.coroot i lam) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (LusztigAlgebraB.theta C i) k • vector W lam hlam ∈ globalBasis W lam hlam := by
  rw [globalBasis_eq]
  exact RootFormGlobal.dividedPower_smul_vector_mem_globalBasis C (labels W lam) i
    ((le_labels_iff W hlam i k).mpr hk)

/-- `0` does not belong to the lower global basis of `V(lam)`. -/
theorem zero_not_mem_globalBasis_module :
    (0 : IntegrableModule W lam hlam) ∉ globalBasis W lam hlam := by
  rw [globalBasis_eq]
  exact RootFormGlobal.zero_not_mem_globalBasis_module C (labels W lam)

/-- The vectors `θ_i^(k) • u_lam` with `k > ⟨h_i, lam⟩` vanish, so they do not belong to the lower
global basis of `V(lam)`. -/
theorem dividedPower_smul_vector_not_mem_globalBasis (i : I) {k : ℕ}
    (hk : W.coroot i lam < k) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (LusztigAlgebraB.theta C i) k • vector W lam hlam ∉ globalBasis W lam hlam := by
  rw [globalBasis_eq]
  exact RootFormGlobal.dividedPower_smul_vector_not_mem_globalBasis C (labels W lam) i
    (Nat.lt_of_not_ge fun h => not_le.mpr hk ((le_labels_iff W hlam i k).mp h))

/-- Among the scalar multiples of the highest weight vector only `u_lam` itself belongs to the
lower global basis of `V(lam)`. -/
theorem smul_vector_mem_globalBasis_iff (a : RatFunc ℚ) :
    a • vector W lam hlam ∈ globalBasis W lam hlam ↔ a = 1 := by
  rw [globalBasis_eq]
  exact RootFormGlobal.smul_vector_mem_globalBasis_iff C (labels W lam) a

/-- `-u_lam` does not belong to the lower global basis of `V(lam)`: the signs of its members are
fixed. -/
theorem neg_vector_not_mem_globalBasis : -vector W lam hlam ∉ globalBasis W lam hlam := by
  rw [globalBasis_eq]
  exact RootFormGlobal.neg_vector_not_mem_globalBasis C (labels W lam)

/-- `q • u_lam` does not belong to the lower global basis of `V(lam)`: its class modulo
`q L(lam)` is zero. -/
theorem X_smul_vector_not_mem_globalBasis :
    (RatFunc.X : RatFunc ℚ) • vector W lam hlam ∉ globalBasis W lam hlam := by
  rw [globalBasis_eq]
  exact RootFormGlobal.X_smul_vector_not_mem_globalBasis C (labels W lam)

/-- `2 • u_lam` does not belong to the lower global basis of `V(lam)`: its class modulo
`q L(lam)` is not in `B(lam)`. -/
theorem two_smul_vector_not_mem_globalBasis :
    (2 : RatFunc ℚ) • vector W lam hlam ∉ globalBasis W lam hlam := by
  rw [globalBasis_eq]
  exact RootFormGlobal.two_smul_vector_not_mem_globalBasis C (labels W lam)

/-- `(1 + q) • u_lam` does not belong to the lower global basis of `V(lam)`: the bar involution
sends it to `(1 + q⁻¹) • u_lam`. -/
theorem one_add_X_smul_vector_not_mem_globalBasis :
    (1 + RatFunc.X : RatFunc ℚ) • vector W lam hlam ∉ globalBasis W lam hlam := by
  rw [globalBasis_eq]
  exact RootFormGlobal.one_add_X_smul_vector_not_mem_globalBasis C (labels W lam)

/-- `((1 + q + q²) / (1 + q²)) • u_lam` does not belong to the lower global basis of `V(lam)`: it
is fixed by the bar involution and has the class of `u_lam` modulo `q L(lam)`, but its coefficient
is not a Laurent polynomial in `q`. -/
theorem symmetric_quotient_smul_vector_not_mem_globalBasis :
    ((1 + RatFunc.X + RatFunc.X ^ 2) / (1 + RatFunc.X ^ 2) : RatFunc ℚ) • vector W lam hlam ∉
      globalBasis W lam hlam := by
  rw [globalBasis_eq]
  exact RootFormGlobal.symmetric_quotient_smul_vector_not_mem_globalBasis C (labels W lam)

/-- For a weight `lam` killed by all simple coroots the module `V(lam)` is the line spanned by
`u_lam` and its lower global basis is `{u_lam}`. -/
theorem globalBasis_eq_of_eq_zero (h0 : ∀ i, W.coroot i lam = 0) :
    globalBasis W lam hlam = {vector W lam hlam} := by
  rw [globalBasis_eq]
  exact RootFormGlobal.globalBasis_eq_of_eq_zero C (labels W lam) fun i => by
    rw [labels, h0 i, Int.toNat_zero]

/-! ### Lusztig's canonical basis of `V(lam)` -/

/-- The highest weight vector `u_lam` belongs to Lusztig's canonical basis of `V(lam)`. -/
theorem vector_mem_canonicalBasis : vector W lam hlam ∈ canonicalBasis W lam hlam := by
  rw [canonicalBasis_eq]
  exact RootFormGlobal.vector_mem_canonicalBasis C (labels W lam)

/-- `θ_i • u_lam` belongs to Lusztig's canonical basis of `V(lam)` when `⟨h_i, lam⟩ ≥ 1`. -/
theorem theta_smul_vector_mem_canonicalBasis (i : I) (hi : 1 ≤ W.coroot i lam) :
    LusztigAlgebraB.theta C i • vector W lam hlam ∈ canonicalBasis W lam hlam := by
  rw [canonicalBasis_eq]
  exact RootFormGlobal.theta_smul_vector_mem_canonicalBasis C (labels W lam) i
    ((le_labels_iff W hlam i 1).mpr (by rw [Nat.cast_one]; exact hi))

/-- The vectors `θ_i^(k) • u_lam` with `k ≤ ⟨h_i, lam⟩` belong to Lusztig's canonical basis of
`V(lam)`. -/
theorem dividedPower_smul_vector_mem_canonicalBasis (i : I) {k : ℕ}
    (hk : (k : ℤ) ≤ W.coroot i lam) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (LusztigAlgebraB.theta C i) k • vector W lam hlam ∈ canonicalBasis W lam hlam := by
  rw [canonicalBasis_eq]
  exact RootFormGlobal.dividedPower_smul_vector_mem_canonicalBasis C (labels W lam) i
    ((le_labels_iff W hlam i k).mpr hk)

/-- `0` does not belong to Lusztig's canonical basis of `V(lam)`. -/
theorem zero_not_mem_canonicalBasis :
    (0 : IntegrableModule W lam hlam) ∉ canonicalBasis W lam hlam :=
  fun h => h.1 rfl

/-- When `⟨h_i, lam⟩ = 0` the vector `θ_i • u_lam` vanishes: the element `θ_i` of the canonical
basis of `f` gives no element of the canonical basis of `V(lam)`. -/
theorem theta_smul_vector_not_mem_canonicalBasis (i : I) (hi : W.coroot i lam = 0) :
    LusztigAlgebraB.theta C i • vector W lam hlam ∉ canonicalBasis W lam hlam := by
  rw [canonicalBasis_eq]
  exact RootFormGlobal.theta_smul_vector_not_mem_canonicalBasis C (labels W lam) i (by
    rw [labels, hi, Int.toNat_zero])

/-- The members of Lusztig's canonical basis of `V(lam)` are fixed by the bar involution. -/
theorem bar_eq_of_mem_canonicalBasis {x : IntegrableModule W lam hlam}
    (hx : x ∈ canonicalBasis W lam hlam) : bar W lam hlam x = x :=
  RootFormGlobal.bar_eq_of_mem_canonicalBasis C (labels W lam) hx

/-- The members of Lusztig's canonical basis of `V(lam)` lie in the form of `V(lam)` over
`ℤ[q, q⁻¹]`. -/
theorem mem_integralForm_of_mem_canonicalBasis {x : IntegrableModule W lam hlam}
    (hx : x ∈ canonicalBasis W lam hlam) : x ∈ integralForm W lam hlam :=
  RootFormGlobal.mem_integralForm_of_mem_canonicalBasis C (labels W lam) hx

/-- Among the scalar multiples of the highest weight vector only `u_lam` itself belongs to
Lusztig's canonical basis of `V(lam)`. -/
theorem smul_vector_mem_canonicalBasis_iff (a : RatFunc ℚ) :
    a • vector W lam hlam ∈ canonicalBasis W lam hlam ↔ a = 1 := by
  rw [canonicalBasis_eq]
  exact RootFormGlobal.smul_vector_mem_canonicalBasis_iff C (labels W lam) a

/-- `-u_lam` does not belong to Lusztig's canonical basis of `V(lam)`: the signs of its members
are fixed. -/
theorem neg_vector_not_mem_canonicalBasis : -vector W lam hlam ∉ canonicalBasis W lam hlam := by
  rw [canonicalBasis_eq]
  exact RootFormGlobal.neg_vector_not_mem_canonicalBasis C (labels W lam)

/-- The vector `θ_i • u_lam` belongs to both the canonical basis and the lower global basis of
`V(lam)` when `⟨h_i, lam⟩ ≥ 1`. -/
theorem theta_smul_vector_mem_inter (i : I) (hi : 1 ≤ W.coroot i lam) :
    LusztigAlgebraB.theta C i • vector W lam hlam ∈
      canonicalBasis W lam hlam ∩ globalBasis W lam hlam := by
  rw [globalBasis_eq, canonicalBasis_eq]
  exact RootFormGlobal.theta_smul_vector_mem_inter C (labels W lam) i
    ((le_labels_iff W hlam i 1).mpr (by rw [Nat.cast_one]; exact hi))

end Module

/-! ### Rank one -/

section RankOne

variable {I : Type*} [Unique I] (C : CartanDatum I)

/-- In rank one the coefficient functionals `x ↦ (1, ẽ^k x)` map the `S`-span of the divided
powers into `S`. -/
theorem form_one_kashiwaraE_pow_mem_of_mem_span {R₀ : Type*} [CommRing R₀]
    {_ : Algebra R₀ (RatFunc ℚ)} (S : Subalgebra R₀ (RatFunc ℚ)) (k : ℕ) {x : LusztigAlgebraB C}
    (hx : x ∈ Submodule.span S (Set.range fun k : ℕ =>
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
        (LusztigAlgebraB.theta C default) k)) :
    LusztigAlgebraB.form C 1 ((LusztigAlgebraB.kashiwaraE C default ^ k) x) ∈ S := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, rfl⟩ := hx
    beta_reduce
    rw [LusztigAlgebraB.RankOne.form_one_kashiwaraE_pow_dividedPower_eq]
    split_ifs
    · exact one_mem S
    · exact zero_mem S
  | zero =>
    rw [map_zero, map_zero]
    exact zero_mem S
  | add x y _ _ hx hy =>
    rw [map_add, map_add]
    exact add_mem hx hy
  | smul s x _ hx =>
    have h : s • x = (s : RatFunc ℚ) • x := rfl
    rw [h, map_smul, map_smul, smul_eq_mul]
    exact mul_mem s.2 hx

/-- In rank one the coefficient functionals `x ↦ (1, ẽ^k x)` intertwine the bar involutions of
`f` and of `ℚ(q)`. -/
theorem form_one_kashiwaraE_pow_bar (k : ℕ) (x : LusztigAlgebraB C) :
    LusztigAlgebraB.form C 1
        ((LusztigAlgebraB.kashiwaraE C default ^ k) (LusztigAlgebraB.bar C x)) =
      ratFuncBar (LusztigAlgebraB.form C 1 ((LusztigAlgebraB.kashiwaraE C default ^ k) x)) := by
  have hx : x ∈ Submodule.span (RatFunc ℚ) (Set.range fun n : ℕ =>
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
        (LusztigAlgebraB.theta C default) n) := by
    rw [LusztigAlgebraB.RankOne.span_dividedPower]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, rfl⟩ := hx
    beta_reduce
    rw [LusztigAlgebraB.bar_dividedPower_theta,
      LusztigAlgebraB.RankOne.form_one_kashiwaraE_pow_dividedPower_eq]
    split_ifs
    · rw [map_one]
    · rw [map_zero]
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, map_add, hx, hy, map_add, map_add, map_add]
  | smul a x _ hx =>
    rw [LusztigAlgebraB.bar_smul, map_smul, map_smul, hx, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul, map_mul]

/-- For `𝔰𝔩₂`, that is for a Cartan datum on a one-element index set, the lower global basis
of the negative part is the set of the divided powers `θ^(k)`. -/
theorem globalBasis_eq_of_unique :
    LusztigAlgebraB.globalBasis C = Set.range fun k : ℕ =>
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
        (LusztigAlgebraB.theta C default) k := by
  ext G
  constructor
  · intro h
    obtain ⟨h1, -, h3, h4⟩ := (LusztigAlgebraB.mem_globalBasis_iff C).mp h
    obtain ⟨m, hm⟩ := LusztigAlgebraB.RankOne.exists_sub_mem_of_mk_mem_crystalImage C h4
    refine ⟨m, ?_⟩
    symm
    rw [← sub_eq_zero]
    refine LusztigAlgebraB.RankOne.eq_zero_of_form_one_kashiwaraE_pow_eq_zero C fun k => ?_
    obtain ⟨y, hy, hxy⟩ := LusztigAlgebraB.form_one_kashiwaraE_pow_of_mem_smul C default k hm
    rw [map_sub, map_sub, LusztigAlgebraB.RankOne.form_one_kashiwaraE_pow_dividedPower_eq] at hxy ⊢
    have hA := form_one_kashiwaraE_pow_mem_of_mem_span C _ k
      (RootFormGlobal.mem_span_dividedPower_of_mem_integralForm C _ (X_mem_laurentSubalgebra ℚ)
        (inv_X_mem_laurentSubalgebra ℚ) h1)
    have hbar : ratFuncBar (LusztigAlgebraB.form C 1
        ((LusztigAlgebraB.kashiwaraE C default ^ k) G)) =
        LusztigAlgebraB.form C 1 ((LusztigAlgebraB.kashiwaraE C default ^ k) G) := by
      rw [← form_one_kashiwaraE_pow_bar, h3]
    have h5 := eq_rat_of_mem_laurentSubalgebra hA hbar (c := if m = k then 1 else 0) hy (by
      rw [← hxy]
      split_ifs <;> simp)
    rw [h5]
    split_ifs <;> simp
  · rintro ⟨k, rfl⟩
    exact dividedPower_theta_mem_globalBasis C default k

/-- For `𝔰𝔩₂`, the lower global basis of the negative part is linearly independent over
`ℚ(q)`. -/
theorem linearIndependent_globalBasis_of_unique :
    LinearIndependent (RatFunc ℚ)
      (fun G : LusztigAlgebraB.globalBasis C => (G : LusztigAlgebraB C)) :=
  (LusztigAlgebraB.RankOne.linearIndependent_dividedPower C).linearIndepOn_id'
    (globalBasis_eq_of_unique C).symm

/-- For `𝔰𝔩₂`, the lower global basis of the negative part spans it over `ℚ(q)`. -/
theorem span_globalBasis_of_unique :
    Submodule.span (RatFunc ℚ) (LusztigAlgebraB.globalBasis C) = ⊤ := by
  rw [globalBasis_eq_of_unique]
  exact LusztigAlgebraB.RankOne.span_dividedPower C

/-- The comparison of Lusztig's canonical basis with Kashiwara's lower global basis, for the
negative part of `𝔰𝔩₂`: the two are the same set. -/
theorem canonicalBasis_eq_globalBasis_of_unique :
    LusztigAlgebraB.canonicalBasis C = LusztigAlgebraB.globalBasis C := by
  rw [LusztigAlgebraB.RankOne.canonicalBasis_eq, globalBasis_eq_of_unique]

section RankOneModule

open IntegrableModule

variable {I : Type*} [Unique I] {C : CartanDatum I} {P : Type*} [AddCommGroup P]
variable (W : WeightLattice C P) (lam : P) (hlam : W.IsDominant lam)

/-- For `𝔰𝔩₂`, that is for a Cartan datum on a one-element index set, the lower global basis
of `V(lam)` is the set of the vectors `θ^(k) • u_lam` with `k ≤ ⟨h, lam⟩`. -/
theorem globalBasis_module_eq_of_unique :
    globalBasis W lam hlam = (fun k : ℕ =>
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
        (LusztigAlgebraB.theta C default) k • vector W lam hlam) ''
      {k | (k : ℤ) ≤ W.coroot default lam} := by
  ext x
  rw [globalBasis_eq, RootFormGlobal.globalBasis_module_eq_of_unique C (labels W lam)]
  exact exists_congr fun k => and_congr (le_labels_iff W hlam default k) Iff.rfl

/-- For `𝔰𝔩₂`, the lower global basis of `V(lam)` has `⟨h, lam⟩ + 1` elements. -/
theorem ncard_globalBasis_module_of_unique :
    ((globalBasis W lam hlam).ncard : ℤ) = W.coroot default lam + 1 := by
  have h : (RootForm.globalBasis C (labels W lam)).ncard = labels W lam default + 1 := by
    rw [RootFormGlobal.globalBasis_module_eq_of_unique C (labels W lam), Set.InjOn.ncard_image]
    · rw [show {k | k ≤ labels W lam default} = ((Finset.Iic (labels W lam default) : Finset ℕ) :
        Set ℕ) from (Finset.coe_Iic _).symm, Set.ncard_coe_finset, Nat.card_Iic]
    · intro k hk m _ hkm
      by_contra hne
      exact RootForm.mk_dividedPower_theta_smul_vector_ne C (labels W lam) default hk hne
        (congrArg _ hkm)
  have h2 : (globalBasis W lam hlam).ncard = labels W lam default + 1 := by
    rw [globalBasis_eq]
    exact h
  rw [h2, Nat.cast_add, Nat.cast_one, natCast_labels W hlam]

/-- For `𝔰𝔩₂` with the weight lattice `ℤ`, on which the simple coroot is the identity, the lower
global basis of `V(m)`, `m ≥ 0`, has `m + 1` elements. -/
theorem typeAOne_ncard_globalBasis (m : ℤ) (hm : WeightLattice.typeAOne.IsDominant m) :
    ((globalBasis WeightLattice.typeAOne m hm).ncard : ℤ) = m + 1 :=
  ncard_globalBasis_module_of_unique WeightLattice.typeAOne m hm

/-- For `𝔰𝔩₂`, the lower global basis of `V(lam)` spans it over `ℚ(q)`. -/
theorem span_globalBasis_module_of_unique :
    Submodule.span (RatFunc ℚ) (globalBasis W lam hlam) = ⊤ := by
  rw [globalBasis_eq]
  exact RootFormGlobal.span_globalBasis_module_of_unique C (labels W lam)

/-- For `𝔰𝔩₂`, Lusztig's canonical basis of `V(lam)` is the set of the vectors `θ^(k) • u_lam`
with `k ≤ ⟨h, lam⟩`. -/
theorem canonicalBasis_module_eq_of_unique :
    canonicalBasis W lam hlam = (fun k : ℕ =>
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
        (LusztigAlgebraB.theta C default) k • vector W lam hlam) ''
      {k | (k : ℤ) ≤ W.coroot default lam} := by
  ext x
  rw [canonicalBasis_eq, RootFormGlobal.canonicalBasis_module_eq_of_unique C (labels W lam)]
  exact exists_congr fun k => and_congr (le_labels_iff W hlam default k) Iff.rfl

/-- The comparison of Lusztig's canonical basis with Kashiwara's lower global basis, for the
modules `V(lam)` of `𝔰𝔩₂`: the two are the same set. -/
theorem canonicalBasis_module_eq_globalBasis_of_unique :
    canonicalBasis W lam hlam = globalBasis W lam hlam := by
  rw [canonicalBasis_module_eq_of_unique, globalBasis_module_eq_of_unique]

end RankOneModule

end RankOne

/-! ### Rank two -/

section RankTwo

variable {I : Type*} (C : CartanDatum I)

/-- For two different indices `i`, `j` the products `θ_i^(a) θ_j^(b)` of divided powers belong to
the lower global basis of the negative part: they are the monomials `f̃_i^a f̃_j^b 1`, they are
fixed by the bar involution, and `ẽ_j^b ẽ_i^a` sends them to `1`. -/
theorem dividedPower_mul_dividedPower_mem_globalBasis {i j : I} (h : j ≠ i) (a b : ℕ) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (LusztigAlgebraB.theta C i) a *
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d j)
          (LusztigAlgebraB.theta C j) b ∈ LusztigAlgebraB.globalBasis C :=
  LusztigAlgebraB.dividedPower_mul_dividedPower_mem_globalBasis C h a b

/-- For two different indices `i`, `j` both products `θ_i θ_j` and `θ_j θ_i` belong to the lower
global basis of the negative part. -/
theorem theta_mul_theta_mem_globalBasis {i j : I} (h : j ≠ i) :
    LusztigAlgebraB.theta C i * LusztigAlgebraB.theta C j ∈ LusztigAlgebraB.globalBasis C ∧
      LusztigAlgebraB.theta C j * LusztigAlgebraB.theta C i ∈ LusztigAlgebraB.globalBasis C :=
  ⟨LusztigAlgebraB.theta_mul_theta_mem_globalBasis C h,
    LusztigAlgebraB.theta_mul_theta_mem_globalBasis C h.symm⟩

/-- In type `A₂` (the quantum group of `𝔰𝔩₃`) the elements `θ_0^(2) θ_1` and `θ_1 θ_0^(2)` belong
to the lower global basis, and their classes modulo `q L(∞)` are two different members of
`B(∞)`. -/
theorem typeA_two_dividedPower_mul_theta_mem_globalBasis :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (LusztigAlgebraB.theta (CartanDatum.typeA 2) 0) 2 *
        LusztigAlgebraB.theta (CartanDatum.typeA 2) 1 ∈
        LusztigAlgebraB.globalBasis (CartanDatum.typeA 2) ∧
      LusztigAlgebraB.theta (CartanDatum.typeA 2) 1 *
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (LusztigAlgebraB.theta (CartanDatum.typeA 2) 0) 2 ∈
        LusztigAlgebraB.globalBasis (CartanDatum.typeA 2) ∧
      (Submodule.Quotient.mk
          (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (LusztigAlgebraB.theta (CartanDatum.typeA 2) 0) 2 *
          LusztigAlgebraB.theta (CartanDatum.typeA 2) 1) :
        LusztigAlgebraB (CartanDatum.typeA 2) ⧸
          (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice (CartanDatum.typeA 2)) ≠
        Submodule.Quotient.mk
          (LusztigAlgebraB.theta (CartanDatum.typeA 2) 1 *
            dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
              (LusztigAlgebraB.theta (CartanDatum.typeA 2) 0) 2) :=
  ⟨LusztigAlgebraB.typeA_two_dividedPower_mul_theta_mem_globalBasis,
    LusztigAlgebraB.typeA_two_theta_mul_dividedPower_mem_globalBasis,
    LusztigAlgebraB.typeA_two_mk_dividedPower_mul_theta_ne⟩

/-- In type `A₂` the quantum Serre relation reads `θ_0 θ_1 θ_0 = θ_0^(2) θ_1 + θ_1 θ_0^(2)`.
This element lies in the form over `ℚ[q, q⁻¹]` and in `L(∞)` and is fixed by the bar involution,
but it does not belong to the lower global basis: its class modulo `q L(∞)` is the sum of two
different members of `B(∞)`. -/
theorem typeA_two_theta_mul_theta_mul_theta_not_mem_globalBasis :
    LusztigAlgebraB.theta (CartanDatum.typeA 2) 0 * LusztigAlgebraB.theta (CartanDatum.typeA 2) 1 *
          LusztigAlgebraB.theta (CartanDatum.typeA 2) 0 =
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (LusztigAlgebraB.theta (CartanDatum.typeA 2) 0) 2 *
          LusztigAlgebraB.theta (CartanDatum.typeA 2) 1 +
        LusztigAlgebraB.theta (CartanDatum.typeA 2) 1 *
          dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (LusztigAlgebraB.theta (CartanDatum.typeA 2) 0) 2 ∧
      LusztigAlgebraB.theta (CartanDatum.typeA 2) 0 *
          LusztigAlgebraB.theta (CartanDatum.typeA 2) 1 *
          LusztigAlgebraB.theta (CartanDatum.typeA 2) 0 ∈
        LusztigAlgebraB.rationalForm (CartanDatum.typeA 2) ∧
      LusztigAlgebraB.theta (CartanDatum.typeA 2) 0 *
          LusztigAlgebraB.theta (CartanDatum.typeA 2) 1 *
          LusztigAlgebraB.theta (CartanDatum.typeA 2) 0 ∈
        LusztigAlgebraB.crystalLattice (CartanDatum.typeA 2) ∧
      LusztigAlgebraB.bar (CartanDatum.typeA 2)
          (LusztigAlgebraB.theta (CartanDatum.typeA 2) 0 *
            LusztigAlgebraB.theta (CartanDatum.typeA 2) 1 *
            LusztigAlgebraB.theta (CartanDatum.typeA 2) 0) =
        LusztigAlgebraB.theta (CartanDatum.typeA 2) 0 *
          LusztigAlgebraB.theta (CartanDatum.typeA 2) 1 *
          LusztigAlgebraB.theta (CartanDatum.typeA 2) 0 ∧
      LusztigAlgebraB.theta (CartanDatum.typeA 2) 0 *
          LusztigAlgebraB.theta (CartanDatum.typeA 2) 1 *
          LusztigAlgebraB.theta (CartanDatum.typeA 2) 0 ∉
        LusztigAlgebraB.globalBasis (CartanDatum.typeA 2) :=
  ⟨LusztigAlgebraB.typeA_two_theta_mul_theta_mul_theta,
    LusztigAlgebraB.typeA_two_theta_mul_theta_mul_theta_mem.1,
    LusztigAlgebraB.typeA_two_theta_mul_theta_mul_theta_mem.2.1,
    LusztigAlgebraB.typeA_two_theta_mul_theta_mul_theta_mem.2.2,
    LusztigAlgebraB.typeA_two_theta_mul_theta_mul_theta_not_mem_globalBasis⟩

/-- In type `A₂` the monomial `f̃_0 f̃_1 f̃_0 1` is congruent modulo `q L(∞)` to the member
`θ_1 θ_0^(2)` of the lower global basis without being equal to it: the member of the lower global
basis with a given class in `B(∞)` need not be a monomial in Kashiwara's operators. -/
theorem typeA_two_mk_kashiwaraF_monomial_eq_mk :
    (Submodule.Quotient.mk (LusztigAlgebraB.kashiwaraF (CartanDatum.typeA 2) 0
          (LusztigAlgebraB.kashiwaraF (CartanDatum.typeA 2) 1
            (LusztigAlgebraB.kashiwaraF (CartanDatum.typeA 2) 0 1))) :
        LusztigAlgebraB (CartanDatum.typeA 2) ⧸
          (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice (CartanDatum.typeA 2)) =
        Submodule.Quotient.mk
          (LusztigAlgebraB.theta (CartanDatum.typeA 2) 1 *
            dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
              (LusztigAlgebraB.theta (CartanDatum.typeA 2) 0) 2) ∧
      LusztigAlgebraB.kashiwaraF (CartanDatum.typeA 2) 0
          (LusztigAlgebraB.kashiwaraF (CartanDatum.typeA 2) 1
            (LusztigAlgebraB.kashiwaraF (CartanDatum.typeA 2) 0 1)) ≠
        LusztigAlgebraB.theta (CartanDatum.typeA 2) 1 *
          dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (LusztigAlgebraB.theta (CartanDatum.typeA 2) 0) 2 :=
  LusztigAlgebraB.typeA_two_mk_kashiwaraF_monomial_eq_mk

end RankTwo

/-! ### Every Cartan datum -/

section General

variable {I : Type*} (C : CartanDatum I)

/-- The members of the lower global basis of the negative part, through the crystal `B(∞)`: an
element `G` is a member exactly when it lies in the form over `ℚ[q, q⁻¹]`, is fixed by the bar
involution and lies in `L(∞)` with its class in `L(∞) / q L(∞)` a member of `B(∞)`. -/
theorem mem_globalBasis_iff_crystal (G : LusztigAlgebraB C) :
    G ∈ LusztigAlgebraB.globalBasis C ↔ G ∈ LusztigAlgebraB.rationalForm C ∧
      LusztigAlgebraB.bar C G = G ∧ ∃ x : LusztigAlgebraB.crystalLattice C,
        (x : LusztigAlgebraB C) = G ∧ Submodule.Quotient.mk x ∈ LusztigAlgebraB.crystal C := by
  constructor
  · rintro ⟨h1, -, h3, h4⟩
    exact ⟨h1, h3, h4⟩
  · rintro ⟨h1, h3, x, rfl, hx⟩
    exact ⟨h1, x.2, h3, x, rfl, hx⟩

/-- For every Cartan datum, each member `b` of `B(∞)` is the class in `L(∞) / q L(∞)` of exactly
one member `G(b)` of the lower global basis of the negative part. -/
theorem existsUnique_mem_globalBasis {b : ↥(LusztigAlgebraB.crystalLattice C) ⧸
      Submodule.comap (LusztigAlgebraB.crystalLattice C).subtype
        ((RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C)}
    (hb : b ∈ LusztigAlgebraB.crystal C) :
    ∃! G : LusztigAlgebraB.crystalLattice C,
      (G : LusztigAlgebraB C) ∈ LusztigAlgebraB.globalBasis C ∧ Submodule.Quotient.mk G = b := by
  refine Crystal.existsUnique_mk_eq_of_image_toAmbient (fun G hG => hG.2.1) ?_ hb
  rw [LusztigAlgebraB.image_toAmbient_crystal]
  exact (global_basis_existence_of_globalInv (IntegrableModule.RootForm.loopOutput C)
    (LusztigAlgebraB.toSubmodule_rationalForm_le_iSup C) (LusztigAlgebraB.globalInv C)
    (IntegrableModule.RootForm.globalInv C)).2.1

/-- For every Cartan datum, Lusztig's canonical basis of the negative part and Kashiwara's lower
global basis are the same set. -/
theorem canonicalBasis_eq_globalBasis :
    LusztigAlgebraB.canonicalBasis C = LusztigAlgebraB.globalBasis C :=
  LusztigAlgebraB.canonicalBasis_eq_globalBasis (IntegrableModule.RootForm.loopOutput C)
    (LusztigAlgebraB.globalInv C)

/-- For every Cartan datum, the lower global basis of the negative part is a canonical basis up
to signs: a basis over `ℤ[q, q⁻¹]` of Lusztig's integral form (the subring generated by the
divided powers over `ℤ[q, q⁻¹]`, smaller than the form over `ℚ[q, q⁻¹]` of the definition), fixed
by the bar involution and almost orthonormal for Lusztig's form. -/
theorem isCanonicalBasisUpToSign_globalBasis :
    LusztigAlgebraB.IsCanonicalBasisUpToSign C (LusztigAlgebraB.globalBasis C) :=
  LusztigAlgebraB.isCanonicalBasisUpToSign_globalBasis C

/-- The signs of the members of the lower global basis are fixed: the negative of a member is
not a member. -/
theorem neg_not_mem_globalBasis {G : LusztigAlgebraB C} (hG : G ∈ LusztigAlgebraB.globalBasis C) :
    -G ∉ LusztigAlgebraB.globalBasis C := by
  intro hG'
  have hLI := (global_basis_existence_of_globalInv (IntegrableModule.RootForm.loopOutput C)
    (LusztigAlgebraB.toSubmodule_rationalForm_le_iSup C) (LusztigAlgebraB.globalInv C)
    (IntegrableModule.RootForm.globalInv C)).2.2.2.2.1
  have hne : (⟨-G, hG'⟩ : LusztigAlgebraB.globalBasis C) ≠ ⟨G, hG⟩ := by
    intro h
    have h1 : -G = G := congrArg Subtype.val h
    have h2 : (2 : RatFunc ℚ) • G = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← h1]
      exact neg_add_cancel G
    rw [(smul_eq_zero.mp h2).resolve_left two_ne_zero] at hG
    exact zero_not_mem_globalBasis C hG
  have h3 : -(-G) ∈ Submodule.span (RatFunc ℚ)
      ((fun G : LusztigAlgebraB.globalBasis C => (G : LusztigAlgebraB C)) '' {⟨G, hG⟩}ᶜ) :=
    Submodule.neg_mem _ (Submodule.subset_span ⟨⟨-G, hG'⟩, hne, rfl⟩)
  rw [neg_neg] at h3
  exact hLI.notMem_span ⟨G, hG⟩ h3

/-- In finite type, for a reduced word `w` of the longest element, every member of the lower
global basis of the negative part is congruent to one PBW monomial of `w` modulo `q` times the
`ℤ[q]`-span of the PBW monomials of `w`. -/
theorem exists_pbwMonomial_sub_mem_of_mem_globalBasis [Fintype I] [DecidableEq I]
    (hC : C.IsFiniteType) {w : List I}
    (hw : C.IsLongestWord w) {G : LusztigAlgebraB C} (hG : G ∈ LusztigAlgebraB.globalBasis C) :
    ∃ p ∈ LusztigAlgebraB.pbwMonomials C w,
      G - p ∈ Submodule.span (Algebra.adjoin ℤ {(RatFunc.X : RatFunc ℚ)})
        ((fun x => (RatFunc.X : RatFunc ℚ) • x) '' LusztigAlgebraB.pbwMonomials C w) :=
  LusztigAlgebraB.exists_pbwMonomial_sub_mem_of_mem_globalBasis hC hw hG

/-- For every Cartan datum the lower global basis of the negative part is a basis over `ℚ(q)`:
its members are linearly independent and span the negative part. -/
theorem linearIndependent_and_span_globalBasis :
    LinearIndependent (RatFunc ℚ)
        (fun G : LusztigAlgebraB.globalBasis C => (G : LusztigAlgebraB C)) ∧
      Submodule.span (RatFunc ℚ) (LusztigAlgebraB.globalBasis C) = ⊤ :=
  (global_basis_existence_of_globalInv (IntegrableModule.RootForm.loopOutput C)
    (LusztigAlgebraB.toSubmodule_rationalForm_le_iSup C) (LusztigAlgebraB.globalInv C)
    (IntegrableModule.RootForm.globalInv C)).2.2.2.2.imp_right And.left

/-- Every member of the lower global basis of the negative part lies in Lusztig's integral form
`A_f` over `ℤ[q, q⁻¹]`, which is smaller than the form over `ℚ[q, q⁻¹]` of the definition. -/
theorem mem_integralForm_of_mem_globalBasis {G : LusztigAlgebraB C}
    (hG : G ∈ LusztigAlgebraB.globalBasis C) : G ∈ LusztigAlgebraB.integralForm C :=
  LusztigAlgebraB.mem_integralForm_of_mem_globalBasis (IntegrableModule.RootForm.loopOutput C)
    (LusztigAlgebraB.globalInv C) hG

/-- The lower global basis through the integral form: the same set is obtained when the form
`A_f` over `ℤ[q, q⁻¹]` takes the place of the form over `ℚ[q, q⁻¹]`.  An element `G` is a member
exactly when it lies in `A_f` and in `L(∞)`, is fixed by the bar involution, and has its class in
`L(∞) / q L(∞)` in `B(∞)`. -/
theorem mem_globalBasis_iff_integralForm (G : LusztigAlgebraB C) :
    G ∈ LusztigAlgebraB.globalBasis C ↔ G ∈ LusztigAlgebraB.integralForm C ∧
      G ∈ LusztigAlgebraB.crystalLattice C ∧ LusztigAlgebraB.bar C G = G ∧
      ∃ x : LusztigAlgebraB.crystalLattice C,
        (x : LusztigAlgebraB C) = G ∧ Submodule.Quotient.mk x ∈ LusztigAlgebraB.crystal C :=
  ⟨fun h => ⟨mem_integralForm_of_mem_globalBasis C h, h.2⟩,
    fun h => ⟨LusztigAlgebraB.mem_rationalForm_of_mem_integralForm C h.1, h.2⟩⟩

/-- The lower global basis of the negative part is the global crystal basis of the integral form
`A_f`, the set defined with the form over `ℤ[q, q⁻¹]`. -/
theorem globalBasis_eq_integralGlobalBasis :
    LusztigAlgebraB.globalBasis C = LusztigAlgebraB.integralGlobalBasis C :=
  (LusztigAlgebraB.integralGlobalBasis_eq_globalBasis C).symm

section GeneralModule

open IntegrableModule

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P]
variable (W : WeightLattice C P) (lam : P) (hlam : W.IsDominant lam)

/-- The members of the lower global basis of `V(lam)`, through the crystal `B(lam)`: a vector `G`
is a member exactly when it lies in the form over `ℚ[q, q⁻¹]`, is fixed by the bar involution and
lies in `L(lam)` with its class in `L(lam) / q L(lam)` a member of `B(lam)`. -/
theorem mem_globalBasis_module_iff_crystal (G : IntegrableModule W lam hlam) :
    G ∈ globalBasis W lam hlam ↔ G ∈ rationalForm W lam hlam ∧ bar W lam hlam G = G ∧
      ∃ x : crystalLattice W lam hlam, (x : IntegrableModule W lam hlam) = G ∧
        Submodule.Quotient.mk x ∈ crystal W lam hlam := by
  constructor
  · rintro ⟨h1, -, h3, h4⟩
    exact ⟨h1, h3, h4⟩
  · rintro ⟨h1, h3, x, rfl, hx⟩
    exact ⟨h1, x.2, h3, x, rfl, hx⟩

/-- For every Cartan datum and every dominant weight `lam`, each member `b` of `B(lam)` is the
class in `L(lam) / q L(lam)` of exactly one member `G(b)` of the lower global basis of
`V(lam)`. -/
theorem existsUnique_mem_globalBasis_module
    {b : ↥(crystalLattice W lam hlam) ⧸ Submodule.comap (crystalLattice W lam hlam).subtype
      ((RatFunc.X : RatFunc ℚ) • crystalLattice W lam hlam)}
    (hb : b ∈ crystal W lam hlam) :
    ∃! G : crystalLattice W lam hlam,
      (G : IntegrableModule W lam hlam) ∈ globalBasis W lam hlam ∧
        Submodule.Quotient.mk G = b := by
  rw [globalBasis_eq]
  exact crystal_induction W lam hlam
    (motive := fun L B => ∀ b ∈ B, ∃! G : L,
      (G : IntegrableModule W lam hlam) ∈ RootForm.globalBasis C (labels W lam) ∧
        Submodule.Quotient.mk G = b)
    (fun _ hb => RootFormGlobal.existsUnique_mem_globalBasis_module C (labels W lam) hb) b hb

/-- For every Cartan datum and every dominant weight `lam`, Lusztig's canonical basis of `V(lam)`
and Kashiwara's lower global basis of `V(lam)` are the same set. -/
theorem canonicalBasis_module_eq_globalBasis :
    canonicalBasis W lam hlam = globalBasis W lam hlam := by
  rw [globalBasis_eq, canonicalBasis_eq]
  exact RootFormGlobal.canonicalBasis_module_eq_globalBasis C (labels W lam)

/-- The lower global basis of `V(lam)` is the set of the nonzero vectors `G • u_lam`, for `G` in
the lower global basis of the negative part. -/
theorem globalBasis_module_eq_smul_vector :
    globalBasis W lam hlam =
      {x | x ≠ 0 ∧ ∃ G ∈ LusztigAlgebraB.globalBasis C, x = G • vector W lam hlam} := by
  rw [globalBasis_eq]
  exact RootFormGlobal.globalBasis_module_eq_smul_vector C (labels W lam)

/-- For every Cartan datum and every dominant weight `lam` the lower global basis of `V(lam)` is
a basis over `ℚ(q)`: its members are linearly independent and span `V(lam)`. -/
theorem linearIndependent_and_span_globalBasis_module :
    LinearIndependent (RatFunc ℚ)
        (fun G : globalBasis W lam hlam => (G : IntegrableModule W lam hlam)) ∧
      Submodule.span (RatFunc ℚ) (globalBasis W lam hlam) = ⊤ := by
  rw [globalBasis_eq]
  exact RootFormGlobal.linearIndependent_and_span_globalBasis_module C (labels W lam)

/-- For every Cartan datum and every dominant weight `lam`, the members of Lusztig's canonical
basis of `V(lam)` are linearly independent over `ℚ(q)`. -/
theorem linearIndependent_canonicalBasis_module :
    LinearIndependent (RatFunc ℚ)
      (fun x : canonicalBasis W lam hlam => (x : IntegrableModule W lam hlam)) := by
  rw [canonicalBasis_eq]
  exact RootFormGlobal.linearIndependent_canonicalBasis_module C (labels W lam)

/-- For every Cartan datum and every dominant weight `lam`, Lusztig's canonical basis of `V(lam)`
spans `V(lam)` over `ℚ(q)`: with the linear independence, it is a basis of `V(lam)`. -/
theorem span_canonicalBasis_module :
    Submodule.span (RatFunc ℚ) (canonicalBasis W lam hlam) = ⊤ := by
  rw [canonicalBasis_eq]
  exact RootFormGlobal.span_canonicalBasis_module C (labels W lam)

end GeneralModule

end General

/-! ### Finite type: a lowest weight vector -/

section Extremal

open IntegrableModule

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {P : Type*} [AddCommGroup P]
variable (W : WeightLattice C P) (lam : P) (hlam : W.IsDominant lam)

/-- In finite type the canonical basis of `V(lam)`, which is the lower global basis, contains a
lowest weight vector (Kamnitzer and Tingley, Comment 5.10): one of its members is killed by
every `F_j`. -/
theorem exists_mem_canonicalBasis_forall_uq_F_smul_eq_zero (hC : C.IsFiniteType) :
    ∃ b : IntegrableModule W lam hlam, b ∈ globalBasis W lam hlam ∧
      b ∈ canonicalBasis W lam hlam ∧
      ∀ j, Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        W.torusDatum j • b = 0 := by
  obtain ⟨b, hb, hF⟩ :=
    RootFormGlobal.exists_mem_globalBasis_forall_opF_eq_zero C (labels W lam) hC
  have hb' : b ∈ globalBasis W lam hlam := by
    rw [globalBasis_eq]
    exact hb
  refine ⟨b, hb', ?_, fun j => ?_⟩
  · rw [canonicalBasis_module_eq_globalBasis]
    exact hb'
  · change Carrier.torusRep W lam hlam _ b = 0
    rw [Carrier.torusRep, rep_F]
    exact hF j

end Extremal

/-! ### The root lattice form

The same space with the torus generated by the `K_i` alone is the root lattice form
`IntegrableModule.RootForm C n` of `V(lam)`, with `n i = ⟨h_i, lam⟩`; its lower global basis and
its canonical basis are those of `V(lam)`. -/

section RootLatticeForm

open IntegrableModule

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P]
variable (W : WeightLattice C P) (lam : P) (hlam : W.IsDominant lam)

/-- The lower global basis of `V(lam)` is the lower global basis of the root lattice form of
`V(lam)`. -/
theorem globalBasis_eq_rootForm :
    globalBasis W lam hlam = RootForm.globalBasis C (labels W lam) :=
  globalBasis_eq W lam hlam

/-- Lusztig's canonical basis of `V(lam)` is the canonical basis of the root lattice form of
`V(lam)`. -/
theorem canonicalBasis_eq_rootForm :
    canonicalBasis W lam hlam = RootForm.canonicalBasis C (labels W lam) :=
  canonicalBasis_eq W lam hlam

/-- Every root lattice form is a module `V(lam)`: every family `n` of natural numbers is the
family of the numbers `⟨h_i, lam⟩` of a dominant weight `lam` of the standard weight lattice of
the Cartan datum, and the lower global basis and the canonical basis of the root lattice form
`IntegrableModule.RootForm C n` are then those of `V(lam)`. -/
theorem exists_globalBasis_eq_rootForm (C : CartanDatum I) (n : I → ℕ) :
    ∃ (lam : ((I → ℤ) →₀ ℤ) × (I →₀ ℤ)) (hlam : (WeightLattice.standard C).IsDominant lam),
      labels (WeightLattice.standard C) lam = n ∧
        globalBasis (WeightLattice.standard C) lam hlam =
          RootForm.globalBasis C (labels (WeightLattice.standard C) lam) ∧
        canonicalBasis (WeightLattice.standard C) lam hlam =
          RootForm.canonicalBasis C (labels (WeightLattice.standard C) lam) :=
  ⟨(Finsupp.single (fun i => (n i : ℤ)) 1, 0),
    (WeightLattice.standard_isDominant_iff C _).mpr fun i => Int.natCast_nonneg (n i),
    funext fun i => by rw [labels, WeightLattice.standard_coroot_apply, Int.toNat_natCast],
    globalBasis_eq (WeightLattice.standard C) _ _, canonicalBasis_eq (WeightLattice.standard C) _ _⟩

end RootLatticeForm

end GlobalBasisSanity

end QuantumGroup
