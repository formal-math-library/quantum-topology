import Canon.Lemmas.ComplementaryLemmas.FlatDegeneration.QuantumTorus
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# The quantum torus at a root of unity as a Poisson order

Let `ζ` be an element of a field `K` of characteristic zero with `ζ ^ N = 1`. The quantum torus over
`K[T;T⁻¹]` of a finitely generated group `E` degenerates flatly at `T = ζ`, see
`ComplementaryLemmas.FlatDegeneration.exists_quantumTorus`. The lifts of this degeneration are linear over
`K`, its fibre at `T = ζ` is a finite module over the group algebra, and the derivation that belongs
to a generator `a` of the group algebra is `e b ↦ (2 ω(a, b) / N) e (N a + b)`.

## Main results

* `ComplementaryLemmas.FlatDegeneration.exists_quantumTorus_root`: the degeneration with these properties.
-/

open LaurentPolynomial Skein Skein.QuantumTorus ComplementaryLemmas.FlatDegenerationAt

namespace ComplementaryLemmas.FlatDegeneration

section Finite

variable {K : Type*} [Field K]

/-- A Laurent polynomial is its value at `ζ` plus a multiple of `T - ζ`. -/
theorem sub_dvd_sub_eval₂ (ζ : Kˣ) (r : K[T;T⁻¹]) :
    (T 1 - C (ζ : K)) ∣ r - C (eval₂ (RingHom.id K) ζ r) := by
  induction r using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, add_sub_add_comm]; exact dvd_add hp hq
  | C_mul_T n a =>
    obtain ⟨q, hq⟩ := isUnit_T (R := K) 1
    obtain ⟨z, hz⟩ : ∃ z : K[T;T⁻¹]ˣ, z = Units.map C.toMonoidHom ζ := ⟨_, rfl⟩
    have hzn (m : ℤ) : ((z ^ m : K[T;T⁻¹]ˣ) : K[T;T⁻¹]) = C ((ζ ^ m : Kˣ) : K) := by
      rw [hz, ← map_zpow]
      rfl
    obtain ⟨g, hg, -⟩ := exists_zpow_sub_one_eq (q * z⁻¹) n
    refine ⟨C a * (z ^ n : K[T;T⁻¹]ˣ) * (z⁻¹ : K[T;T⁻¹]ˣ) * g, ?_⟩
    have h₁ := hzn 1
    rw [zpow_one, zpow_one] at h₁
    rw [mul_zpow, inv_zpow, Units.val_mul, Units.val_mul, val_zpow hq] at hg
    rw [eval₂_C_mul_T, RingHom.id_apply, map_mul, ← hzn, ← h₁, ← hq]
    linear_combination C a * ((z ^ n : K[T;T⁻¹]ˣ) : K[T;T⁻¹]) * hg -
      C a * T n * (z ^ n).mul_inv + C a * ((z ^ n : K[T;T⁻¹]ˣ) : K[T;T⁻¹]) * g * z.mul_inv

variable {E : Type*} [AddCommGroup E] {ω : E →+ E →+ ℤ} {q : K[T;T⁻¹]ˣ}
  (F : _root_.FlatDegenerationAt K[T;T⁻¹] (QuantumTorus K[T;T⁻¹] q ω) (AddMonoidAlgebra K E))

/-- The fibre at the root of unity is a finite module over the group algebra. -/
theorem exists_finset_toAtRoot [Module.Finite ℤ E] {ζ : K} (hq : (q : K[T;T⁻¹]) = T 1)
    (hFq : F.q = T 1) (hζ : F.ζ = C ζ)
    (hF : ∀ (c : K) (a : E), F.toQuotient (.single a c) =
      Ideal.Quotient.mk _ ((C c : K[T;T⁻¹]) • e q ω (F.N • a))) :
    ∃ s : Finset (AtRoot F), ∀ x, ∃ c : AtRoot F → AddMonoidAlgebra K E,
      x = ∑ y ∈ s, toAtRoot F (F.toQuotient (c y)) * y := by
  classical
  have hζN : ζ ^ F.N = 1 := by
    have h := F.ζ_pow
    rw [hζ, ← map_pow, ← map_one C] at h
    exact (C : K →+* K[T;T⁻¹]).injective h
  obtain ⟨z, rfl⟩ : IsUnit ζ := IsUnit.of_pow_eq_one hζN (Nat.one_le_iff_ne_zero.mp F.one_le_N)
  let π : QuantumTorus K[T;T⁻¹] q ω →+* AtRoot F := (toAtRoot F).comp (Ideal.Quotient.mk _)
  -- a Laurent polynomial acts by its value
  have hπ (r : K[T;T⁻¹]) (x : QuantumTorus K[T;T⁻¹] q ω) :
      π (r • x) = π ((C (eval₂ (RingHom.id K) z r) : K[T;T⁻¹]) • x) := by
    obtain ⟨g, hg⟩ := sub_dvd_sub_eval₂ z r
    refine Ideal.Quotient.eq.mpr ?_
    rw [← sub_smul, hg, mul_smul]
    exact mem_span_algebraMap.mpr ⟨g • x, by rw [hFq, hζ]⟩
  let H : AddSubgroup E := (nsmulAddMonoidHom F.N : E →+ E).range
  have hfg : AddGroup.FG E := Module.Finite.iff_addGroup_fg.mp inferInstance
  have hH : Finite (E ⧸ H) := by
    refine AddCommGroup.finite_of_fg_isAddTorsion _ fun x => ?_
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨F.N, F.one_le_N, (QuotientAddGroup.eq_zero_iff _).mpr ⟨a, rfl⟩⟩
  have hr (a : E) : ∃ b, a = F.N • b + (QuotientAddGroup.mk a : E ⧸ H).out := by
    obtain ⟨b, hb⟩ := QuotientAddGroup.eq.mp (Quotient.out_eq (QuotientAddGroup.mk a : E ⧸ H))
    have hb' : F.N • b = -(QuotientAddGroup.mk a : E ⧸ H).out + a := hb
    exact ⟨b, by rw [hb', neg_add_eq_sub, sub_add_cancel]⟩
  refine ⟨(Set.finite_range fun c : E ⧸ H => π (e q ω c.out)).toFinset, fun x => ?_⟩
  obtain ⟨y, rfl⟩ : ∃ y, π y = x := by
    obtain ⟨w, rfl⟩ := toAtRoot_surjective F x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective w
    exact ⟨y, rfl⟩
  induction y using induction_smul_e with
  | zero => exact ⟨0, by simp⟩
  | add x y hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨d, hd⟩ := hy
    exact ⟨c + d, by simp [hc, hd, add_mul, Finset.sum_add_distrib]⟩
  | smul_e r a =>
    obtain ⟨b, hb⟩ := hr a
    obtain ⟨a', ha', hb⟩ : ∃ a', π (e q ω a') ∈ Set.range (fun c : E ⧸ H => π (e q ω c.out)) ∧
        a = F.N • b + a' := ⟨_, ⟨_, rfl⟩, hb⟩
    refine ⟨Pi.single (π (e q ω a')) (.single b (eval₂ (RingHom.id K) z r)), ?_⟩
    rw [Finset.sum_eq_single (π (e q ω a'))
      (fun y _ hy => by rw [Pi.single_eq_of_ne hy, map_zero, map_zero, zero_mul])
      fun h => absurd ((Set.Finite.mem_toFinset _).mpr ha') h, Pi.single_eq_same, hF]
    change _ = π _ * π _
    have hω : ω (F.N • b) a' = F.N * ω b a' := by simp
    have hzN : z ^ F.N = 1 := Units.ext hζN
    have hz : ((z ^ (F.N * ω b a') : Kˣ) : K) = 1 := by
      rw [zpow_mul, zpow_natCast, hzN, one_zpow, Units.val_one]
    rw [← map_mul, smul_mul_assoc, e_mul_e, ← hb, ← mul_smul, hω, val_zpow hq, hπ, eq_comm, hπ,
      eval₂_C_mul_T, hz, mul_one, RingHom.id_apply]

end Finite

/-- The quantum torus over `K[T;T⁻¹]` of a finitely generated group gives a Poisson order at every
`ζ ∈ K` with `ζ ^ N = 1`: the lifts are linear over `K`, the fibre at `ζ` is a finite module over
the group algebra, and the derivation of a generator `a` of the group algebra is
`e b ↦ (2 ω(a, b) / N) e (N a + b)`. -/
theorem exists_quantumTorus_root {K : Type*} [Field K] [CharZero K] {N : ℕ} (hN : N ≠ 0) {ζ : K}
    (hζ : ζ ^ N = 1) {E : Type*} [AddCommGroup E] [Module.Finite ℤ E]
    (hE : Function.Injective fun a : E => N • a) {ω : E →+ E →+ ℤ} (hω : ∀ a b, ω b a = -ω a b)
    {q : K[T;T⁻¹]ˣ} (hq : (q : K[T;T⁻¹]) = T 1) :
    ∃ F : _root_.FlatDegenerationAt K[T;T⁻¹] (QuantumTorus K[T;T⁻¹] q ω) (AddMonoidAlgebra K E),
      F.q = T 1 ∧ F.N = N ∧ F.ζ = C ζ ∧ (∀ a, F.reduceOne (e q ω a) = .single a 1) ∧
      (∀ (c : K) (a : E), F.toQuotient (.single a c) =
        Ideal.Quotient.mk _ ((C c : K[T;T⁻¹]) • e q ω (N • a))) ∧
      (∀ (a b : E) (c d : K), F.bracket (.single a c) (.single b d) =
        .single (a + b) (2 * (ω a b : K) * (c * d))) ∧
      (∀ (c : K) y, F.lift ((C c : K[T;T⁻¹]) • y) = (C c : K[T;T⁻¹]) • F.lift y) ∧
      (∃ s : Finset (AtRoot F), ∀ x, ∃ c : AtRoot F → AddMonoidAlgebra K E,
        x = ∑ y ∈ s, toAtRoot F (F.toQuotient (c y)) * y) ∧
      ∀ a b, F.derivation (.single a 1) (Ideal.Quotient.mk _ (e q ω b)) =
        Ideal.Quotient.mk _ ((C (2 * ω a b / N : K) : K[T;T⁻¹]) • e q ω (N • a + b)) := by
  obtain ⟨F, h₁, rfl, h₃, h₄, h₅, h₆, hl⟩ := exists_quantumTorus_lift hN hζ hE hω hq
  refine ⟨F, h₁, rfl, h₃, h₄, h₅, h₆, fun c y => ?_, exists_finset_toAtRoot F hq h₁ h₃ h₅,
    fun a b => ?_⟩
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    change F.lift (Ideal.Quotient.mk _ ((C c : K[T;T⁻¹]) • x)) = _
    induction x using induction_smul_e with
    | zero => simp
    | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, map_add, map_add, smul_add]
    | smul_e r a =>
      induction r using LaurentPolynomial.induction_on' with
      | add p q hp hq =>
        rw [add_smul, smul_add, map_add, map_add, hp, hq, map_add, map_add, smul_add]
      | C_mul_T n d => rw [hl, ← mul_smul, ← mul_assoc, ← map_mul, hl, ← mul_smul, ← mul_assoc,
          ← map_mul]
  · have he (a : E) : F.lift (Ideal.Quotient.mk _ (e q ω a)) = e q ω a := by simpa using hl 1 0 a
    have hN' : (C (F.N : K)⁻¹ : K[T;T⁻¹]) * F.N = 1 := by
      rw [← map_natCast C, ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN), map_one]
    obtain ⟨x, hx, x', hx'⟩ := exists_zpow_sub_one_eq (q ^ F.N) (ω a b)
    obtain ⟨y, hy, y', hy'⟩ := exists_zpow_sub_one_eq (q ^ F.N) (-ω a b)
    have ht : F.t = F.N * ((q ^ F.N : K[T;T⁻¹]ˣ) - 1) := by
      rw [F.t_eq, h₁, ← hq, nsmul_eq_mul, Units.val_pow_eq_pow_val]
    have h₇ : ω (F.N • a) b = F.N * ω a b := by simp
    have h₈ : ω b (F.N • a) = F.N * -ω a b := by simp [hω a b]
    refine (derivation_eq _ (c := (C (F.N : K)⁻¹ * (x - y)) • e q ω (F.N • a + b)) ?_).trans ?_
    · rw [h₅, map_one, one_smul, he, he, e_mul_e, e_mul_e, add_comm b, ← sub_smul, ← mul_smul, h₇,
        h₈, zpow_mul, zpow_mul, zpow_natCast, ht]
      congr 1
      linear_combination hx - hy - ((q ^ F.N : K[T;T⁻¹]ˣ) - 1 : K[T;T⁻¹]) * (x - y) * hN'
    · rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, ← sub_smul]
      refine mem_span_algebraMap.mpr
        ⟨(C (F.N : K)⁻¹ * C (F.N : K)⁻¹ * (x' - y')) • e q ω (F.N • a + b), ?_⟩
      rw [← mul_smul, ht, div_eq_mul_inv, map_mul, map_mul, map_ofNat, map_intCast]
      congr 1
      rw [Int.cast_neg] at hy'
      linear_combination C (F.N : K)⁻¹ * (hx' - hy') -
        C (F.N : K)⁻¹ * ((q ^ F.N : K[T;T⁻¹]ˣ) - 1 : K[T;T⁻¹]) * (x' - y') * hN'

end ComplementaryLemmas.FlatDegeneration
