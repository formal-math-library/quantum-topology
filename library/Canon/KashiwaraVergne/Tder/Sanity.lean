import Canon.KashiwaraVergne.Tder
import Canon.Lemmas.KashiwaraVergne.Tder
import Canon.Lemmas.KashiwaraVergne.Bch
import Canon.Lemmas.KashiwaraVergne.JacCocycle
import Canon.Lemmas.KashiwaraVergne.JacNatural
import Canon.Algebra.Lie.TangentialDerivation.Completed.Sanity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for tangential derivations, the divergence and the cocycle `j`

* `KV.tder`: the tuples `r = (y, 0)`, `t = (y, x)` and `([x, y], 0)` of the source belong to
  it, `(x, 0)` and `(y², 0)` do not; for every `n`, the operator `KV.tupleDer a` of a tuple in it
  is a derivation with `x_k ↦ [x_k, a_k]` that preserves Lie series, a tuple in it is determined
  by its derivation, every tangential derivation given by Lie series comes from it, and it is
  closed under the bracket of derivations; in one variable it is zero. Its tuples are the elements
  of `FreeLieAlgebra.completion.tangentialDerivations`, one tuple for each derivation.
* `KV.div`: the values on `r`, `t`, `([x, y], 0)` and `(0, [x, y])`, the cocycle property for
  every `n`, and the closure of the tuples of divergence zero under the bracket.
* `KV.jac`: it vanishes at `0`, `r` and `t`, equals the divergence when the derivation kills
  the divergence, starts as `div u + (u · div u) / 2`, for `u = ([x, y], 0)` the cyclic
  word `xyxy` has coefficient `1` in `j(exp u)`, it vanishes exactly when `div u` does, and
  it satisfies the cocycle condition `j(g h) = j(g) + g · j(h)` on commuting elements and
  along one-parameter subgroups, with `j(exp 2u) = j(exp u) + exp u · j(exp u)` and
  `j(g⁻¹) = -g⁻¹ · j(g)`; the cocycle condition for all `g`, `h`, whose composite is again
  the exponential of a tuple in `tder_n`, the independence of the tuple, the rule for the
  simplicial and coproduct maps, and Proposition 5.3 of the source for a monomial.
-/

namespace KV.Tder.Sanity

open Finset

/-! ### Tangential derivations -/

/-- The tuple `r = (y, 0)` of the source is a tangential derivation. -/
theorem r_mem_tder : (![Ass.gen 1, 0] : Fin 2 → Ass ℚ (Fin 2)) ∈ tder ℚ 2 := by
  refine KV.mem_tder_iff.mpr fun k => ?_
  fin_cases k
  · exact ⟨KV.gen_mem_lie 1, by simp [Ass.coeff_gen]⟩
  · exact ⟨(lie ℚ (Fin 2)).zero_mem', by simp⟩

/-- The tuple `t = (y, x)` of the source is a tangential derivation. -/
theorem t_mem_tder : (![Ass.gen 1, Ass.gen 0] : Fin 2 → Ass ℚ (Fin 2)) ∈ tder ℚ 2 := by
  refine KV.mem_tder_iff.mpr fun k => ?_
  fin_cases k
  · exact ⟨KV.gen_mem_lie 1, by simp [Ass.coeff_gen]⟩
  · exact ⟨KV.gen_mem_lie 0, by simp [Ass.coeff_gen]⟩

/-- The tuple `([x, y], 0)` is a tangential derivation. -/
theorem commutator_mem_tder :
    (![Ass.gen 0 * Ass.gen 1 - Ass.gen 1 * Ass.gen 0, 0] : Fin 2 → Ass ℚ (Fin 2)) ∈ tder ℚ 2 := by
  refine KV.mem_tder_iff.mpr fun k => ?_
  fin_cases k
  · exact ⟨KV.mul_sub_mul_mem_lie (KV.gen_mem_lie 0) (KV.gen_mem_lie 1),
      by simp [Ass.coeff_gen_mul, Ass.coeff_gen]⟩
  · exact ⟨(lie ℚ (Fin 2)).zero_mem', by simp⟩

/-- The tuple `(x, 0)` is not in `tder_2`: its first member contains the term `x`. (Its
derivation is zero, as `[x, x] = 0`.) -/
theorem gen_self_not_mem_tder : (![Ass.gen 0, 0] : Fin 2 → Ass ℚ (Fin 2)) ∉ tder ℚ 2 := by
  intro h
  have h0 := (KV.mem_tder_iff.mp h 0).2
  simp [Ass.coeff_gen] at h0

/-- The tuple `(y², 0)` is not in `tder_2`: `y²` is not a Lie series. -/
theorem sq_not_mem_tder :
    (![Ass.gen 1 * Ass.gen 1, 0] : Fin 2 → Ass ℚ (Fin 2)) ∉ tder ℚ 2 := by
  intro h
  have h0 := KV.coeff_replicate_of_mem_lie (KV.mem_tder_iff.mp h 0).1 1 (k := 2) (by norm_num)
  simp [List.replicate, Ass.coeff_gen_mul, Ass.coeff_gen] at h0

/-- Definition 3.1 of the source for a tuple `a` in `tder_n`: the operator `u = tupleDer a` sends
each generator `x_k` to `[x_k, a_k]`, satisfies the derivation rule, and maps Lie series to Lie
series. So it restricts to a derivation of `lie_n` with `u(x_k) = [x_k, a_k]`, the tangential
derivation of the tuple. -/
theorem tupleDer_of_mem_tder (n : ℕ) (a : Fin n → Ass ℚ (Fin n)) (ha : a ∈ tder ℚ n) :
    (∀ k, tupleDer a (Ass.gen k) = Ass.gen k * a k - a k * Ass.gen k) ∧
      (∀ f g, tupleDer a (f * g) = f * tupleDer a g + tupleDer a f * g) ∧
      ∀ f ∈ lie ℚ (Fin n), tupleDer a f ∈ lie ℚ (Fin n) :=
  ⟨KV.tupleDer_gen a, KV.tupleDer_mul a,
    fun _ hf => KV.tupleDer_mem_lie (fun k => (KV.mem_tder_iff.mp ha k).1) hf⟩

/-- A tuple in `tder_n` is determined by its tangential derivation. -/
theorem eq_of_tupleDer_eq (n : ℕ) (a b : Fin n → Ass ℚ (Fin n)) (ha : a ∈ tder ℚ n)
    (hb : b ∈ tder ℚ n) (h : tupleDer a = tupleDer b) : a = b :=
  KV.tupleDer_injOn_tder ha hb h

/-- Every derivation `x_k ↦ [x_k, a_k]` with Lie series `a_k` is the tangential derivation of
a tuple in `tder_n`. -/
theorem exists_mem_tder (n : ℕ) (a : Fin n → Ass ℚ (Fin n)) (ha : ∀ k, a k ∈ lie ℚ (Fin n)) :
    ∃ b ∈ tder ℚ n, tupleDer b = tupleDer a :=
  KV.exists_mem_tder_tupleDer_eq ha

/-- In one variable the only tangential derivation is zero. -/
theorem tder_one : tder ℚ 1 = ⊥ :=
  KV.tder_one_eq_bot

/-- Proposition 3.1 of the source on tuples: for `a`, `b` in `tder_n` with derivations `u`,
`v`, the tuple with members `u(b_k) - v(a_k) + [a_k, b_k]` lies in `tder_n`, and its
derivation is the commutator `[u, v]`. -/
theorem bracket_mem_tder (n : ℕ) (a b : Fin n → Ass ℚ (Fin n)) (ha : a ∈ tder ℚ n)
    (hb : b ∈ tder ℚ n) :
    (fun k => tupleDer a (b k) - tupleDer b (a k) + (a k * b k - b k * a k)) ∈ tder ℚ n ∧
      tupleDer (fun k => tupleDer a (b k) - tupleDer b (a k) + (a k * b k - b k * a k)) =
        tupleDer a * tupleDer b - tupleDer b * tupleDer a :=
  ⟨KV.bracket_mem_tder ha hb, (KV.tupleDer_mul_sub_mul a b).symm⟩

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- A tuple in `tder_n` gives an element of the Lie algebra of tangential derivations of the
completed free Lie algebra, `FreeLieAlgebra.completion.tangentialDerivations`: on Lie series it is
`tupleDer a`. -/
theorem exists_mem_tangentialDerivations (n : ℕ) (a : Fin n → Ass ℚ (Fin n))
    (ha : a ∈ tder ℚ n) :
    ∃ D ∈ FreeLieAlgebra.completion.tangentialDerivations ℚ (Fin n),
      ∀ f, (D f).1.1 = (tupleDer a f.1).1 := by
  have hm : ∀ f : Ass ℚ (Fin n), f ∈ lie ℚ (Fin n) ↔ f ∈ FreeLieAlgebra.completion ℚ (Fin n) :=
    fun f => Submodule.mem_iInf _
  have hl : ∀ k, a k ∈ lie ℚ (Fin n) := fun k => (KV.mem_tder_iff.mp ha k).1
  have key : ∀ f g : Ass ℚ (Fin n), tupleDer a (f * g - g * f) =
      f * tupleDer a g - tupleDer a g * f - (g * tupleDer a f - tupleDer a f * g) := fun f g => by
    rw [map_sub, KV.tupleDer_mul, KV.tupleDer_mul]
    abel
  refine ⟨⟨{ toFun := fun f => ⟨tupleDer a f.1, (hm _).1 (KV.tupleDer_mem_lie hl ((hm _).2 f.2))⟩
             map_add' := fun f g => Subtype.ext (map_add (tupleDer a) f.1 g.1)
             map_smul' := fun c f => Subtype.ext (map_smul (tupleDer a) c f.1) },
      fun f g => Subtype.ext (key f.1 g.1)⟩, ⟨fun k f hf => ?_, fun k => ?_⟩, fun f => rfl⟩
  · exact Ass.mem_degreeGE_iff.1 (KV.tupleDer_mem_degreeGE a (f := f.1) (m := k)
      (Ass.mem_degreeGE_iff.2 hf))
  · rw [show FreeLieAlgebra.completion.gen ℚ (Fin n) k =
      ⟨Ass.gen k, (hm _).1 (KV.gen_mem_lie k)⟩ from
        Subtype.ext (Subtype.ext (FreeAlgebra.toCompletion_ι ℚ (Fin n) k))]
    exact ⟨⟨a k, (hm _).1 (hl k)⟩, Subtype.ext (KV.tupleDer_gen a k)⟩

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- Conversely each of those derivations acts as `tupleDer a` for exactly one tuple `a` in
`tder_n`: so `tder_n` is that Lie algebra. -/
theorem existsUnique_mem_tder (n : ℕ)
    (D : LieDerivation ℚ (FreeLieAlgebra.completion ℚ (Fin n))
      (FreeLieAlgebra.completion ℚ (Fin n)))
    (hD : D ∈ FreeLieAlgebra.completion.tangentialDerivations ℚ (Fin n)) :
    ∃! a : Fin n → Ass ℚ (Fin n), a ∈ tder ℚ n ∧ ∀ f, (D f).1.1 = (tupleDer a f.1).1 := by
  have hg : ∀ k, (FreeLieAlgebra.completion.gen ℚ (Fin n) k).1 = (Ass.gen k : Ass ℚ (Fin n)) :=
    fun k => Subtype.ext (FreeAlgebra.toCompletion_ι ℚ (Fin n) k)
  have hb : ∀ k, ∃ b ∈ lie ℚ (Fin n), (D (FreeLieAlgebra.completion.gen ℚ (Fin n) k)).1.1 =
      (Ass.gen k * b - b * Ass.gen k).1 := fun k => by
    obtain ⟨b, hb⟩ := hD.2 k
    refine ⟨b.1, (Submodule.mem_iInf _).2 b.2, ?_⟩
    rw [hb, ← hg]
    rfl
  choose b hbl hb using hb
  obtain ⟨a, ha, h⟩ := KV.exists_mem_tder_tupleDer_eq hbl
  obtain ⟨E, hE, hEa⟩ := exists_mem_tangentialDerivations n a ha
  have hDE : D = E := FreeLieAlgebra.completion.Sanity.eq_of_apply_gen_eq hD hE fun k =>
    Subtype.ext (Subtype.ext (by rw [hEa, hb, h, hg, KV.tupleDer_gen]))
  refine ⟨a, ⟨ha, fun f => hDE ▸ hEa f⟩, fun c hc => KV.tupleDer_injOn_tder hc.1 ha ?_⟩
  refine congrArg Ass.der (funext fun k => ?_)
  have h1 := (hc.2 (FreeLieAlgebra.completion.gen ℚ (Fin n) k)).symm.trans (hDE ▸ hEa _)
  rw [hg] at h1
  rw [← KV.tupleDer_gen, ← KV.tupleDer_gen]
  exact Subtype.ext h1

/-! ### The divergence -/

/-- In two variables, `div (a, b) = tr (x (∂_x a)) + tr (y (∂_y b))`. -/
theorem div_two (a : Fin 2 → Ass ℚ (Fin 2)) :
    div a = tr.mk (Ass.gen 0 * Ass.partialDeriv 0 (a 0)) +
      tr.mk (Ass.gen 1 * Ass.partialDeriv 1 (a 1)) := by
  rw [KV.div_apply, Fin.sum_univ_two, map_add]

/-- The divergence of `r = (y, 0)` and of `t = (y, x)` vanishes. -/
theorem div_r_t :
    div (![Ass.gen 1, 0] : Fin 2 → Ass ℚ (Fin 2)) = 0 ∧
      div (![Ass.gen 1, Ass.gen 0] : Fin 2 → Ass ℚ (Fin 2)) = 0 := by
  constructor <;>
  · rw [KV.div_apply, Fin.sum_univ_two]
    simp [Ass.partialDeriv_gen]

/-- The divergence of `([x, y], 0)` is `-tr (x y)`, and that of `(0, [x, y])` is `tr (x y)`. -/
theorem div_commutator :
    div (![Ass.gen 0 * Ass.gen 1 - Ass.gen 1 * Ass.gen 0, 0] : Fin 2 → Ass ℚ (Fin 2)) =
        -tr.mk (Ass.gen 0 * Ass.gen 1) ∧
      div (![0, Ass.gen 0 * Ass.gen 1 - Ass.gen 1 * Ass.gen 0] : Fin 2 → Ass ℚ (Fin 2)) =
        tr.mk (Ass.gen 0 * Ass.gen 1) := by
  have e0 : Ass.partialDeriv 0 (Ass.gen 0 * Ass.gen 1 - Ass.gen 1 * Ass.gen 0 : Ass ℚ (Fin 2)) =
      -Ass.gen 1 := by
    rw [map_sub, Ass.partialDeriv_mul_gen, Ass.partialDeriv_mul_gen, if_neg (by decide),
      if_pos rfl, zero_sub]
  have e1 : Ass.partialDeriv 1 (Ass.gen 0 * Ass.gen 1 - Ass.gen 1 * Ass.gen 0 : Ass ℚ (Fin 2)) =
      Ass.gen 0 := by
    rw [map_sub, Ass.partialDeriv_mul_gen, Ass.partialDeriv_mul_gen, if_pos rfl,
      if_neg (by decide), sub_zero]
  constructor
  · rw [KV.div_apply, Fin.sum_univ_two]
    change tr.mk (Ass.gen 0 * Ass.partialDeriv 0
      (Ass.gen 0 * Ass.gen 1 - Ass.gen 1 * Ass.gen 0 : Ass ℚ (Fin 2)) +
      Ass.gen 1 * Ass.partialDeriv 1 (0 : Ass ℚ (Fin 2))) = _
    rw [e0, map_zero, mul_zero, add_zero]
    exact (congrArg tr.mk (mul_neg (Ass.gen 0 : Ass ℚ (Fin 2)) (Ass.gen 1))).trans (map_neg _ _)
  · rw [KV.div_apply, Fin.sum_univ_two]
    change tr.mk (Ass.gen 0 * Ass.partialDeriv 0 (0 : Ass ℚ (Fin 2)) +
      Ass.gen 1 * Ass.partialDeriv 1
        (Ass.gen 0 * Ass.gen 1 - Ass.gen 1 * Ass.gen 0 : Ass ℚ (Fin 2))) = _
    rw [e1, map_zero, mul_zero, zero_add, KV.tr.mk_mul_comm]

/-- The divergence of `([x, y], 0)` is not zero. -/
theorem div_commutator_ne_zero :
    div (![Ass.gen 0 * Ass.gen 1 - Ass.gen 1 * Ass.gen 0, 0] : Fin 2 → Ass ℚ (Fin 2)) ≠ 0 := by
  intro h
  rw [KV.div_apply, Fin.sum_univ_two] at h
  have h2 := KV.tr.apply_eq_of_mk_eq
    (Ass.coeff [0, 1] + Ass.coeff [1, 0] : Ass ℚ (Fin 2) →ₗ[ℚ] ℚ)
    (by simp [Ass.coeff_one])
    (fun a b => by simp [Ass.coeff_mul, Finset.sum_range_succ]; ring) (h.trans (map_zero _).symm)
  simp [Ass.partialDeriv_mul_gen, Ass.coeff_gen_mul, Ass.coeff_gen] at h2

/-- Proposition 3.6 of the source: the divergence is a cocycle. The derivations `u`, `v` of
tuples `a`, `b` in `tder_n` act on `tr_n`, through maps `U`, `V`, and the divergence of the
tuple of `[u, v]` is `u · div v - v · div u`. -/
theorem div_cocycle (n : ℕ) (a b : Fin n → Ass ℚ (Fin n)) (ha : a ∈ tder ℚ n)
    (hb : b ∈ tder ℚ n) :
    ∃ U V : tr ℚ (Fin n) →ₗ[ℚ] tr ℚ (Fin n),
      (∀ f, U (tr.mk f) = tr.mk (tupleDer a f)) ∧ (∀ f, V (tr.mk f) = tr.mk (tupleDer b f)) ∧
        div (fun k => tupleDer a (b k) - tupleDer b (a k) + (a k * b k - b k * a k)) =
          U (div b) - V (div a) := by
  obtain ⟨U, hU⟩ := KV.tr.exists_tupleDer_lift a
  obtain ⟨V, hV⟩ := KV.tr.exists_tupleDer_lift b
  refine ⟨U, V, hU, hV, ?_⟩
  rw [KV.div_apply b, KV.div_apply a, hU, hV]
  exact KV.div_bracket (fun k => KV.coeff_nil_of_mem_lie (KV.mem_tder_iff.mp ha k).1)
    (fun k => KV.coeff_nil_of_mem_lie (KV.mem_tder_iff.mp hb k).1)

/-- The tuples in `tder_n` of divergence zero are closed under the bracket: if `div u = 0` and
`div v = 0`, then the divergence of the tuple of `[u, v]` vanishes. -/
theorem div_bracket_eq_zero (n : ℕ) (a b : Fin n → Ass ℚ (Fin n)) (ha : a ∈ tder ℚ n)
    (hb : b ∈ tder ℚ n) (h0a : div a = 0) (h0b : div b = 0) :
    div (fun k => tupleDer a (b k) - tupleDer b (a k) + (a k * b k - b k * a k)) = 0 := by
  obtain ⟨U, V, -, -, h⟩ := div_cocycle n a b ha hb
  rw [h, h0a, h0b, map_zero, map_zero, sub_zero]

/-- The divergence under the simplicial and coproduct maps and under permutations of the
variables: if the new variable `x_i` belongs to the old variable `x_(s i)`, the divergence of
`ins s a` is the divergence of `a` with every old variable replaced by the sum of the new
variables that belong to it; `S` is this substitution on `tr`. -/
theorem div_ins_eq (m n : ℕ) (s : Fin n → Option (Fin m)) (a : Fin m → Ass ℚ (Fin m)) :
    ∃ S : tr ℚ (Fin m) →ₗ[ℚ] tr ℚ (Fin n),
      (∀ f, S (tr.mk f) = tr.mk (Ass.subst
        (fun l => ∑ i ∈ Finset.univ.filter fun i => s i = some l, Ass.gen i) f)) ∧
        div (ins s a) = S (div a) := by
  obtain ⟨S, hS⟩ := KV.tr.exists_subst_lift (K := ℚ)
    (fun l => ∑ i ∈ Finset.univ.filter fun i => s i = some l, (Ass.gen i : Ass ℚ (Fin n)))
  exact ⟨S, hS, KV.div_ins s a hS⟩

/-- The source's rule for the coproduct map `u ↦ u^{12,3}`:
`div (u^{12,3}) = (div u)(x_1 + x_2, x_3)`. -/
theorem div_coproduct (a : Fin 2 → Ass ℚ (Fin 2)) :
    ∃ S : tr ℚ (Fin 2) →ₗ[ℚ] tr ℚ (Fin 3),
      (∀ f, S (tr.mk f) = tr.mk (Ass.subst ![Ass.gen 0 + Ass.gen 1, Ass.gen 2] f)) ∧
        div (ins ![some 0, some 0, some 1] a) = S (div a) := by
  obtain ⟨S, hS, h⟩ := div_ins_eq 2 3 ![some 0, some 0, some 1] a
  refine ⟨S, fun f => ?_, h⟩
  rw [hS]
  congr 3
  funext l
  fin_cases l <;> simp [Finset.sum_filter, Fin.sum_univ_three]

/-- The linear map `S` from `tr_2` to `tr_3` is the substitution of the series `b 0`, `b 1` of
three variables for the two variables. -/
abbrev IsSubst (b : Fin 2 → Ass ℚ (Fin 3)) (S : tr ℚ (Fin 2) →ₗ[ℚ] tr ℚ (Fin 3)) : Prop :=
  ∀ f, S (tr.mk f) = tr.mk (Ass.subst b f)

/-- Proposition 3.7 of the source for two variables, `div (du) = δ (div u)`, where
`du = u^{2,3} - u^{12,3} + u^{1,23} - u^{1,2}` and
`(δ f)(x_1, x_2, x_3) = f(x_2, x_3) - f(x_1 + x_2, x_3) + f(x_1, x_2 + x_3) - f(x_1, x_2)`;
the four substitutions on `tr` are `S₁`, `S₂`, `S₃`, `S₄`. -/
theorem div_differential (a : Fin 2 → Ass ℚ (Fin 2)) :
    ∃ S₁ S₂ S₃ S₄ : tr ℚ (Fin 2) →ₗ[ℚ] tr ℚ (Fin 3),
      IsSubst ![Ass.gen 1, Ass.gen 2] S₁ ∧ IsSubst ![Ass.gen 0 + Ass.gen 1, Ass.gen 2] S₂ ∧
      IsSubst ![Ass.gen 0, Ass.gen 1 + Ass.gen 2] S₃ ∧ IsSubst ![Ass.gen 0, Ass.gen 1] S₄ ∧
        div (ins ![none, some 0, some 1] a - ins ![some 0, some 0, some 1] a +
            ins ![some 0, some 1, some 1] a - ins ![some 0, some 1, none] a) =
          S₁ (div a) - S₂ (div a) + S₃ (div a) - S₄ (div a) := by
  obtain ⟨S₁, h₁, e₁⟩ := div_ins_eq 2 3 ![none, some 0, some 1] a
  obtain ⟨S₂, h₂, e₂⟩ := div_ins_eq 2 3 ![some 0, some 0, some 1] a
  obtain ⟨S₃, h₃, e₃⟩ := div_ins_eq 2 3 ![some 0, some 1, some 1] a
  obtain ⟨S₄, h₄, e₄⟩ := div_ins_eq 2 3 ![some 0, some 1, none] a
  refine ⟨S₁, S₂, S₃, S₄, fun f => ?_, fun f => ?_, fun f => ?_, fun f => ?_, ?_⟩
  · rw [h₁]
    congr 3
    funext l
    fin_cases l <;> simp [Finset.sum_filter, Fin.sum_univ_three]
  · rw [h₂]
    congr 3
    funext l
    fin_cases l <;> simp [Finset.sum_filter, Fin.sum_univ_three]
  · rw [h₃]
    congr 3
    funext l
    fin_cases l <;> simp [Finset.sum_filter, Fin.sum_univ_three]
  · rw [h₄]
    congr 3
    funext l
    fin_cases l <;> simp [Finset.sum_filter, Fin.sum_univ_three]
  · rw [map_sub, map_add, map_sub, e₁, e₂, e₃, e₄]

/-! ### The cocycle `j` -/

/-- `j` vanishes at the identity, the exponential of the zero derivation. -/
theorem jac_zero_eq : jac (0 : Fin 2 → Ass ℚ (Fin 2)) = 0 :=
  KV.jac_zero

/-- If the derivation `u` of the tuple `a` kills `x (∂_x a_1) + y (∂_y a_2)`, whose class is
`div u`, then `j(exp u) = div u`. -/
theorem jac_eq_div (a : Fin 2 → Ass ℚ (Fin 2))
    (h : tupleDer a (Ass.gen 0 * Ass.partialDeriv 0 (a 0) +
      Ass.gen 1 * Ass.partialDeriv 1 (a 1)) = 0) : jac a = div a := by
  apply KV.jac_eq_div_of_tupleDer_eq_zero
  rw [Fin.sum_univ_two]
  exact h

/-- `j` vanishes at the exponentials of `r = (y, 0)` and of `t = (y, x)`. -/
theorem jac_r_t :
    jac (![Ass.gen 1, 0] : Fin 2 → Ass ℚ (Fin 2)) = 0 ∧
      jac (![Ass.gen 1, Ass.gen 0] : Fin 2 → Ass ℚ (Fin 2)) = 0 := by
  constructor
  · rw [KV.jac_eq_div_of_tupleDer_eq_zero, div_r_t.1]
    rw [Fin.sum_univ_two]
    simp [Ass.partialDeriv_gen]
  · rw [KV.jac_eq_div_of_tupleDer_eq_zero, div_r_t.2]
    rw [Fin.sum_univ_two]
    simp [Ass.partialDeriv_gen]

/-- The first terms `j(exp u) = div u + (u · div u) / 2 + ⋯`: for a tuple `a` whose members
start in degree `e ≥ 1` and such that `s = x (∂_x a_1) + y (∂_y a_2)` starts in degree `d`, the
rest is the class of a series that starts in degree `d + 2 e`. -/
theorem jac_first_terms (a : Fin 2 → Ass ℚ (Fin 2)) (e d : ℕ) (he : 1 ≤ e)
    (ha : ∀ k, a k ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart ℚ (Fin 2)) e)
    (hd : Ass.gen 0 * Ass.partialDeriv 0 (a 0) + Ass.gen 1 * Ass.partialDeriv 1 (a 1) ∈
      GradedCompletion.degreeGE (FreeAlgebra.gradedPart ℚ (Fin 2)) d) :
    ∃ R ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart ℚ (Fin 2)) (d + 2 * e),
      jac a = div a + (2 : ℚ)⁻¹ • tr.mk (tupleDer a (Ass.gen 0 * Ass.partialDeriv 0 (a 0) +
        Ass.gen 1 * Ass.partialDeriv 1 (a 1))) + tr.mk R := by
  have h := KV.exists_jac_eq (a := a) (d := d) he ha (by rw [Fin.sum_univ_two]; exact hd)
  rw [Fin.sum_univ_two] at h
  exact h

/-- The functional on series that adds the coefficients of the two rotations of the word
`x y x y` descends to cyclic words. -/
theorem exists_cyclic_functional :
    ∃ ψ : tr ℚ (Fin 2) →ₗ[ℚ] ℚ,
      ∀ f, ψ (tr.mk f) = Ass.coeff [0, 1, 0, 1] f + Ass.coeff [1, 0, 1, 0] f := by
  have h1 : (Ass.coeff [0, 1, 0, 1] + Ass.coeff [1, 0, 1, 0] : Ass ℚ (Fin 2) →ₗ[ℚ] ℚ) 1 = 0 := by
    simp [Ass.coeff_one]
  have hc : ∀ a b : Ass ℚ (Fin 2),
      (Ass.coeff [0, 1, 0, 1] + Ass.coeff [1, 0, 1, 0] : Ass ℚ (Fin 2) →ₗ[ℚ] ℚ) (a * b) =
      (Ass.coeff [0, 1, 0, 1] + Ass.coeff [1, 0, 1, 0] : Ass ℚ (Fin 2) →ₗ[ℚ] ℚ) (b * a) := by
    intro a b
    simp [Ass.coeff_mul, Finset.sum_range_succ]
    ring
  obtain ⟨ψ, hψ⟩ := KV.tr.exists_lift _ h1 hc
  exact ⟨ψ, fun f => by rw [hψ, LinearMap.add_apply]⟩

/-- For `u = ([x, y], 0)` the cyclic word `x y x y` has coefficient `1` in `j(exp u)`: here
`div u = -tr (x y)` and `u · div u = 2 tr (x y x y) - 2 tr (x x y y)`, which enters with the
factor `1 / 2`. -/
theorem jac_commutator (ψ : tr ℚ (Fin 2) →ₗ[ℚ] ℚ)
    (hψ : ∀ f, ψ (tr.mk f) = Ass.coeff [0, 1, 0, 1] f + Ass.coeff [1, 0, 1, 0] f) :
    ψ (jac (![Ass.gen 0 * Ass.gen 1 - Ass.gen 1 * Ass.gen 0, 0] : Fin 2 → Ass ℚ (Fin 2))) =
      1 := by
  have h01 := Ass.mul_mem_degreeGE (Ass.gen_mem_degreeGE_one (K := ℚ) (0 : Fin 2))
    (Ass.gen_mem_degreeGE_one (1 : Fin 2))
  have h10 := Ass.mul_mem_degreeGE (Ass.gen_mem_degreeGE_one (K := ℚ) (1 : Fin 2))
    (Ass.gen_mem_degreeGE_one (0 : Fin 2))
  have ha : ∀ k, (![Ass.gen 0 * Ass.gen 1 - Ass.gen 1 * Ass.gen 0, 0] :
      Fin 2 → Ass ℚ (Fin 2)) k ∈
      GradedCompletion.degreeGE (FreeAlgebra.gradedPart ℚ (Fin 2)) 2 := by
    intro k
    fin_cases k
    · exact Submodule.sub_mem _ h01 h10
    · exact Submodule.zero_mem _
  have e0 : Ass.partialDeriv 0 (Ass.gen 0 * Ass.gen 1 - Ass.gen 1 * Ass.gen 0 : Ass ℚ (Fin 2)) =
      -Ass.gen 1 := by
    rw [map_sub, Ass.partialDeriv_mul_gen, Ass.partialDeriv_mul_gen, if_neg (by decide),
      if_pos rfl, zero_sub]
  have hS : ∑ k, Ass.gen k * Ass.partialDeriv k
      ((![Ass.gen 0 * Ass.gen 1 - Ass.gen 1 * Ass.gen 0, 0] : Fin 2 → Ass ℚ (Fin 2)) k) =
      -(Ass.gen 0 * Ass.gen 1) := by
    rw [Fin.sum_univ_two]
    change Ass.gen 0 * Ass.partialDeriv 0
      (Ass.gen 0 * Ass.gen 1 - Ass.gen 1 * Ass.gen 0 : Ass ℚ (Fin 2)) +
      Ass.gen 1 * Ass.partialDeriv 1 (0 : Ass ℚ (Fin 2)) = _
    rw [e0, map_zero, mul_zero, add_zero]
    exact mul_neg (Ass.gen 0 : Ass ℚ (Fin 2)) (Ass.gen 1)
  obtain ⟨R, hR, h⟩ := KV.exists_jac_eq (e := 2) (d := 2) (by norm_num) ha
    (hS ▸ Submodule.neg_mem _ h01)
  have hR1 := Ass.mem_degreeGE_iff_coeff.mp hR [0, 1, 0, 1] (by simp)
  have hR2 := Ass.mem_degreeGE_iff_coeff.mp hR [1, 0, 1, 0] (by simp)
  rw [h, hS, KV.div_apply, hS, map_add, map_add, map_smul, hψ, hψ, hψ, hR1, hR2]
  simp [KV.tupleDer_mul, KV.tupleDer_gen, Ass.coeff_gen_mul, Ass.coeff_gen, mul_sub, sub_mul,
    mul_assoc]
  norm_num

/-- Proposition 5.2 of the source: for a tuple in `tder_n` with derivation `u`, `j(exp u)`
vanishes exactly when `div u` does. -/
theorem jac_eq_zero_iff_div (n : ℕ) (a : Fin n → Ass ℚ (Fin n)) (ha : a ∈ tder ℚ n) :
    jac a = 0 ↔ div a = 0 :=
  KV.jac_eq_zero_iff fun k => KV.coeff_nil_of_mem_lie (KV.mem_tder_iff.mp ha k).1

/-- The cocycle condition (18) of the source, `j(g h) = j(g) + g · j(h)`, on commuting elements
`g = exp u`, `h = exp v` of the group of tangential automorphisms, for which
`g h = exp (u + v)`: for tuples in `tder_n` with commuting derivations `u`, `v`,
`j(exp (u + v)) = j(exp u) + exp u · j(exp v)`, where `E` is the action of `exp u` on `tr_n`. -/
theorem jac_cocycle_of_commute (n : ℕ) (a b : Fin n → Ass ℚ (Fin n)) (ha : a ∈ tder ℚ n)
    (hb : b ∈ tder ℚ n) (h : Commute (tupleDer a) (tupleDer b)) :
    ∃ E : tr ℚ (Fin n) →ₗ[ℚ] tr ℚ (Fin n),
      (∀ f, E (tr.mk f) = tr.mk (tanExp a f)) ∧ jac (a + b) = jac a + E (jac b) := by
  obtain ⟨E, hE⟩ := KV.tr.exists_tanExp_lift a
  exact ⟨E, hE, KV.jac_add_of_commute ha hb h hE⟩

/-- The cocycle condition along a one-parameter subgroup: for a tuple with derivation `u` and
rational numbers `s`, `t`, `j(exp ((s + t) u)) = j(exp (s u)) + exp (s u) · j(exp (t u))`,
where `E` is the action of `exp (s u)` on `tr_n`. -/
theorem jac_cocycle_smul (n : ℕ) (a : Fin n → Ass ℚ (Fin n)) (s t : ℚ) :
    ∃ E : tr ℚ (Fin n) →ₗ[ℚ] tr ℚ (Fin n),
      (∀ f, E (tr.mk f) = tr.mk (tanExp (s • a) f)) ∧
        jac ((s + t) • a) = jac (s • a) + E (jac (t • a)) := by
  obtain ⟨E, hE⟩ := KV.tr.exists_tanExp_lift (s • a)
  exact ⟨E, hE, KV.jac_add_smul a s t hE⟩

/-- `j(exp 2u) = j(exp u) + exp u · j(exp u)`, where `E` is the action of `exp u` on `tr_n`. -/
theorem jac_two_smul (n : ℕ) (a : Fin n → Ass ℚ (Fin n)) :
    ∃ E : tr ℚ (Fin n) →ₗ[ℚ] tr ℚ (Fin n),
      (∀ f, E (tr.mk f) = tr.mk (tanExp a f)) ∧ jac ((2 : ℚ) • a) = jac a + E (jac a) := by
  obtain ⟨E, hE⟩ := KV.tr.exists_tanExp_lift a
  refine ⟨E, hE, ?_⟩
  have h := KV.jac_add_smul a 1 1 (E := E) (by rwa [one_smul])
  rw [one_smul] at h
  norm_num at h
  exact h

/-- Remark 5.1 of the source, `j(g⁻¹) = -g⁻¹ · j(g)`, for `g = exp u`: the inverse of `g` is
`exp (-u)`, and `E` is its action on `tr_n`. -/
theorem jac_neg (n : ℕ) (a : Fin n → Ass ℚ (Fin n)) :
    ∃ E : tr ℚ (Fin n) →ₗ[ℚ] tr ℚ (Fin n),
      (∀ f, E (tr.mk f) = tr.mk (tanExp (-a) f)) ∧ jac (-a) = -E (jac a) := by
  obtain ⟨E, hE⟩ := KV.tr.exists_tanExp_lift (-a)
  refine ⟨E, hE, ?_⟩
  have e : (-1 : ℚ) • a = -a := neg_one_smul ℚ a
  have h := KV.jac_add_smul a (-1) 1 (E := E) (by rwa [e])
  rw [neg_add_cancel, zero_smul, KV.jac_zero, e, one_smul] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- The cocycle condition (18) of the source, `j(g h) = j(g) + g · j(h)`, for all `g`, `h`.
The exponentials of the derivations of the tuples in `tder_n` are closed under composition:
for `g = exp u` and `h = exp v` the composite `g h` is `exp w` for the derivation `w` of a
tuple in `tder_n`; and for every such `w`, `j(exp w) = j(exp u) + exp u · j(exp v)`, where `E`
is the action of `exp u` on `tr_n`. -/
theorem jac_cocycle (n : ℕ) (a b : Fin n → Ass ℚ (Fin n)) (ha : a ∈ tder ℚ n)
    (hb : b ∈ tder ℚ n) :
    (∃ c ∈ tder ℚ n, tanExp c = tanExp a * tanExp b) ∧
      ∀ c ∈ tder ℚ n, tanExp c = tanExp a * tanExp b →
        ∃ E : tr ℚ (Fin n) →ₗ[ℚ] tr ℚ (Fin n),
          (∀ f, E (tr.mk f) = tr.mk (tanExp a f)) ∧ jac c = jac a + E (jac b) :=
  ⟨⟨bch a b, KV.bch_mem_tder ha hb,
      KV.tanExp_bch (KV.tder_le_tupleDegGE_one n ha) (KV.tder_le_tupleDegGE_one n hb)⟩,
    fun _ hc h => ⟨tr.map (tanExp a),
      KV.tr.map_mk_of_isFilteredAlgHom (KV.isFilteredAlgHom_tanExp a),
      KV.jac_of_tanExp_eq_mul ha hb hc h⟩⟩

/-- `j` is a function of the automorphism `exp u`: tuples in `tder_n` whose derivations have
the same exponential have the same `j`, because the exponential is injective on `tder_n`. -/
theorem jac_eq_of_tanExp_eq (n : ℕ) (a b : Fin n → Ass ℚ (Fin n)) (ha : a ∈ tder ℚ n)
    (hb : b ∈ tder ℚ n) (h : tanExp a = tanExp b) : jac a = jac b := by
  rw [KV.tanExp_injOn_tder ha hb h]

/-- `j` under the simplicial and coproduct maps and under permutations of the variables: if
the new variable `x_i` belongs to the old variable `x_(s i)`, then `j` at the exponential of
the derivation of `ins s a` is `j` at the exponential of the derivation of `a` with every old
variable replaced by the sum of the new variables that belong to it; `S` is this substitution
on `tr`. -/
theorem jac_ins_eq (m n : ℕ) (s : Fin n → Option (Fin m)) (a : Fin m → Ass ℚ (Fin m)) :
    ∃ S : tr ℚ (Fin m) →ₗ[ℚ] tr ℚ (Fin n),
      (∀ f, S (tr.mk f) = tr.mk (Ass.subst
        (fun l => ∑ i ∈ Finset.univ.filter fun i => s i = some l, Ass.gen i) f)) ∧
        jac (ins s a) = S (jac a) :=
  ⟨tr.map (Ass.subst (KV.strandSum ℚ s)),
    KV.tr.map_mk_of_isFilteredAlgHom (KV.Ass.isFilteredAlgHom_subst _), KV.jac_ins s a⟩

/-- Proposition 5.3 of the source for `f = c x ^ d`: if the derivation `u` of a tuple in
`tder_2` kills `x + y` and `div u = tr (f(x) + f(y) - f(x + y))`, then `j(exp u) = div u`. -/
theorem jac_eq_div_of_special (g : Fin 2 → Ass ℚ (Fin 2)) (hg : g ∈ tder ℚ 2)
    (hsp : tupleDer g (Ass.gen 0 + Ass.gen 1) = 0) (c : ℚ) (d : ℕ)
    (hdiv : div g = tr.mk (c • (Ass.gen 0 ^ d + Ass.gen 1 ^ d - (Ass.gen 0 + Ass.gen 1) ^ d))) :
    jac g = div g :=
  KV.jac_eq_div_of_special hg hsp hdiv

end KV.Tder.Sanity
