/-
Braids whose closures have a prescribed Conway polynomial.
-/
import Canon.Alexander.ConwayPolynomial
import Canon.Lemmas.Braid.Basic
import Canon.Lemmas.Braid.KnotBraid
import Canon.Lemmas.Burau.Conway
import Canon.Lemmas.Burau.ConwayMarkov

/-!
# Braids with a prescribed Conway polynomial

For every polynomial `f` in `z²` with constant term `1` some braid has a permutation with a
single cycle and Conway polynomial `f`.

Call a polynomial `p` *insertable* (`Braid.IsInsertable`) if, for every `n ≥ 2`, the braids on
`n` strands embed into a braid group with more strands and a braid `g` there such that
`C(β g) = p C(β) + C(β σ)` for the last generator `σ` of `B_n`: in Conway's skein theory, `g` is
the element `p + σ` of the Hecke algebra of two strands, realised by a braid and some closed
strands.  Then

* `-z` and `z` are insertable (`σ⁻¹` and a braid with one more strand);
* the sum of two insertable polynomials is insertable: insert them along the two bands
  `σ_n`, `σ_{n-1} σ_n σ_{n-1}⁻¹` of `B_{n+1}`;
* with `p`, also `-z² p + z` is insertable: insert `p` at the last generator next to the braid
  `σ_{n-1} σ_n σ_{n-1}⁻² σ_n`.

So every odd polynomial is insertable, and inserting `p` next to the braid `σ₁⁻²` gives a knot
with Conway polynomial `1 - z p`.

## Main results

* `Braid.exists_isCycleOn_conwayPolynomial_eq`: the realisation.
-/

open Polynomial
open Burau (conwayPolynomial conwayPolynomial_mul_mul_inv)

namespace Braid

open BraidGroup

/-- The last Artin generator of the braid group on `m + 2` strands. -/
def lastGen (m : ℕ) : BraidGroup (m + 2) :=
  σ (n := m + 2) (Fin.last m)

/-- The permutation of the braid is one cycle through all strands. -/
def HasOneCycle {n : ℕ} (β : BraidGroup n) : Prop :=
  ∀ x y, (toPerm n β).SameCycle x y

/-- A polynomial `p` is insertable if for every number `m + 2` of strands the braid group maps
into a braid group with a braid `g` such that inserting `g` acts on the Conway polynomial as
`p` plus the last generator, and keeps closures that are knots. -/
def IsInsertable (p : ℤ[X]) : Prop :=
  ∀ m : ℕ, ∃ (M : ℕ) (ι : BraidGroup (m + 2) →* BraidGroup (M + 2)) (g : BraidGroup (M + 2)),
    IsConj (ι (lastGen m)) (lastGen M) ∧
      ∀ β, conwayPolynomial (ι β * g) =
            p * conwayPolynomial β + conwayPolynomial (β * lastGen m) ∧
          (HasOneCycle (β * lastGen m) → HasOneCycle (ι β * g))

variable {n : ℕ}

/-- Having a single cycle is invariant under conjugation. -/
theorem hasOneCycle_conj_iff (α β : BraidGroup n) :
    HasOneCycle (α * β * α⁻¹) ↔ HasOneCycle β := by
  simp only [HasOneCycle, map_mul, map_inv, Equiv.Perm.sameCycle_conj]
  refine ⟨fun h x y => ?_, fun h x y => h _ _⟩
  simpa using h (toPerm n α x) (toPerm n α y)

/-- The two products of two braids have a single cycle together. -/
theorem hasOneCycle_mul_comm (α β : BraidGroup n) :
    HasOneCycle (α * β) ↔ HasOneCycle (β * α) := by
  conv_lhs => rw [← hasOneCycle_conj_iff α⁻¹]
  simp

/-- Having a single cycle depends only on the permutation of the braid. -/
theorem hasOneCycle_congr {α β : BraidGroup n} (h : toPerm n α = toPerm n β) :
    HasOneCycle α ↔ HasOneCycle β := by
  simp [HasOneCycle, h]

/-- The permutation of a generator is an involution. -/
theorem toPerm_σ_mul_self (i : Fin (n - 1)) : toPerm n (σ i) * toPerm n (σ i) = 1 := by
  rw [toPerm_σ, adjSwap, Equiv.swap_mul_self]

/-- The Conway polynomial does not depend on the order of two factors. -/
theorem conwayPolynomial_mul_comm [NeZero n] (α β : BraidGroup n) :
    conwayPolynomial (α * β) = conwayPolynomial (β * α) := by
  conv_lhs => rw [← conwayPolynomial_mul_mul_inv α⁻¹]
  simp

/-- Conway's relation, solved for the negative crossing. -/
theorem conwayPolynomial_mul_σ_inv_mul [NeZero n] (α γ : BraidGroup n) (i : Fin (n - 1)) :
    conwayPolynomial (α * (σ i)⁻¹ * γ) =
      conwayPolynomial (α * σ i * γ) - X * conwayPolynomial (α * γ) := by
  linear_combination -(Burau.conwayPolynomial_mul_σ_mul_sub α γ i)

/-- Conway's relation for two equal crossings in a row. -/
theorem conwayPolynomial_mul_σ_mul_σ [NeZero n] (u : BraidGroup n) (i : Fin (n - 1)) :
    conwayPolynomial (u * σ i * σ i) =
      conwayPolynomial u + X * conwayPolynomial (u * σ i) := by
  have h := Burau.conwayPolynomial_mul_σ_mul_sub (u * σ i) 1 i
  simp only [mul_one, mul_inv_cancel_right] at h
  linear_combination h

/-- An inverse generator has the permutation of the generator. -/
theorem toPerm_σ_inv (i : Fin (n - 1)) : toPerm n (σ i)⁻¹ = toPerm n (σ i) := by
  rw [map_inv, toPerm_σ, adjSwap, Equiv.swap_inv]

section TwoGenerators

variable {m : ℕ}

/-- A straight strand splits off: the Conway polynomial is zero. -/
theorem conwayPolynomial_inclSucc (β : BraidGroup (m + 2)) :
    conwayPolynomial (inclSucc (m + 2) β) = 0 := by
  have h := Burau.conwayPolynomial_mul_σ_mul_sub (inclSucc (m + 2) β) 1
    (Fin.last (m + 1) : Fin (m + 3 - 1))
  simp only [mul_one] at h
  rw [Burau.conwayPolynomial_stab, Burau.conwayPolynomial_stab_inv, sub_self] at h
  exact (mul_eq_zero.1 h.symm).resolve_left X_ne_zero

/-- A Markov stabilisation keeps the Conway polynomial. -/
theorem conwayPolynomial_inclSucc_mul_lastGen (β : BraidGroup (m + 2)) :
    conwayPolynomial (inclSucc (m + 2) β * lastGen (m + 1)) = conwayPolynomial β :=
  Burau.conwayPolynomial_stab β

/-- A Markov stabilisation keeps the property of having a single cycle. -/
theorem hasOneCycle_inclSucc_mul_lastGen (β : BraidGroup (m + 2)) :
    HasOneCycle (inclSucc (m + 2) β * lastGen (m + 1)) ↔ HasOneCycle β := by
  obtain ⟨h1, h2, h3⟩ := toPerm_inclSucc_mul_adjSwap β (Fin.last (m + 1)) rfl
  rw [HasOneCycle, map_mul, lastGen, toPerm_σ]
  exact Equiv.Perm.forall_sameCycle_iff_of_insert_last h1 h2 h3

/-- The last generator of `B_{m+2}`, seen on one strand more, and the new last generator satisfy
the braid relation. -/
theorem lastGen_braid :
    inclSucc (m + 2) (lastGen m) * lastGen (m + 1) * inclSucc (m + 2) (lastGen m) =
      lastGen (m + 1) * inclSucc (m + 2) (lastGen m) * lastGen (m + 1) := by
  rw [lastGen, lastGen, inclSucc_σ]
  exact σ_braid rfl

/-- The last generators on consecutive numbers of strands are conjugate. -/
theorem isConj_inclSucc_lastGen :
    IsConj (inclSucc (m + 2) (lastGen m)) (lastGen (m + 1)) := by
  rw [lastGen, lastGen, inclSucc_σ]
  exact isConj_σ _ _

/-- The Conway polynomial of `β σ_{n-1}³`. -/
theorem conwayPolynomial_mul_lastGen_cube (β : BraidGroup (m + 2)) :
    conwayPolynomial (β * lastGen m * lastGen m * lastGen m) =
      (1 + X ^ 2) * conwayPolynomial (β * lastGen m) + X * conwayPolynomial β := by
  simp only [lastGen]
  rw [conwayPolynomial_mul_σ_mul_σ, conwayPolynomial_mul_σ_mul_σ]
  ring

/-- The Conway polynomial of `β σ_{n-1} σ_n σ_{n-1} σ_n`. -/
theorem conwayPolynomial_inclSucc_mul_four (β : BraidGroup (m + 2)) :
    conwayPolynomial (inclSucc (m + 2) β * inclSucc (m + 2) (lastGen m) * lastGen (m + 1) *
        inclSucc (m + 2) (lastGen m) * lastGen (m + 1)) =
      (1 + X ^ 2) * conwayPolynomial (β * lastGen m) + X * conwayPolynomial β := by
  set a := inclSucc (m + 2) (lastGen m) with ha
  set b := lastGen (m + 1)
  have e : inclSucc (m + 2) β * a * b * a * b = inclSucc (m + 2) β * a * a * b * a := by
    simp only [mul_assoc]
    rw [← mul_assoc b a b, ← lastGen_braid]
    simp only [← ha, mul_assoc]
    rfl
  rw [e, conwayPolynomial_mul_comm, ha]
  simp only [← mul_assoc, ← map_mul]
  rw [conwayPolynomial_inclSucc_mul_lastGen, mul_assoc (lastGen m), mul_assoc (lastGen m),
    conwayPolynomial_mul_comm, conwayPolynomial_mul_lastGen_cube]

/-- The Conway polynomial of `β σ_{n-1} σ_n²`. -/
theorem conwayPolynomial_inclSucc_mul_sq (β : BraidGroup (m + 2)) :
    conwayPolynomial (inclSucc (m + 2) β * lastGen (m + 1) * lastGen (m + 1)) =
      X * conwayPolynomial β := by
  rw [lastGen, conwayPolynomial_mul_σ_mul_σ, conwayPolynomial_inclSucc,
    show σ (n := m + 3) (Fin.last (m + 1)) = lastGen (m + 1) from rfl,
    conwayPolynomial_inclSucc_mul_lastGen, zero_add]

/-- The negative crossing at the last generator of `B_{m+2}`, one strand more. -/
theorem conwayPolynomial_mul_inclSucc_lastGen_inv_mul (α γ : BraidGroup (m + 3)) :
    conwayPolynomial (α * (inclSucc (m + 2) (lastGen m))⁻¹ * γ) =
      conwayPolynomial (α * inclSucc (m + 2) (lastGen m) * γ) -
        X * conwayPolynomial (α * γ) := by
  rw [lastGen, inclSucc_σ]
  exact conwayPolynomial_mul_σ_inv_mul _ _ _

end TwoGenerators

/-- `-z` is insertable: the inverse of the last generator. -/
theorem isInsertable_neg_X : IsInsertable (-X) := by
  intro m
  refine ⟨m, MonoidHom.id _, (lastGen m)⁻¹, IsConj.refl _, fun β => ⟨?_, ?_⟩⟩
  · have h := conwayPolynomial_mul_σ_inv_mul β 1 (Fin.last m : Fin (m + 2 - 1))
    simp only [mul_one] at h
    simp only [MonoidHom.id_apply, lastGen, h]
    ring
  · refine (hasOneCycle_congr ?_).1
    rw [MonoidHom.id_apply, map_mul, map_mul, lastGen, toPerm_σ_inv]

/-- `z` is insertable: the braid `σ_n σ_{n-1}⁻¹ σ_n σ_{n-1}` on one strand more. -/
theorem isInsertable_X : IsInsertable X := by
  intro m
  set a := inclSucc (m + 2) (lastGen m) with ha
  set b := lastGen (m + 1) with hb
  refine ⟨m + 1, inclSucc (m + 2), b * a⁻¹ * b * a, isConj_inclSucc_lastGen, fun β => ⟨?_, ?_⟩⟩
  · have h1 : conwayPolynomial (inclSucc (m + 2) β * b * a * b * a) =
        (1 + X ^ 2) * conwayPolynomial (β * lastGen m) + X * conwayPolynomial β := by
      have e : inclSucc (m + 2) β * b * a * b * a = inclSucc (m + 2) β * a * b * a * a := by
        simp only [mul_assoc]
        rw [← mul_assoc a b a, ← mul_assoc b (a * b), ← mul_assoc a b (a * a)]
        rw [← mul_assoc b a b, ← lastGen_braid]
        simp only [← ha, ← hb, mul_assoc]
      rw [e, mul_assoc _ a a, conwayPolynomial_mul_comm, ha]
      simp only [← mul_assoc, ← map_mul]
      rw [conwayPolynomial_inclSucc_mul_lastGen, mul_assoc (lastGen m * lastGen m),
        conwayPolynomial_mul_comm, ← mul_assoc, conwayPolynomial_mul_lastGen_cube]
    have h2 : conwayPolynomial (inclSucc (m + 2) β * b * b * a) =
        X * conwayPolynomial (β * lastGen m) := by
      rw [conwayPolynomial_mul_comm, ha]
      simp only [← mul_assoc, ← map_mul]
      rw [conwayPolynomial_inclSucc_mul_sq, conwayPolynomial_mul_comm]
    have h := conwayPolynomial_mul_inclSucc_lastGen_inv_mul (inclSucc (m + 2) β * b) (b * a)
    simp only [← ha, ← mul_assoc] at h
    simp only [← mul_assoc]
    rw [h, h1, h2]
    ring
  · intro h
    have h' := (hasOneCycle_inclSucc_mul_lastGen (β * lastGen m)).2 h
    rw [map_mul] at h'
    refine (hasOneCycle_congr ?_).1 h'
    have hbr := congrArg (toPerm (m + 3)) (lastGen_braid (m := m))
    rw [map_mul, map_mul, map_mul, map_mul] at hbr
    rw [← ha, ← hb] at hbr
    have haa : toPerm (m + 3) a⁻¹ = toPerm (m + 3) a := by
      rw [ha, lastGen, inclSucc_σ, toPerm_σ_inv]
    have haa' : toPerm (m + 3) a * toPerm (m + 3) a = 1 := by
      rw [ha, lastGen, inclSucc_σ, toPerm_σ_mul_self]
    simp only [map_mul, haa, ← ha, ← hb]
    rw [← hbr]
    simp only [mul_assoc, haa', mul_one]

/-- The sum of two insertable polynomials is insertable. -/
theorem IsInsertable.add {p₁ p₂ : ℤ[X]} (h₁ : IsInsertable p₁) (h₂ : IsInsertable p₂) :
    IsInsertable (p₁ + p₂) := by
  intro m
  set a := inclSucc (m + 2) (lastGen m) with ha
  set b := lastGen (m + 1) with hb
  obtain ⟨M₁, ι₁, g₁, hc₁, hg₁⟩ := h₁ (m + 1)
  obtain ⟨M₂, ι₂, g₂, hc₂, hg₂⟩ := h₂ M₁
  have hband : IsConj (ι₁ (a * b * a⁻¹)) (lastGen M₁) :=
    ((ι₁.map_isConj (isConj_iff.2 ⟨a⁻¹, by simp [mul_assoc]⟩ :
      IsConj (a * b * a⁻¹) b))).trans hc₁
  obtain ⟨w, hw⟩ := isConj_iff.1 hband.symm
  refine ⟨M₂, ι₂.comp (ι₁.comp (inclSucc (m + 2))), ι₂ (g₁ * w) * g₂ * ι₂ w⁻¹,
    ((ι₂.map_isConj ((ι₁.map_isConj isConj_inclSucc_lastGen).trans hc₁)).trans hc₂),
    fun β => ?_⟩
  set B := inclSucc (m + 2) β with hB
  set x := w⁻¹ * (ι₁ B * g₁) * w with hx
  have eG : ι₂.comp (ι₁.comp (inclSucc (m + 2))) β * (ι₂ (g₁ * w) * g₂ * ι₂ w⁻¹) =
      ι₂ w * (ι₂ x * g₂) * (ι₂ w)⁻¹ := by
    simp only [MonoidHom.comp_apply, ← hB, hx, map_mul, map_inv]
    group
  have hxσ : x * lastGen M₁ = w⁻¹ * (ι₁ B * g₁ * ι₁ (a * b * a⁻¹)) * w⁻¹⁻¹ := by
    rw [← hw, hx]
    group
  have e1 : a * b * a⁻¹ * B * b = (B * b)⁻¹ * (B * (a * b)) * (B * b) := by
    have hbr : a * b * a = b * a * b := lastGen_braid
    calc a * b * a⁻¹ * B * b = (B * b)⁻¹ * (B * ((b * a * b) * a⁻¹)) * (B * b) := by group
      _ = _ := by rw [← hbr]; group
  constructor
  · have hBa : conwayPolynomial (a * b * a⁻¹ * B) = conwayPolynomial β := by
      rw [conwayPolynomial_mul_comm, ← mul_assoc, ← mul_assoc,
        conwayPolynomial_mul_comm _ a⁻¹, ha, ← map_inv]
      simp only [← mul_assoc, hB, ← map_mul, hb]
      rw [conwayPolynomial_inclSucc_mul_lastGen, mul_assoc, conwayPolynomial_mul_comm,
        mul_inv_cancel_right]
    have hBb : conwayPolynomial (a * b * a⁻¹ * B * b) = conwayPolynomial (β * lastGen m) := by
      rw [e1, show ∀ u v : BraidGroup (m + 3), u⁻¹ * v * u = u⁻¹ * v * u⁻¹⁻¹ by simp,
        conwayPolynomial_mul_mul_inv, ← mul_assoc, hB, ha, ← map_mul, hb,
        conwayPolynomial_inclSucc_mul_lastGen]
    rw [eG, conwayPolynomial_mul_mul_inv, (hg₂ x).1, hxσ, conwayPolynomial_mul_mul_inv,
      conwayPolynomial_mul_comm (ι₁ B * g₁), ← mul_assoc, ← map_mul, (hg₁ _).1, hBa, hBb, hx,
      show w⁻¹ * (ι₁ B * g₁) * w = w⁻¹ * (ι₁ B * g₁) * w⁻¹⁻¹ by simp,
      conwayPolynomial_mul_mul_inv, (hg₁ B).1, hB, conwayPolynomial_inclSucc,
      conwayPolynomial_inclSucc_mul_lastGen]
    ring
  · intro h
    rw [eG, hasOneCycle_conj_iff]
    apply (hg₂ x).2
    rw [hxσ, hasOneCycle_conj_iff, hasOneCycle_mul_comm, ← mul_assoc, ← map_mul]
    apply (hg₁ _).2
    rw [e1, show ∀ u v : BraidGroup (m + 3), u⁻¹ * v * u = u⁻¹ * v * u⁻¹⁻¹ by simp,
      hasOneCycle_conj_iff, ← mul_assoc, hB, ha, ← map_mul,
      hasOneCycle_inclSucc_mul_lastGen]
    exact h

/-- With `p`, the polynomial `-z² p + z` is insertable. -/
theorem IsInsertable.shift {p : ℤ[X]} (hp : IsInsertable p) :
    IsInsertable (-X ^ 2 * p + X) := by
  intro m
  set a := inclSucc (m + 2) (lastGen m) with ha
  set b := lastGen (m + 1) with hb
  obtain ⟨M, ι, g, hc, hg⟩ := hp (m + 1)
  set w := a * b * a⁻¹ * a⁻¹ * b with hwdef
  refine ⟨M, ι.comp (inclSucc (m + 2)), g * ι w,
    (ι.map_isConj isConj_inclSucc_lastGen).trans hc, fun β => ?_⟩
  set B := inclSucc (m + 2) β with hB
  have eG : ι.comp (inclSucc (m + 2)) β * (g * ι w) =
      (ι w)⁻¹ * (ι (w * B) * g) * (ι w)⁻¹⁻¹ := by
    simp only [MonoidHom.comp_apply, ← hB, map_mul]
    group
  have hbr : a * b * a = b * a * b := lastGen_braid
  constructor
  · have h4 := conwayPolynomial_inclSucc_mul_four β
    have h2 : conwayPolynomial (B * a * b * b) = X * conwayPolynomial (β * lastGen m) := by
      rw [hB, ha, ← map_mul, hb, conwayPolynomial_inclSucc_mul_sq]
    have h5 : conwayPolynomial (B * a * b * a⁻¹ * b) =
        conwayPolynomial (β * lastGen m) + X * conwayPolynomial β := by
      rw [ha, conwayPolynomial_mul_inclSucc_lastGen_inv_mul, ← ha, h2, hB, ha, hb, h4]
      ring
    have hw0 : conwayPolynomial (w * B) = -X ^ 2 * conwayPolynomial β := by
      rw [conwayPolynomial_mul_comm, hwdef]
      simp only [← mul_assoc]
      rw [ha, conwayPolynomial_mul_inclSucc_lastGen_inv_mul, ← ha, inv_mul_cancel_right,
        h2, h5]
      ring
    have hw1 : conwayPolynomial (w * B * b) =
        conwayPolynomial (β * lastGen m) + X * conwayPolynomial β := by
      rw [mul_assoc, conwayPolynomial_mul_comm, ← h5]
      congr 1
      calc B * b * w = B * (b * a * b) * a⁻¹ * a⁻¹ * b := by rw [hwdef]; group
        _ = _ := by rw [← hbr]; group
    rw [eG, conwayPolynomial_mul_mul_inv, (hg _).1, hw0, hw1]
    ring
  · intro h
    rw [eG, hasOneCycle_conj_iff]
    apply (hg _).2
    have h' := (hasOneCycle_inclSucc_mul_lastGen (lastGen m * β)).2
      ((hasOneCycle_mul_comm _ _).1 h)
    rw [map_mul] at h'
    refine (hasOneCycle_congr ?_).1 h'
    have haa : toPerm (m + 3) a⁻¹ = toPerm (m + 3) a := by
      rw [ha, lastGen, inclSucc_σ, toPerm_σ_inv]
    have haa' : toPerm (m + 3) a * toPerm (m + 3) a = 1 := by
      rw [ha, lastGen, inclSucc_σ, toPerm_σ_mul_self]
    have hbb : toPerm (m + 3) b * toPerm (m + 3) b = 1 := by
      rw [hb, lastGen, toPerm_σ_mul_self]
    simp only [hwdef, map_mul, haa, ← ha, ← hb, ← hB]
    rw [mul_assoc (toPerm (m + 3) a * toPerm (m + 3) b), haa', mul_one,
      mul_assoc (toPerm (m + 3) a) (toPerm (m + 3) b), hbb, mul_one]

/-- All odd polynomials are insertable. -/
theorem isInsertable_of_forall_coeff_eq_zero {p : ℤ[X]} (hp : ∀ k, p.coeff (2 * k) = 0) :
    IsInsertable p := by
  have h0 : IsInsertable 0 := by simpa using isInsertable_X.add isInsertable_neg_X
  have hmon : ∀ k : ℕ, IsInsertable (X ^ (2 * k + 1)) ∧ IsInsertable (-X ^ (2 * k + 1)) := by
    intro k
    induction k with
    | zero => simpa using ⟨isInsertable_X, isInsertable_neg_X⟩
    | succ k ih =>
      refine ⟨?_, ?_⟩
      · convert ih.2.shift.add isInsertable_neg_X using 1; ring
      · convert ih.1.shift.add isInsertable_neg_X using 1; ring
  have hC : ∀ (c : ℤ) (k : ℕ), IsInsertable (C c * X ^ (2 * k + 1)) := by
    intro c k
    induction c using Int.induction_on with
    | zero => simpa using h0
    | succ i ih =>
      convert ih.add (hmon k).1 using 1
      simp only [map_add, map_one]; ring
    | pred i ih =>
      convert ih.add (hmon k).2 using 1
      simp only [map_sub, map_one]; ring
  have hsum : ∀ s : Finset ℕ, IsInsertable (∑ i ∈ s, C (p.coeff i) * X ^ i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' i
      · simpa [hp k] using ih
      · exact (hC _ k).add ih
  rw [p.as_sum_support_C_mul_X_pow]
  exact hsum _

/-- **Realisation of Conway polynomials.**  Every polynomial in `z²` with constant term `1` is
the Conway polynomial of a braid whose closure is a knot. -/
theorem exists_isCycleOn_conwayPolynomial_eq {f : ℤ[X]} (h0 : f.coeff 0 = 1)
    (hodd : ∀ k, f.coeff (2 * k + 1) = 0) :
    ∃ (M : ℕ) (β : BraidGroup (M + 2)),
      (toPerm (M + 2) β).IsCycleOn Set.univ ∧ conwayPolynomial β = f := by
  set p : ℤ[X] := -f.divX with hpdef
  have hp : ∀ k, p.coeff (2 * k) = 0 := fun k => by
    rw [hpdef, coeff_neg, coeff_divX, hodd, neg_zero]
  obtain ⟨M, ι, g, -, hg⟩ := isInsertable_of_forall_coeff_eq_zero hp 0
  set s : BraidGroup 2 := lastGen 0 with hs
  set β₀ : BraidGroup 2 := s⁻¹ * s⁻¹ with hβ₀
  have hstab : conwayPolynomial (s⁻¹) = 1 ∧ conwayPolynomial s = 1 := by
    constructor
    · have := Burau.conwayPolynomial_stab_inv (n := 0) 1
      rwa [map_one, one_mul, Burau.conwayPolynomial_one_strand] at this
    · exact Burau.conwayPolynomial_two_σ
  refine ⟨M, ι β₀ * g, ?_, ?_⟩
  · have hc : HasOneCycle (β₀ * s) := by
      rw [hβ₀, inv_mul_cancel_right]
      refine (hasOneCycle_congr (α := s) ?_).1 ?_
      · rw [hs, lastGen, toPerm_σ_inv]
      · intro x y
        fin_cases x <;> fin_cases y <;> first
          | exact Equiv.Perm.SameCycle.refl _ _
          | exact ⟨1, by rw [zpow_one, hs, lastGen, toPerm_σ]; rfl⟩
    exact ⟨(toPerm (M + 2) _).bijective.bijOn_univ, fun x _ y _ => (hg β₀).2 hc x y⟩
  · have h1 : conwayPolynomial β₀ = -X := by
      have h := conwayPolynomial_mul_σ_inv_mul s⁻¹ 1 (Fin.last 0 : Fin (2 - 1))
      simp only [mul_one, show σ (n := 2) (Fin.last 0) = s from rfl, inv_mul_cancel] at h
      rw [Burau.conwayPolynomial_two_one, hstab.1] at h
      rw [hβ₀, h]; ring
    rw [(hg β₀).1, h1, hβ₀, inv_mul_cancel_right, hstab.1, hpdef]
    have hd := X_mul_divX_add f
    rw [h0, map_one] at hd
    linear_combination hd

end Braid
