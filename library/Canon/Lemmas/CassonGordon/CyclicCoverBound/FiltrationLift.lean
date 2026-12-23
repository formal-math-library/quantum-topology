/-
Finiteness modulo a prime of cycles of a complex with an action of a group of prime power order.
-/
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Abel

/-!
# The filtration by the powers of `t - 1`

Let `A` be a complex of abelian groups with an automorphism `t` of order `q = p ^ a`, and
`π : A → B` the quotient map to the coinvariants, as for the chains of a free action of the cyclic
group of order `q` on a space.  Modulo `p` the operator `(t - 1) ^ q` vanishes and the kernel of
`(t - 1) ^ i`, for `i < q`, lies in the image of `t - 1`.  The filtration of `A` by the images of
the powers of `t - 1` hence has `q` steps, each a quotient of `B`: if `B` has finitely many
cycles modulo `p` up to boundaries, so has `A`.

## Main results

* `CassonGordon.exists_sub_one_pow_apply_eq_nsmul`: `(t - 1) ^ q` is divisible by `p`.
* `CassonGordon.exists_eq_of_sub_one_pow_apply_eq_nsmul`: the kernel of `(t - 1) ^ i` modulo `p`.
* `CassonGordon.exists_finset_cycles_mod_lift`: finiteness of the cycles modulo `p`, lifted.
-/

open Finset Polynomial

namespace CassonGordon

variable {p a : ℕ} [Fact p.Prime]

/-- An integral polynomial that vanishes modulo `p` is `p` times a polynomial. -/
private theorem exists_eq_C_mul {f : ℤ[X]}
    (hf : f.map (Int.castRingHom (ZMod p)) = 0) : ∃ R : ℤ[X], f = C (p : ℤ) * R :=
  C_dvd_iff_dvd_coeff _ _ |>.2 fun n => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 <| by
    simpa using congrArg (fun g : (ZMod p)[X] => g.coeff n) hf

/-- Modulo `p`, the polynomial `(X - 1) ^ (p ^ a)` is `X ^ (p ^ a) - 1`. -/
private theorem exists_sub_one_pow_eq :
    ∃ R : ℤ[X], (X - 1) ^ p ^ a = X ^ p ^ a - 1 + C (p : ℤ) * R := by
  obtain ⟨R, hR⟩ := exists_eq_C_mul (p := p) (f := (X - 1) ^ p ^ a - (X ^ p ^ a - 1)) (by
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_sub,
      Polynomial.map_pow, map_X, Polynomial.map_one, sub_pow_char_pow, one_pow, sub_self])
  exact ⟨R, (eq_add_of_sub_eq hR).trans (add_comm _ _)⟩

/-- Modulo `p`, the polynomial `1 + X + ⋯ + X ^ (p ^ a - 1)` is `(X - 1) ^ (p ^ a - 1)`. -/
private theorem exists_geom_sum_eq :
    ∃ R : ℤ[X], ∑ i ∈ range (p ^ a), X ^ i = (X - 1) ^ (p ^ a - 1) + C (p : ℤ) * R := by
  obtain ⟨R, hR⟩ := exists_eq_C_mul (p := p)
      (f := ∑ i ∈ range (p ^ a), X ^ i - (X - 1) ^ (p ^ a - 1)) (by
    refine mul_right_cancel₀ (X_sub_C_ne_zero (1 : ZMod p)) ?_
    rw [Polynomial.map_sub, Polynomial.map_sum, Polynomial.map_pow, Polynomial.map_sub, map_X,
      Polynomial.map_one, map_one, zero_mul, sub_mul, sub_eq_zero, ← pow_succ,
      Nat.sub_add_cancel (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos), sub_pow_char_pow, one_pow,
      ← geom_sum_mul]
    simp)
  exact ⟨R, (eq_add_of_sub_eq hR).trans (add_comm _ _)⟩

/-- The value of a product of endomorphisms. -/
private theorem mul_apply' {A : Type*} [AddCommGroup A] (f g : AddMonoid.End A) (x : A) :
    (f * g) x = f (g x) :=
  rfl

variable {A : Type*} [AddCommGroup A] (t : AddMonoid.End A)

omit [Fact p.Prime] in
/-- The value of `p` times an endomorphism. -/
private theorem aeval_C_mul_apply (R : ℤ[X]) (x : A) :
    aeval t (C (p : ℤ) * R) x = p • aeval t R x := by
  rw [map_mul, aeval_C, map_natCast]
  rfl

/-- For an endomorphism `t` with `t ^ q = 1`, `q = p ^ a`, every value of `(t - 1) ^ q` is
divisible by `p`. -/
theorem exists_sub_one_pow_apply_eq_nsmul (ht : t ^ p ^ a = 1) (x : A) :
    ∃ y : A, ((t - 1) ^ p ^ a) x = p • y := by
  obtain ⟨R, hR⟩ := exists_sub_one_pow_eq (p := p) (a := a)
  have h := congrArg (aeval t) hR
  rw [map_pow, map_sub, aeval_X, map_one, map_add, map_sub, map_pow, aeval_X, map_one, ht,
    sub_self, zero_add] at h
  exact ⟨aeval t R x, by rw [h, aeval_C_mul_apply]⟩

/-- **The kernel of a power of `t - 1` modulo `p`.**  Let `t ^ q = 1`, `q = p ^ a`, on a group
without `p`-torsion, suppose that the kernel of the norm `1 + t + ⋯ + t ^ (q - 1)` is the image of
`t - 1` and that the fixed elements are norms.  If `i < q` and `(t - 1) ^ i` maps `x` to a multiple
of `p`, then `x` lies in the sum of the image of `t - 1` and the multiples of `p`. -/
theorem exists_eq_of_sub_one_pow_apply_eq_nsmul (ht : t ^ p ^ a = 1)
    (hfree : ∀ y : A, p • y = 0 → y = 0)
    (hker : ∀ y : A, (∑ i ∈ range (p ^ a), t ^ i) y = 0 → ∃ z, y = (t - 1) z)
    (hfix : ∀ y : A, (t - 1) y = 0 → ∃ w, y = (∑ i ∈ range (p ^ a), t ^ i) w) :
    ∀ {i : ℕ}, i < p ^ a → ∀ {x y : A}, ((t - 1) ^ i) x = p • y →
      ∃ u v : A, x = (t - 1) u + p • v := by
  intro i
  induction i with
  | zero => exact fun _ x y h => ⟨0, y, by rw [map_zero, zero_add]; exact h⟩
  | succ i ih =>
    intro hi x y h
    set Nm : AddMonoid.End A := ∑ i ∈ range (p ^ a), t ^ i with hNm
    rw [pow_succ'] at h
    replace h : (t - 1) (((t - 1) ^ i) x) = p • y := h
    have hNS : Nm * (t - 1) = 0 := by rw [hNm, geom_sum_mul, ht, sub_self]
    have hy : Nm y = 0 := by
      refine hfree _ ?_
      rw [← map_nsmul, ← h]
      exact congrArg (fun f : AddMonoid.End A => f (((t - 1) ^ i) x)) hNS
    obtain ⟨z, rfl⟩ := hker y hy
    obtain ⟨w, hw⟩ := hfix (((t - 1) ^ i) x - p • z) (by rw [map_sub, map_nsmul, h, sub_self])
    obtain ⟨R, hR⟩ := exists_geom_sum_eq (p := p) (a := a)
    have hN : Nm = (t - 1) ^ (p ^ a - 1) + aeval t (C (p : ℤ) * R) := by
      have h1 := congrArg (aeval t) hR
      rw [map_sum, map_add] at h1
      simpa only [map_pow, map_sub, aeval_X, map_one] using h1
    rw [hN] at hw
    replace hw := hw.trans (congrArg (_ + ·) (aeval_C_mul_apply t R w))
    rw [sub_eq_iff_eq_add] at hw
    have hsplit : (t - 1) ^ (p ^ a - 1) = (t - 1) ^ i * (t - 1) ^ (p ^ a - 1 - i) := by
      rw [← pow_add]
      congr 1
      omega
    have h2 : ((t - 1) ^ i) (x - ((t - 1) ^ (p ^ a - 1 - i)) w) =
        p • (aeval t R w + z) := by
      rw [map_sub, hw, hsplit, smul_add]
      exact sub_eq_iff_eq_add.2 (by erw [mul_apply']; abel)
    obtain ⟨u, v, huv⟩ := ih (by omega) h2
    refine ⟨u + ((t - 1) ^ (p ^ a - 2 - i)) w, v, ?_⟩
    have hsplit' : (t - 1) ^ (p ^ a - 1 - i) = (t - 1) * (t - 1) ^ (p ^ a - 2 - i) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [sub_eq_iff_eq_add.1 huv, hsplit', map_add]
    erw [mul_apply']
    abel

variable {A₂ A₁ A₀ B₂ B₁ B₀ : Type*} [AddCommGroup A₂] [AddCommGroup A₁] [AddCommGroup A₀]
  [AddCommGroup B₂] [AddCommGroup B₁] [AddCommGroup B₀]

/-- **Finiteness of cycles modulo `p`, lifted.**  Three terms `A₂ → A₁ → A₀` of a complex with an
action of `t`, of order `q = p ^ a` on `A₁`, map onto those of a complex `B`, the kernel in degree
one being the image of `t - 1`; in degree zero the kernel of `(t - 1) ^ i` modulo `p`, `i < q`,
lies in the image of `t - 1`.  If `B₁` has finitely many cycles modulo `p`, up to boundaries and
multiples of `p`, so has `A₁`. -/
theorem exists_finset_cycles_mod_lift (dA' : A₂ →+ A₁) (dA : A₁ →+ A₀)
    (hdd : ∀ x, dA (dA' x) = 0) (dB' : B₂ →+ B₁) (dB : B₁ →+ B₀)
    (π₂ : A₂ →+ B₂) (π₁ : A₁ →+ B₁) (π₀ : A₀ →+ B₀)
    (hπ' : ∀ x, π₁ (dA' x) = dB' (π₂ x)) (hπ : ∀ x, π₀ (dA x) = dB (π₁ x))
    (t₂ : AddMonoid.End A₂) (t₁ : AddMonoid.End A₁) (t₀ : AddMonoid.End A₀)
    (htd' : ∀ x, dA' (t₂ x) = t₁ (dA' x)) (htd : ∀ x, dA (t₁ x) = t₀ (dA x))
    (hπt : ∀ x, π₀ (t₀ x) = π₀ x) (ht₁ : t₁ ^ p ^ a = 1)
    (hsurj₂ : Function.Surjective π₂) (hsurj₁ : Function.Surjective π₁)
    (hker₁ : ∀ x, π₁ x = 0 → ∃ u, x = (t₁ - 1) u)
    (hker₀ : ∀ {i : ℕ}, i < p ^ a → ∀ {x y : A₀}, ((t₀ - 1) ^ i) x = p • y →
      ∃ u v : A₀, x = (t₀ - 1) u + p • v)
    (hB : ∃ s : Finset B₁, ∀ c b, dB c = p • b → ∃ y ∈ s, ∃ e f, c = y + dB' e + p • f) :
    ∃ s : Finset A₁, ∀ c b, dA c = p • b → ∃ y ∈ s, ∃ e f, c = y + dA' e + p • f := by
  classical
  have hS' : ∀ (i : ℕ) (x : A₂), dA' (((t₂ - 1) ^ i) x) = ((t₁ - 1) ^ i) (dA' x) := by
    intro i
    induction i with
    | zero => intro x; simp
    | succ i ih =>
      intro x
      rw [pow_succ', pow_succ', mul_apply', mul_apply', ← ih]
      exact (map_sub dA' _ _).trans (congrArg (· - _) (htd' _))
  have hS : ∀ (i : ℕ) (x : A₁), dA (((t₁ - 1) ^ i) x) = ((t₀ - 1) ^ i) (dA x) := by
    intro i
    induction i with
    | zero => intro x; simp
    | succ i ih =>
      intro x
      rw [pow_succ', pow_succ', mul_apply', mul_apply', ← ih]
      exact (map_sub dA _ _).trans (congrArg (· - _) (htd _))
  suffices H : ∀ j i : ℕ, i + j = p ^ a → ∃ s : Finset A₁, ∀ c b, dA c = p • b →
      (∃ u f, c = ((t₁ - 1) ^ i) u + p • f) → ∃ y ∈ s, ∃ e f, c = y + dA' e + p • f by
    obtain ⟨s, hs⟩ := H (p ^ a) 0 (Nat.zero_add _)
    exact ⟨s, fun c b h => hs c b h ⟨c, 0, by simp⟩⟩
  intro j
  induction j with
  | zero =>
    rintro i rfl
    refine ⟨{0}, fun c b _ ⟨u, f, hc⟩ => ?_⟩
    obtain ⟨y, hy⟩ := exists_sub_one_pow_apply_eq_nsmul t₁ ht₁ u
    exact ⟨0, Finset.mem_singleton_self _, 0, y + f, by rw [hc, hy, map_zero, smul_add]; abel⟩
  | succ j ih =>
    intro i hij
    obtain ⟨sB, hsB⟩ := hB
    obtain ⟨s, hs⟩ := ih (i + 1) (by omega)
    -- representatives, for the finitely many cycles modulo `p` of `B₁`
    let P : B₁ → A₁ → Prop := fun y c => ∃ b u f e g,
      dA c = p • b ∧ c = ((t₁ - 1) ^ i) u + p • f ∧ π₁ u = y + dB' e + p • g
    let rep : B₁ → A₁ := fun y => if h : ∃ c, P y c then h.choose else 0
    refine ⟨(sB ×ˢ s).image fun yz => rep yz.1 + yz.2, fun c b hc ⟨u, f, hcu⟩ => ?_⟩
    have h0 : ((t₀ - 1) ^ i) (dA u) = p • (b - dA f) := by
      rw [← hS, smul_sub, ← hc, hcu, map_add, map_nsmul, add_sub_cancel_right]
    obtain ⟨x, v, hxv⟩ := hker₀ (by omega) h0
    have h1 : dB (π₁ u) = p • π₀ v := by
      rw [← hπ, hxv, map_add, map_nsmul]
      have : π₀ ((t₀ - 1) x) = 0 := by
        change π₀ (t₀ x - x) = 0
        rw [map_sub, hπt, sub_self]
      rw [this, zero_add]
    obtain ⟨y, hy, e, g, hu⟩ := hsB _ _ h1
    have hP : ∃ c, P y c := ⟨c, b, u, f, e, g, hc, hcu, hu⟩
    have hrep : rep y = hP.choose := dif_pos hP
    obtain ⟨b', u', f', e', g', hc', hcu', hu'⟩ := hP.choose_spec
    rw [← hrep] at hc' hcu'
    obtain ⟨E, hE⟩ := hsurj₂ (e - e')
    obtain ⟨G, hG⟩ := hsurj₁ (g - g')
    obtain ⟨x', hx'⟩ := hker₁ (u - u' - dA' E - p • G) (by
      rw [map_sub, map_sub, map_sub, map_nsmul, hπ', hE, hG, hu, hu', map_sub, smul_sub]
      abel)
    let F : A₁ := ((t₁ - 1) ^ i) G + (f - f')
    let c' : A₁ := c - rep y - dA' (((t₂ - 1) ^ i) E) - p • F
    have hc'eq : c' = ((t₁ - 1) ^ (i + 1)) x' := by
      rw [pow_succ, mul_apply', ← hx', map_sub, map_sub, map_sub,
        map_nsmul, ← hS']
      simp only [c', F]
      rw [hcu, hcu', smul_add, smul_sub]
      abel
    obtain ⟨z, hz, e'', f'', hz'⟩ := hs c' (b - b' - dA F) (by
      simp only [c', map_sub, map_nsmul, hdd, hc, hc', smul_sub, sub_zero]) ⟨x', 0, by
      rw [hc'eq, smul_zero, add_zero]⟩
    refine ⟨rep y + z, Finset.mem_image.2 ⟨(y, z), Finset.mem_product.2 ⟨hy, hz⟩, rfl⟩,
      ((t₂ - 1) ^ i) E + e'', F + f'', ?_⟩
    rw [map_add, smul_add]
    simp only [c'] at hz'
    rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add, sub_eq_iff_eq_add] at hz'
    rw [hz']
    abel

end CassonGordon
