import Canon.Lemmas.ConformalBlock.Coordinates.LocallyNilpotentExp
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Tactic.NoncommRing

/-!
# Rules for exponentials of locally nilpotent endomorphisms

Exponentials are natural, they intertwine a bilinear map for which the endomorphisms obey the
Leibniz rule, and the exponential of a sum of commuting endomorphisms is the composite. If the
bracket with an element of an algebra is locally nilpotent, its exponential is an automorphism.

## Main definitions

* `Module.End.rightBracket`: the bracket `x ↦ x a - a x`.
* `Module.End.bracketExp`: its exponential, the conjugation by `exp a`.

## Main results

* `Module.End.map_locExp`.
* `Module.End.bilin_locExp`.
* `Module.End.locExp_add`.
-/

noncomputable section

open Finset

namespace Module.End

variable {k V A W : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup A] [Module k A]
  [AddCommGroup W] [Module k W] {DA : Module.End k A} {DV : Module.End k V} {DW : Module.End k W}
  (hA : ∀ a, ∃ n, (DA ^ n) a = 0) (hV : ∀ v, ∃ n, (DV ^ n) v = 0) (hW : ∀ w, ∃ n, (DW ^ n) w = 0)

/-- Exponentials are natural. -/
theorem map_locExp (T : V →ₗ[k] W) (h : ∀ v, DW (T v) = T (DV v)) (v : V) :
    locExp DW hW (T v) = T (locExp DV hV v) := by
  have hn : ∀ n, (DW ^ n) (T v) = T ((DV ^ n) v) := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', mul_apply, ih, h, pow_succ', mul_apply]
  obtain ⟨N, hN⟩ := hV v
  rw [locExp_apply_eq_truncExp hV hN le_rfl,
    locExp_apply_eq_truncExp hW (by rw [hn, hN, map_zero]) le_rfl, truncExp_apply, truncExp_apply,
    map_sum]
  exact sum_congr rfl fun n _ => by rw [hn, map_smul]

/-- Equal endomorphisms have equal exponentials. -/
theorem locExp_congr {D : Module.End k V} (h : D = DV) (hD : ∀ v, ∃ n, (D ^ n) v = 0) (v : V) :
    locExp D hD v = locExp DV hV v := by
  subst h
  rfl

/-- The exponential of an endomorphism that kills a vector fixes it. -/
theorem locExp_apply_of_eq_zero {v : V} (h : DV v = 0) : locExp DV hV v = v := by
  rw [locExp_apply_eq_truncExp hV (N := 1) (by rwa [pow_one]) le_rfl, truncExp_apply]
  simp

/-- The exponential of an endomorphism whose square kills a vector. -/
theorem locExp_apply_of_sq_eq_zero {v : V} (h : DV (DV v) = 0) : locExp DV hV v = v + DV v := by
  rw [locExp_apply_eq_truncExp hV (N := 2) (by rwa [pow_two]) le_rfl, truncExp_apply]
  simp [sum_range_succ]

/-- The exponential changes a vector by its images under the positive powers. -/
theorem locExp_sub_mem (S : Submodule k V) {v : V} (h : ∀ n, (DV ^ (n + 1)) v ∈ S) :
    locExp DV hV v - v ∈ S := by
  obtain ⟨N, hN⟩ := hV v
  rw [locExp_apply_eq_truncExp hV hN (Nat.le_succ N), truncExp_apply, sum_range_succ', pow_zero,
    Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, one_apply, add_sub_cancel_right]
  exact sum_mem fun n _ => S.smul_mem _ (h n)

variable [CharZero k]

/-- **Exponentials intertwine a bilinear map with the Leibniz rule.** -/
theorem bilin_locExp (B : A →ₗ[k] V →ₗ[k] W) (h : ∀ a v, DW (B a v) = B (DA a) v + B a (DV v))
    (a : A) (v : V) : locExp DW hW (B a v) = B (locExp DA hA a) (locExp DV hV v) := by
  obtain ⟨m, hm⟩ := hA a
  obtain ⟨n, hn⟩ := hV v
  have h0 : ∀ i j, m + n ≤ i + j → B ((DA ^ i) a) ((DV ^ j) v) = 0 := fun i j hij => by
    rcases le_or_gt m i with hi | hi
    · rw [pow_map_zero_of_le hi hm, map_zero, LinearMap.zero_apply]
    · rw [pow_map_zero_of_le (by omega : n ≤ j) hn, map_zero]
  have hz : (DW ^ (m + n)) (B a v) = 0 := by
    rw [pow_bilin B h]
    exact sum_eq_zero fun ij hij => by
      rw [h0 _ _ (HasAntidiagonal.mem_antidiagonal.1 hij).ge, smul_zero]
  rw [locExp_apply_eq_truncExp hW hz le_rfl, locExp_apply_eq_truncExp hA hm (Nat.le_add_right m n),
    locExp_apply_eq_truncExp hV hn (Nat.le_add_left n m)]
  exact (sub_eq_zero.1 ((Submodule.mem_bot k).1 (truncExp_bilin_sub_mem B h a v ⊥ (m + n)
    fun i j hij => (Submodule.mem_bot k).2 (h0 i j hij)))).symm

/-- **The exponential of a sum of commuting endomorphisms.** -/
theorem locExp_add {D D' : Module.End k V} (hD : ∀ v, ∃ n, (D ^ n) v = 0)
    (hD' : ∀ v, ∃ n, (D' ^ n) v = 0) (hs : ∀ v, ∃ n, ((D + D') ^ n) v = 0) (hc : Commute D D')
    (v : V) : locExp (D + D') hs v = locExp D hD (locExp D' hD' v) := by
  obtain ⟨n, hn⟩ := hD' v
  obtain ⟨s, hs'⟩ := hs v
  choose m hm using fun j => hD ((D' ^ j) v)
  let I := n + (range n).sup m + s
  have h0 : ∀ i j, (range n).sup m ≤ i ∨ n ≤ j → (D ^ i) ((D' ^ j) v) = 0 := fun i j hij => by
    by_cases hj : n ≤ j
    · rw [pow_map_zero_of_le hj hn, map_zero]
    · exact pow_map_zero_of_le ((le_sup (f := m) (mem_range.2 (not_le.1 hj))).trans
        (hij.resolve_right hj)) (hm j)
  have hw : (D ^ I) (truncExp D' I v) = 0 := by
    rw [truncExp_apply, map_sum]
    exact sum_eq_zero fun j _ => by rw [map_smul, h0 I j (Or.inl (by omega)), smul_zero]
  let d : Subalgebra.centralizer k {D'} := ⟨D, by
    rw [Subalgebra.mem_centralizer_iff]
    rintro _ rfl
    exact hc.eq.symm⟩
  have hd : ∀ i, (LinearMap.mulLeft k d ^ i) 1 = d ^ i := fun i => by
    rw [LinearMap.pow_mulLeft, LinearMap.mulLeft_apply, mul_one]
  have h1 := truncExp_bilin_sub_mem (Subalgebra.centralizer k {D'}).val.toLinearMap
    (DA := LinearMap.mulLeft k d) (DV := D') (DW := D + D') (fun a v => by
      have ha := LinearMap.congr_fun ((Subalgebra.mem_centralizer_iff k).1 a.2 D' rfl) v
      exact congrArg (D (a.1 v) + ·) ha) 1 v ⊥ I fun i j hij => by
      rw [hd]
      exact (Submodule.mem_bot k).2 (h0 i j (by omega))
  have h2 : (Subalgebra.centralizer k {D'}).val (truncExp (LinearMap.mulLeft k d) I 1) =
      truncExp D I := by
    rw [truncExp_apply, map_sum]
    exact sum_congr rfl fun i _ => by rw [hd, map_smul, map_pow]; rfl
  rw [locExp_apply_eq_truncExp hD' hn (by omega : n ≤ I), locExp_apply_eq_truncExp hD hw le_rfl,
    locExp_apply_eq_truncExp hs hs' (by omega : s ≤ I), ← h2]
  exact (sub_eq_zero.1 ((Submodule.mem_bot k).1 h1)).symm

variable {B : Type*} [Ring B] [Algebra k B]

variable (k) in
omit [CharZero k] in
/-- The bracket `x ↦ x a - a x` in an algebra. -/
def rightBracket (a : B) : Module.End k B :=
  LinearMap.mulRight k a - LinearMap.mulLeft k a

omit [CharZero k] in
theorem rightBracket_apply (a x : B) : rightBracket k a x = x * a - a * x :=
  rfl

omit [CharZero k] in
/-- The bracket with an element is a derivation. -/
theorem rightBracket_mul (a x y : B) :
    rightBracket k a (x * y) = rightBracket k a x * y + x * rightBracket k a y := by
  simp only [rightBracket_apply]
  noncomm_ring

omit [CharZero k] in
/-- Brackets with commuting elements commute. -/
theorem commute_rightBracket {a b : B} (h : Commute a b) :
    Commute (rightBracket k a) (rightBracket k b) := by
  refine LinearMap.ext fun x => ?_
  change (x * b - b * x) * a - a * (x * b - b * x) = (x * a - a * x) * b - b * (x * a - a * x)
  have h1 : x * b * a = x * a * b := by rw [mul_assoc, mul_assoc, h.eq]
  have h2 : a * (b * x) = b * (a * x) := by rw [← mul_assoc, ← mul_assoc, h.eq]
  rw [sub_mul, sub_mul, mul_sub, mul_sub, h1, h2]
  simp only [mul_assoc]
  abel

variable {a : B} (ha : ∀ x, ∃ n, (rightBracket k a ^ n) x = 0)

/-- Conjugation by the exponential of an element with locally nilpotent bracket. -/
def bracketExp : B ≃ₐ[k] B :=
  AlgEquiv.ofLinearEquiv (locExpEquiv (rightBracket k a) ha)
    (locExp_apply_of_eq_zero ha (by rw [rightBracket_apply, one_mul, mul_one, sub_self]))
    (bilin_locExp ha ha ha (LinearMap.mul k B) (rightBracket_mul a))

/-- Conjugations by exponentials of commuting elements compose. -/
theorem bracketExp_add {b : B} (hb : ∀ x, ∃ n, (rightBracket k b ^ n) x = 0)
    (hs : ∀ x, ∃ n, (rightBracket k (a + b) ^ n) x = 0) (h : Commute a b) (x : B) :
    bracketExp hs x = bracketExp ha (bracketExp hb x) := by
  have e : rightBracket k (a + b) = rightBracket k a + rightBracket k b :=
    LinearMap.ext fun y => by
      simp only [rightBracket_apply, LinearMap.add_apply, mul_add, add_mul]
      abel
  exact (locExp_congr (e ▸ hs) e hs x).trans
    (locExp_add ha hb (e ▸ hs) (commute_rightBracket h) x)

end Module.End
