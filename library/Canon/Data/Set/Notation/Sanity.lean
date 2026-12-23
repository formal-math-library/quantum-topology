import Canon.Data.Set.Notation
import Mathlib.Data.Complex.Basic
import Mathlib.Data.PNat.Defs
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.SetTheory.Cardinal.Finite

namespace NotationSanity

/-- `ℚ` is a field: `2` is invertible. Catches `ℚ` transcribed onto a ring such as `ℤ`.
Catalogue: nt-not-integers-rationals-reals-complex-numbers. -/
theorem rat_half_add_half : (1 / 2 : ℚ) + 1 / 2 = 1 := by norm_num

/-- `ℤ` is a ring and not a field: `2` is not a unit. Catches `ℤ` transcribed onto `ℚ`.
Catalogue: nt-not-integers-rationals-reals-complex-numbers. -/
theorem int_two_not_isUnit : ¬IsUnit (2 : ℤ) := by
  rw [Int.isUnit_iff]
  omega

/-- `ℂ` contains a square root of `-1`. Catches `ℂ` transcribed onto `ℝ`.
Catalogue: nt-not-integers-rationals-reals-complex-numbers. -/
theorem complex_I_sq : Complex.I ^ 2 = -1 := Complex.I_sq

/-- `𝔽_5 = ℤ/5ℤ` has exactly `5` elements. Catches `𝔽_p` read as `ℤ_p` or as `ZMod (p - 1)`.
Catalogue: nt-not-integers-rationals-reals-complex-numbers. -/
theorem zmod_five_card : Fintype.card (ZMod 5) = 5 := ZMod.card 5

/-- `ℕ = {0, 1, 2, …}`: the elements below `3` are `0, 1, 2`. Catches `ℕ` starting at `1`.
Catalogue: nt-not-natural-numbers. -/
theorem nat_range_three : Finset.range 3 = {0, 1, 2} := by decide

/-- Not every natural number is positive. Catches `ℕ` rebound to the positive integers.
Catalogue: nt-not-natural-numbers. -/
theorem nat_not_forall_pos : ¬∀ n : ℕ, 0 < n := fun h => (h 0).ne rfl

/-- Stein's `N = {1, 2, 3, …}` is `ℕ+`, every element of which is positive. Catches Stein's `N`
transcribed onto `ℕ` without the hypothesis `0 < n`. Catalogue: nt-not-natural-numbers. -/
theorem pnat_pos (n : ℕ+) : 0 < (n : ℕ) := n.pos

/-- A canonical isomorphism is a given equivalence, so its inverse is a map that statements can
evaluate: the inverse of the Chinese remainder equivalence `ℤ/6 ≃ ℤ/2 × ℤ/3` sends `(1, 2)` to
`5`. Catches a canonical isomorphism transcribed as a one-way homomorphism, which has no inverse
to evaluate. Catalogue: nt-not-definitional-equality-and-canonical-isomorphism-notation. -/
theorem chineseRemainder_symm_one_two :
    (ZMod.chineseRemainder (m := 2) (n := 3) (by decide)).symm (1, 2) = 5 := by
  rw [RingEquiv.symm_apply_eq]
  ext <;> rfl

/-- A canonical isomorphism is a given term that statements can evaluate: the Chinese remainder
equivalence `ℤ/6 ≃ ℤ/2 × ℤ/3` sends `5` to `(1, 2)`. Catches a canonical isomorphism transcribed
as a bare `Nonempty`, which has no map to evaluate.
Catalogue: nt-not-definitional-equality-and-canonical-isomorphism-notation. -/
theorem chineseRemainder_five :
    ZMod.chineseRemainder (m := 2) (n := 3) (by decide) 5 = (1, 2) := by
  ext <;> rfl

/-- Milne's `X ≅ Y` (⸢isomorphic⸣) is a proposition: `ℤ/6` and `ℤ/2 × ℤ/3` are isomorphic rings.
Catalogue: nt-not-versus. -/
theorem zmod_six_isomorphic : Nonempty (ZMod 6 ≃+* ZMod 2 × ZMod 3) :=
  ⟨ZMod.chineseRemainder (m := 2) (n := 3) (by decide)⟩

/-- A set of size `2` is not isomorphic to one of size `3`. Catches ⸢isomorphic⸣ transcribed so
that any two objects qualify. Catalogue: nt-not-versus. -/
theorem not_isomorphic_fin_two_three : ¬Nonempty (Fin 2 ≃ Fin 3) := by
  rintro ⟨e⟩
  simpa using Fintype.card_congr e

/-- Milne's ⸢unique isomorphism⸣: `ℤ` has exactly one ring automorphism, so `Subsingleton` is the
uniqueness clause. Catches ⸢unique⸣ transcribed as mere existence. Catalogue: nt-not-versus. -/
theorem int_ringEquiv_subsingleton : Subsingleton (ℤ ≃+* ℤ) :=
  ⟨fun e f => RingEquiv.ext fun x => RingHom.congr_fun (RingHom.ext_int e.toRingHom f.toRingHom) x⟩

/-- `Bool` has two distinct self-equivalences: being isomorphic does not single out a canonical
isomorphism. Catches Milne's `≃` transcribed as `Nonempty`. Catalogue: nt-not-versus. -/
theorem bool_equiv_not_subsingleton : ¬Subsingleton (Bool ≃ Bool) := by
  intro h
  have := congrArg (· true) (h.elim (Equiv.refl Bool) (Equiv.swap true false))
  simp at this

/-- Doubling `ℕ ↪ ℕ` is injective and not surjective. Catches `↪` read as a bijection.
Catalogue: nt-not-and. -/
theorem double_injective_not_surjective :
    Function.Injective (fun n : ℕ => 2 * n) ∧ ¬Function.Surjective (fun n : ℕ => 2 * n) := by
  refine ⟨fun a b h => by simpa using h, fun h => ?_⟩
  obtain ⟨n, hn : 2 * n = 1⟩ := h 1
  omega

/-- `Int.toNat : ℤ ↠ ℕ` is surjective and not injective. Catches `↠` read as a bijection.
Catalogue: nt-not-and. -/
theorem toNat_surjective_not_injective :
    Function.Surjective Int.toNat ∧ ¬Function.Injective Int.toNat := by
  refine ⟨fun m => ⟨m, by simp⟩, fun h => ?_⟩
  have := @h (-1) 0 rfl
  omega

/-- An injective homomorphism `ℤ ↪ ℚ` is `Function.Injective ⇑f` of the bundled map.
Catalogue: nt-not-and. -/
theorem intCast_injective : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective

/-- `#{0, 1, 2} = 3`. Catches a count that is off by one or ignores duplicates wrongly.
Catalogue: nt-not-cardinality-notation. -/
theorem ncard_zero_one_two : ({0, 1, 2} : Set ℕ).ncard = 3 := by
  rw [Set.ncard_eq_toFinset_card']
  rfl

/-- The empty set has cardinality `0` in every reading. Catalogue: nt-not-cardinality-notation. -/
theorem card_empty :
    (∅ : Set ℕ).ncard = 0 ∧ (∅ : Set ℕ).encard = 0 ∧ Cardinal.mk (∅ : Set ℕ) = 0 :=
  ⟨Set.ncard_empty ℕ, Set.encard_empty, Cardinal.mk_eq_zero _⟩

/-- `Set.ncard` gives the junk value `0` on an infinite set while `Set.encard` gives `⊤`. Catches
an infinite `#S` transcribed with `ncard` and no finiteness hypothesis.
Catalogue: nt-not-cardinality-notation. -/
theorem ncard_univ_nat_junk :
    (Set.univ : Set ℕ).ncard = 0 ∧ (Set.univ : Set ℕ).encard = ⊤ :=
  ⟨Set.Infinite.ncard Set.infinite_univ, Set.encard_eq_top_iff.2 Set.infinite_univ⟩

/-- At full generality `#S` is `Cardinal.mk`, which sees `#ℕ = ℵ₀`. Catches a transcription
onto a `ℕ`-valued count. Catalogue: nt-not-cardinality-notation. -/
theorem mk_nat : Cardinal.mk ℕ = Cardinal.aleph0 := Cardinal.mk_nat

/-- `𝔭 = (2) ⊂ ℤ` is a prime ideal. Catalogue: nt-not-gothic-letters-for-ideals. -/
theorem span_two_isPrime : (Ideal.span {(2 : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime two_ne_zero).2 Int.prime_two

/-- `𝔪 = (2) ⊂ ℤ` is a maximal ideal. Catalogue: nt-not-gothic-letters-for-ideals. -/
theorem span_two_isMaximal : (Ideal.span {(2 : ℤ)}).IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible Int.prime_two.irreducible

/-- The letter carries no hypothesis: `𝔞 = (4)` is an ideal of `ℤ` that is not prime. Catches a
Fraktur letter transcribed as ⸢prime ideal⸣. Catalogue: nt-not-gothic-letters-for-ideals. -/
theorem span_four_not_isPrime : ¬(Ideal.span {(4 : ℤ)}).IsPrime := by
  rw [Ideal.span_singleton_prime (by norm_num)]
  intro h
  exact (h.dvd_mul.1 (by norm_num : (4 : ℤ) ∣ 2 * 2)).elim (by norm_num) (by norm_num)

end NotationSanity
