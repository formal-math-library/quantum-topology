import Canon.AlgebraicGeometry.Stack.BunG.HiggsBundle.ChernCharacter
import Canon.Lemmas.ComplementaryLemmas.ChernCharacter.Free
import Canon.Lemmas.ComplementaryLemmas.ChernCharacter.Quadric

/-!
# Tests for `RationalChernCharacter`
-/

noncomputable section

namespace ComplementaryLemmas.ChernCharacterTests

open CategoryTheory AlgebraicGeometry Scheme Finset

variable {k : Type} [Field k] [Algebra k ℂ] {X : Scheme.{0}} {s : X ⟶ Spec (.of k)} {E : X.Modules}
  (c : RationalChernCharacter s E)

/-- **In degree two** the Chern character is the first Chern class. -/
theorem ch_one : c.ch 1 = c.chernClass 1 := by
  have h := c.newton 1
  have hf : {a ∈ antidiagonal 1 | a.1 < 1} = {((0, 1) : ℕ × ℕ)} := by decide
  rw [hf, sum_singleton] at h
  simpa [c.isChernClasses.2.1] using h.symm

/-- A multiple of a class by a positive whole number vanishes only if the class does. -/
theorem natCast_mul_eq_zero_iff {B : Type} [TopologicalSpace B] {n : ℕ} (hn : n ≠ 0)
    {x : ComplexCohomology B} : (n : ComplexCohomology B) * x = 0 ↔ x = 0 := by
  have h : (n : ComplexCohomology B) * x = (n : ℂ) • x := by
    rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  rw [h, smul_eq_zero_iff_right (Nat.cast_ne_zero.2 hn)]

/-- **Vanishing.** The Chern character vanishes in positive degrees exactly if the Chern classes
do. -/
theorem ch_eq_zero_iff : (∀ i, 0 < i → c.ch i = 0) ↔ ∀ i, 0 < i → c.chernClass i = 0 := by
  constructor
  · intro h i hi
    have hs := c.newton i
    rw [sum_eq_zero, mul_zero, natCast_mul_eq_zero_iff hi.ne'] at hs
    · exact hs
    · intro a ha
      obtain ⟨ha, hlt⟩ := mem_filter.1 ha
      rw [h a.2 (by have := mem_antidiagonal.1 ha; omega), mul_zero, mul_zero]
  · intro h i hi
    have hs := c.newton i
    rw [h i hi, mul_zero, sum_eq_single (0, i), c.isChernClasses.2.1] at hs
    · rcases Nat.even_or_odd (i + 1) with h1 | h1
      · simpa [h1.neg_one_pow, natCast_mul_eq_zero_iff i.factorial_ne_zero] using hs.symm
      · simpa [h1.neg_one_pow, natCast_mul_eq_zero_iff i.factorial_ne_zero] using hs.symm
    · rintro ⟨a, b⟩ ha hne
      obtain ⟨ha, -⟩ := mem_filter.1 ha
      have h0 : a ≠ 0 := by
        rintro rfl
        exact hne (congrArg (Prod.mk 0) ((zero_add b).symm.trans (mem_antidiagonal.1 ha)))
      rw [h a (Nat.pos_of_ne_zero h0), mul_zero, zero_mul]
    · exact fun h0 => absurd (mem_filter.2 ⟨mem_antidiagonal.2 (zero_add i), hi⟩) h0

/-- **Line bundles.** The Chern character of a line bundle is the exponential of its first Chern
class. -/
theorem factorial_mul_ch (h : c.rank = 1) (i : ℕ) :
    (i.factorial : ComplexCohomology (X.ValuedPoints s ℂ)) * c.ch i = c.chernClass 1 ^ i := by
  obtain ⟨-, h0, hr, -⟩ := c.isChernClasses
  induction i with
  | zero => simp [c.ch_zero, h]
  | succ i ih =>
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simpa using ch_one c
    have hs := c.newton (i + 1)
    rw [hr _ (by omega), mul_zero, sum_eq_add_of_mem (0, i + 1) (1, i)] at hs
    · have h1 := ((isUnit_one.neg.pow _).mul_right_eq_zero).1 hs.symm
      rw [pow_succ', ← ih]
      simpa [h0, ← sub_eq_add_neg, sub_eq_zero] using h1
    · simp
    · simp [hi, add_comm]
    · simp
    · rintro ⟨a, b⟩ ha ⟨h1, h2⟩
      have hab := mem_antidiagonal.1 (mem_filter.1 ha).1
      have : 1 < a := by
        by_contra! h3
        interval_cases a
        · exact h1 (Prod.ext rfl (by simpa using hab))
        · exact h2 (Prod.ext rfl (by simpa [add_comm] using hab))
      rw [hr a (h ▸ this), mul_zero, zero_mul]

include c in
/-- **The rank** is the dimension of the fibres, so it is determined by the sheaf. -/
theorem finrank_complexFibre (x : X.ValuedPoints s ℂ) :
    Module.finrank ℂ (ComplexFibre s E x) = c.rank :=
  ComplexFibre.finrank_eq x c.isLocallyFreeOfRank

/-- **The trivial bundle.** A sheaf with a basis of `r` global sections has a Chern character,
which is `r` in degree zero and vanishes in positive degrees. -/
theorem exists_trivial {r : ℕ} (s : X ⟶ Spec (.of k))
    (φ : SheafOfModules.free (R := X.ringCatSheaf) (Fin r) ≅ E) :
    ∃ c : RationalChernCharacter s E, c.ch 0 = r ∧ ∀ i, 0 < i → c.ch i = 0 := by
  obtain ⟨c, hr, hc⟩ := ChernCharacter.exists_rationalChernCharacter_of_iso s φ
  exact ⟨c, c.ch_zero.trans (congrArg Nat.cast hr), hc⟩

/-- **A bundle that is not trivial.** The images of the projections of the plane to its lines form a
line bundle on the quadric `a (1 - a) = b c`. It has a Chern character, and `ch_1` is not zero. -/
theorem exists_ch_one_ne_zero : ∃ E : ChernCharacter.quadric.left.Modules,
    Nonempty (RationalChernCharacter ChernCharacter.quadric.hom E) ∧
      ∀ c : RationalChernCharacter ChernCharacter.quadric.hom E, c.ch 1 ≠ 0 :=
  ChernCharacter.exists_ch_one_ne_zero

end ComplementaryLemmas.ChernCharacterTests

end
