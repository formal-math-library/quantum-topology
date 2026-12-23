import Canon.Crystal.Abstract
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Lemmas on abstract crystals

* First consequences of Kashiwara's axioms that hold in every abstract crystal: finiteness of
  `ε_i` and `φ_i` along a nonzero operator and the value `⟨h_i, α_i⟩ = 2` that the axioms force.
* The iterates `ẽ_i^k` and `f̃_i^k` of the operators, how `ε_i`, `φ_i` and the weight change
  along them, and what upper and lower normality say in terms of them.
* Words: a word `i_1 ⋯ i_k` in the index set acts on an element of a crystal as
  `f̃_{i_1} ⋯ f̃_{i_k}`, and the elements reached from `b₀` by paths of the crystal graph are the
  nonzero values of words on `b₀`.
* Isomorphisms of crystals compose and can be inverted, and they transport iterated operators,
  words, the crystal graph, normality and highest weight elements.
* A weight map and locally nilpotent operators `ẽ_i` with partial inverses `f̃_i` are the data of
  an upper normal crystal.
-/

namespace AbstractCrystal

variable {I P : Type*} [AddCommGroup P] {α : I → P} {h : I → P →+ ℤ}

section Basic

variable {B : Type*} (C : AbstractCrystal α h B)

/-- `ẽ_i b = b'` exactly when `f̃_i b' = b`. -/
theorem e_eq_some_iff {i : I} {b b' : B} : C.e i b = some b' ↔ C.f i b' = some b :=
  (C.f_eq_some_iff i b' b).symm

/-- `φ_i(b)` is `-∞` exactly when `ε_i(b)` is. -/
theorem φ_eq_bot_iff {i : I} {b : B} : C.φ i b = ⊥ ↔ C.ε i b = ⊥ := by
  rw [C.φ_eq_ε_add]; simp

/-- If `ẽ_i b` is not zero then `φ_i(b)` is finite. -/
theorem φ_ne_bot_of_e {i : I} {b b' : B} (hb : C.e i b = some b') : C.φ i b ≠ ⊥ := by
  intro hφ
  rw [C.e_eq_none_of_φ i b hφ] at hb
  exact absurd hb (by simp)

/-- If `ẽ_i b` is not zero then `ε_i(b)` is finite. -/
theorem ε_ne_bot_of_e {i : I} {b b' : B} (hb : C.e i b = some b') : C.ε i b ≠ ⊥ :=
  fun hε => C.φ_ne_bot_of_e hb (C.φ_eq_bot_iff.2 hε)

/-- The integer values of `ε_i` and `φ_i` at the two ends of an arrow `b' = ẽ_i b`: with
`a = ε_i(b)` and `n = ⟨h_i, wt b⟩`, one has `ε_i(b') = a - 1`, `φ_i(b) = a + n`,
`φ_i(b') = a + n + 1`, `⟨h_i, wt b'⟩ = n + 2` and `⟨h_i, α_i⟩ = 2`. -/
theorem exists_int_of_e {i : I} {b b' : B} (hb : C.e i b = some b') :
    ∃ a : ℤ, C.ε i b = (a : WithBot ℤ) ∧ C.ε i b' = ((a - 1 : ℤ) : WithBot ℤ) ∧
      C.φ i b = ((a + h i (C.wt b) : ℤ) : WithBot ℤ) ∧
      C.φ i b' = ((a + h i (C.wt b) + 1 : ℤ) : WithBot ℤ) ∧
      h i (C.wt b') = h i (C.wt b) + 2 ∧ h i (α i) = 2 := by
  have h1 := C.ε_of_e i b b' hb
  have h2 := C.φ_of_e i b b' hb
  have h3 := C.wt_of_e i b b' hb
  have h4 := C.φ_eq_ε_add i b
  have h5 := C.φ_eq_ε_add i b'
  have h6 := C.ε_ne_bot_of_e hb
  rw [h3, map_add] at h5
  revert h1 h2 h4 h5 h6
  generalize C.ε i b = x, C.ε i b' = x', C.φ i b = y, C.φ i b' = y'
  intro h1 h2 h4 h5 h6
  induction x using WithBot.recBotCoe with
  | bot => exact absurd rfl h6
  | coe a =>
    induction x' using WithBot.recBotCoe with
    | bot => simp at h1
    | coe a' =>
      subst h4
      have ha : a' + 1 = a := by exact_mod_cast h1
      subst h5
      have hh : a' + (h i (C.wt b) + h i (α i)) = a + h i (C.wt b) + 1 := by exact_mod_cast h2
      have h2' : h i (α i) = 2 := by omega
      refine ⟨a, rfl, ?_, ?_, ?_, ?_, h2'⟩
      · congr 1; omega
      · norm_cast
      · norm_cast
      · rw [h3, map_add, h2']

/-- The axioms force `⟨h_i, α_i⟩ = 2` as soon as some `ẽ_i b` is not zero. -/
theorem apply_root_eq_two_of_e {i : I} {b b' : B} (hb : C.e i b = some b') : h i (α i) = 2 :=
  let ⟨_, _, _, _, _, _, h2⟩ := C.exists_int_of_e hb
  h2

/-- The integer values of `ε_i` and `φ_i` at the two ends of an arrow `b' = f̃_i b`: with
`a = ε_i(b)` and `n = ⟨h_i, wt b⟩`, one has `ε_i(b') = a + 1`, `φ_i(b) = a + n`,
`φ_i(b') = a + n - 1`, `⟨h_i, wt b'⟩ = n - 2` and `⟨h_i, α_i⟩ = 2`. -/
theorem exists_int_of_f {i : I} {b b' : B} (hb : C.f i b = some b') :
    ∃ a : ℤ, C.ε i b = (a : WithBot ℤ) ∧ C.ε i b' = ((a + 1 : ℤ) : WithBot ℤ) ∧
      C.φ i b = ((a + h i (C.wt b) : ℤ) : WithBot ℤ) ∧
      C.φ i b' = ((a + h i (C.wt b) - 1 : ℤ) : WithBot ℤ) ∧
      h i (C.wt b') = h i (C.wt b) - 2 ∧ h i (α i) = 2 := by
  obtain ⟨a, h1, h2, h3, h4, h5, h6⟩ := C.exists_int_of_e ((C.f_eq_some_iff i b b').1 hb)
  refine ⟨a - 1, ?_, ?_, ?_, ?_, ?_, h6⟩
  · rw [h2]
  · rw [h1]; congr 1; omega
  · rw [h4]; congr 1; omega
  · rw [h3]; congr 1; omega
  · omega

end Basic

section Iterate

variable {B : Type*} (C : AbstractCrystal α h B)

/-- `ẽ_i^0 b = b`. -/
@[simp]
theorem eIter_zero (i : I) (b : B) : C.eIter i 0 b = some b :=
  rfl

/-- `f̃_i^0 b = b`. -/
@[simp]
theorem fIter_zero (i : I) (b : B) : C.fIter i 0 b = some b :=
  rfl

/-- `ẽ_i^(k+1) b = ẽ_i (ẽ_i^k b)`. -/
theorem eIter_succ (i : I) (k : ℕ) (b : B) :
    C.eIter i (k + 1) b = (C.eIter i k b).bind (C.e i) :=
  Function.iterate_succ_apply' _ _ _

/-- `f̃_i^(k+1) b = f̃_i (f̃_i^k b)`. -/
theorem fIter_succ (i : I) (k : ℕ) (b : B) :
    C.fIter i (k + 1) b = (C.fIter i k b).bind (C.f i) :=
  Function.iterate_succ_apply' _ _ _

/-- `ẽ_i^(k+1) b = ẽ_i^k (ẽ_i b)`. -/
theorem eIter_succ' (i : I) (k : ℕ) (b : B) :
    C.eIter i (k + 1) b = (C.e i b).bind (C.eIter i k) := by
  induction k generalizing b with
  | zero => rw [eIter_succ, eIter_zero, Option.bind_some]; cases C.e i b <;> rfl
  | succ k ih =>
    rw [eIter_succ, ih]
    cases hb : C.e i b with
    | none => rfl
    | some b' => simp only [Option.bind_some]; rw [eIter_succ]

/-- `f̃_i^(k+1) b = f̃_i^k (f̃_i b)`. -/
theorem fIter_succ' (i : I) (k : ℕ) (b : B) :
    C.fIter i (k + 1) b = (C.f i b).bind (C.fIter i k) := by
  induction k generalizing b with
  | zero => rw [fIter_succ, fIter_zero, Option.bind_some]; cases C.f i b <;> rfl
  | succ k ih =>
    rw [fIter_succ, ih]
    cases hb : C.f i b with
    | none => rfl
    | some b' => simp only [Option.bind_some]; rw [fIter_succ]

/-- `ẽ_i^1 b = ẽ_i b`. -/
@[simp]
theorem eIter_one (i : I) (b : B) : C.eIter i 1 b = C.e i b := by
  rw [eIter_succ, eIter_zero]; rfl

/-- `f̃_i^1 b = f̃_i b`. -/
@[simp]
theorem fIter_one (i : I) (b : B) : C.fIter i 1 b = C.f i b := by
  rw [fIter_succ, fIter_zero]; rfl

/-- Once an iterate of `ẽ_i` vanishes, so does the next one. -/
theorem eIter_succ_eq_none {i : I} {k : ℕ} {b : B} (hk : C.eIter i k b = none) :
    C.eIter i (k + 1) b = none := by
  rw [eIter_succ, hk]; rfl

/-- Once an iterate of `f̃_i` vanishes, so does the next one. -/
theorem fIter_succ_eq_none {i : I} {k : ℕ} {b : B} (hk : C.fIter i k b = none) :
    C.fIter i (k + 1) b = none := by
  rw [fIter_succ, hk]; rfl

/-- Once an iterate of `ẽ_i` vanishes, so do all later ones. -/
theorem eIter_eq_none_of_le {i : I} {k l : ℕ} {b : B} (hkl : k ≤ l)
    (hk : C.eIter i k b = none) : C.eIter i l b = none := by
  induction hkl with
  | refl => exact hk
  | step _ ih => exact C.eIter_succ_eq_none ih

/-- Once an iterate of `f̃_i` vanishes, so do all later ones. -/
theorem fIter_eq_none_of_le {i : I} {k l : ℕ} {b : B} (hkl : k ≤ l)
    (hk : C.fIter i k b = none) : C.fIter i l b = none := by
  induction hkl with
  | refl => exact hk
  | step _ ih => exact C.fIter_succ_eq_none ih

/-- `ẽ_i^k b = b'` exactly when `f̃_i^k b' = b`. -/
theorem eIter_eq_some_iff {i : I} {k : ℕ} {b b' : B} :
    C.eIter i k b = some b' ↔ C.fIter i k b' = some b := by
  induction k generalizing b b' with
  | zero => simp only [eIter_zero, fIter_zero, Option.some.injEq]; exact eq_comm
  | succ k ih =>
    rw [eIter_succ, fIter_succ', Option.bind_eq_some_iff, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨c, hc, hcb⟩
      exact ⟨c, (C.f_eq_some_iff i b' c).2 hcb, ih.1 hc⟩
    · rintro ⟨c, hc, hcb⟩
      exact ⟨c, ih.2 hcb, (C.f_eq_some_iff i b' c).1 hc⟩

/-- Along `b' = ẽ_i^k b` the value of `ε_i` drops by `k`. -/
theorem ε_of_eIter {i : I} {k : ℕ} {b b' : B} (hb : C.eIter i k b = some b') :
    C.ε i b = C.ε i b' + ((k : ℤ) : WithBot ℤ) := by
  induction k generalizing b' with
  | zero =>
    rw [eIter_zero, Option.some.injEq] at hb
    subst hb
    simp
  | succ k ih =>
    rw [eIter_succ, Option.bind_eq_some_iff] at hb
    obtain ⟨c, hc, hcb⟩ := hb
    rw [ih hc, ← C.ε_of_e i c b' hcb, add_assoc]
    congr 1
    rw [← WithBot.coe_one, ← WithBot.coe_add, add_comm]
    rfl

/-- Along `b' = f̃_i^k b` the weight drops by `k α_i`. -/
theorem wt_of_fIter {i : I} {k : ℕ} {b b' : B} (hb : C.fIter i k b = some b') :
    C.wt b' = C.wt b - k • α i := by
  induction k generalizing b' with
  | zero =>
    rw [fIter_zero, Option.some.injEq] at hb
    subst hb
    simp
  | succ k ih =>
    rw [fIter_succ, Option.bind_eq_some_iff] at hb
    obtain ⟨c, hc, hcb⟩ := hb
    rw [C.wt_of_f i c b' hcb, ih hc, succ_nsmul, sub_sub]

/-- In an upper normal crystal, `ε_i(b)` is a natural number `n` with `ẽ_i^n b ≠ 0` and
`ẽ_i^(n+1) b = 0`. -/
theorem IsUpperNormal.exists_nat {C : AbstractCrystal α h B} (hC : C.IsUpperNormal) (i : I)
    (b : B) : ∃ n : ℕ, C.ε i b = ((n : ℤ) : WithBot ℤ) ∧ C.eIter i n b ≠ none ∧
      C.eIter i (n + 1) b = none := by
  obtain ⟨⟨n, hn, hε⟩, hmax⟩ := hC i b
  refine ⟨n, hε, hn, ?_⟩
  by_contra hne
  have hle := hmax ⟨n + 1, hne, rfl⟩
  rw [hε, WithBot.coe_le_coe] at hle
  push_cast at hle
  omega

/-- In a lower normal crystal, `φ_i(b)` is a natural number `n` with `f̃_i^n b ≠ 0` and
`f̃_i^(n+1) b = 0`. -/
theorem IsLowerNormal.exists_nat {C : AbstractCrystal α h B} (hC : C.IsLowerNormal) (i : I)
    (b : B) : ∃ n : ℕ, C.φ i b = ((n : ℤ) : WithBot ℤ) ∧ C.fIter i n b ≠ none ∧
      C.fIter i (n + 1) b = none := by
  obtain ⟨⟨n, hn, hφ⟩, hmax⟩ := hC i b
  refine ⟨n, hφ, hn, ?_⟩
  by_contra hne
  have hle := hmax ⟨n + 1, hne, rfl⟩
  rw [hφ, WithBot.coe_le_coe] at hle
  push_cast at hle
  omega

/-- A crystal is upper normal as soon as every `ε_i(b)` is a natural number `n` with
`ẽ_i^n b ≠ 0` and `ẽ_i^(n+1) b = 0`. -/
theorem isUpperNormal_of_exists_nat
    (hC : ∀ i b, ∃ n : ℕ, C.ε i b = ((n : ℤ) : WithBot ℤ) ∧ C.eIter i n b ≠ none ∧
      C.eIter i (n + 1) b = none) : C.IsUpperNormal := by
  intro i b
  obtain ⟨n, hε, hn, hn'⟩ := hC i b
  refine ⟨⟨n, hn, hε⟩, ?_⟩
  rintro x ⟨k, hk, rfl⟩
  rw [hε, WithBot.coe_le_coe]
  by_contra hlt
  exact hk (C.eIter_eq_none_of_le (by omega) hn')

/-- A crystal is lower normal as soon as every `φ_i(b)` is a natural number `n` with
`f̃_i^n b ≠ 0` and `f̃_i^(n+1) b = 0`. -/
theorem isLowerNormal_of_exists_nat
    (hC : ∀ i b, ∃ n : ℕ, C.φ i b = ((n : ℤ) : WithBot ℤ) ∧ C.fIter i n b ≠ none ∧
      C.fIter i (n + 1) b = none) : C.IsLowerNormal := by
  intro i b
  obtain ⟨n, hφ, hn, hn'⟩ := hC i b
  refine ⟨⟨n, hn, hφ⟩, ?_⟩
  rintro x ⟨k, hk, rfl⟩
  rw [hφ, WithBot.coe_le_coe]
  by_contra hlt
  exact hk (C.fIter_eq_none_of_le (by omega) hn')

/-- In an upper normal crystal, `ẽ_i b = 0` exactly when `ε_i(b) = 0`. -/
theorem IsUpperNormal.e_eq_none_iff {C : AbstractCrystal α h B} (hC : C.IsUpperNormal) (i : I)
    (b : B) : C.e i b = none ↔ C.ε i b = 0 := by
  obtain ⟨n, hε, hn, hn'⟩ := hC.exists_nat i b
  constructor
  · intro he
    have : n = 0 := by
      by_contra h0
      exact hn (C.eIter_eq_none_of_le (Nat.one_le_iff_ne_zero.2 h0) (by rw [eIter_one]; exact he))
    rw [hε, this]; rfl
  · intro h0
    have : n = 0 := by
      rw [hε, ← WithBot.coe_zero, WithBot.coe_inj] at h0
      exact_mod_cast h0
    subst this
    rw [← eIter_one]; exact hn'

/-- In a lower normal crystal, `f̃_i b = 0` exactly when `φ_i(b) = 0`. -/
theorem IsLowerNormal.f_eq_none_iff {C : AbstractCrystal α h B} (hC : C.IsLowerNormal) (i : I)
    (b : B) : C.f i b = none ↔ C.φ i b = 0 := by
  obtain ⟨n, hφ, hn, hn'⟩ := hC.exists_nat i b
  constructor
  · intro hf
    have : n = 0 := by
      by_contra h0
      exact hn (C.fIter_eq_none_of_le (Nat.one_le_iff_ne_zero.2 h0) (by rw [fIter_one]; exact hf))
    rw [hφ, this]; rfl
  · intro h0
    have : n = 0 := by
      rw [hφ, ← WithBot.coe_zero, WithBot.coe_inj] at h0
      exact_mod_cast h0
    subst this
    rw [← fIter_one]; exact hn'

/-- In an upper normal crystal every `ε_i(b)` is at least `0`. -/
theorem IsUpperNormal.zero_le_ε {C : AbstractCrystal α h B} (hC : C.IsUpperNormal) (i : I)
    (b : B) : 0 ≤ C.ε i b := by
  obtain ⟨n, hε, -, -⟩ := hC.exists_nat i b
  rw [hε, ← WithBot.coe_zero, WithBot.coe_le_coe]
  exact Int.natCast_nonneg n

/-- In a lower normal crystal every `φ_i(b)` is at least `0`. -/
theorem IsLowerNormal.zero_le_φ {C : AbstractCrystal α h B} (hC : C.IsLowerNormal) (i : I)
    (b : B) : 0 ≤ C.φ i b := by
  obtain ⟨n, hφ, -, -⟩ := hC.exists_nat i b
  rw [hφ, ← WithBot.coe_zero, WithBot.coe_le_coe]
  exact Int.natCast_nonneg n

end Iterate

section Graph

variable {B : Type*} (C : AbstractCrystal α h B)

/-- The value `f̃_{i_1} ⋯ f̃_{i_k} b` of the word `[i_1, …, i_k]` on `b`, as an element of
`B ∪ {0}`; the last letter acts first. -/
def fWord (w : List I) (b : B) : Option B :=
  w.foldr (fun i x => x.bind (C.f i)) (some b)

/-- The empty word fixes every element. -/
@[simp]
theorem fWord_nil (b : B) : C.fWord [] b = some b :=
  rfl

/-- `f̃_i (f̃_w b)` is the value of the word `i w`. -/
@[simp]
theorem fWord_cons (i : I) (w : List I) (b : B) :
    C.fWord (i :: w) b = (C.fWord w b).bind (C.f i) :=
  rfl

/-- The value of a concatenation `v w` is the value of `v` on the value of `w`. -/
theorem fWord_append (v w : List I) (b : B) :
    C.fWord (v ++ w) b = (C.fWord w b).bind (C.fWord v) := by
  induction v with
  | nil =>
    rw [List.nil_append]
    cases hw : C.fWord w b <;> rfl
  | cons i v ih =>
    rw [List.cons_append, fWord_cons, ih]
    cases hw : C.fWord w b <;> rfl

/-- The word `i^k` acts as the iterate `f̃_i^k`. -/
theorem fWord_replicate (i : I) (k : ℕ) (b : B) :
    C.fWord (List.replicate k i) b = C.fIter i k b := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, fWord_cons, ih, fIter_succ]

/-- The weight of `f̃_{i_1} ⋯ f̃_{i_k} b` is `wt b - (α_{i_1} + ⋯ + α_{i_k})`. -/
theorem wt_of_fWord {w : List I} {b b' : B} (hb : C.fWord w b = some b') :
    C.wt b' = C.wt b - (w.map α).sum := by
  induction w generalizing b' with
  | nil =>
    rw [fWord_nil, Option.some.injEq] at hb
    subst hb
    simp
  | cons i w ih =>
    rw [fWord_cons, Option.bind_eq_some_iff] at hb
    obtain ⟨c, hc, hcb⟩ := hb
    rw [C.wt_of_f i c b' hcb, ih hc, List.map_cons, List.sum_cons, sub_sub, add_comm]

/-- A path of the crystal graph from `b₀` to `b` spells a word with value `b` on `b₀`. -/
theorem exists_fWord_of_path {b₀ b : B} (p : @Quiver.Path B C.crystalGraph b₀ b) :
    ∃ w : List I, C.fWord w b₀ = some b := by
  induction p with
  | nil => exact ⟨[], rfl⟩
  | cons _ a ih =>
    obtain ⟨w, hw⟩ := ih
    exact ⟨a.1 :: w, by rw [fWord_cons, hw]; exact a.2⟩

/-- A word with a nonzero value on `b₀` gives a path of the crystal graph from `b₀` to that
value. -/
theorem nonempty_path_of_fWord {w : List I} {b₀ b : B} (hw : C.fWord w b₀ = some b) :
    Nonempty (@Quiver.Path B C.crystalGraph b₀ b) := by
  induction w generalizing b with
  | nil =>
    rw [fWord_nil, Option.some.injEq] at hw
    subst hw
    exact ⟨@Quiver.Path.nil B C.crystalGraph _⟩
  | cons i w ih =>
    rw [fWord_cons, Option.bind_eq_some_iff] at hw
    obtain ⟨c, hc, hcb⟩ := hw
    obtain ⟨p⟩ := ih hc
    exact ⟨@Quiver.Path.cons B C.crystalGraph _ _ _ p ⟨i, hcb⟩⟩

/-- The elements generated by `b₀` are the nonzero values `f̃_{i_1} ⋯ f̃_{i_k} b₀`. -/
theorem mem_generatedBy_iff {b₀ b : B} :
    b ∈ C.generatedBy b₀ ↔ ∃ w : List I, C.fWord w b₀ = some b :=
  ⟨fun ⟨p⟩ => C.exists_fWord_of_path p, fun ⟨_, hw⟩ => C.nonempty_path_of_fWord hw⟩

/-- Every element is generated by itself. -/
theorem self_mem_generatedBy (b₀ : B) : b₀ ∈ C.generatedBy b₀ :=
  ⟨@Quiver.Path.nil B C.crystalGraph _⟩

/-- The set generated by `b₀` is stable under the operators `f̃_i`. -/
theorem f_mem_generatedBy {b₀ b b' : B} {i : I} (hb : b ∈ C.generatedBy b₀)
    (hf : C.f i b = some b') : b' ∈ C.generatedBy b₀ := by
  obtain ⟨p⟩ := hb
  exact ⟨@Quiver.Path.cons B C.crystalGraph _ _ _ p ⟨i, hf⟩⟩

/-- What is generated by an element generated by `b₀` is generated by `b₀`. -/
theorem generatedBy_subset {b₀ b : B} (hb : b ∈ C.generatedBy b₀) :
    C.generatedBy b ⊆ C.generatedBy b₀ := by
  rintro c ⟨q⟩
  obtain ⟨p⟩ := hb
  exact ⟨@Quiver.Path.comp B C.crystalGraph _ _ _ p q⟩

/-- A set that contains `b₀` and is stable under the operators `f̃_i` contains everything that
`b₀` generates. -/
theorem generatedBy_subset_of_forall {S : Set B} {b₀ : B} (h0 : b₀ ∈ S)
    (hS : ∀ i b b', b ∈ S → C.f i b = some b' → b' ∈ S) : C.generatedBy b₀ ⊆ S := by
  rintro b ⟨p⟩
  induction p with
  | nil => exact h0
  | cons _ a ih => exact hS a.1 _ _ ih a.2

/-- The arrows of colour `i` of the crystal graph are the pairs `(b, b')` with `ẽ_i b' = b`. -/
theorem nonempty_arrow_iff {b b' : B} :
    Nonempty (@Quiver.Hom B C.crystalGraph b b') ↔ ∃ i, C.e i b' = some b :=
  ⟨fun ⟨a⟩ => ⟨a.1, (C.f_eq_some_iff a.1 b b').1 a.2⟩,
    fun ⟨i, hi⟩ => ⟨⟨i, (C.f_eq_some_iff i b b').2 hi⟩⟩⟩

end Graph

section Iso

variable {B₁ B₂ B₃ : Type*} {C₁ : AbstractCrystal α h B₁} {C₂ : AbstractCrystal α h B₂}
  {C₃ : AbstractCrystal α h B₃}

/-- The identity is an isomorphism of crystals. -/
theorem isIso_refl (C : AbstractCrystal α h B₁) : C.IsIso C (Equiv.refl B₁) :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => by simp, fun _ _ => by simp⟩

/-- A bijection that respects `wt`, `ε_i`, `φ_i` and the arrows of the crystal graphs, in both
directions, is an isomorphism of crystals. -/
theorem isIso_of_f_iff (ψ : B₁ ≃ B₂) (hwt : ∀ b, C₂.wt (ψ b) = C₁.wt b)
    (hε : ∀ i b, C₂.ε i (ψ b) = C₁.ε i b) (hφ : ∀ i b, C₂.φ i (ψ b) = C₁.φ i b)
    (hf : ∀ i b b', C₂.f i (ψ b) = some (ψ b') ↔ C₁.f i b = some b') : C₁.IsIso C₂ ψ := by
  refine ⟨hwt, hε, hφ, fun i b => ?_, fun i b => ?_⟩
  · cases hb : C₁.e i b with
    | none =>
      cases hc : C₂.e i (ψ b) with
      | none => rfl
      | some c =>
        have h1 : C₂.f i (ψ (ψ.symm c)) = some (ψ b) := by
          rw [ψ.apply_symm_apply]
          exact (C₂.f_eq_some_iff i c (ψ b)).2 hc
        rw [(C₁.f_eq_some_iff i _ b).1 ((hf i _ b).1 h1)] at hb
        exact absurd hb (by simp)
    | some b' =>
      exact (C₂.f_eq_some_iff i _ _).1 ((hf i b' b).2 ((C₁.f_eq_some_iff i b' b).2 hb))
  · cases hb : C₁.f i b with
    | none =>
      cases hc : C₂.f i (ψ b) with
      | none => rfl
      | some c =>
        rw [← ψ.apply_symm_apply c] at hc
        rw [(hf i b _).1 hc] at hb
        exact absurd hb (by simp)
    | some b' => exact (hf i b b').2 hb

/-- The inverse of an isomorphism of crystals is an isomorphism. -/
theorem IsIso.symm {ψ : B₁ ≃ B₂} (hψ : C₁.IsIso C₂ ψ) : C₂.IsIso C₁ ψ.symm := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hψ
  refine ⟨fun b => ?_, fun i b => ?_, fun i b => ?_, fun i b => ?_, fun i b => ?_⟩
  · rw [← h1, Equiv.apply_symm_apply]
  · rw [← h2, Equiv.apply_symm_apply]
  · rw [← h3, Equiv.apply_symm_apply]
  · have := h4 i (ψ.symm b)
    rw [Equiv.apply_symm_apply] at this
    rw [this, Option.map_map]
    simp
  · have := h5 i (ψ.symm b)
    rw [Equiv.apply_symm_apply] at this
    rw [this, Option.map_map]
    simp

/-- Isomorphisms of crystals compose. -/
theorem IsIso.trans {ψ : B₁ ≃ B₂} {χ : B₂ ≃ B₃} (hψ : C₁.IsIso C₂ ψ) (hχ : C₂.IsIso C₃ χ) :
    C₁.IsIso C₃ (ψ.trans χ) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hψ
  obtain ⟨k1, k2, k3, k4, k5⟩ := hχ
  refine ⟨fun b => ?_, fun i b => ?_, fun i b => ?_, fun i b => ?_, fun i b => ?_⟩
  · rw [Equiv.trans_apply, k1, h1]
  · rw [Equiv.trans_apply, k2, h2]
  · rw [Equiv.trans_apply, k3, h3]
  · rw [Equiv.trans_apply, k4, h4, Option.map_map]; rfl
  · rw [Equiv.trans_apply, k5, h5, Option.map_map]; rfl

/-- An isomorphism commutes with the iterates of `ẽ_i`. -/
theorem IsIso.eIter_apply {ψ : B₁ ≃ B₂} (hψ : C₁.IsIso C₂ ψ) (i : I) (k : ℕ) (b : B₁) :
    C₂.eIter i k (ψ b) = (C₁.eIter i k b).map ψ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [eIter_succ, eIter_succ, ih]
    cases hk : C₁.eIter i k b with
    | none => rfl
    | some c => exact hψ.2.2.2.1 i c

/-- An isomorphism commutes with the iterates of `f̃_i`. -/
theorem IsIso.fIter_apply {ψ : B₁ ≃ B₂} (hψ : C₁.IsIso C₂ ψ) (i : I) (k : ℕ) (b : B₁) :
    C₂.fIter i k (ψ b) = (C₁.fIter i k b).map ψ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [fIter_succ, fIter_succ, ih]
    cases hk : C₁.fIter i k b with
    | none => rfl
    | some c => exact hψ.2.2.2.2 i c

/-- An isomorphism commutes with the action of words. -/
theorem IsIso.fWord_apply {ψ : B₁ ≃ B₂} (hψ : C₁.IsIso C₂ ψ) (w : List I) (b : B₁) :
    C₂.fWord w (ψ b) = (C₁.fWord w b).map ψ := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [fWord_cons, fWord_cons, ih]
    cases hw : C₁.fWord w b with
    | none => rfl
    | some c => exact hψ.2.2.2.2 i c

/-- An isomorphism carries the set generated by `b₀` onto the set generated by its image. -/
theorem IsIso.mem_generatedBy_iff {ψ : B₁ ≃ B₂} (hψ : C₁.IsIso C₂ ψ) (b₀ b : B₁) :
    ψ b ∈ C₂.generatedBy (ψ b₀) ↔ b ∈ C₁.generatedBy b₀ := by
  rw [C₂.mem_generatedBy_iff, C₁.mem_generatedBy_iff]
  refine exists_congr fun w => ?_
  rw [hψ.fWord_apply, Option.map_eq_some_iff]
  constructor
  · rintro ⟨c, hc, hcb⟩
    rw [hc, ψ.injective hcb]
  · intro hw
    exact ⟨b, hw, rfl⟩

/-- Upper normality passes along an isomorphism. -/
theorem IsIso.isUpperNormal {ψ : B₁ ≃ B₂} (hψ : C₁.IsIso C₂ ψ) (hC : C₁.IsUpperNormal) :
    C₂.IsUpperNormal := by
  refine C₂.isUpperNormal_of_exists_nat fun i b => ?_
  obtain ⟨n, hε, hn, hn'⟩ := hC.exists_nat i (ψ.symm b)
  refine ⟨n, ?_, ?_, ?_⟩
  · rw [← hε, ← hψ.2.1, Equiv.apply_symm_apply]
  · have := hψ.eIter_apply i n (ψ.symm b)
    rw [Equiv.apply_symm_apply] at this
    rw [this]
    simpa using hn
  · have := hψ.eIter_apply i (n + 1) (ψ.symm b)
    rw [Equiv.apply_symm_apply] at this
    rw [this, hn']
    rfl

/-- Lower normality passes along an isomorphism. -/
theorem IsIso.isLowerNormal {ψ : B₁ ≃ B₂} (hψ : C₁.IsIso C₂ ψ) (hC : C₁.IsLowerNormal) :
    C₂.IsLowerNormal := by
  refine C₂.isLowerNormal_of_exists_nat fun i b => ?_
  obtain ⟨n, hφ, hn, hn'⟩ := hC.exists_nat i (ψ.symm b)
  refine ⟨n, ?_, ?_, ?_⟩
  · rw [← hφ, ← hψ.2.2.1, Equiv.apply_symm_apply]
  · have := hψ.fIter_apply i n (ψ.symm b)
    rw [Equiv.apply_symm_apply] at this
    rw [this]
    simpa using hn
  · have := hψ.fIter_apply i (n + 1) (ψ.symm b)
    rw [Equiv.apply_symm_apply] at this
    rw [this, hn']
    rfl

/-- Normality passes along an isomorphism. -/
theorem IsIso.isNormal {ψ : B₁ ≃ B₂} (hψ : C₁.IsIso C₂ ψ) (hC : C₁.IsNormal) : C₂.IsNormal :=
  ⟨hψ.isUpperNormal hC.1, hψ.isLowerNormal hC.2⟩

/-- An isomorphism carries a highest weight element to a highest weight element of the same
weight. -/
theorem IsIso.isHighestWeight {ψ : B₁ ≃ B₂} (hψ : C₁.IsIso C₂ ψ) {μ : P} {b₀ : B₁}
    (hC : C₁.IsHighestWeight μ b₀) : C₂.IsHighestWeight μ (ψ b₀) := by
  obtain ⟨h1, h2, h3⟩ := hC
  refine ⟨by rw [hψ.1, h1], fun i => by rw [hψ.2.2.2.1, h2]; rfl, ?_⟩
  rw [Set.eq_univ_iff_forall]
  intro b
  have hb : ψ.symm b ∈ C₁.generatedBy b₀ := by rw [h3]; exact Set.mem_univ _
  have := (hψ.mem_generatedBy_iff b₀ (ψ.symm b)).2 hb
  rwa [Equiv.apply_symm_apply] at this

end Iso

section OfOperators

variable {B : Type*}

/-- A weight map and operators `ẽ_i`, `f̃_i` on a set, such that `f̃_i b = b'` exactly when
`ẽ_i b' = b`, every `ẽ_i` raises the weight by `α_i` and some power of `ẽ_i` kills any given
element, are the data of an upper normal crystal with `φ_i(b) = ε_i(b) + ⟨h_i, wt b⟩`, as soon
as `⟨h_i, α_i⟩ = 2` for all `i`. -/
theorem exists_isUpperNormal_of_operators (hα : ∀ i, h i (α i) = 2) (wt : B → P)
    (e f : I → B → Option B) (hef : ∀ i b b', f i b = some b' ↔ e i b' = some b)
    (hwt : ∀ i b b', e i b = some b' → wt b' = wt b + α i)
    (hnil : ∀ i b, ∃ k, (fun x : Option B => x.bind (e i))^[k] (some b) = none) :
    ∃ K : AbstractCrystal α h B, K.wt = wt ∧ K.e = e ∧ K.f = f ∧ K.IsUpperNormal := by
  classical
  have hnone : ∀ (i : I) (k : ℕ), (fun x : Option B => x.bind (e i))^[k] none = none := by
    intro i k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl
  have hmono : ∀ (i : I) (b : B) (k l : ℕ), k ≤ l →
      (fun x : Option B => x.bind (e i))^[k] (some b) = none →
      (fun x : Option B => x.bind (e i))^[l] (some b) = none := by
    intro i b k l hkl hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hkl
    rw [Function.iterate_add_apply, hk, hnone]
  have key : ∀ i b, ∃ n : ℕ, (fun x : Option B => x.bind (e i))^[n] (some b) ≠ none ∧
      (fun x : Option B => x.bind (e i))^[n + 1] (some b) = none := by
    intro i b
    have h0 : Nat.find (hnil i b) ≠ 0 := by
      intro h0
      have h1 := Nat.find_spec (hnil i b)
      rw [h0] at h1
      exact absurd h1 (by simp)
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h0
    refine ⟨n, Nat.find_min (hnil i b) (by omega), ?_⟩
    have h1 := Nat.find_spec (hnil i b)
    rwa [hn] at h1
  choose n hn hn' using key
  have huniq : ∀ i b (m : ℕ), (fun x : Option B => x.bind (e i))^[m] (some b) ≠ none →
      (fun x : Option B => x.bind (e i))^[m + 1] (some b) = none → n i b = m := by
    intro i b m hm hm'
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact hm (hmono i b (n i b + 1) m hlt (hn' i b))
    · exact hn i b (hmono i b (m + 1) (n i b) hgt hm')
  have hstep : ∀ i b b', e i b = some b' → n i b = n i b' + 1 := by
    intro i b b' hb
    have hiter : ∀ k, (fun x : Option B => x.bind (e i))^[k + 1] (some b) =
        (fun x : Option B => x.bind (e i))^[k] (some b') := by
      intro k
      rw [Function.iterate_succ_apply, Option.bind_some, hb]
    refine huniq i b _ ?_ ?_
    · rw [hiter]
      exact hn i b'
    · rw [hiter]
      exact hn' i b'
  have hφe : ∀ i b b', e i b = some b' →
      (((n i b' : ℕ) : ℤ) : WithBot ℤ) + ((h i (wt b') : ℤ) : WithBot ℤ) =
        (((n i b : ℕ) : ℤ) : WithBot ℤ) + ((h i (wt b) : ℤ) : WithBot ℤ) + 1 := by
    intro i b b' hb
    rw [hwt i b b' hb, map_add, hα, hstep i b b' hb, ← WithBot.coe_one, ← WithBot.coe_add,
      ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_inj]
    push_cast
    ring
  have hεe : ∀ i b b', e i b = some b' →
      (((n i b' : ℕ) : ℤ) : WithBot ℤ) + 1 = (((n i b : ℕ) : ℤ) : WithBot ℤ) := by
    intro i b b' hb
    rw [hstep i b b' hb, ← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_inj]
    push_cast
    ring
  refine ⟨{
    wt := wt
    ε := fun i b => ((n i b : ℤ) : WithBot ℤ)
    φ := fun i b => ((n i b : ℤ) : WithBot ℤ) + ((h i (wt b) : ℤ) : WithBot ℤ)
    e := e
    f := f
    φ_eq_ε_add := fun _ _ => rfl
    wt_of_e := hwt
    ε_of_e := hεe
    φ_of_e := hφe
    wt_of_f := fun i b b' hb => by
      rw [hwt i b' b ((hef i b b').1 hb), add_sub_cancel_right]
    ε_of_f := fun i b b' hb => (hεe i b' b ((hef i b b').1 hb)).symm
    φ_of_f := fun i b b' hb => (hφe i b' b ((hef i b b').1 hb)).symm
    f_eq_some_iff := hef
    e_eq_none_of_φ := fun i b hb => by
      rw [← WithBot.coe_add] at hb
      exact absurd hb (WithBot.coe_ne_bot)
    f_eq_none_of_φ := fun i b hb => by
      rw [← WithBot.coe_add] at hb
      exact absurd hb (WithBot.coe_ne_bot) }, rfl, rfl, rfl, ?_⟩
  exact isUpperNormal_of_exists_nat _ fun i b => ⟨n i b, rfl, hn i b, hn' i b⟩

end OfOperators

end AbstractCrystal
