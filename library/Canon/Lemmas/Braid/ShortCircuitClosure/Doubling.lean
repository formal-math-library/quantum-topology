/-
The doubling homomorphism of braid groups.
-/
import Canon.Lemmas.Braid.CableRev
import Canon.Lemmas.Braid.Dehornoy.SigmaWord
import Canon.Lemmas.Braid.Geometric
import Canon.Lemmas.Braid.NatFamily
import Canon.Lemmas.Braid.Pure
import Canon.Lemmas.Perm.LocalCycle

/-!
# The doubling homomorphism

A braid on `k + 1` strands can be performed by the even strands of a braid on `2 * k + 1`
strands, the odd strands hanging straight, all in front of the even strands or all behind
them.  Two neighbouring even strands `2 * j` and `2 * j + 2` then cross on one side of the odd
strand between them, so that the generator `σ j` becomes `σ (2 * j + 1)` conjugated by
`σ (2 * j)` or by its inverse: a band generator.  These conjugates satisfy the braid relations
again (`ArtinFamily.Rel.doubled`), which gives the *doubling homomorphism*
`Braid.BraidGroup.doubling a k : BraidGroup (k + 1) →* BraidGroup (2 * k + 1)`; the flag `a`
chooses the side.

The permutation of a doubled braid moves the even strands like the braid and fixes the odd
strands (`Braid.BraidGroup.toPerm_doubling`).  Hence a braid is pure if and only if its double
is pure, and doubling restricts to the pure braid groups (`Braid.PureBraidGroup.doubling`).  On
words doubling replaces every letter by three letters (`Braid.BraidGroup.mk_doubleWord`).

## Main definitions and statements

* `ArtinFamily.doubled`, `ArtinFamily.Rel.doubled`: the doubled family of a family with the
  braid relations has the braid relations.
* `Braid.BraidGroup.doubling`: the doubling homomorphism.
* `Braid.evenStrand`: the even strands.
* `Braid.BraidGroup.toPerm_doubling`: the permutation of a doubled braid.
* `Braid.BraidGroup.doubling_mem_pureBraidGroup_iff`, `Braid.PureBraidGroup.doubling`: purity.
* `Braid.doubleWord`, `Braid.BraidGroup.mk_doubleWord`,
  `Braid.BraidGroup.mk_doubleWord_mem_pureBraidGroup_iff`: doubling on words.
* `Braid.strandPerm_doubleWord`, `Braid.strandPerm_doubleWord_eq_one_iff`: the permutation of
  the strands of a doubled word.
-/

namespace ArtinFamily

variable {G : Type*} [Group G] {s : ℕ → G} {m : ℕ}

/-- The *doubled family* of a family `s`: its member `j` is `s (2 * j + 1)` conjugated by
`s (2 * j)` if the flag is `true`, and by the inverse of `s (2 * j)` if the flag is `false`. -/
def doubled (a : Bool) (s : ℕ → G) (j : ℕ) : G :=
  cond a (s (2 * j)) (s (2 * j))⁻¹ * s (2 * j + 1) * (cond a (s (2 * j)) (s (2 * j))⁻¹)⁻¹

/-- With the flag `true`, the member `j` of the doubled family is `s (2 * j + 1)` conjugated by `s
(2 * j)`. -/
theorem doubled_true (s : ℕ → G) (j : ℕ) :
    doubled true s j = s (2 * j) * s (2 * j + 1) * (s (2 * j))⁻¹ :=
  rfl

/-- With the flag `false`, the member `j` of the doubled family is `s (2 * j + 1)` conjugated by the
inverse of `s (2 * j)`. -/
theorem doubled_false (s : ℕ → G) (j : ℕ) :
    doubled false s j = (s (2 * j))⁻¹ * s (2 * j + 1) * s (2 * j) := by
  rw [doubled, Bool.cond_false, inv_inv]

/-- The doubled family for the flag `false` consists of the inverses of the members of the
doubled family, for the flag `true`, of the family of the inverses. -/
theorem doubled_false_eq (s : ℕ → G) :
    doubled false s = fun j => (doubled true (fun i => (s i)⁻¹) j)⁻¹ := by
  funext j
  rw [doubled_false, doubled_true, mul_inv_rev, mul_inv_rev, inv_inv, inv_inv, inv_inv,
    mul_assoc]

/-- Let `s₁`, `s₂`, `s₃` satisfy the relations of three consecutive generators of a braid group,
and let `s₀` commute with `s₂` and `s₃`.  Then `s₀ * s₁ * s₀⁻¹` and `s₂ * s₃ * s₂⁻¹` satisfy the
braid relation: they are the conjugates of `s₂` and `s₃` by `s₀ * s₂ * s₁`. -/
theorem conj_braid {s₀ s₁ s₂ s₃ : G} (h02 : Commute s₀ s₂) (h03 : Commute s₀ s₃)
    (h13 : Commute s₁ s₃) (h12 : s₁ * s₂ * s₁ = s₂ * s₁ * s₂)
    (h23 : s₂ * s₃ * s₂ = s₃ * s₂ * s₃) :
    s₀ * s₁ * s₀⁻¹ * (s₂ * s₃ * s₂⁻¹) * (s₀ * s₁ * s₀⁻¹) =
      s₂ * s₃ * s₂⁻¹ * (s₀ * s₁ * s₀⁻¹) * (s₂ * s₃ * s₂⁻¹) := by
  have key : ∀ h p q : G, p * q * p = q * p * q →
      h * p * h⁻¹ * (h * q * h⁻¹) * (h * p * h⁻¹) =
        h * q * h⁻¹ * (h * p * h⁻¹) * (h * q * h⁻¹) := by
    intro h p q hpq
    calc h * p * h⁻¹ * (h * q * h⁻¹) * (h * p * h⁻¹) = h * (p * q * p) * h⁻¹ := by group
      _ = h * (q * p * q) * h⁻¹ := by rw [hpq]
      _ = h * q * h⁻¹ * (h * p * h⁻¹) * (h * q * h⁻¹) := by group
  have hx : s₀ * s₁ * s₀⁻¹ = s₀ * s₂ * s₁ * s₂ * (s₀ * s₂ * s₁)⁻¹ := by
    have e : s₂ * s₁ * s₂ * s₁⁻¹ * s₂⁻¹ = s₁ := by
      rw [← h12]
      group
    calc s₀ * s₁ * s₀⁻¹ = s₀ * (s₂ * s₁ * s₂ * s₁⁻¹ * s₂⁻¹) * s₀⁻¹ := by rw [e]
      _ = s₀ * s₂ * s₁ * s₂ * (s₀ * s₂ * s₁)⁻¹ := by group
  have hy : s₂ * s₃ * s₂⁻¹ = s₀ * s₂ * s₁ * s₃ * (s₀ * s₂ * s₁)⁻¹ := by
    have e1 : s₁ * s₃ * s₁⁻¹ = s₃ := by rw [h13.eq, mul_inv_cancel_right]
    have e2 : s₀ * (s₂ * s₃ * s₂⁻¹) * s₀⁻¹ = s₂ * s₃ * s₂⁻¹ := by
      rw [((h02.mul_right h03).mul_right h02.inv_right).eq, mul_inv_cancel_right]
    calc s₂ * s₃ * s₂⁻¹ = s₀ * (s₂ * (s₁ * s₃ * s₁⁻¹) * s₂⁻¹) * s₀⁻¹ := by rw [e1, e2]
      _ = s₀ * s₂ * s₁ * s₃ * (s₀ * s₂ * s₁)⁻¹ := by group
  rw [hx, hy]
  exact key _ _ _ h23

/-- **The doubled family of a family with the braid relations has the braid relations**, among
half as many members. -/
theorem Rel.doubled (a : Bool) (h : Rel s m) : Rel (doubled a s) (m / 2) := by
  -- the flag `true`, for every family
  have key : ∀ {t : ℕ → G}, Rel t m → Rel (ArtinFamily.doubled true t) (m / 2) := by
    intro t ht
    refine ⟨fun i j hij hj => ?_, fun i hi => ?_⟩
    · have c : ∀ p q, p ≤ 2 * i + 1 → 2 * j ≤ q → q ≤ 2 * j + 1 → Commute (t p) (t q) :=
        fun p q hp hq hq' => ht.commute (by omega) (by omega) (Or.inl (by omega))
      have cj : ∀ p, p ≤ 2 * i + 1 → Commute (t p) (ArtinFamily.doubled true t j) := fun p hp =>
        ((c p _ hp le_rfl (by omega)).mul_right (c p _ hp (by omega) le_rfl)).mul_right
          (c p _ hp le_rfl (by omega)).inv_right
      exact (((cj _ (by omega)).mul_left (cj _ le_rfl)).mul_left (cj _ (by omega)).inv_left).eq
    · have e : 2 * (i + 1) = 2 * i + 2 := by ring
      simp only [doubled_true, e]
      exact conj_braid (ht.commute (by omega) (by omega) (Or.inl (by omega)))
        (ht.commute (by omega) (by omega) (Or.inl (by omega)))
        (ht.commute (by omega) (by omega) (Or.inl (by omega))) (ht.braid (2 * i + 1) (by omega))
        (ht.braid (2 * i + 2) (by omega))
  cases a
  · rw [doubled_false_eq]
    exact (key h.inv).inv
  · exact key h

end ArtinFamily

namespace Braid

/-- The even strands: the strand `j` of `k + 1` strands as the strand `2 * j` of `2 * k + 1`
strands. -/
def evenStrand (k : ℕ) : Fin (k + 1) ↪ Fin (2 * k + 1) where
  toFun j := ⟨2 * j.val, by have := j.isLt; omega⟩
  inj' i j h := Fin.ext (by have := congrArg Fin.val h; simp only at this; omega)

/-- The even strand of the strand `j` is the strand `2 * j`. -/
@[simp]
theorem evenStrand_val (k : ℕ) (j : Fin (k + 1)) : (evenStrand k j).val = 2 * j.val :=
  rfl

namespace BraidGroup

/-- The *doubling homomorphism* from the braid group on `k + 1` strands to the braid group on
`2 * k + 1` strands: the braid is performed by the even strands, and the generator `σ j` goes to
`σ (2 * j + 1)` conjugated by `σ (2 * j)` (flag `true`) or by its inverse (flag `false`). -/
def doubling (a : Bool) (k : ℕ) : BraidGroup (k + 1) →* BraidGroup (2 * k + 1) :=
  lift (fun j => ArtinFamily.doubled a (σNat (2 * k + 1)) j.val)
    (fun i j hij => ((σNat_rel (2 * k + 1)).doubled a).comm i.val j.val hij
      (by have := j.isLt; omega))
    (fun i j hij => by
      have h := ((σNat_rel (2 * k + 1)).doubled a).braid i.val (by have := j.isLt; omega)
      rwa [hij] at h)

/-- The double of a generator. -/
theorem doubling_σ (a : Bool) (k : ℕ) (j : Fin (k + 1 - 1)) :
    doubling a k (σ j) = ArtinFamily.doubled a (σNat (2 * k + 1)) j.val :=
  lift_σ _ _ _ j

/-- The double of a generator for the flag `true`. -/
theorem doubling_true_σ (k : ℕ) (j : Fin (k + 1 - 1)) :
    doubling true k (σ j) = σ ⟨2 * j.val, by have := j.isLt; omega⟩ *
      σ ⟨2 * j.val + 1, by have := j.isLt; omega⟩ *
      (σ ⟨2 * j.val, by have := j.isLt; omega⟩)⁻¹ := by
  have hj := j.isLt
  rw [doubling_σ, ArtinFamily.doubled_true, σNat_of_lt (by omega), σNat_of_lt (by omega)]

/-- The double of a generator for the flag `false`. -/
theorem doubling_false_σ (k : ℕ) (j : Fin (k + 1 - 1)) :
    doubling false k (σ j) = (σ ⟨2 * j.val, by have := j.isLt; omega⟩)⁻¹ *
      σ ⟨2 * j.val + 1, by have := j.isLt; omega⟩ *
      σ ⟨2 * j.val, by have := j.isLt; omega⟩ := by
  have hj := j.isLt
  rw [doubling_σ, ArtinFamily.doubled_false, σNat_of_lt (by omega), σNat_of_lt (by omega)]

/-! ### The permutation of a doubled braid -/

/-- The permutation of the double of a generator is the transposition of two consecutive even
strands. -/
theorem toPerm_doubling_σ (a : Bool) (k : ℕ) (j : Fin (k + 1 - 1)) :
    toPerm (2 * k + 1) (doubling a k (σ j)) =
      Equiv.swap (evenStrand k ⟨j.val, by have := j.isLt; omega⟩)
        (evenStrand k ⟨j.val + 1, by have := j.isLt; omega⟩) := by
  have hj := j.isLt
  have key : ∀ A B C : Fin (2 * k + 1), A ≠ B → A ≠ C → B ≠ C →
      Equiv.swap A B * Equiv.swap B C * Equiv.swap A B = Equiv.swap A C := by
    intro A B C hAB hAC hBC
    rw [Equiv.swap_comm A B, Equiv.swap_comm B C]
    exact Equiv.swap_mul_swap_mul_swap hBC.symm hAC.symm
  have h0 : toPerm (2 * k + 1) (σNat (2 * k + 1) (2 * j.val)) =
      Equiv.swap ⟨2 * j.val, by omega⟩ ⟨2 * j.val + 1, by omega⟩ := by
    rw [σNat_of_lt (by omega)]
    exact toPerm_σ_eq_swap _
  have h1 : toPerm (2 * k + 1) (σNat (2 * k + 1) (2 * j.val + 1)) =
      Equiv.swap ⟨2 * j.val + 1, by omega⟩ ⟨2 * (j.val + 1), by omega⟩ := by
    rw [σNat_of_lt (by omega)]
    exact toPerm_σ_eq_swap _
  have hc : toPerm (2 * k + 1)
      (cond a (σNat (2 * k + 1) (2 * j.val)) (σNat (2 * k + 1) (2 * j.val))⁻¹) =
      Equiv.swap ⟨2 * j.val, by omega⟩ ⟨2 * j.val + 1, by omega⟩ := by
    cases a
    · rw [Bool.cond_false, map_inv, h0, Equiv.swap_inv]
    · rw [Bool.cond_true, h0]
  rw [doubling_σ, ArtinFamily.doubled, map_mul, map_mul, map_inv, hc, h1, Equiv.swap_inv]
  exact key _ _ _ (Fin.ne_of_val_ne (by dsimp only; omega))
    (Fin.ne_of_val_ne (by dsimp only; omega)) (Fin.ne_of_val_ne (by dsimp only; omega))

/-- **The permutation of a doubled braid** moves the even strands like the permutation of the
braid, and fixes the odd strands. -/
theorem toPerm_doubling (a : Bool) (k : ℕ) (b : BraidGroup (k + 1)) :
    toPerm (2 * k + 1) (doubling a k b) = (toPerm (k + 1) b).viaEmbedding (evenStrand k) := by
  have h : (toPerm (2 * k + 1)).comp (doubling a k) =
      (Equiv.Perm.viaEmbeddingHom (evenStrand k)).comp (toPerm (k + 1)) := by
    ext j : 1
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, toPerm_doubling_σ, toPerm_σ_eq_swap,
      Equiv.Perm.viaEmbeddingHom_apply, Equiv.Perm.viaEmbedding_swap]
  exact DFunLike.congr_fun h b

/-- **A braid is pure if and only if its double is pure.** -/
theorem doubling_mem_pureBraidGroup_iff (a : Bool) (k : ℕ) {b : BraidGroup (k + 1)} :
    doubling a k b ∈ PureBraidGroup (2 * k + 1) ↔ b ∈ PureBraidGroup (k + 1) := by
  rw [PureBraidGroup.mem_iff, PureBraidGroup.mem_iff, toPerm_doubling,
    ← Equiv.Perm.viaEmbeddingHom_apply]
  exact map_eq_one_iff _ (Equiv.Perm.viaEmbeddingHom_injective _)

end BraidGroup

/-- The doubling homomorphism on pure braids: the restriction of `Braid.BraidGroup.doubling` to
the pure braid groups. -/
def PureBraidGroup.doubling (a : Bool) (k : ℕ) :
    ↥(PureBraidGroup (k + 1)) →* ↥(PureBraidGroup (2 * k + 1)) :=
  ((BraidGroup.doubling a k).comp (PureBraidGroup (k + 1)).subtype).codRestrict
    (PureBraidGroup (2 * k + 1)) fun q => (BraidGroup.doubling_mem_pureBraidGroup_iff a k).2 q.2

/-- The doubling of a pure braid is, as a braid, the doubling of the underlying braid. -/
@[simp]
theorem PureBraidGroup.coe_doubling (a : Bool) (k : ℕ) (q : ↥(PureBraidGroup (k + 1))) :
    (PureBraidGroup.doubling a k q : BraidGroup (2 * k + 1)) = BraidGroup.doubling a k q :=
  rfl

/-! ### Doubling on words -/

/-- The three letters that double a letter of a word: the letter `j` becomes the letter
`2 * j + 1`, with the same exponent, between the letter `2 * j` with the exponent given by the
flag and the same letter with the opposite exponent. -/
def doubleLetter (a : Bool) {k : ℕ} (x : Fin (k + 1 - 1) × Bool) :
    List (Fin (2 * k + 1 - 1) × Bool) :=
  [(⟨2 * x.1.val, by have := x.1.isLt; omega⟩, a),
    (⟨2 * x.1.val + 1, by have := x.1.isLt; omega⟩, x.2),
    (⟨2 * x.1.val, by have := x.1.isLt; omega⟩, !a)]

/-- The *doubled word* of a word in the generators of the braid group on `k + 1` strands and
their inverses: every letter is replaced by the three letters that double it. -/
def doubleWord (a : Bool) {k : ℕ} (w : List (Fin (k + 1 - 1) × Bool)) :
    List (Fin (2 * k + 1 - 1) × Bool) :=
  w.flatMap (doubleLetter a)

/-- The doubled word of the empty word is empty. -/
@[simp]
theorem doubleWord_nil (a : Bool) {k : ℕ} :
    doubleWord a ([] : List (Fin (k + 1 - 1) × Bool)) = [] :=
  rfl

/-- The doubled word of a word with first letter `x` consists of the three letters that double `x`,
followed by the doubled word of the rest. -/
@[simp]
theorem doubleWord_cons (a : Bool) {k : ℕ} (x : Fin (k + 1 - 1) × Bool)
    (w : List (Fin (k + 1 - 1) × Bool)) :
    doubleWord a (x :: w) = doubleLetter a x ++ doubleWord a w :=
  List.flatMap_cons

/-- The doubled word is three times as long as the word. -/
theorem length_doubleWord (a : Bool) {k : ℕ} (w : List (Fin (k + 1 - 1) × Bool)) :
    (doubleWord a w).length = 3 * w.length := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [doubleWord_cons, List.length_append, ih, List.length_cons]
    show 3 + 3 * w.length = 3 * (w.length + 1)
    ring

namespace BraidGroup

/-- The braid of the three letters that double a letter is the double of the braid of the
letter. -/
theorem mk_doubleLetter (a : Bool) {k : ℕ} (x : Fin (k + 1 - 1) × Bool) :
    mk (2 * k + 1) (FreeGroup.mk (doubleLetter a x)) =
      doubling a k (mk (k + 1) (FreeGroup.mk [x])) := by
  obtain ⟨j, b⟩ := x
  have hj := j.isLt
  have e : FreeGroup.mk (doubleLetter a (j, b)) =
      FreeGroup.mk [((⟨2 * j.val, by omega⟩ : Fin (2 * k + 1 - 1)), a)] *
        FreeGroup.mk [((⟨2 * j.val + 1, by omega⟩ : Fin (2 * k + 1 - 1)), b)] *
        FreeGroup.mk [((⟨2 * j.val, by omega⟩ : Fin (2 * k + 1 - 1)), !a)] := by
    rw [FreeGroup.mul_mk, FreeGroup.mul_mk]
    rfl
  rw [e, map_mul, map_mul]
  cases a <;> cases b <;>
    simp only [mk_mk_singleton_true, mk_mk_singleton_false, Bool.not_true, Bool.not_false,
      map_inv, doubling_true_σ, doubling_false_σ, mul_inv_rev, inv_inv, mul_assoc]

/-- **Doubling on words**: the braid of the doubled word is the double of the braid of the
word. -/
theorem mk_doubleWord (a : Bool) {k : ℕ} (w : List (Fin (k + 1 - 1) × Bool)) :
    mk (2 * k + 1) (FreeGroup.mk (doubleWord a w)) =
      doubling a k (mk (k + 1) (FreeGroup.mk w)) := by
  induction w with
  | nil => rw [doubleWord_nil, mk_mk_nil, mk_mk_nil, map_one]
  | cons x w ih =>
    rw [doubleWord_cons, mk_mk_append, ih, mk_doubleLetter, ← map_mul, ← mk_mk_append,
      List.singleton_append]

/-- The doubled word of a word represents a pure braid if and only if the word does. -/
theorem mk_doubleWord_mem_pureBraidGroup_iff (a : Bool) {k : ℕ}
    (w : List (Fin (k + 1 - 1) × Bool)) :
    mk (2 * k + 1) (FreeGroup.mk (doubleWord a w)) ∈ PureBraidGroup (2 * k + 1) ↔
      mk (k + 1) (FreeGroup.mk w) ∈ PureBraidGroup (k + 1) := by
  rw [mk_doubleWord, doubling_mem_pureBraidGroup_iff]

end BraidGroup

/-! ### The strands of a doubled word -/

/-- **The permutation of the strands of a doubled word** moves the even strands like the
permutation of the strands of the word, and fixes the odd strands. -/
theorem strandPerm_doubleWord (a : Bool) {k : ℕ} (w : List (Fin (k + 1 - 1) × Bool)) :
    strandPerm (doubleWord a w) = (strandPerm w).viaEmbedding (evenStrand k) := by
  rw [strandPerm_eq_toPerm_inv, strandPerm_eq_toPerm_inv, BraidGroup.mk_doubleWord,
    BraidGroup.toPerm_doubling, ← Equiv.Perm.viaEmbeddingHom_apply,
    ← Equiv.Perm.viaEmbeddingHom_apply, map_inv]

/-- The strand of a doubled word that starts at an even point ends at the even point of the
end of the strand of the word. -/
theorem strandPerm_doubleWord_evenStrand (a : Bool) {k : ℕ} (w : List (Fin (k + 1 - 1) × Bool))
    (j : Fin (k + 1)) :
    strandPerm (doubleWord a w) (evenStrand k j) = evenStrand k (strandPerm w j) := by
  rw [strandPerm_doubleWord, Equiv.Perm.viaEmbedding_apply]

/-- The strand of a doubled word that starts at an odd point ends at this point. -/
theorem strandPerm_doubleWord_of_odd (a : Bool) {k : ℕ} (w : List (Fin (k + 1 - 1) × Bool))
    {x : Fin (2 * k + 1)} (hx : x.val % 2 = 1) : strandPerm (doubleWord a w) x = x := by
  rw [strandPerm_doubleWord]
  refine Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ ?_
  rintro ⟨j, rfl⟩
  rw [evenStrand_val, Nat.mul_mod_right] at hx
  exact zero_ne_one hx

/-- The strands of a doubled word end where they start if and only if those of the word do. -/
theorem strandPerm_doubleWord_eq_one_iff (a : Bool) {k : ℕ}
    (w : List (Fin (k + 1 - 1) × Bool)) :
    strandPerm (doubleWord a w) = 1 ↔ strandPerm w = 1 := by
  rw [strandPerm_doubleWord, ← Equiv.Perm.viaEmbeddingHom_apply]
  exact map_eq_one_iff _ (Equiv.Perm.viaEmbeddingHom_injective _)

end Braid
