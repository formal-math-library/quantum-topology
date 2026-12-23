/-
Minima along a climbing choice, and the value at the bottom of a diagram.
-/
import Canon.Lemmas.BorderedKnot.StateSum.Turns

/-!
# Kauffman's state weights at minima

A minimum joins the intervals beside it, so its weights are determinants with the sum of the two
columns in front.  The colours make that column a multiple of the column of the strand that
arrives at the minimum, unless the component that the walk passes last closes there; then it
vanishes.

## Main results

* `BorderedKnot.StateSum.Climbed.min`: a minimum that completes no component.
* `BorderedKnot.StateSum.Climbed.min_eq_zero`: the closing of the component passed last.
* `BorderedKnot.StateSum.Climbed.nil`, `BorderedKnot.StateSum.Climbed.final`: the two ends.
-/

namespace BorderedKnot.StateSum

open Finset

variable {R : Type*} [CommRing R] {u : Rˣ}

/-- The potentials below a minimum. -/
def minCol (p : ℕ) (v : ℕ → R) (j : ℕ) : R := if j < p then -v j else v (j + 2)

/-- The minor of `U` on the columns `f`, with the column `z` in front. -/
def frontMinor {n : ℕ} (z : Fin (n + 1) → R) (U : Fin (n + 1) → ℕ → R) (f : Fin n → ℕ) : R :=
  (Matrix.of fun a => Fin.cons (z a) fun s => U a (f s) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R).det

/-- The expansion along the column in front. -/
theorem frontMinor_eq_sum {n : ℕ} (z : Fin (n + 1) → R) (U : Fin (n + 1) → ℕ → R)
    (f : Fin n → ℕ) :
    frontMinor z U f =
      ∑ a : Fin (n + 1), (-1) ^ (a : ℕ) * z a * minor (U ∘ a.succAbove) f := by
  rw [frontMinor, Matrix.det_succ_column_zero]
  refine Fintype.sum_congr _ _ fun a => ?_
  congr 1

/-- The minor is additive in the column in front. -/
theorem frontMinor_add {n : ℕ} (z z' : Fin (n + 1) → R) (U : Fin (n + 1) → ℕ → R)
    (f : Fin n → ℕ) :
    frontMinor (fun a => z a + z' a) U f = frontMinor z U f + frontMinor z' U f := by
  simp only [frontMinor_eq_sum, ← sum_add_distrib]
  exact Fintype.sum_congr _ _ fun a => by ring

/-- A column in front that stands also behind gives zero. -/
theorem frontMinor_col {n : ℕ} (U : Fin (n + 1) → ℕ → R) (f : Fin n → ℕ) (s : Fin n) :
    frontMinor (fun a => U a (f s)) U f = 0 :=
  Matrix.det_zero_of_column_eq (Fin.succ_ne_zero s).symm fun a => by simp

/-- The column in front may be moved behind the `t` elements below it. -/
theorem frontMinor_insertNth {n : ℕ} (U U' : Fin (n + 1) → ℕ → R) (f g : Fin n → ℕ)
    (t : Fin (n + 1)) (i : ℕ)
    (h : ∀ a s, U' a (f s) = (if (s : ℕ) < t then (-1 : R) else 1) * U a (g s)) :
    frontMinor (fun a => U a i) U' f = minor U (t.insertNth i g) := by
  rw [frontMinor_eq_sum]
  refine Eq.trans ?_ (Matrix.det_succ_column _ t).symm
  refine Fintype.sum_congr _ _ fun a => ?_
  have h₁ : minor (U' ∘ a.succAbove) f = (Matrix.of fun b (s : Fin n) =>
      (if (s : ℕ) < t then (-1 : R) else 1) * U (a.succAbove b) (g s)).det := by
    rw [minor]
    congr 1
    ext b s
    simp [h]
  have hprod := Matrix.det_mul_row (fun s : Fin n => if (s : ℕ) < t then (-1 : R) else 1)
    (Matrix.of fun b s => U (a.succAbove b) (g s))
  simp only [Matrix.of_apply] at hprod
  have h₂ : (Matrix.of fun (a : Fin (n + 1)) (s : Fin (n + 1)) =>
      U a (t.insertNth (α := fun _ => ℕ) i g s)).submatrix a.succAbove t.succAbove =
      Matrix.of fun b s => U (a.succAbove b) (g s) := by
    ext b s
    simp
  rw [h₁, hprod, prod_neg_one_lt (by omega), h₂]
  simp only [Matrix.of_apply, Fin.insertNth_apply_same, pow_add]
  ring

/-- The elements below a bound come first in an increasing enumeration. -/
theorem lt_card_filter_iff {n : ℕ} {f : Fin n → ℕ} (hf : StrictMono f) (p : ℕ) (s : Fin n) :
    (s : ℕ) < (univ.filter fun b => f b < p).card ↔ f s < p := by
  constructor
  · intro hs
    by_contra hne
    have hsub : (univ.filter fun b => f b < p) ⊆ Iio s := fun b hb => mem_Iio.2 <|
      lt_of_not_ge fun hab => hne ((hf.monotone hab).trans_lt (mem_filter.1 hb).2)
    have := card_le_card hsub
    rw [Fin.card_Iio] at this
    omega
  · intro hs
    have hsub : Iic s ⊆ univ.filter fun b => f b < p := fun b hb =>
      mem_filter.2 ⟨mem_univ b, (hf.monotone (mem_Iic.1 hb)).trans_lt hs⟩
    have := card_le_card hsub
    rw [Fin.card_Iic] at this
    omega

/-- The value of a represented function with an element inserted into an enumeration. -/
theorem Rep.apply_insert {m : ℕ} {α : R} {n : ℕ} {U : Fin (n + 1) → ℕ → R} {G : Finset ℕ → R}
    (hG : Rep m α U G) {g : Fin n → ℕ} (hg : StrictMono g) (hgm : ∀ s, g s ≤ m)
    (t : Fin (n + 1)) {i : ℕ} (him : i ≤ m) (hlt : ∀ s : Fin n, (s : ℕ) < t → g s < i)
    (hge : ∀ s : Fin n, ¬(s : ℕ) < t → i < g s) :
    G (insert i (univ.image g)) = α * minor U (t.insertNth i g) := by
  have hmono : StrictMono (t.insertNth (α := fun _ => ℕ) i g) := by
    intro a b hab
    rcases Fin.eq_self_or_eq_succAbove t a with rfl | ⟨a, rfl⟩
    · rcases Fin.eq_self_or_eq_succAbove a b with rfl | ⟨b, rfl⟩
      · exact absurd hab (lt_irrefl _)
      · rw [Fin.lt_succAbove_iff_le_castSucc] at hab
        have hab' : (a : ℕ) ≤ (b : ℕ) := hab
        simpa using hge b (by omega)
    · rcases Fin.eq_self_or_eq_succAbove t b with rfl | ⟨b, rfl⟩
      · rw [Fin.succAbove_lt_iff_castSucc_lt] at hab
        simpa using hlt a hab
      · simpa using hg (Fin.succAbove_lt_succAbove_iff.1 hab)
  have himg : univ.image (t.insertNth (α := fun _ => ℕ) i g) = insert i (univ.image g) := by
    ext j
    simp only [mem_image, mem_univ, true_and, mem_insert]
    constructor
    · rintro ⟨a, rfl⟩
      rcases Fin.eq_self_or_eq_succAbove t a with rfl | ⟨a, rfl⟩ <;> simp
    · rintro (rfl | ⟨a, rfl⟩)
      exacts [⟨t, by simp⟩, ⟨t.succAbove a, by simp⟩]
  rw [← himg, hG.apply hmono fun a => ?_]
  rcases Fin.eq_self_or_eq_succAbove t a with rfl | ⟨a, rfl⟩ <;> simp [him, hgm]

/-- The minors below a minimum. -/
theorem Rep.min {S B : Line} {p : ℕ} (h : CapRel S B p) {α : R} {n : ℕ}
    {U : Fin (n + 1) → ℕ → R} {G : Finset ℕ → R} (hG : Rep B.m α U G) {X : Finset ℕ}
    (hX : X ⊆ range (S.m + 1)) :
    minOp p G X = if hc : X.card = n then
      α * frontMinor (fun a => U a p + U a (p + 2)) (fun a => minCol p (U a))
        (X.orderEmbOfFin hc)
    else 0 := by
  have hm := h.m_eq
  have hle := h.le
  set Y := (X.erase p).image (skip p) with hY
  have hY' : ∀ y ∈ Y, y ≠ p ∧ y ≠ p + 2 ∧ y ≤ B.m := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hy
    have := mem_range.1 (hX (mem_erase.1 hj).2)
    have := (mem_erase.1 hj).1
    unfold skip
    split_ifs <;> omega
  have hins : ∀ i, i = p ∨ i = p + 2 →
      insert i Y ⊆ range (B.m + 1) ∧ (insert i Y).card = (X.erase p).card + 1 := by
    intro i hi
    refine ⟨insert_subset (mem_range.2 (by omega))
      fun y hy => mem_range.2 (Nat.lt_succ_of_le (hY' y hy).2.2), ?_⟩
    rw [card_insert_of_notMem fun hiY => by have := hY' i hiY; omega, hY,
      card_image_of_injective _ (skip_strictMono p).injective]
  have hins₂ : insert p (insert (p + 2) Y) ⊆ range (B.m + 1) ∧
      (insert p (insert (p + 2) Y)).card = (X.erase p).card + 2 := by
    refine ⟨insert_subset (mem_range.2 (by omega)) (hins _ (Or.inr rfl)).1, ?_⟩
    rw [card_insert_of_notMem, (hins _ (Or.inr rfl)).2]
    simp only [mem_insert]
    rintro (h' | h')
    · omega
    · exact (hY' p h').1 rfl
  unfold minOp
  by_cases hc : X.card = n
  swap
  · rw [dif_neg hc]
    split_ifs with hp
    · refine hG.apply_eq_zero hins₂.1 ?_
      rw [hins₂.2, card_erase_of_mem hp]
      have := card_pos.2 ⟨p, hp⟩
      omega
    · have hXp := erase_eq_of_notMem hp
      have hYX : X.image (skip p) = Y := by rw [hY, hXp]
      rw [hYX, hG.apply_eq_zero (hins _ (Or.inl rfl)).1
          (by rw [(hins _ (Or.inl rfl)).2, hXp]; omega),
        hG.apply_eq_zero (hins _ (Or.inr rfl)).1
          (by rw [(hins _ (Or.inr rfl)).2, hXp]; omega), add_zero]
  rw [dif_pos hc]
  set f := X.orderEmbOfFin hc with hf
  have hfX : ∀ t, f t ∈ X := X.orderEmbOfFin_mem hc
  have hfB : ∀ s, f s ≤ S.m := fun s => Nat.le_of_lt_succ (mem_range.1 (hX (hfX s)))
  have hfim : univ.image f = X :=
    eq_of_subset_of_card_le (fun j hj => by obtain ⟨s, -, rfl⟩ := mem_image.1 hj; exact hfX s)
      (by simp [card_image_of_injective _ f.injective, hc])
  set t : Fin (n + 1) := ⟨(univ.filter fun s => f s < p).card,
    Nat.lt_succ_of_le ((card_le_univ _).trans (by simp))⟩ with ht
  have hlt : ∀ s : Fin n, (s : ℕ) < t ↔ f s < p := fun s =>
    lt_card_filter_iff f.strictMono p s
  split_ifs with hp
  · -- the joined interval is occupied
    obtain ⟨s₀, hs₀⟩ : p ∈ Set.range f := by simpa [hf] using hp
    set g : Fin n → ℕ := fun s => if s = s₀ then p + 2 else skip p (f s) with hg
    have hgm : StrictMono g := by
      intro a b hab
      have := f.strictMono hab
      simp only [hg, skip]
      split_ifs <;> subst_vars <;> omega
    have hgB : ∀ s, g s ≤ B.m := fun s => by
      have := hfB s
      simp only [hg, skip]
      split_ifs <;> omega
    have hgim : insert p (univ.image g) = insert p (insert (p + 2) Y) := by
      ext j
      simp only [mem_insert, mem_image, mem_univ, true_and, hY, mem_erase, ← hfim, hg]
      constructor
      · rintro (rfl | ⟨s, rfl⟩)
        · exact Or.inl rfl
        · by_cases hs : s = s₀
          · exact Or.inr (Or.inl (if_pos hs))
          · exact Or.inr (Or.inr ⟨f s, ⟨fun e => hs (f.injective (e.trans hs₀.symm)), s, rfl⟩,
              (if_neg hs).symm⟩)
      · rintro (rfl | rfl | ⟨y, ⟨hy, s, rfl⟩, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨s₀, if_pos rfl⟩
        · exact Or.inr ⟨s, if_neg fun e : s = s₀ => hy (e ▸ hs₀)⟩
    have hval : ∀ a s, minCol p (U a) (f s) =
        (if (s : ℕ) < t then (-1 : R) else 1) * U a (g s) := fun a s => by
      simp only [minCol, hlt s, hg, skip]
      split_ifs <;> subst_vars <;> simp_all
    rw [← hgim, hG.apply_insert hgm hgB t (by omega)
      (fun s hs => by
        rw [hlt s] at hs
        simp only [hg, skip]
        split_ifs <;> subst_vars <;> omega)
      (fun s hs => by
        rw [hlt s] at hs
        simp only [hg, skip]
        split_ifs <;> subst_vars <;> omega),
      frontMinor_add, ← frontMinor_insertNth U (fun a => minCol p (U a)) f g t p hval]
    have hzero : frontMinor (fun a => U a (p + 2)) (fun a => minCol p (U a)) f = 0 := by
      rw [show (fun a => U a (p + 2)) = fun a => (fun a => minCol p (U a)) a (f s₀) by
        funext a; simp [minCol, hs₀]]
      exact frontMinor_col _ _ s₀
    rw [hzero, add_zero]
  · -- it is not
    have hne : ∀ s, f s ≠ p := fun s e => hp (e ▸ hfX s)
    set g : Fin n → ℕ := fun s => skip p (f s) with hg
    have hgB : ∀ s, g s ≤ B.m := fun s => by
      have := hfB s
      simp only [hg, skip]
      split_ifs <;> omega
    have hgim : univ.image g = X.image (skip p) := by
      rw [← hfim, image_image]
      rfl
    have hval : ∀ a s, minCol p (U a) (f s) =
        (if (s : ℕ) < t then (-1 : R) else 1) * U a (g s) := fun a s => by
      simp only [minCol, hlt s, hg, skip]
      split_ifs <;> simp
    have hterm : ∀ i, i = p ∨ i = p + 2 → G (insert i (X.image (skip p))) =
        α * frontMinor (fun a => U a i) (fun a => minCol p (U a)) f := fun i hi => by
      rw [← hgim, hG.apply_insert (g := g) ((skip_strictMono p).comp f.strictMono) hgB t
        (by omega)
        (fun s hs => by
          rw [hlt s] at hs
          simp only [hg, skip]
          split_ifs
          omega)
        (fun s hs => by
          rw [hlt s] at hs
          have := hne s
          simp only [hg, skip]
          split_ifs
          omega),
        frontMinor_insertNth U (fun a => minCol p (U a)) f g t i hval]
    rw [hterm _ (Or.inl rfl), hterm _ (Or.inr rfl), ← mul_add, ← frontMinor_add]

/-- The jump of the colour across a turn. -/
theorem CapRel.colour_sub {S B : Line} {p : ℕ} (h : CapRel S B p) (v : ℕ → R) :
    colour u B v h.dn - colour u B v h.upn =
      ((gauge u S p * (if B.up (p + 1) then u ^ 2 else 1) : Rˣ) : R) * (v p + v (p + 2)) := by
  have hu := u.mul_inv
  have := h.le
  have := h.m_eq
  have hg₁ : gauge u B (p + 1) = gaugeFactor u (B.up (p + 1)) * gauge u S p := by
    rw [gauge_eq_mul u B (by omega), h.gauge_right u le_rfl]
  cases hb : B.up p <;>
    simp [colour, CapRel.dn, CapRel.upn, hg₁, h.gauge_right u le_rfl, h.up_turn, hb, gaugeFactor,
      pow_two] <;>
    grind

/-- **A minimum that completes no component.** -/
theorem Climbed.min {S B : Line} {p : ℕ} {G : Finset ℕ → R} (hcl : Climbed u B G)
    (h : CapRel S B p) (htime : ∀ q, q < S.m → B.time (skip p q) = S.time q)
    (hturn : B.time h.dn < B.time h.upn) : Climbed u S (minOp p G) := by
  obtain ⟨k, pos, U, K, hR, hG⟩ := hcl
  obtain ⟨hdn, hupn, hdnm, hupnm, hdnp, hupnp⟩ := h.turn
  obtain ⟨A, hA⟩ := hR.exists_pos _ hdnm hdn
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by have := A.isLt; omega⟩
  set E : Fin (n + 1) → R := fun a => colour u B (U a) h.upn with hE
  have hEA : E A = 0 := by
    by_contra hne
    have := hR.tri A _ hupnm hupn hne
    rw [hA] at this
    omega
  set c : Rˣ := gauge u S p * (if B.up (p + 1) then u ^ 2 else 1) with hc
  have hz : ∀ a, U a p + U a (p + 2) =
      ((c⁻¹ : Rˣ) : R) * ((if a = A then 1 else 0) - E a) := fun a => by
    have h₁ := h.colour_sub (u := u) (U a)
    rw [← hc, ← hA, hR.normal] at h₁
    rw [hE, h₁, ← mul_assoc, Units.inv_mul, one_mul]
  -- the strand that arrives is added to the others
  set V : Fin (n + 1) → ℕ → R := fun a j => U a j + E a * U A j with hV
  set W : Fin n → ℕ → R := fun b => minCol p (V (A.succAbove b)) with hW
  have hVz : ∀ b, V (A.succAbove b) p + V (A.succAbove b) (p + 2) = 0 := fun b => by
    have h₁ := hz (A.succAbove b)
    have h₂ := hz A
    rw [if_neg (Fin.succAbove_ne _ _)] at h₁
    rw [if_pos rfl, hEA] at h₂
    simp only [hV]
    linear_combination h₁ + E (A.succAbove b) * h₂
  have hWcol : ∀ b q, q < S.m → colour u S (W b) q = colour u B (U (A.succAbove b)) (skip p q) +
      E (A.succAbove b) * colour u B (U A) (skip p q) := by
    intro b q hq
    rw [← colour_add_smul]
    refine (h.colour_skip (V (A.succAbove b)) (W b) (fun j hj => ?_) (fun j hj => ?_) hq).symm
    · rcases hj.lt_or_eq with hj' | rfl
      · simp [hW, minCol, hj']
      · simp only [hW, minCol, lt_irrefl, if_false]
        linear_combination hVz b
    · simp [hW, minCol, show ¬j < p by omega]
  -- the positions
  have hskip : ∀ b, ∃ q, q < S.m ∧ skip p q = pos (A.succAbove b) := by
    intro b
    rcases h.eq_or_exists_skip (hR.lt (A.succAbove b)) with e | e | e
    · exact absurd (hR.anti.injective (e.trans hA.symm)) (Fin.succAbove_ne _ _)
    · exact absurd (e ▸ hR.down (A.succAbove b)) (by simp [hupn])
    · exact e
  choose pos' hpos'm hpos' using hskip
  -- the exponent
  obtain ⟨z, hzg⟩ : ∃ z : ℤ, c⁻¹ = (-1 : Rˣ) ^ (A : ℕ) * u ^ z := by
    set D := (univ.filter fun b => p ≤ pos' b).card with hD
    obtain ⟨w, hw⟩ := exists_gauge_eq u S p
    have hset : (univ.filter fun b => p ≤ pos' b).image pos' =
        (Ico p S.m).filter fun q => S.up q = false := by
      ext q
      simp only [mem_image, mem_filter, mem_univ, true_and, mem_Ico]
      constructor
      · rintro ⟨b, hb, rfl⟩
        exact ⟨⟨hb, hpos'm b⟩, by rw [← h.up_other _ (hpos'm b), hpos']; exact hR.down _⟩
      · rintro ⟨⟨h₁, h₂⟩, h₃⟩
        obtain ⟨a, ha⟩ := hR.exists_pos (skip p q) (by
          rw [h.m_eq, skip]; split_ifs <;> omega) (by rwa [h.up_other q h₂])
        obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq (y := A) (x := a)
          fun e => (h.skip_ne q).1 (by rw [← ha, e, hA])
        exact ⟨b, by rwa [(skip_strictMono p).injective ((hpos' b).trans ha)],
          (skip_strictMono p).injective ((hpos' b).trans ha)⟩
    have hinj : Function.Injective pos' := fun b b' e => Fin.succAbove_right_injective
      (hR.anti.injective (by rw [← hpos', ← hpos', e]))
    have hAD : (A : ℕ) = D := by
      have h₁ : (univ.filter fun b : Fin n => (b : ℕ) < A) =
          univ.filter fun b => p ≤ pos' b := by
        ext b
        simp only [mem_filter, mem_univ, true_and]
        rw [show (b : ℕ) < A ↔ b.castSucc < A from Iff.rfl,
          ← Fin.succAbove_lt_iff_castSucc_lt, ← hR.anti.lt_iff_gt, hA, ← hpos']
        unfold skip
        split_ifs <;> omega
      rw [hD, ← h₁, Fin.card_filter_val_lt, Nat.min_eq_right (by omega)]
    rw [← hset, card_image_of_injective _ hinj] at hw
    rw [← hD, ← hAD] at hw
    refine ⟨-w - if B.up (p + 1) then 2 else 0, ?_⟩
    rw [hc, hw, mul_assoc, mul_inv, ← inv_pow, inv_neg_one]
    congr 1
    split_ifs
    · rw [zpow_sub, mul_inv, zpow_neg]; rfl
    · rw [mul_one, sub_zero, zpow_neg]
  refine ⟨n, pos', W, K + z, ?_, ?_⟩
  · constructor
    · intro b b' hb
      refine (skip_strictMono p).lt_iff_lt.1 ?_
      rw [hpos', hpos']
      exact hR.anti (Fin.strictMono_succAbove A hb)
    · exact hpos'm
    · exact fun b => by rw [← h.up_other _ (hpos'm b), hpos']; exact hR.down _
    · intro q hq hdown
      obtain ⟨a, ha⟩ := hR.exists_pos (skip p q)
        (by rw [h.m_eq, skip]; split_ifs <;> omega) (by rwa [h.up_other q hq])
      obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq (y := A) (x := a)
        fun e => (h.skip_ne q).1 (by rw [← ha, e, hA])
      exact ⟨b, (skip_strictMono p).injective ((hpos' b).trans ha)⟩
    · intro b
      have h₀ : ∀ a, V a 0 = 0 := fun a => by simp [hV, hR.zero_left]
      rcases Nat.eq_zero_or_pos p with hp | hp
      · have := hVz b
        simp only [hp, h₀, zero_add] at this
        simpa [hW, minCol, hp] using this
      · simp [hW, minCol, hp, h₀]
    · intro b
      have hle := h.le
      simp [hW, minCol, hV, show ¬S.m < p by omega, ← h.m_eq, hR.zero_right]
    · intro b b'
      rw [hWcol _ _ (hpos'm b'), hpos', hR.normal, hR.normal,
        if_neg (Fin.succAbove_ne A b').symm, mul_zero, add_zero]
      simp
    · intro q hq
      simp only [hWcol _ _ hq, sum_add_distrib, ← sum_mul]
      have h₁ := Fin.sum_univ_succAbove E A
      have h₂ := Fin.sum_univ_succAbove (fun a => colour u B (U a) (skip p q)) A
      rw [hEA, zero_add] at h₁
      rw [← h₁, hR.total _ hupnm, one_mul, add_comm, ← h₂,
        hR.total _ (by rw [h.m_eq, skip]; split_ifs <;> omega)]
    · intro b q hq hup hne
      have hsk : skip p q < B.m := by rw [h.m_eq, skip]; split_ifs <;> omega
      have hup' : B.up (skip p q) = true := (h.up_other q hq).trans hup
      rw [← htime q hq, ← htime _ (hpos'm b), hpos']
      rw [hWcol _ _ hq] at hne
      by_cases h₁ : colour u B (U (A.succAbove b)) (skip p q) = 0
      · have h₂ : E (A.succAbove b) ≠ 0 := fun h₂ => hne (by simp [h₁, h₂])
        have h₃ : colour u B (U A) (skip p q) ≠ 0 := fun h₃ => hne (by simp [h₁, h₃])
        exact ((hR.tri A _ hsk hup' h₃).trans (hA ▸ hturn.le)).trans
          (hR.tri _ _ hupnm hupn h₂)
      · exact hR.tri _ _ hsk hup' h₁
  · intro X hX
    rw [Rep.min h hG hX]
    split_ifs with hc'
    swap
    · rfl
    set f := X.orderEmbOfFin hc'
    have hrows : frontMinor (fun a => U a p + U a (p + 2)) (fun a => minCol p (U a)) f =
        frontMinor (fun a => V a p + V a (p + 2)) (fun a => minCol p (V a)) f := by
      refine Matrix.det_eq_of_forall_row_eq_smul_add_const (fun a => -E a) A (by simp [hEA])
        fun a s => ?_
      refine Fin.cases ?_ (fun s => ?_) s <;>
        simp only [Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, hV, minCol, hEA]
      · ring
      · split_ifs <;> ring
    rw [hrows, frontMinor_eq_sum, Fintype.sum_eq_single A fun a ha => by
      obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq ha
      rw [hVz b, mul_zero, zero_mul]]
    have hVA : V A p + V A (p + 2) = ((c⁻¹ : Rˣ) : R) := by
      simp [hV, hEA, hz A]
    rw [hVA, show ((fun a => minCol p (V a)) ∘ A.succAbove) = W from rfl, hzg, zpow_add]
    have hsigns : ((-1 : R) ^ (A : ℕ)) * (-1) ^ (A : ℕ) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    linear_combination (((u ^ K : Rˣ) : R) * ((u ^ z : Rˣ) : R) * minor W f) * hsigns

/-- **The component that the walk passes last closes**: the weights vanish. -/
theorem Climbed.min_eq_zero {S B : Line} {p : ℕ} {G : Finset ℕ → R} (hcl : Climbed u B G)
    (h : CapRel S B p)
    (hlast : ∀ q, q < S.m → S.up q = false → B.time (skip p q) < B.time h.upn)
    {X : Finset ℕ} (hX : X ⊆ range (S.m + 1)) : minOp p G X = 0 := by
  obtain ⟨k, pos, U, K, hR, hG⟩ := hcl
  obtain ⟨hdn, hupn, hdnm, hupnm, hdnp, hupnp⟩ := h.turn
  obtain ⟨A, hA⟩ := hR.exists_pos _ hdnm hdn
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by have := A.isLt; omega⟩
  have hE : ∀ a, a ≠ A → colour u B (U a) h.upn = 0 := by
    intro a ha
    rcases h.eq_or_exists_skip (hR.lt a) with e | e | ⟨q, hq, e⟩
    · exact absurd (hR.anti.injective (e.trans hA.symm)) ha
    · exact absurd (e ▸ hR.down a) (by simp [hupn])
    · by_contra hne
      have h₁ := hR.tri a _ hupnm hupn hne
      have h₂ := hlast q hq (by rw [← h.up_other q hq, e]; exact hR.down a)
      rw [e] at h₂
      omega
  have hEA : colour u B (U A) h.upn = 1 := by
    rw [← hR.total _ hupnm, Fintype.sum_eq_single A hE]
  have hz : ∀ a, U a p + U a (p + 2) = 0 := fun a => by
    have h₁ := h.colour_sub (u := u) (U a)
    rw [← hA, hR.normal] at h₁
    refine (Units.mul_right_eq_zero _).1 (h₁.symm.trans ?_)
    rcases eq_or_ne a A with rfl | ha
    · simp [hEA]
    · simp [ha, hE a ha]
  rw [Rep.min h hG hX]
  split_ifs
  · simp [frontMinor_eq_sum, hz]
  · rfl

/-- A line without strands. -/
theorem Climbed.nil {L : Line} (hL : L.m = 0) {G : Finset ℕ → R} (h₀ : G ∅ = 1)
    (h₁ : G {0} = 0) : Climbed u L G := by
  refine ⟨0, Fin.elim0, Fin.elim0, 0, ?_, fun x hx => ?_⟩
  · constructor <;> intros <;> first | omega | exact Fin.elim0 ‹Fin 0› | exact finZeroElim
  · rw [hL] at hx
    rcases subset_singleton_iff.1 (by simpa using hx) with rfl | rfl
    · simp [h₀, minor]
    · simp [h₁]

/-- **The value between the last two strands.** -/
theorem Climbed.final {L : Line} {G : Finset ℕ → R} (hcl : Climbed u L G) (hL : L.m = 2)
    (hup : L.up 1 = !L.up 0) : ∃ K : ℤ, G {1} = ((u ^ K : Rˣ) : R) := by
  obtain ⟨k, pos, U, K, hR, hG⟩ := hcl
  obtain ⟨a, ha⟩ := hR.exists_pos (if L.up 0 then 1 else 0) (by rw [hL]; split_ifs <;> omega)
    (by cases h : L.up 0 <;> simp [h, hup])
  have huniq : ∀ b, b = a := fun b => hR.anti.injective (by
    rw [ha]
    have h₁ := hR.lt b
    have h₂ := hR.down b
    rcases Nat.lt_or_ge (pos b) 1 with hb | hb
    · rw [show pos b = 0 by omega] at h₂ ⊢
      simp [h₂]
    · rw [show pos b = 1 by omega, hup] at h₂
      rw [show pos b = 1 by omega]
      simp_all)
  have hk : k = 1 := by
    have h₁ := Finset.card_univ (α := Fin k)
    rw [show (univ : Finset (Fin k)) = {a} from eq_singleton_iff_unique_mem.2
      ⟨mem_univ a, fun b _ => huniq b⟩, card_singleton, Fintype.card_fin] at h₁
    exact h₁.symm
  subst hk
  refine ⟨K - 1, ?_⟩
  have hnorm := hR.normal a a
  rw [ha, if_pos rfl] at hnorm
  have h0 := hR.zero_left a
  have h2 := hR.zero_right a
  rw [hL] at h2
  have hg1 : gauge u L 1 = gaugeFactor u (L.up 1) := by
    rw [gauge, hL, show Ico 1 2 = {1} from rfl, prod_singleton]
  have hg2 : gauge u L 2 = 1 := by rw [gauge, hL, Ico_self, prod_empty]
  have hU : U a 1 = ((u⁻¹ : Rˣ) : R) := by
    have hu := u.mul_inv
    cases h : L.up 0 <;> simp [colour, h, hup, hg1, hg2, gaugeFactor, h0, h2] at hnorm <;>
      grind
  have h₁ := hG.apply (f := fun _ : Fin 1 => 1) (fun b b' hb => by omega) (fun _ => by omega)
  rw [show univ.image (fun _ : Fin 1 => 1) = {1} from rfl] at h₁
  rw [h₁, minor, Matrix.det_fin_one, Matrix.of_apply, Subsingleton.elim (0 : Fin 1) a, hU,
    zpow_sub, zpow_one, Units.val_mul]

end BorderedKnot.StateSum
