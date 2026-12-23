/-
The rows of a coloured Burau matrix at the strands of colour one.
-/
import Canon.Lemmas.Burau.Coloured
import Canon.Lemmas.ReshetikhinTuraev.LinkingMatrix

/-!
# Coloured Burau matrices at a strand of colour one

A strand of colour one passes through the coloured Burau blocks as a single entry: its row of
the coloured Burau matrix of a word is supported at the position where the strand ends, and the
entry there is the product `Burau.passProd` of the colours of the strands it passes on one chosen
side, one for each letter, with the sign of the letter as exponent.

For colours in `ℤ`, written multiplicatively, the exponent of this product is, with weights `a` on
the strands that pass and `b` on the others, half of the weighted crossing numbers plus a term
that only depends on the order of the positions at the start and at the end
(`Burau.two_mul_sum_passProd_aux`).  When the weights come back to themselves this term vanishes
(`Burau.two_mul_sum_passProd_of_comp_eq`): the exponent is the linking number.
-/

namespace Burau

open Braid

variable {m : ℕ} {G : Type*} [CommGroup G]

/-- The product of the colours that multiply the entry of the strand that starts in the position
`k` when this strand has colour one: at a generator at which it starts in the lower position the
colour of the upper strand, at an inverse of a generator at which it starts in the upper position
the inverse of the colour of the lower strand. -/
def passProd : List (Fin (m - 1) × Bool) → (Fin m → G) → Fin m → G
  | [], _, _ => 1
  | l :: w, c, k =>
    ((if k = lo l.1 ∧ l.2 = true then c (hi l.1) else 1) *
      (if k = hi l.1 ∧ l.2 = false then (c (lo l.1))⁻¹ else 1)) *
      passProd w (c ∘ BraidGroup.adjSwap m l.1) (BraidGroup.adjSwap m l.1 k)

/-- The product of the empty word. -/
@[simp]
theorem passProd_nil (c : Fin m → G) (k : Fin m) :
    passProd ([] : List (Fin (m - 1) × Bool)) c k = 1 := rfl

/-- The product of a word with a first letter. -/
theorem passProd_cons (l : Fin (m - 1) × Bool) (w : List (Fin (m - 1) × Bool)) (c : Fin m → G)
    (k : Fin m) :
    passProd (l :: w) c k =
      ((if k = lo l.1 ∧ l.2 = true then c (hi l.1) else 1) *
        (if k = hi l.1 ∧ l.2 = false then (c (lo l.1))⁻¹ else 1)) *
        passProd w (c ∘ BraidGroup.adjSwap m l.1) (BraidGroup.adjSwap m l.1 k) := rfl

/-- The products are natural in the group of the colours. -/
theorem map_passProd {H : Type*} [CommGroup H] (f : G →* H)
    (w : List (Fin (m - 1) × Bool)) (c : Fin m → G) (k : Fin m) :
    f (passProd w c k) = passProd w (f ∘ c) k := by
  induction w generalizing c k with
  | nil => simp
  | cons l w ih =>
    rw [passProd_cons, passProd_cons, map_mul, map_mul, ih, apply_ite f, apply_ite f, map_one,
      map_inv]
    rfl

/-- An entry of a block matrix times a matrix. -/
theorem blockMat_mul_apply {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R)
    (i : Fin (m - 1)) (N : Matrix (Fin m) (Fin m) R) (k j : Fin m) :
    (blockMat M i * N) k j = blockFun M i (fun l => N l j) k := by
  rw [← blockMat_mulVec]
  rfl

/-- **The row of a strand of colour one** of a coloured Burau matrix has one entry, at the
position where the strand ends. -/
theorem colBurau_apply_of_eq_one {R : Type*} [CommRing R] (w : List (Fin (m - 1) × Bool))
    (c : Fin m → Rˣ) {k : Fin m} (hk : c k = 1) (j : Fin m) :
    colBurau w c k j = if j = strandPerm w k then ((passProd w c k : Rˣ) : R) else 0 := by
  induction w generalizing c k with
  | nil =>
    rw [colBurau_nil, strandPerm_nil, passProd_nil, Matrix.one_apply, Units.val_one,
      Equiv.Perm.one_apply]
    simp only [eq_comm]
  | cons l w ih =>
    obtain ⟨i, b⟩ := l
    have hk' : (c ∘ BraidGroup.adjSwap m i) (BraidGroup.adjSwap m i k) = 1 := by
      rw [Function.comp_apply, adjSwap_adjSwap, hk]
    have hrest := ih (c ∘ BraidGroup.adjSwap m i) hk'
    have hperm : strandPerm ((i, b) :: w) k = strandPerm w (BraidGroup.adjSwap m i k) := by
      rw [strandPerm_cons]
      rfl
    rw [colBurau_cons, blockMat_mul_apply, hperm, passProd_cons]
    by_cases h1 : k = lo i
    · subst h1
      rw [adjSwap_lo] at hrest ⊢
      rw [blockFun_lo]
      simp only [hrest]
      cases b
      · simp [colBlock, lo_ne_hi]
      · simp [colBlock, hk, lo_ne_hi]
    · by_cases h2 : k = hi i
      · subst h2
        rw [adjSwap_hi] at hrest ⊢
        rw [blockFun_hi]
        simp only [hrest]
        cases b
        · simp [colBlock, hk, hi_ne_lo]
        · simp [colBlock, hi_ne_lo]
      · rw [blockFun_of_ne _ _ _ h1 h2]
        have h3 : BraidGroup.adjSwap m i k = k := Equiv.swap_apply_of_ne_of_ne h1 h2
        rw [h3] at hrest ⊢
        rw [hrest]
        simp [h1, h2]

/-! ### The exponent and the crossing numbers -/

/-- The sum of `b p * a q` over the pairs of positions `p < q`. -/
def pairSum (a b : Fin m → ℤ) : ℤ := ∑ p, ∑ q, if p < q then b p * a q else 0

/-- Exchanging the two positions of a letter changes `pairSum` by the two products there. -/
theorem pairSum_comp_adjSwap (i : Fin (m - 1)) (a b : Fin m → ℤ) :
    pairSum (a ∘ BraidGroup.adjSwap m i) (b ∘ BraidGroup.adjSwap m i) =
      pairSum a b + b (hi i) * a (lo i) - b (lo i) * a (hi i) := by
  set s := BraidGroup.adjSwap m i with hs
  have hlt : ∀ (p q : Fin m) (z : ℤ), (if s p < s q then z else 0) = (if p < q then z else 0) +
      (if p = hi i ∧ q = lo i then z else 0) - (if p = lo i ∧ q = hi i then z else 0) := by
    intro p q z
    have hv : ∀ r : Fin m, (s r).val =
        if r.val = i.val then i.val + 1 else if r.val = i.val + 1 then i.val else r.val := by
      intro r
      split_ifs with h1 h2
      · exact adjSwap_val_left i h1
      · exact adjSwap_val_right i h2
      · exact adjSwap_val_other i h1 h2
    simp only [Fin.lt_def, Fin.ext_iff, hv, lo_val, hi_val]
    split_ifs <;> omega
  have hre : pairSum (a ∘ s) (b ∘ s) = ∑ p, ∑ q, if s p < s q then b p * a q else 0 := by
    rw [pairSum, ← Equiv.sum_comp s (fun p => ∑ q, if p < q then (b ∘ s) p * (a ∘ s) q else 0)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Equiv.sum_comp s (fun q => if s p < q then (b ∘ s) (s p) * (a ∘ s) q else 0)]
    simp only [hs, Function.comp_apply, adjSwap_adjSwap]
  have htwo : ∀ (u v : Fin m) (f : Fin m → Fin m → ℤ),
      (∑ p, ∑ q, if p = u ∧ q = v then f p q else 0) = f u v := by
    intro u v f
    rw [Finset.sum_eq_single u, Finset.sum_eq_single v] <;> simp +contextual
  rw [hre]
  simp only [hlt, Finset.sum_add_distrib, Finset.sum_sub_distrib, htwo]
  rfl

/-- The weighted number of crossings of the strands, named by their start, when the strand that
is now in position `x` started in `p x`. -/
def crossSum (w : List (Fin (m - 1) × Bool)) (p : Equiv.Perm (Fin m)) (a b : Fin m → ℤ) : ℤ :=
  ∑ x, ∑ y, a x * b y * ReshetikhinTuraev.crossingAux w p x y

/-- The weighted crossing numbers of a word with a first letter. -/
theorem crossSum_cons (i : Fin (m - 1)) (e : Bool) (w : List (Fin (m - 1) × Bool))
    (p : Equiv.Perm (Fin m)) (a b : Fin m → ℤ) :
    crossSum ((i, e) :: w) p a b =
      (if e then 1 else -1) * (a (p (lo i)) * b (p (hi i)) + a (p (hi i)) * b (p (lo i))) +
        crossSum w (p * BraidGroup.adjSwap m i) a b := by
  have hne : p (lo i) ≠ p (hi i) := fun h => lo_ne_hi i (p.injective h)
  have hc : ∀ x y, ReshetikhinTuraev.crossingAux ((i, e) :: w) p x y =
      (if x = p (lo i) ∧ y = p (hi i) then (if e then 1 else -1) else 0) +
        (if x = p (hi i) ∧ y = p (lo i) then (if e then 1 else -1) else 0) +
        ReshetikhinTuraev.crossingAux w (p * BraidGroup.adjSwap m i) x y := by
    intro x y
    change (if (x = p (lo i) ∧ y = p (hi i)) ∨ (x = p (hi i) ∧ y = p (lo i)) then
      (if e then (1 : ℤ) else -1) else 0) + _ = _
    by_cases h1 : x = p (lo i) ∧ y = p (hi i)
    · have h2 : ¬(x = p (hi i) ∧ y = p (lo i)) := fun h => hne (h1.1.symm.trans h.1)
      rw [if_pos (Or.inl h1), if_pos h1, if_neg h2, add_zero]
    · by_cases h2 : x = p (hi i) ∧ y = p (lo i)
      · rw [if_pos (Or.inr h2), if_neg h1, if_pos h2, zero_add]
      · rw [if_neg (not_or.2 ⟨h1, h2⟩), if_neg h1, if_neg h2, add_zero]
  have htwo : ∀ (u v : Fin m) (f : Fin m → Fin m → ℤ),
      (∑ p, ∑ q, if p = u ∧ q = v then f p q else 0) = f u v := by
    intro u v f
    rw [Finset.sum_eq_single u, Finset.sum_eq_single v] <;> simp +contextual
  simp only [crossSum, hc, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, htwo]
  cases e <;> simp

/-- The weighted exponents of the products along a word. -/
theorem two_mul_sum_passProd_aux (w : List (Fin (m - 1) × Bool)) (p : Equiv.Perm (Fin m))
    (a b : Fin m → ℤ) :
    2 * ∑ k, a (p k) * (passProd w (fun j => Multiplicative.ofAdd (b (p j))) k).toAdd =
      crossSum w p a b + pairSum (a ∘ p ∘ ⇑(strandPerm w)⁻¹) (b ∘ p ∘ ⇑(strandPerm w)⁻¹) -
        pairSum (a ∘ p) (b ∘ p) := by
  induction w generalizing p with
  | nil =>
    simp [crossSum, ReshetikhinTuraev.crossingAux]
  | cons l w ih =>
    obtain ⟨i, e⟩ := l
    set s := BraidGroup.adjSwap m i with hs
    have hlast : ∀ f : Fin m → ℤ,
        f ∘ p ∘ ⇑(strandPerm ((i, e) :: w))⁻¹ = f ∘ ⇑(p * s) ∘ ⇑(strandPerm w)⁻¹ := by
      intro f
      rw [strandPerm_cons_inv]
      rfl
    have hrest : ∑ k, a (p k) *
        (passProd w ((fun j => Multiplicative.ofAdd (b (p j))) ∘ s) (s k)).toAdd =
        ∑ k, a ((p * s) k) *
          (passProd w (fun j => Multiplicative.ofAdd (b ((p * s) j))) k).toAdd := by
      refine Fintype.sum_equiv s _ _ fun k => ?_
      rw [hs, Equiv.Perm.mul_apply, adjSwap_adjSwap]
      rfl
    have hsum : ∑ k, a (p k) *
        (passProd ((i, e) :: w) (fun j => Multiplicative.ofAdd (b (p j))) k).toAdd =
        (if e then a (p (lo i)) * b (p (hi i)) else -(a (p (hi i)) * b (p (lo i)))) +
          ∑ k, a (p k) *
            (passProd w ((fun j => Multiplicative.ofAdd (b (p j))) ∘ s) (s k)).toAdd := by
      simp only [passProd_cons, toAdd_mul, mul_add, Finset.sum_add_distrib]
      congr 1
      cases e <;> simp [apply_ite Multiplicative.toAdd, mul_ite, Finset.sum_ite_eq']
    have hpair := pairSum_comp_adjSwap i (a ∘ p) (b ∘ p)
    have hcomp : ∀ f : Fin m → ℤ, (f ∘ p) ∘ s = f ∘ ⇑(p * s) := fun f => rfl
    rw [← hs, hcomp, hcomp] at hpair
    rw [hsum, mul_add, hrest, ih, crossSum_cons, hlast, hlast, hpair, ← hs]
    simp only [Function.comp_apply]
    cases e <;> simp <;> ring

/-- **The exponent of the products and the crossing numbers.**  If the weights `a` and `b` come
back to themselves along the strands, twice the weighted sum of the exponents is the weighted
number of crossings. -/
theorem two_mul_sum_passProd_of_comp_eq (w : List (Fin (m - 1) × Bool)) (a b : Fin m → ℤ)
    (ha : ∀ k, a (strandPerm w k) = a k) (hb : ∀ k, b (strandPerm w k) = b k) :
    2 * ∑ k, a k * (passProd w (fun j => Multiplicative.ofAdd (b j)) k).toAdd =
      ∑ x, ∑ y, a x * b y * ReshetikhinTuraev.crossing w x y := by
  have h := two_mul_sum_passProd_aux w 1 a b
  have hfix : ∀ f : Fin m → ℤ, (∀ k, f (strandPerm w k) = f k) →
      f ∘ ⇑(1 : Equiv.Perm (Fin m)) ∘ ⇑(strandPerm w)⁻¹ = f ∘ ⇑(1 : Equiv.Perm (Fin m)) := by
    intro f hf
    funext k
    have h1 := hf ((strandPerm w)⁻¹ k)
    rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h1
    exact h1.symm
  rw [hfix a ha, hfix b hb, add_sub_cancel_right] at h
  exact h

end Burau
