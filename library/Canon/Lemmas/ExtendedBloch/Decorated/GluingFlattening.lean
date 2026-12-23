/-
Strong flattenings of an ordered gluing and their potentials.
-/
import Canon.Lemmas.ExtendedBloch.Decorated.StrongFlattening
import Canon.Lemmas.ExtendedBloch.Flattening
import Canon.RingTheory.KTheory.StrongFlattening

/-!
# Strong flattenings of ordered gluings and potentials

A passage of a normal path through a tetrahedron contributes the difference of a quantity of its
two sides: in a vertex link a logarithm of the pair of opposite edges at the vertex and the side,
for the parity the parity of the side sign. Vanishing along all closed paths without backtracking
therefore gives potentials on the corners and signs on the tetrahedra, invariant across glued
sides, and conversely; the conditions around the edges follow from the potentials, as the two
sides at an edge of a tetrahedron enter with opposite orientations.

## Main results

* `StrongFlattening.exists_invariant_potential`
* `StrongFlattening.exists_tetrahedron_signs`
* `StrongFlattening.exists_potentials_of_isStrongFlattening`
* `StrongFlattening.isStrongFlattening_of_potentials`
-/

noncomputable section

open Finset RogersSheets FlattenedBloch

namespace StrongFlattening

section Paths

variable {X C A : Type*} [AddCommGroup A] {σ : X → X} {ctx : X → C} {Q : X → A}

/-- Paths with backtracking reduce to paths without. -/
theorem sum_eq_zero_of_forall_noBacktrack (hσ' : ∀ x, σ x ≠ x) (hσ : ∀ x, σ (σ x) = x)
    (h : ∀ (m : ℕ) (γ : Fin (m + 1) → X × X), (∀ k, ctx (γ k).1 = ctx (γ k).2 ∧
      (γ k).1 ≠ (γ k).2 ∧ σ (γ k).2 = (γ (k + 1)).1) → ∑ k, (Q (γ k).2 - Q (γ k).1) = 0)
    (n : ℕ) : ∀ x : Fin (n + 1) → X, (∀ k, ctx (σ (x k)) = ctx (x (k + 1))) →
      ∑ k, (Q (x k) - Q (σ (x k))) = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x hx
    by_cases hb : ∀ k, σ (x k) ≠ x (k + 1)
    · have := h n (fun k => (σ (x k), x (k + 1))) fun k => ⟨hx k, hb k, rfl⟩
      rw [sum_sub_distrib] at this ⊢
      rwa [show ∑ k, Q (x (k + 1)) = ∑ k, Q (x k) from
        Equiv.sum_comp (Equiv.addRight 1) fun k => Q (x k)] at this
    push Not at hb
    obtain ⟨k₀, hk₀⟩ := hb
    match n with
    | 0 => exact absurd (hk₀.trans (congrArg x (Subsingleton.elim (α := Fin 1) _ _))) (hσ' (x k₀))
    | 1 =>
      rw [Fin.sum_univ_two]
      fin_cases k₀
      · rw [show σ (x 0) = x 1 from hk₀, ← show σ (σ (x 0)) = σ (x 1) from congrArg σ hk₀, hσ]
        abel
      · rw [show σ (x 1) = x 0 from hk₀, ← show σ (σ (x 1)) = σ (x 0) from congrArg σ hk₀, hσ]
        abel
    | n + 2 =>
      let r : Fin (n + 3) := k₀ - (Fin.last (n + 1)).castSucc
      let x' : Fin (n + 3) → X := fun k => x (k + r)
      have hx' : ∀ k, ctx (σ (x' k)) = ctx (x' (k + 1)) := fun k => by
        simp only [x', add_right_comm k 1 r]
        exact hx _
      have hlast : σ (x' (Fin.last (n + 1)).castSucc) = x' (Fin.last (n + 2)) := by
        simp only [x', r, add_sub_cancel]
        rw [hk₀]
        refine congrArg x ?_
        rw [← Fin.succ_last, ← Fin.coeSucc_eq_succ]
        abel
      rw [← Equiv.sum_comp (Equiv.addRight r) fun k => Q (x k) - Q (σ (x k))]
      show ∑ k, (Q (x' k) - Q (σ (x' k))) = 0
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, ← hlast, hσ, add_assoc, sub_add_sub_cancel,
        sub_self, add_zero]
      refine ih n (by omega) (fun k => x' k.castSucc.castSucc) fun k => ?_
      rcases eq_or_ne k (Fin.last n) with rfl | hk
      · have e : ctx (σ (x' (Fin.last (n + 2)))) = ctx (x' 0) := by
          rw [hx', Fin.last_add_one]
        rw [← hlast, hσ] at e
        rw [Fin.last_add_one, Fin.castSucc_zero, Fin.castSucc_zero, ← e, hx']
        refine congrArg (fun j => ctx (x' j)) (Fin.ext ?_)
        rw [Fin.coeSucc_eq_succ]
        simp
      · rw [hx']
        refine congrArg (fun j => ctx (x' j)) (Fin.ext ?_)
        rw [Fin.coeSucc_eq_succ]
        simp only [Fin.val_succ, Fin.val_castSucc]
        exact (Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.2 hk)).symm

/-- **Invariant potentials.** If the differences along all closed paths without backtracking add
up to zero, a potential on the contexts makes the quantity invariant under the involution. -/
theorem exists_invariant_potential (hσ' : ∀ x, σ x ≠ x) (hσ : ∀ x, σ (σ x) = x)
    (h : ∀ (m : ℕ) (γ : Fin (m + 1) → X × X), (∀ k, ctx (γ k).1 = ctx (γ k).2 ∧
      (γ k).1 ≠ (γ k).2 ∧ σ (γ k).2 = (γ (k + 1)).1) → ∑ k, (Q (γ k).2 - Q (γ k).1) = 0) :
    ∃ c : C → A, ∀ x, Q x + c (ctx x) = Q (σ x) + c (ctx (σ x)) := by
  let step : C → C → A → Prop := fun u v s =>
    ∃ x, ctx x = u ∧ ctx (σ x) = v ∧ s = Q x - Q (σ x)
  have key : ∀ u v s, Reach step u v s → ∃ (n : ℕ) (pos : Fin (n + 1) → C) (x : Fin n → X),
      pos 0 = u ∧ pos (Fin.last n) = v ∧ ∑ k, (Q (x k) - Q (σ (x k))) = s ∧
      ∀ k, ctx (x k) = pos k.castSucc ∧ ctx (σ (x k)) = pos k.succ := by
    intro u v s hr
    induction hr with
    | refl => exact ⟨0, fun _ => u, isEmptyElim, rfl, rfl, by simp, isEmptyElim⟩
    | @tail y z s t _ hs ih =>
      obtain ⟨n, pos, x, h₀, hl, hsum, hpos⟩ := ih
      obtain ⟨e, he, he', rfl⟩ := hs
      refine ⟨n + 1, Fin.snoc pos z, Fin.snoc x e, ?_, Fin.snoc_last _ _, ?_,
        Fin.lastCases ?_ fun k => ?_⟩
      · rw [← Fin.castSucc_zero, Fin.snoc_castSucc, h₀]
      · rw [Fin.sum_univ_castSucc]
        simp [hsum]
      · simp [he, he', hl]
      · simp only [Fin.snoc_castSucc, ← Fin.castSucc_succ, hpos, and_self]
  have hstep : ∀ u v s, step u v s → step v u (-s) := by
    rintro u v s ⟨x, h₁, h₂, rfl⟩
    exact ⟨σ x, h₂, by rw [hσ, h₁], by rw [hσ]; abel⟩
  obtain ⟨c, hc⟩ := exists_potential step hstep fun u s hr => by
    obtain ⟨n, pos, x, h₀, hl, hsum, hpos⟩ := key u u s hr
    match n with
    | 0 => simpa using hsum.symm
    | m + 1 =>
      rw [← hsum]
      refine sum_eq_zero_of_forall_noBacktrack hσ' hσ h m x fun k => ?_
      rw [(hpos k).2, (hpos (k + 1)).1]
      rcases eq_or_ne k (Fin.last m) with rfl | hk
      · rw [Fin.succ_last, hl, Fin.last_add_one, Fin.castSucc_zero, h₀]
      · refine congrArg pos (Fin.ext ?_)
        simp [Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.2 hk)]
  refine ⟨c, fun x => ?_⟩
  have := hc _ _ _ ⟨x, rfl, rfl, rfl⟩
  rw [sub_eq_sub_iff_add_eq_add] at this
  rw [← this, add_comm]

end Paths

/-! ### The local identities of a flattened tetrahedron -/

/-- The log parameters as combinations of the first two. -/
def logVec : Fin 3 → ℤ × ℤ := ![(1, 0), (0, 1), (-1, -1)]

/-- The pair logarithms as combinations of the first two log parameters. -/
def pairVec : Fin 3 → ℤ × ℤ := ![(0, 0), (0, 1), (1, 1)]

/-- The orientation of an ordered pair of corners of a triangle. -/
def cyclicSign : Fin 3 → Fin 3 → ℤ := ![![0, 1, -1], ![-1, 0, 1], ![1, -1, 0]]

/-- The pair logarithm at a vertex and a side of a flattening. -/
abbrev sideLog (F : Flattening) (a i : Fin 4) : ℂ :=
  pairLog (flatFst F.z F.p) (flatSnd F.z F.q) (pair a i)

/-- A combination of the two log parameters. -/
def evalVec (F : Flattening) : ℤ × ℤ →+ ℂ :=
  ((zmultiplesHom ℂ) (flatFst F.z F.p)).coprod ((zmultiplesHom ℂ) (flatSnd F.z F.q))

/-- The values of the combinations. -/
theorem evalVec_spec (F : Flattening) :
    (∀ k, evalVec F (logVec k) = F.logParam k) ∧
      ∀ a i, evalVec F (pairVec (pair a i)) = sideLog F a i := by
  have hp : ∀ k, evalVec F (pairVec k) = pairLog (flatFst F.z F.p) (flatSnd F.z F.q) k :=
      fun k => by
    fin_cases k <;> simp [evalVec, pairVec, pairLog]
  refine ⟨fun k => ?_, fun a i => hp _⟩
  fin_cases k <;> simp [evalVec, logVec, Flattening.logParam, flatFst, flatSnd]
  ring

/-- **A passage in a vertex link** is the difference of the pair logarithms of its sides. -/
theorem cornerSign_smul_edgeParam (F : Flattening) {a i j : Fin 4} (hai : a ≠ i) (haj : a ≠ j)
    (hij : i ≠ j) :
    OrderedGluing.cornerSign 1 a i j • F.edgeParam a (OrderedGluing.fourth a i j) =
      sideLog F a j - sideLog F a i := by
  have key : ∀ a i j : Fin 4, a ≠ i → a ≠ j → i ≠ j → OrderedGluing.cornerSign 1 a i j •
      logVec (edgePair a (OrderedGluing.fourth a i j)) =
        pairVec (pair a j) - pairVec (pair a i) := by decide
  rw [Flattening.edgeParam, ← (evalVec_spec F).1, ← (evalVec_spec F).2 a j,
    ← (evalVec_spec F).2 a i, ← map_zsmul, key a i j hai haj hij, map_sub]

/-- **An edge** is a signed sum over the two sides at it of the potentials at its first end. -/
theorem sum_side_eq_neg_edgeParam (F : Flattening) (c : Fin 4 → ℂ) {a b : Fin 4} (hab : a ≠ b) :
    ∑ z : Fin 4 × Fin 3 × Fin 3 with z.1.succAbove z.2.1 = a ∧ z.1.succAbove z.2.2 = b,
      ((-1) ^ (z.1 : ℕ) * cyclicSign z.2.1 z.2.2) •
        (sideLog F (z.1.succAbove z.2.1) z.1 + c (z.1.succAbove z.2.1)) = -F.edgeParam a b := by
  have key : ∀ a b : Fin 4, a ≠ b →
      ∑ z : Fin 4 × Fin 3 × Fin 3 with z.1.succAbove z.2.1 = a ∧ z.1.succAbove z.2.2 = b,
          ((-1) ^ (z.1 : ℕ) * cyclicSign z.2.1 z.2.2) • pairVec (pair a z.1) =
        -logVec (edgePair a b) ∧
      ∑ z : Fin 4 × Fin 3 × Fin 3 with z.1.succAbove z.2.1 = a ∧ z.1.succAbove z.2.2 = b,
          ((-1 : ℤ) ^ (z.1 : ℕ) * cyclicSign z.2.1 z.2.2) = 0 := by decide
  calc ∑ z : Fin 4 × Fin 3 × Fin 3 with z.1.succAbove z.2.1 = a ∧ z.1.succAbove z.2.2 = b,
        ((-1) ^ (z.1 : ℕ) * cyclicSign z.2.1 z.2.2) •
          (sideLog F (z.1.succAbove z.2.1) z.1 + c (z.1.succAbove z.2.1))
      = ∑ z : Fin 4 × Fin 3 × Fin 3 with z.1.succAbove z.2.1 = a ∧ z.1.succAbove z.2.2 = b,
        (evalVec F (((-1) ^ (z.1 : ℕ) * cyclicSign z.2.1 z.2.2) • pairVec (pair a z.1)) +
          ((-1) ^ (z.1 : ℕ) * cyclicSign z.2.1 z.2.2) • c a) := by
        refine sum_congr rfl fun z hz => ?_
        obtain ⟨-, rfl, -⟩ := mem_filter.1 hz
        rw [smul_add, map_zsmul, (evalVec_spec F).2]
    _ = -F.edgeParam a b := by
        rw [sum_add_distrib, ← map_sum, (key a b hab).1, ← Finset.sum_smul, (key a b hab).2,
          zero_smul, add_zero, map_neg, (evalVec_spec F).1]
        rfl

/-- The parity of the sign of a side. -/
def sideExponent (F : Flattening) : Fin 4 → ZMod 2 := ![F.p, 0, F.q, F.p + F.q]

/-- **A parity passed** is the sum of the parities of the two sides and of their numbers, plus
one. -/
theorem edgeParity_eq (F : Flattening) {i j : Fin 4} (hij : i ≠ j) :
    F.edgeParity i j = sideExponent F i + sideExponent F j + ((i : ℕ) + (j : ℕ) + 1) := by
  have key : ∀ p q : ZMod 2, ∀ i j : Fin 4, i ≠ j →
      (![p, q, p + q + 1] : Fin 3 → ZMod 2) (edgePair i j) =
        (![p, 0, q, p + q] : Fin 4 → ZMod 2) i + ![p, 0, q, p + q] j +
          ((i : ℕ) + (j : ℕ) + 1) := by decide
  exact key _ _ i j hij

/-- The sign of a parity. -/
def paritySign (a : ZMod 2) : ℂ := (-1) ^ a.val

/-- Signs multiply. -/
theorem paritySign_add (a b : ZMod 2) : paritySign (a + b) = paritySign a * paritySign b := by
  have hcase : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases hcase a with rfl | rfl <;> rcases hcase b with rfl | rfl <;>
    simp [paritySign, show (1 + 1 : ZMod 2) = 0 from rfl, ZMod.val_one]

/-- Different parities have different signs. -/
theorem paritySign_injective : Function.Injective paritySign := fun a b h => by
  have hcase : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases hcase a with rfl | rfl <;> rcases hcase b with rfl | rfl <;>
    first | rfl | norm_num [paritySign, ZMod.val_one] at h

/-- The sign of an integer. -/
theorem paritySign_intCast (n : ℤ) : paritySign n = (-1 : ℂ) ^ n := by
  rcases Int.even_or_odd n with hn | hn
  · rw [hn.neg_one_zpow, show (n : ZMod 2) = 0 from
      (ZMod.intCast_zmod_eq_zero_iff_dvd n 2).2 (even_iff_two_dvd.1 hn)]
    simp [paritySign]
  · obtain ⟨r, rfl⟩ := hn
    rw [Odd.neg_one_zpow ⟨r, rfl⟩]
    simp [paritySign, show (2 : ZMod 2) = 0 from rfl, ZMod.val_one]

/-- The sign of a side is that of its parity. -/
theorem paritySign_sideExponent (F : Flattening) (i : Fin 4) :
    paritySign (sideExponent F i) = sideSign F.p F.q i := by
  fin_cases i <;> simp [sideExponent, sideSign, ← paritySign_intCast, ← Int.cast_add]
  rfl

/-! ### Ordered gluings -/

variable {K : OrderedGluing} {eps : Fin K.numTet → ℤ} {F : Fin K.numTet → Flattening}

/-- The sign of the orientation drops out at a corner. -/
theorem cornerSign_smul_smul {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (a i j : Fin 4) (x : ℂ) :
    OrderedGluing.cornerSign ε a i j • ε • x = OrderedGluing.cornerSign 1 a i j • x := by
  rcases hε with rfl | rfl <;> simp [OrderedGluing.cornerSign]

/-- Along a normal path of an oriented gluing the numbers of the sides and one for each passage
add up to an even number. -/
theorem sum_sides_eq_zero (he : K.IsOrientation eps) {m : ℕ}
    {γ : Fin (m + 1) → Fin K.numTet × Fin 4 × Fin 4} (hγ : K.IsNormalPath γ) :
    ∑ k, (((γ k).2.1 : ℕ) + ((γ k).2.2 : ℕ) + 1 : ZMod 2) = 0 := by
  let e : Fin (m + 1) → ZMod 2 := fun k => if eps (γ k).1 = 1 then 0 else 1
  have hs : ∀ k, e (k + 1) + ((γ (k + 1)).2.1 : ℕ) = e k + ((γ k).2.2 : ℕ) + 1 := fun k => by
    have h := he.2 ((γ k).1, (γ k).2.2)
    rw [hγ k, finRotate_apply] at h
    revert h
    generalize (γ (k + 1)).2.1 = i
    generalize (γ k).2.2 = j
    rcases he.1 (γ k).1 with h₁ | h₁ <;> rcases he.1 (γ (k + 1)).1 with h₂ | h₂ <;>
      simp only [e, h₁, h₂] <;> revert i j <;> decide
  have h1 : ∑ k, e (k + 1) + ∑ k, (((γ (k + 1)).2.1 : ℕ) : ZMod 2) =
      ∑ k, e k + ∑ k, (((γ k).2.2 : ℕ) + 1 : ZMod 2) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by rw [hs k, add_assoc]
  rw [show ∑ k, e (k + 1) = ∑ k, e k from Equiv.sum_comp (Equiv.addRight 1) e,
    show ∑ k, (((γ (k + 1)).2.1 : ℕ) : ZMod 2) = ∑ k, (((γ k).2.1 : ℕ) : ZMod 2) from
      Equiv.sum_comp (Equiv.addRight 1) fun k => (((γ k).2.1 : ℕ) : ZMod 2), add_left_cancel_iff]
    at h1
  simp only [add_assoc, sum_add_distrib] at h1 ⊢
  rw [h1, CharTwo.add_self_eq_zero]

/-- **A closed path of corners** is a closed normal path in the link of a vertex, and the
differences of the pair logarithms add up to the log-parameter along it. -/
theorem isLinkCurve_of_sides (he : K.IsOrientation eps) {m : ℕ}
    {x y : Fin (m + 1) → (Fin K.numTet × Fin 4) × Fin 3} (ht : ∀ k, (x k).1.1 = (y k).1.1)
    (ha : ∀ k, (x k).1.2.succAbove (x k).2 = (y k).1.2.succAbove (y k).2)
    (hxy : ∀ k, (K.partner (y k).1, (y k).2) = x (k + 1)) :
    K.IsLinkCurve (fun k => ((x k).1.1, (x k).1.2, (y k).1.2))
        (fun k => (x k).1.2.succAbove (x k).2) ∧
      ∑ k, (sideLog (F (y k).1.1) ((y k).1.2.succAbove (y k).2) (y k).1.2 -
          sideLog (F (x k).1.1) ((x k).1.2.succAbove (x k).2) (x k).1.2) =
        ∑ k, OrderedGluing.cornerSign (eps (x k).1.1) ((x k).1.2.succAbove (x k).2) (x k).1.2
            (y k).1.2 • eps (x k).1.1 • (F (x k).1.1).edgeParam ((x k).1.2.succAbove (x k).2)
          (OrderedGluing.fourth ((x k).1.2.succAbove (x k).2) (x k).1.2 (y k).1.2) := by
  refine ⟨⟨fun k => ?_, fun k => ⟨Fin.succAbove_ne _ _, (y k).2, ha k,
    congrArg (fun l => (x (k + 1)).1.2.succAbove l) (Prod.ext_iff.1 (hxy k)).2.symm⟩⟩,
    Finset.sum_congr rfl fun k _ => ?_⟩
  · rw [finRotate_apply]
    show K.partner ((x k).1.1, (y k).1.2) = (x (k + 1)).1
    rw [ht k]
    exact (Prod.ext_iff.1 (hxy k)).1
  · rw [← ht k, ← ha k, cornerSign_smul_smul (he.1 _)]
    rcases eq_or_ne (x k).1.2 (y k).1.2 with hij | hij
    · rw [hij, sub_self]
      simp [OrderedGluing.cornerSign]
    · exact (cornerSign_smul_edgeParam _ (Fin.succAbove_ne _ _)
        (by rw [ha k]; exact Fin.succAbove_ne _ _) hij).symm

/-- **Signs of the tetrahedra.** If the parities along the closed normal paths vanish, signs on the
tetrahedra make the side signs agree. -/
theorem exists_tetrahedron_signs (he : K.IsOrientation eps)
    (h : ∀ (m : ℕ) (γ : Fin (m + 1) → Fin K.numTet × Fin 4 × Fin 4), K.IsNormalPath γ →
      (∀ k, (γ k).2.1 ≠ (γ k).2.2) → ∑ k, (F (γ k).1).edgeParity (γ k).2.1 (γ k).2.2 = 0) :
    ∃ g : Fin K.numTet → ℂ, (∀ t, g t * g t = 1) ∧ ∀ f : Fin K.numTet × Fin 4,
      g f.1 * sideSign (F f.1).p (F f.1).q f.2 =
        g (K.partner f).1 * sideSign (F (K.partner f).1).p (F (K.partner f).1).q
          (K.partner f).2 := by
  obtain ⟨b, hb⟩ := exists_invariant_potential (σ := K.partner) (ctx := Prod.fst)
    (Q := fun x : Fin K.numTet × Fin 4 => sideExponent (F x.1) x.2)
    K.partner_ne K.partner_partner fun m γ hγ => by
      have hij : ∀ k, (γ k).1.2 ≠ (γ k).2.2 := fun k hij =>
        (hγ k).2.1 (Prod.ext (hγ k).1 hij)
      have hn : K.IsNormalPath fun k => ((γ k).1.1, (γ k).1.2, (γ k).2.2) := fun k => by
        rw [finRotate_apply, show ((γ k).1.1, (γ k).2.2) = (γ k).2 from Prod.ext (hγ k).1 rfl]
        exact (hγ k).2.2
      have hz := h m _ hn hij
      simp only [edgeParity_eq _ (hij _)] at hz
      rw [sum_add_distrib, sum_sides_eq_zero he hn, add_zero] at hz
      refine Eq.trans (sum_congr rfl fun k _ => ?_) hz
      rw [← (hγ k).1, CharTwo.sub_eq_add, add_comm]
  refine ⟨fun t => paritySign (b t), fun t => ?_, fun f => ?_⟩
  · rw [← paritySign_add, CharTwo.add_self_eq_zero]
    simp [paritySign]
  · rw [← paritySign_sideExponent, ← paritySign_sideExponent, ← paritySign_add, ← paritySign_add,
      add_comm, hb f, add_comm]

/-- **A strong flattening has potentials.** -/
theorem exists_potentials_of_isStrongFlattening (he : K.IsOrientation eps)
    (h : IsStrongFlattening K eps F) :
    ∃ (c : Fin K.numTet → Fin 4 → ℂ) (g : Fin K.numTet → ℂ), (∀ t, g t * g t = 1) ∧
      (∀ f : Fin K.numTet × Fin 4, ∀ k : Fin 3,
        pairLog (flatFst (F f.1).z (F f.1).p) (flatSnd (F f.1).z (F f.1).q)
            (pair (f.2.succAbove k) f.2) + c f.1 (f.2.succAbove k) =
          pairLog (flatFst (F (K.partner f).1).z (F (K.partner f).1).p)
              (flatSnd (F (K.partner f).1).z (F (K.partner f).1).q)
              (pair ((K.partner f).2.succAbove k) (K.partner f).2) +
            c (K.partner f).1 ((K.partner f).2.succAbove k)) ∧
      ∀ f : Fin K.numTet × Fin 4,
        g f.1 * sideSign (F f.1).p (F f.1).q f.2 =
          g (K.partner f).1 * sideSign (F (K.partner f).1).p (F (K.partner f).1).q
            (K.partner f).2 := by
  obtain ⟨c, hc⟩ := exists_invariant_potential
    (σ := fun x : (Fin K.numTet × Fin 4) × Fin 3 => (K.partner x.1, x.2))
    (ctx := fun x => (x.1.1, x.1.2.succAbove x.2))
    (Q := fun x => sideLog (F x.1.1) (x.1.2.succAbove x.2) x.1.2)
    (fun x hx => K.partner_ne x.1 (congrArg Prod.fst hx))
    (fun x => Prod.ext (K.partner_partner x.1) rfl) fun m γ hγ => by
      have h' := isLinkCurve_of_sides (F := F) he (x := fun k => (γ k).1) (y := fun k => (γ k).2)
        (fun k => (Prod.ext_iff.1 (hγ k).1).1) (fun k => (Prod.ext_iff.1 (hγ k).1).2)
        fun k => (hγ k).2.2
      exact h'.2.trans (h.2.2.1 m _ _ h'.1)
  obtain ⟨g, hg, hg'⟩ := exists_tetrahedron_signs he h.2.2.2
  exact ⟨fun t a => c (t, a), g, hg, fun f k => hc (f, k), hg'⟩

/-- **Flattenings with potentials are strong.** -/
theorem isStrongFlattening_of_potentials (he : K.IsOrientation eps)
    (c : Fin K.numTet → Fin 4 → ℂ) (g : Fin K.numTet → ℂ) (hg₂ : ∀ t, g t * g t = 1)
    (hc : ∀ f : Fin K.numTet × Fin 4, ∀ k : Fin 3,
      pairLog (flatFst (F f.1).z (F f.1).p) (flatSnd (F f.1).z (F f.1).q)
          (pair (f.2.succAbove k) f.2) + c f.1 (f.2.succAbove k) =
        pairLog (flatFst (F (K.partner f).1).z (F (K.partner f).1).p)
            (flatSnd (F (K.partner f).1).z (F (K.partner f).1).q)
            (pair ((K.partner f).2.succAbove k) (K.partner f).2) +
          c (K.partner f).1 ((K.partner f).2.succAbove k))
    (hg : ∀ f : Fin K.numTet × Fin 4,
      g f.1 * sideSign (F f.1).p (F f.1).q f.2 =
        g (K.partner f).1 * sideSign (F (K.partner f).1).p (F (K.partner f).1).q
          (K.partner f).2) :
    IsStrongFlattening K eps F := by
  classical
  refine ⟨he, fun e he' => ?_, fun m γ a hγ => ?_, fun m γ hγ hij => ?_⟩
  · let edge : Fin K.numTet × Fin 4 × Fin 3 × Fin 3 → Fin K.numTet × Fin 4 × Fin 4 := fun z =>
      (z.1, z.2.1.succAbove z.2.2.1, z.2.1.succAbove z.2.2.2)
    let τ : Fin K.numTet × Fin 4 × Fin 3 × Fin 3 → Fin K.numTet × Fin 4 × Fin 3 × Fin 3 :=
      fun z => ((K.partner (z.1, z.2.1)).1, (K.partner (z.1, z.2.1)).2, z.2.2)
    let φ : Fin K.numTet × Fin 4 × Fin 3 × Fin 3 → ℂ := fun z =>
      eps z.1 • ((-1) ^ (z.2.1 : ℕ) * cyclicSign z.2.2.1 z.2.2.2) •
        (sideLog (F z.1) (z.2.1.succAbove z.2.2.1) z.2.1 + c z.1 (z.2.1.succAbove z.2.2.1))
    have hne : ∀ x y, K.EdgeGlued x y → (x.2.1 ≠ x.2.2 ↔ y.2.1 ≠ y.2.2) := fun x y hxy => by
      induction hxy with
      | rel x y hxy =>
        obtain ⟨i, k, l, hk, hl, rfl⟩ := hxy
        rw [hk, hl]
        simp [Fin.succAbove_right_injective.eq_iff]
      | refl x => rfl
      | symm x y _ ih => exact ih.symm
      | trans x y z _ _ ih ih' => exact ih.trans ih'
    have hfib : ∀ x, K.EdgeGlued e x →
        ∑ z with edge z = x, φ z = -(eps x.1 • (F x.1).edgeParam x.2.1 x.2.2) := fun x hx => by
      obtain ⟨t, a, b⟩ := x
      rw [← smul_neg, ← sum_side_eq_neg_edgeParam (F t) (c t) ((hne _ _ hx).1 he'.ne),
        Finset.smul_sum]
      refine sum_bij' (fun z _ => z.2) (fun z _ => (t, z)) (fun z hz => ?_) (fun z hz => ?_)
        (fun z hz => ?_) (fun z _ => rfl) fun z hz => ?_
      · simp only [mem_filter, mem_univ, true_and, edge, Prod.mk.injEq] at hz ⊢
        exact hz.2
      · simp only [mem_filter, mem_univ, true_and, edge, Prod.mk.injEq] at hz ⊢
        exact hz
      all_goals
        simp only [mem_filter, mem_univ, true_and, edge, Prod.mk.injEq] at hz
      · exact Prod.ext hz.1.symm rfl
      · obtain ⟨rfl, -⟩ := hz
        rfl
    have hτ : ∀ z, K.EdgeGlued (edge z) (edge (τ z)) := fun z =>
      .rel _ _ ⟨z.2.1, z.2.2.1, z.2.2.2, rfl, rfl, rfl⟩
    have hττ : ∀ z, τ (τ z) = z := fun z => by
      simp only [τ, Prod.mk.eta, K.partner_partner]
    have hzero : ∑ z with K.EdgeGlued e (edge z), φ z = 0 := by
      refine sum_involution (fun z _ => τ z) (fun z _ => ?_) (fun z _ _ hz => ?_) (fun z hz => ?_)
        fun z _ => hττ z
      · show φ z + φ (τ z) = 0
        simp only [φ, τ, ← hc (z.1, z.2.1) z.2.2.1, smul_smul, ← add_smul]
        have := he.2 (z.1, z.2.1)
        rw [← mul_assoc, ← mul_assoc, ← add_mul, this]
        simp
      · exact K.partner_ne (z.1, z.2.1)
          (Prod.ext (Prod.ext_iff.1 hz).1 (Prod.ext_iff.1 (Prod.ext_iff.1 hz).2).1)
      · simp only [mem_filter, mem_univ, true_and] at hz ⊢
        exact .trans _ _ _ hz (hτ z)
    rw [← neg_eq_zero, ← sum_neg_distrib, ← hzero,
      ← sum_fiberwise_of_maps_to (t := univ.filter (K.EdgeGlued e ·)) (g := edge) (fun z hz => by
        simpa using hz)]
    refine sum_congr rfl fun x hx => ?_
    rw [mem_filter] at hx
    rw [← hfib x hx.2, Finset.filter_filter]
    refine sum_congr (Finset.filter_congr fun z _ => ?_) fun _ _ => rfl
    exact ⟨fun hz => ⟨hz ▸ hx.2, hz⟩, And.right⟩
  · choose hai l hl hl' using hγ.2
    let u : Fin (m + 1) → ℂ := fun k =>
      sideLog (F (γ k).1) (a k) (γ k).2.1 + c (γ k).1 (a k)
    have hu : ∀ k, sideLog (F (γ k).1) (a k) (γ k).2.2 + c (γ k).1 (a k) = u (k + 1) := fun k => by
      have := hc ((γ k).1, (γ k).2.2) (l k)
      rw [hγ.1 k, finRotate_apply] at this
      simp only [← hl k, ← hl' k] at this
      exact this
    have hs : ∀ k, OrderedGluing.cornerSign (eps (γ k).1) (a k) (γ k).2.1 (γ k).2.2 •
        eps (γ k).1 • (F (γ k).1).edgeParam (a k)
          (OrderedGluing.fourth (a k) (γ k).2.1 (γ k).2.2) = u (k + 1) - u k := fun k => by
      rw [← hu k, add_sub_add_right_eq_sub, cornerSign_smul_smul (he.1 _)]
      rcases eq_or_ne (γ k).2.1 (γ k).2.2 with hij | hij
      · rw [hij, sub_self]
        simp [OrderedGluing.cornerSign]
      · exact cornerSign_smul_edgeParam _ (hai k) (by rw [hl k]; exact Fin.succAbove_ne _ _) hij
    rw [sum_congr rfl fun k _ => hs k, sum_sub_distrib,
      show ∑ k, u (k + 1) = ∑ k, u k from Equiv.sum_comp (Equiv.addRight 1) u, sub_self]
  · have hb : ∀ t, ∃ b : ZMod 2, paritySign b = g t := fun t => by
      rcases mul_self_eq_one_iff.1 (hg₂ t) with e | e
      exacts [⟨0, by simp [paritySign, e]⟩, ⟨1, by simp [paritySign, ZMod.val_one, e]⟩]
    choose b hb using hb
    let u : Fin (m + 1) → ZMod 2 := fun k => b (γ k).1 + sideExponent (F (γ k).1) (γ k).2.1
    have hu : ∀ k, b (γ k).1 + sideExponent (F (γ k).1) (γ k).2.2 = u (k + 1) := fun k => by
      apply paritySign_injective
      have := hg ((γ k).1, (γ k).2.2)
      rw [hγ k, finRotate_apply] at this
      simpa only [u, paritySign_add, hb, paritySign_sideExponent] using this
    simp only [edgeParity_eq _ (hij _)]
    rw [sum_add_distrib, sum_sides_eq_zero he hγ, add_zero]
    calc ∑ k, (sideExponent (F (γ k).1) (γ k).2.1 + sideExponent (F (γ k).1) (γ k).2.2)
        = ∑ k, (u k + u (k + 1)) := sum_congr rfl fun k _ => by
          rw [← hu k, add_add_add_comm, CharTwo.add_self_eq_zero, zero_add]
      _ = 0 := by
          rw [sum_add_distrib, show ∑ k, u (k + 1) = ∑ k, u k from
            Equiv.sum_comp (Equiv.addRight 1) u, CharTwo.add_self_eq_zero]

end StrongFlattening

end
