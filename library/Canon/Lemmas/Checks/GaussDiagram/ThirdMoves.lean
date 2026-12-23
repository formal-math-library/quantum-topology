/-
All third moves of Gauss diagrams from those with fixed signs.
-/
import Canon.Lemmas.GaussDiagram.Long.Moves
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Int.Order.Units

/-!
# The versions of the third move on Gauss diagrams

The three arrows of a third move can have any signs.  S. Chmutov, S. Duzhin and J. Mostovoy draw
only some of these moves (CDM, *Introduction to Vassiliev Knot Invariants*, 1.8.4) and remark that
the others are combinations of those with second moves.  This holds for the moves of
`BasedGaussDiagram`: the third moves with any one fixed choice of the three signs suffice.

To change the sign of one arrow of a third move, add two arrows of opposite signs next to its two
ends, beyond the ends of the other two arrows.  The nearer new arrow makes a third move with these
two, and afterwards it cancels the old arrow.

## Main definitions

* `Checks.ThirdMoves.IsThird`: the third moves with given signs.

## Main results

* `Checks.ThirdMoves.isOmega3_iff`: the third moves are those with some signs.
* `Checks.ThirdMoves.eqvGen_isReidemeisterMove_iff`: one choice of the signs suffices.
-/

open BasedGaussDiagram

namespace Checks.ThirdMoves

/-- A third move in which the arrow from the top to the middle strand has the sign `s`, the one
from the top to the bottom strand the sign `t` and the one from the middle to the bottom strand
the sign `r`. -/
def IsThird (s t r : ℤˣ) (D D' : BasedGaussDiagram) : Prop :=
  ∃ (a b c : Fin (2 * D.arrows)) (o : ℤˣ), a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    D.isHead a = true ∧ D.isHead b = true ∧ D.isHead c = true ∧
      (D.sign a = s ∧ D.sign b = t ∧ D.sign c = r) ∧
      ((D.partner b : ℕ) : ℤ) - (D.partner a : ℕ) = ((o * s * r : ℤˣ) : ℤ) ∧
      ((D.partner c : ℕ) : ℤ) - (a : ℕ) = ((o * s * t : ℤˣ) : ℤ) ∧
      ((c : ℕ) : ℤ) - (b : ℕ) = (o : ℤ) ∧
      D' = D.permute
        (Equiv.swap (D.partner a) (D.partner b) * Equiv.swap a (D.partner c) * Equiv.swap b c)

/-- The third moves are those with any three signs. -/
theorem isOmega3_iff {D D' : BasedGaussDiagram} :
    IsOmega3 D D' ↔ ∃ s t r, IsThird s t r D D' := by
  constructor
  · rintro ⟨a, b, c, o, hab, hac, hbc, ha, hb, hc, h1, h2, h3, h4⟩
    exact ⟨_, _, _, a, b, c, o, hab, hac, hbc, ha, hb, hc, ⟨rfl, rfl, rfl⟩, h1, h2, h3, h4⟩
  · rintro ⟨_, _, _, a, b, c, o, hab, hac, hbc, ha, hb, hc, ⟨rfl, rfl, rfl⟩, h1, h2, h3, h4⟩
    exact ⟨a, b, c, o, hab, hac, hbc, ha, hb, hc, h1, h2, h3, h4⟩

variable {κ : Type*} {n n₂ : κ × Bool → ℤ} {ε : κ → ℤˣ} {D D' : BasedGaussDiagram}

/-- The end `q` comes next after the end `p`, in the direction of the line for `e = 1` and against
it for `e = -1`. -/
def Next (n : κ × Bool → ℤ) (p q : κ × Bool) (e : ℤˣ) : Prop :=
  0 < e * (n q - n p) ∧ ∀ z, 0 < e * (n z - n p) → ¬ 0 < e * (n q - n z)

/-- The positions `n₂` are the positions `n` with the places of `p` and `q`, of `p'` and `q'` and
of `p''` and `q''` exchanged. -/
structure Exchange (n n₂ : κ × Bool → ℤ) (p q p' q' p'' q'' : κ × Bool) : Prop where
  /-- The place of `p` is that of `q`, and so on. -/
  left : n₂ p = n q ∧ n₂ p' = n q' ∧ n₂ p'' = n q''
  /-- The place of `q` is that of `p`, and so on. -/
  right : n₂ q = n p ∧ n₂ q' = n p' ∧ n₂ q'' = n p''
  /-- All other ends stay. -/
  other : ∀ z, z ≠ p → z ≠ q → z ≠ p' → z ≠ q' → z ≠ p'' → z ≠ q'' → n₂ z = n z

/-- The order of the three pairs does not matter. -/
theorem Exchange.reverse {p q p' q' p'' q'' : κ × Bool} (h : Exchange n n₂ p q p' q' p'' q'') :
    Exchange n n₂ p'' q'' p' q' p q :=
  ⟨⟨h.left.2.2, h.left.2.1, h.left.1⟩, ⟨h.right.2.2, h.right.2.1, h.right.1⟩,
    fun z h1 h2 h3 h4 h5 h6 => h.other z h5 h6 h3 h4 h1 h2⟩

/-- The numbers of two ends that follow each other differ by one. -/
theorem Next.sub_eq {f : Fin (2 * D.arrows) ≃ κ × Bool} (hf : StrictMono ((fun x => (n x : ℝ)) ∘ f))
    {p q : κ × Bool} {e : ℤˣ} (h : Next n p q e) :
    ((f.symm q : ℕ) : ℤ) - (f.symm p : ℕ) = (e : ℤ) := by
  obtain ⟨h1, h2⟩ := h
  rcases Int.units_eq_one_or e with rfl | rfl
  · have := symm_succ_eq_of_forall_not_between hf (x := p) (y := q)
      (by simp only [Int.cast_lt]; simpa using h1)
      fun z hz hz' => h2 z (by simpa using hz) (by simpa using hz')
    simp only [Units.val_one]
    omega
  · have := symm_succ_eq_of_forall_not_between hf (x := q) (y := p)
      (by simp only [Int.cast_lt]; simpa using h1)
      fun z hz hz' => h2 z (by simpa using hz') (by simpa using hz)
    simp only [Units.val_neg, Units.val_one]
    omega

/-- A family of arrows whose ends are exchanged on the three sides of a triangle gives a third
move. -/
theorem isThird_of_family (h : D.IsCodeOf (fun x => (n x : ℝ)) ε)
    (h₂ : D'.IsCodeOf (fun x => (n₂ x : ℝ)) ε) {a b c : κ} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) {o : ℤˣ} (hT : Next n (a, false) (b, false) (o * ε a * ε c))
    (hM : Next n (a, true) (c, false) (o * ε a * ε b)) (hB : Next n (b, true) (c, true) o)
    (hex : Exchange n n₂ (a, false) (b, false) (a, true) (c, false) (b, true) (c, true)) :
    IsThird (ε a) (ε b) (ε c) D D' := by
  classical
  obtain ⟨f, hf, hD⟩ := h
  have hp : ∀ k, D.partner (f.symm (k, true)) = f.symm (k, false) := fun k => by
    rw [eq_comm, Equiv.symm_apply_eq, (hD _).2.1]
    simp
  have hs : ∀ k, D.sign (f.symm (k, true)) = ε k := fun k => by
    rw [← (hD _).2.2]
    simp
  have hh : ∀ k, D.isHead (f.symm (k, true)) = true := fun k => by
    rw [← (hD _).1]
    simp
  refine ⟨f.symm (a, true), f.symm (b, true), f.symm (c, true), o, by simp [hab], by simp [hac],
    by simp [hbc], hh a, hh b, hh c, ⟨hs a, hs b, hs c⟩, ?_, ?_, hB.sub_eq hf, ?_⟩
  · rw [hp, hp]
    exact hT.sub_eq hf
  · rw [hp]
    exact hM.sub_eq hf
  · rw [hp, hp, hp]
    generalize hπ : Equiv.swap (f.symm (a, false)) (f.symm (b, false)) *
      Equiv.swap (f.symm (a, true)) (f.symm (c, false)) *
      Equiv.swap (f.symm (b, true)) (f.symm (c, true)) = π
    have key : ∀ i, n₂ (f (π i)) = n (f i) := fun i => by
      obtain ⟨⟨e1, e2, e3⟩, ⟨e4, e5, e6⟩, e7⟩ := hex
      rw [← hπ]
      simp only [Equiv.Perm.mul_apply]
      rw [f.injective.map_swap, f.injective.map_swap, f.injective.map_swap]
      simp only [Equiv.apply_symm_apply]
      generalize f i = z
      simp only [Equiv.swap_apply_def]
      split_ifs <;> first
        | exact e7 z ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
        | simp_all only [not_false_eq_true, ne_eq, not_true_eq_false, Prod.mk.injEq, and_true,
            and_false, Bool.true_eq_false, Bool.false_eq_true]
    have hmono : StrictMono fun i => (n₂ (f (π i)) : ℝ) := by
      simp only [key]
      exact hf
    have hpart : ∀ i, f (π (π.symm (D.partner (π i)))) = ((f (π i)).1, !(f (π i)).2) := fun i => by
      rw [Equiv.apply_symm_apply, (hD _).2.1]
    exact h₂.unique ⟨π.trans f, hmono, fun i => ⟨(hD _).1, hpart i, (hD _).2.2⟩⟩

/-- Three disjoint transpositions exchange the places of three pairs of ends. -/
theorem exchange_swap [DecidableEq κ] (n : κ × Bool → ℤ) {p q p' q' p'' q'' : κ × Bool}
    (h : [p, q, p', q', p'', q''].Nodup) :
    Exchange n (n ∘ (Equiv.swap p q * Equiv.swap p' q' * Equiv.swap p'' q''))
      p q p' q' p'' q'' := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at h
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, ⟨h6, h7, h8, h9⟩, ⟨h10, h11, h12⟩, ⟨h13, h14⟩, h15⟩ := h
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, fun z e1 e2 e3 e4 e5 e6 => ?_⟩ <;>
    simp only [Function.comp_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_def] <;>
    split_ifs <;> simp_all

/-- The arrows of a third move, placed on the line at the numbers of their ends. -/
theorem IsThird.exists_family {s t r : ℤˣ} (h : IsThird s t r D D') :
    ∃ (κ : Type) (_ : Finite κ) (n n₂ : κ × Bool → ℤ) (ε : κ → ℤˣ) (a b c : κ) (o : ℤˣ),
      D.IsCodeOf (fun x => (n x : ℝ)) ε ∧ D'.IsCodeOf (fun x => (n₂ x : ℝ)) ε ∧
      Function.Injective n ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ (ε a = s ∧ ε b = t ∧ ε c = r) ∧
      n (b, false) - n (a, false) = ((o * s * r : ℤˣ) : ℤ) ∧
      n (c, false) - n (a, true) = ((o * s * t : ℤˣ) : ℤ) ∧
      n (c, true) - n (b, true) = (o : ℤ) ∧
      Exchange n n₂ (a, false) (b, false) (a, true) (c, false) (b, true) (c, true) := by
  classical
  obtain ⟨a, b, c, o, hab, hac, hbc, ha, hb, hc, ⟨rfl, rfl, rfl⟩, h1, h2, h3, rfl⟩ := h
  have hhead : ∀ i, D.isHead (D.headOf i) = true := fun i => by
    unfold headOf
    split_ifs with hi
    · exact hi
    · rw [D.isHead_partner]
      simpa using hi
  let f : Fin (2 * D.arrows) ≃ {i // D.isHead i = true} × Bool :=
    { toFun := fun i => (⟨D.headOf i, hhead i⟩, D.isHead i)
      invFun := fun x => if x.2 then x.1 else D.partner x.1
      left_inv := fun i => by
        by_cases hi : D.isHead i = true <;> simp [headOf, hi, D.partner_partner]
      right_inv := fun x => by
        obtain ⟨⟨i, hi⟩, _ | _⟩ := x <;> simp [headOf, hi, D.isHead_partner, D.partner_partner] }
  have hD : ∀ i, (f i).2 = D.isHead i ∧ f (D.partner i) = ((f i).1, !(f i).2) ∧
      D.sign (f i).1 = D.sign i := fun i => by
    refine ⟨rfl, Prod.ext (Subtype.ext (D.headOf_partner i)) (D.isHead_partner i), ?_⟩
    change D.sign (D.headOf i) = _
    unfold headOf
    split_ifs
    · rfl
    · exact D.sign_partner i
  let A : {i // D.isHead i = true} := ⟨a, ha⟩
  let B : {i // D.isHead i = true} := ⟨b, hb⟩
  let C : {i // D.isHead i = true} := ⟨c, hc⟩
  have hAB : A ≠ B := fun h => hab (congrArg Subtype.val h)
  have hAC : A ≠ C := fun h => hac (congrArg Subtype.val h)
  have hBC : B ≠ C := fun h => hbc (congrArg Subtype.val h)
  refine ⟨{i // D.isHead i = true}, inferInstance, fun x => ((f.symm x : ℕ) : ℤ), _,
    fun k => D.sign k, A, B, C, o, ⟨f, fun i j hij => ?_, hD⟩, ?_,
    fun x y hxy => f.symm.injective (Fin.ext (Int.natCast_inj.1 hxy)), hAB, hAC, hBC,
    ⟨rfl, rfl, rfl⟩, h1, h2, h3, (exchange_swap _
      (by simp [hAB, hAB.symm, hAC.symm, hBC, hBC.symm])).reverse⟩
  · have h4 : (i : ℕ) < j := hij
    simpa using h4
  · generalize hπ : Equiv.swap (D.partner a) (D.partner b) * Equiv.swap a (D.partner c) *
      Equiv.swap b c = π
    have key : ∀ i, f.symm ((Equiv.swap (B, true) (C, true) * Equiv.swap (A, true) (C, false) *
        Equiv.swap (A, false) (B, false)) (f (π i))) = i := fun i => by
      have hf : ∀ k : {i // D.isHead i = true}, f k = (k, true) ∧ f (D.partner k) = (k, false) :=
        fun k => ⟨(f.symm_apply_eq.1 (rfl : f.symm (k, true) = k)).symm,
          (f.symm_apply_eq.1 (rfl : f.symm (k, false) = D.partner k)).symm⟩
      rw [Equiv.symm_apply_eq, ← hπ]
      simp only [Equiv.Perm.mul_apply]
      rw [f.injective.map_swap, f.injective.map_swap, f.injective.map_swap, (hf A).1, (hf A).2,
        (hf B).1, (hf B).2, (hf C).1, (hf C).2]
      simp
    have hmono : StrictMono fun i => (((f.symm ((Equiv.swap (B, true) (C, true) *
        Equiv.swap (A, true) (C, false) * Equiv.swap (A, false) (B, false)) (f (π i))) : ℕ) : ℤ) :
          ℝ) := by
      simp only [key]
      intro i j hij
      have h4 : (i : ℕ) < j := hij
      simpa using h4
    have hpart : ∀ i, f (π (π.symm (D.partner (π i)))) = ((f (π i)).1, !(f (π i)).2) := fun i => by
      rw [Equiv.apply_symm_apply, (hD _).2.1]
    exact ⟨π.trans f, hmono, fun i => ⟨(hD _).1, hpart i, (hD _).2.2⟩⟩

/-- The positions `n` with two more arrows: their tails come next after the end `u` in the
direction `e`, their heads next after the end `v` in the direction `e'`. -/
def detour (n : κ × Bool → ℤ) (u v : κ × Bool) (e e' : ℤˣ) : (κ ⊕ Bool) × Bool → ℤ
  | (.inl i, b) => 5 * n (i, b)
  | (.inr false, false) => 5 * n u + e
  | (.inr true, false) => 5 * n u + 2 * e
  | (.inr false, true) => 5 * n v + e'
  | (.inr true, true) => 5 * n v + 2 * e'

/-- The signs of the arrows of a detour: `-s` for the first new arrow and `s` for the second. -/
def detourSign (ε : κ → ℤˣ) (s : ℤˣ) : κ ⊕ Bool → ℤˣ :=
  Sum.elim ε fun i => if i then s else -s

/-- The two new arrows of a detour are a second move. -/
theorem isOmega2_detour [Finite κ] {E : BasedGaussDiagram} {u v : κ × Bool} {e e' s : ℤˣ}
    (hD : D.IsCodeOf (fun x => (n x : ℝ)) ε)
    (hE : E.IsCodeOf (fun x => (detour n u v e e' x : ℝ)) (detourSign ε s)) : IsOmega2 D E := by
  refine isOmega2_of_family hE (k₁ := .inr false) (k₂ := .inr true) Sum.inl_injective (by simp)
    (fun x => by cases x <;> simp) (by simp [detourSign, Int.units_mul_self]) (fun b z h1 h2 => ?_)
    (hD.of_lt_iff fun x y hxy => ?_)
  · rw [← Int.cast_min, Int.cast_lt] at h1
    rw [← Int.cast_max, Int.cast_lt] at h2
    rcases Int.units_eq_one_or e with rfl | rfl <;> rcases Int.units_eq_one_or e' with rfl | rfl <;>
      cases b <;> simp only [detour, Units.val_one, Units.val_neg] at h1 h2 <;> omega
  · rw [Int.cast_lt] at hxy ⊢
    change 5 * n x < 5 * n y
    omega

/-- After the exchange of three pairs of ends, the first new arrow of a detour forms a second move
with the arrow that it replaced: without these two, the second new arrow has taken its place. -/
theorem isOmega2_detour_exchange [Finite κ] [DecidableEq κ] {E' : BasedGaussDiagram} {k : κ}
    {u v x y : κ × Bool} {e e' : ℤˣ} {N₂ : (κ ⊕ Bool) × Bool → ℤ} (hn : Function.Injective n)
    (hu : n u - n (k, false) = e) (hv : n v - n (k, true) = e')
    (hne : [u, v, x, y, (k, false), (k, true)].Nodup)
    (h₂ : Exchange n n₂ (k, false) u (k, true) v x y)
    (hN : Exchange (detour n u v e e') N₂ (.inr false, false) (.inl u.1, u.2) (.inr false, true)
      (.inl v.1, v.2) (.inl x.1, x.2) (.inl y.1, y.2))
    (hD : D'.IsCodeOf (fun x => (n₂ x : ℝ)) ε)
    (hE : E'.IsCodeOf (fun x => (N₂ x : ℝ)) (detourSign ε (ε k))) : IsOmega2 D' E' := by
  have hplace : ∀ p : κ × Bool,
      let g := N₂ (if p.1 = k then .inr true else .inl p.1, p.2)
      (g = 5 * n₂ p ∧ n₂ p ≠ n u ∧ n₂ p ≠ n u - e ∧ n₂ p ≠ n v ∧ n₂ p ≠ n v - e') ∨
        (g = 5 * n u + 2 * e ∧ n₂ p = n u) ∨ (g = 5 * n v + 2 * e' ∧ n₂ p = n v) ∨
        (g = 5 * n u + e ∧ n₂ p = n u - e) ∨ (g = 5 * n v + e' ∧ n₂ p = n v - e') := by
    obtain ⟨⟨a1, a2, a3⟩, ⟨a4, a5, a6⟩, a7⟩ := h₂
    obtain ⟨⟨b1, b2, b3⟩, ⟨b4, b5, b6⟩, b7⟩ := hN
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hne
    obtain ⟨⟨c1, c2, c3, c4, c5⟩, ⟨c6, c7, c8, c9⟩, ⟨c10, c11, c12⟩, ⟨c13, c14⟩, c15⟩ := hne
    rintro ⟨i, b⟩
    dsimp only
    by_cases hik : i = k
    · subst hik
      rw [if_pos rfl]
      cases b
      · exact Or.inr (Or.inl ⟨b7 _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), a1⟩)
      · exact Or.inr (Or.inr (Or.inl
          ⟨b7 _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), a2⟩))
    rw [if_neg hik]
    by_cases hpu : (i, b) = u
    · subst hpu
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨b4, by omega⟩)))
    by_cases hpv : (i, b) = v
    · subst hpv
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨b5, by omega⟩)))
    obtain ⟨q, h1, h2, h3, h4, h5, h6⟩ : ∃ q, N₂ (.inl i, b) = 5 * n q ∧ n₂ (i, b) = n q ∧
        q ≠ u ∧ q ≠ v ∧ q ≠ (k, false) ∧ q ≠ (k, true) := by
      by_cases hpx : (i, b) = x
      · subst hpx
        exact ⟨y, b3, a3, Ne.symm c3, Ne.symm c7, c13, c14⟩
      by_cases hpy : (i, b) = y
      · subst hpy
        exact ⟨x, b6, a6, Ne.symm c2, Ne.symm c6, c11, c12⟩
      have hinl : ∀ z : κ × Bool, (i, b) ≠ z → ((Sum.inl i : κ ⊕ Bool), b) ≠ (.inl z.1, z.2) :=
        fun z hz h => hz (Prod.ext (Sum.inl_injective (Prod.mk.inj h).1) (Prod.mk.inj h).2)
      exact ⟨(i, b), b7 _ (by simp) (hinl _ hpu) (by simp) (hinl _ hpv) (hinl _ hpx) (hinl _ hpy),
        a7 _ (by simp [hik]) hpu (by simp [hik]) hpv hpx hpy, hpu, hpv, by simp [hik],
        by simp [hik]⟩
    have h7 := hn.ne h3
    have h8 := hn.ne h4
    have h9 := hn.ne h5
    have h10 := hn.ne h6
    exact Or.inl ⟨by omega, by omega, by omega, by omega, by omega⟩
  have h3 : n u ≠ n v := fun h => by
    have := hn h
    simp_all
  have h4 : n u ≠ n (k, true) := fun h => by
    have := hn h
    simp_all
  have h5 : n v ≠ n (k, false) := fun h => by
    have := hn h
    simp_all
  have h6 : n (k, true) ≠ n (k, false) := fun h => by
    have := hn h
    simp_all
  refine isOmega2_of_family hE (k₁ := .inl k) (k₂ := .inr false)
    (ι := fun i => if i = k then .inr true else .inl i) (fun i j hij => ?_) (by simp)
    (fun z => ?_) (by simp [detourSign, Int.units_mul_self]) (fun b z h1 h2 => ?_) ?_
  · dsimp only at hij
    split_ifs at hij with h1 h2 h2
    · rw [h1, h2]
    · exact Sum.inl_injective hij
  · constructor
    · rintro ⟨i, rfl⟩
      split_ifs with h
      · simp
      · simpa using h
    · rintro ⟨h1, h2⟩
      rcases z with i | i
      · exact ⟨i, if_neg (by simpa using h1)⟩
      · exact ⟨k, by simpa using h2⟩
  · rw [← Int.cast_min, Int.cast_lt] at h1
    rw [← Int.cast_max, Int.cast_lt] at h2
    obtain ⟨⟨b1, b2, b3⟩, ⟨b4, b5, b6⟩, b7⟩ := hN
    obtain ⟨z', hz'⟩ : ∃ z', N₂ z = detour n u v e e' z' := by
      by_contra hno
      push Not at hno
      refine hno z (b7 z ?_ ?_ ?_ ?_ ?_ ?_) <;> rintro rfl
      exacts [hno _ b1, hno _ b4, hno _ b2, hno _ b5, hno _ b3, hno _ b6]
    have hinl : ∀ w, w ≠ (k, b) → ((Sum.inl k : κ ⊕ Bool), b) ≠ (.inl w.1, w.2) := fun w hw h =>
      hw (Prod.ext (Sum.inl_injective (Prod.mk.inj h).1).symm (Prod.mk.inj h).2.symm)
    have hw : u ≠ (k, b) ∧ v ≠ (k, b) ∧ x ≠ (k, b) ∧ y ≠ (k, b) := by
      cases b <;> simp_all
    have hk : N₂ (.inl k, b) = 5 * n (k, b) :=
      b7 _ (by simp) (hinl u hw.1) (by simp) (hinl v hw.2.1) (hinl x hw.2.2.1) (hinl y hw.2.2.2)
    rw [hk, hz'] at h1 h2
    have b1' : N₂ (.inr false, false) = 5 * n u := b1
    have b2' : N₂ (.inr false, true) = 5 * n v := b2
    rcases Int.units_eq_one_or e with rfl | rfl <;> rcases Int.units_eq_one_or e' with rfl | rfl <;>
      simp only [Units.val_one, Units.val_neg] at hu hv <;> rcases b with _ | _ <;>
      simp only [b1', b2'] at h1 h2 <;> rcases z' with ⟨i | _ | _, _ | _⟩ <;>
      simp only [detour, Units.val_one, Units.val_neg] at h1 h2 <;> omega
  · have hsign : (fun i => detourSign ε (ε k) (if i = k then .inr true else .inl i)) = ε := by
      funext i
      split_ifs with h
      · simp [detourSign, h]
      · simp [detourSign]
    rw [hsign]
    refine hD.of_lt_iff fun p q hpq => ?_
    rw [Int.cast_lt] at hpq ⊢
    have h1 := hplace p
    have h2 := hplace q
    dsimp only at h1 h2 ⊢
    rcases Int.units_eq_one_or e with rfl | rfl <;> rcases Int.units_eq_one_or e' with rfl | rfl <;>
      simp only [Units.val_one, Units.val_neg] at * <;> omega

/-- Read against the direction, the order of two ends that follow each other is reversed. -/
theorem Next.reverse {p q : κ × Bool} {e : ℤˣ} (h : Next n p q e) : Next n q p (-e) := by
  obtain ⟨h1, h2⟩ := h
  rcases Int.units_eq_one_or e with rfl | rfl <;>
    simp only [Next, Units.val_one, Units.val_neg, neg_neg] at h1 h2 ⊢ <;>
    exact ⟨by omega, fun z h3 h4 => h2 z (by omega) (by omega)⟩

/-- The positions of a detour are different. -/
theorem detour_injective (hn : Function.Injective n) {u v : κ × Bool} (huv : u ≠ v) (e e' : ℤˣ) :
    Function.Injective (detour n u v e e') := by
  have h1 := hn.ne huv
  rcases Int.units_eq_one_or e with rfl | rfl <;> rcases Int.units_eq_one_or e' with rfl | rfl <;>
    rintro ⟨i | _ | _, _ | _⟩ ⟨j | _ | _, _ | _⟩ h <;>
    simp only [detour, Units.val_one, Units.val_neg] at h <;> first
      | rfl
      | (exfalso; omega)
      | (have h2 := hn (mul_left_cancel₀ (by norm_num) h); simp_all)

/-- Each end of the first new arrow of a detour comes next after the end given for it. -/
theorem next_detour (hn : Function.Injective n) {u v : κ × Bool} (huv : u ≠ v) (e e' : ℤˣ) :
    Next (detour n u v e e') (.inl u.1, u.2) (.inr false, false) e ∧
      Next (detour n u v e e') (.inl v.1, v.2) (.inr false, true) e' := by
  have h1 := hn.ne huv
  have h2 : ∀ w : κ × Bool, detour n u v e e' (.inl w.1, w.2) = 5 * n w := fun w => rfl
  unfold Next
  rw [h2, h2]
  rcases Int.units_eq_one_or e with rfl | rfl <;> rcases Int.units_eq_one_or e' with rfl | rfl <;>
    simp only [detour, Units.val_one, Units.val_neg] <;>
    refine ⟨⟨by omega, ?_⟩, ⟨by omega, ?_⟩⟩ <;> rintro ⟨i | _ | _, _ | _⟩ <;> dsimp only <;> omega

/-- Other ends that follow each other still do so after a detour. -/
theorem next_detour_inl (hn : Function.Injective n) {u v x y : κ × Bool} (e e' : ℤˣ) {e'' : ℤˣ}
    (hne : [u, v, x, y].Nodup) (h : n y - n x = e'') :
    Next (detour n u v e e') (.inl x.1, x.2) (.inl y.1, y.2) e'' := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hne
  have h1 := hn.ne hne.1.2.1
  have h2 := hn.ne hne.1.2.2
  have h3 := hn.ne hne.2.1.1
  have h4 := hn.ne hne.2.1.2
  have h5 : ∀ w : κ × Bool, detour n u v e e' (.inl w.1, w.2) = 5 * n w := fun w => rfl
  unfold Next
  rw [h5, h5]
  rcases Int.units_eq_one_or e with rfl | rfl <;> rcases Int.units_eq_one_or e' with rfl | rfl <;>
    rcases Int.units_eq_one_or e'' with rfl | rfl <;>
    simp only [Units.val_one, Units.val_neg] at h ⊢ <;>
    refine ⟨by omega, ?_⟩ <;> rintro ⟨i | _ | _, _ | _⟩ <;>
    simp only [detour, Units.val_one, Units.val_neg] <;> omega

/-- The two diagrams of an exchange of three pairs of ends, with the same two arrows added by a
second move. -/
theorem exists_detour [Finite κ] {k : κ} {u v x y : κ × Bool} {e e' : ℤˣ}
    (hn : Function.Injective n) (hu : n u - n (k, false) = e) (hv : n v - n (k, true) = e')
    (hne : [u, v, x, y, (k, false), (k, true)].Nodup)
    (h₂ : Exchange n n₂ (k, false) u (k, true) v x y) (hD : D.IsCodeOf (fun x => (n x : ℝ)) ε)
    (hD' : D'.IsCodeOf (fun x => (n₂ x : ℝ)) ε) :
    ∃ E E' N₂, IsOmega2 D E ∧ IsOmega2 D' E' ∧
      E.IsCodeOf (fun x => (detour n u v e e' x : ℝ)) (detourSign ε (ε k)) ∧
      E'.IsCodeOf (fun x => (N₂ x : ℝ)) (detourSign ε (ε k)) ∧
      Exchange (detour n u v e e') N₂ (.inr false, false) (.inl u.1, u.2) (.inr false, true)
        (.inl v.1, v.2) (.inl x.1, x.2) (.inl y.1, y.2) := by
  classical
  have huv : u ≠ v := by
    rintro rfl
    simp at hne
  have hinj := detour_injective hn huv e e'
  have hinl : ∀ {z w : κ × Bool}, z ≠ w → ((Sum.inl z.1 : κ ⊕ Bool), z.2) ≠ (.inl w.1, w.2) :=
    fun hz h => hz (Prod.ext (Sum.inl_injective (Prod.mk.inj h).1) (Prod.mk.inj h).2)
  obtain ⟨τ, hτ⟩ : ∃ τ : Equiv.Perm ((κ ⊕ Bool) × Bool), Exchange (detour n u v e e')
      (detour n u v e e' ∘ τ) (.inr false, false) (.inl u.1, u.2) (.inr false, true)
      (.inl v.1, v.2) (.inl x.1, x.2) (.inl y.1, y.2) := by
    refine ⟨_, exchange_swap _ ?_⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hne ⊢
    exact ⟨by simp, ⟨by simp, hinl huv, hinl hne.1.2.1, hinl hne.1.2.2.1⟩, by simp,
      ⟨hinl hne.2.1.1, hinl hne.2.1.2.1⟩, hinl hne.2.2.1.1⟩
  obtain ⟨E, hE⟩ := exists_isCodeOf (w := fun z => (detour n u v e e' z : ℝ))
    (fun z w h => hinj (Int.cast_injective h)) (detourSign ε (ε k))
  obtain ⟨E', hE'⟩ := exists_isCodeOf (w := fun z => ((detour n u v e e' ∘ τ) z : ℝ))
    (fun z w h => τ.injective (hinj (Int.cast_injective h))) (detourSign ε (ε k))
  exact ⟨E, E', _, isOmega2_detour hD hE, isOmega2_detour_exchange hn hu hv hne h₂ hτ hD' hE', hE,
    hE', hτ⟩

variable {s t r : ℤˣ}

/-- Up to second moves, the sign of the arrow from the top to the middle strand can be changed. -/
theorem IsThird.neg_left (h : IsThird s t r D D') :
    ∃ E E', IsOmega2 D E ∧ IsOmega2 D' E' ∧ IsThird (-s) t r E E' := by
  obtain ⟨κ, _, n, n₂, ε, a, b, c, o, hD, hD', hn, hab, hac, hbc, ⟨rfl, rfl, rfl⟩, hT, hM, hB,
    hex⟩ := h.exists_family
  obtain ⟨E, E', N₂, h1, h2, hE, hE', hN⟩ := exists_detour hn hT hM
    (by simp [hab.symm, hac.symm, hbc, hbc.symm]) hex hD hD'
  have hnext := next_detour hn (u := (b, false)) (v := (c, false)) (by simp [hbc]) (o * ε a * ε c)
    (o * ε a * ε b)
  exact ⟨E, E', h1, h2, isThird_of_family (a := .inr false) (b := .inl b) (c := .inl c) (o := o)
    hE hE' (by simp) (by simp) (by simp [hbc]) (by simpa [detourSign] using hnext.1.reverse)
    (by simpa [detourSign] using hnext.2.reverse) (next_detour_inl hn _ _ (by simp [hbc]) hB) hN⟩

/-- Up to second moves, the sign of the arrow from the top to the bottom strand can be changed. -/
theorem IsThird.neg_middle (h : IsThird s t r D D') :
    ∃ E E', IsOmega2 D E ∧ IsOmega2 D' E' ∧ IsThird s (-t) r E E' := by
  obtain ⟨κ, _, n, n₂, ε, a, b, c, o, hD, hD', hn, hab, hac, hbc, ⟨rfl, rfl, rfl⟩, hT, hM, hB,
    hex⟩ := h.exists_family
  obtain ⟨E, E', N₂, h1, h2, hE, hE', hN⟩ := exists_detour (k := b) (u := (a, false))
    (v := (c, true)) (x := (a, true)) (y := (c, false)) (e := -(o * ε a * ε c)) (e' := o) hn
    (by rw [Units.val_neg, ← hT, neg_sub]) hB (by simp [hab, hac, hac.symm, hbc.symm])
    ⟨⟨hex.right.1, hex.left.2.2, hex.left.2.1⟩, ⟨hex.left.1, hex.right.2.2, hex.right.2.1⟩,
      fun z h1 h2 h3 h4 h5 h6 => hex.other z h2 h1 h5 h6 h3 h4⟩ hD hD'
  have hnext := next_detour hn (u := (a, false)) (v := (c, true)) (by simp) (-(o * ε a * ε c)) o
  have hstay := next_detour_inl hn (u := (a, false)) (v := (c, true)) (-(o * ε a * ε c)) o
    (by simp [hac, hac.symm]) hM
  exact ⟨E, E', h1, h2, isThird_of_family (a := .inl a) (b := .inr false) (c := .inl c) (o := -o)
    hE hE' (by simp) (by simp [hac]) (by simp) (by simpa [detourSign] using hnext.1)
    (by simpa [detourSign] using hstay) hnext.2.reverse
    ⟨⟨hN.right.1, hN.left.2.2, hN.left.2.1⟩, ⟨hN.left.1, hN.right.2.2, hN.right.2.1⟩,
      fun z h1 h2 h3 h4 h5 h6 => hN.other z h2 h1 h5 h6 h3 h4⟩⟩

/-- Up to second moves, the sign of the arrow from the middle to the bottom strand can be
changed. -/
theorem IsThird.neg_right (h : IsThird s t r D D') :
    ∃ E E', IsOmega2 D E ∧ IsOmega2 D' E' ∧ IsThird s t (-r) E E' := by
  obtain ⟨κ, _, n, n₂, ε, a, b, c, o, hD, hD', hn, hab, hac, hbc, ⟨rfl, rfl, rfl⟩, hT, hM, hB,
    hex⟩ := h.exists_family
  obtain ⟨E, E', N₂, h1, h2, hE, hE', hN⟩ := exists_detour (k := c) (u := (a, true))
    (v := (b, true)) (x := (a, false)) (y := (b, false)) (e := -(o * ε a * ε b)) (e' := -o) hn
    (by rw [Units.val_neg, ← hM, neg_sub]) (by rw [Units.val_neg, ← hB, neg_sub])
    (by simp [hab, hac, hbc])
    ⟨⟨hex.right.2.1, hex.right.2.2, hex.left.1⟩, ⟨hex.left.2.1, hex.left.2.2, hex.right.1⟩,
      fun z h1 h2 h3 h4 h5 h6 => hex.other z h5 h6 h2 h1 h4 h3⟩ hD hD'
  have hnext := next_detour hn (u := (a, true)) (v := (b, true)) (by simp [hab]) (-(o * ε a * ε b))
    (-o)
  have hstay := next_detour_inl hn (u := (a, true)) (v := (b, true)) (-(o * ε a * ε b)) (-o)
    (by simp [hab]) hT
  exact ⟨E, E', h1, h2, isThird_of_family (a := .inl a) (b := .inl b) (c := .inr false) (o := -o)
    hE hE' (by simp [hab]) (by simp) (by simp)
    (by simpa [detourSign] using hstay) (by simpa [detourSign] using hnext.1) hnext.2
    ⟨⟨hN.left.2.2, hN.right.1, hN.right.2.1⟩, ⟨hN.right.2.2, hN.left.1, hN.left.2.1⟩,
      fun z h1 h2 h3 h4 h5 h6 => hN.other z h4 h3 h6 h5 h1 h2⟩⟩

/-- **All versions of the third move follow from one.**  Based Gauss diagrams are related by the
moves exactly if they are related by first moves, second moves and the third moves with any one
fixed choice of the three signs. -/
theorem eqvGen_isReidemeisterMove_iff (s t r : ℤˣ) :
    Relation.EqvGen IsReidemeisterMove D D' ↔
      Relation.EqvGen (fun D D' => IsOmega1 D D' ∨ IsOmega2 D D' ∨ IsThird s t r D D') D D' := by
  constructor
  · generalize hR : (fun D D' => IsOmega1 D D' ∨ IsOmega2 D D' ∨ IsThird s t r D D') = R
    -- a third move between two diagrams with two more arrows each
    have hdetour : ∀ {D D' : BasedGaussDiagram} {p : BasedGaussDiagram → BasedGaussDiagram → Prop},
        (∃ E E', IsOmega2 D E ∧ IsOmega2 D' E' ∧ p E E') →
          (∀ E E', p E E' → Relation.EqvGen R E E') → Relation.EqvGen R D D' := by
      rintro D D' p ⟨E, E', h, h', hp⟩ hE
      subst hR
      exact .trans _ _ _ (.rel _ _ (.inr (.inl h))) (.trans _ _ _ (hE E E' hp)
        (.symm _ _ (.rel _ _ (.inr (.inl h')))))
    have hneg : ∀ {P : ℤˣ → Prop} {x : ℤˣ}, P x → (∀ y, P (-y) → P y) → ∀ y, P y := by
      intro P x hx hP y
      rcases eq_or_ne y x with rfl | h
      · exact hx
      · exact hP y (by rwa [Int.units_ne_iff_eq_neg.1 h, neg_neg])
    have h1 : ∀ D D', IsThird s t r D D' → Relation.EqvGen R D D' := fun D D' h => by
      subst hR
      exact .rel _ _ (.inr (.inr h))
    have h2 := hneg (P := fun r => ∀ D D', IsThird s t r D D' → Relation.EqvGen R D D') h1
      fun _ hr D D' h => hdetour h.neg_right hr
    have h3 := hneg (P := fun t => ∀ r D D', IsThird s t r D D' → Relation.EqvGen R D D') h2
      fun _ ht _ D D' h => hdetour h.neg_middle (ht _)
    have h4 := hneg (P := fun s => ∀ t r D D', IsThird s t r D D' → Relation.EqvGen R D D') h3
      fun _ hs _ _ D D' h => hdetour h.neg_left (hs _ _)
    refine fun h => (Relation.EqvGen.is_equivalence R).eqvGen_iff.1
      (Relation.EqvGen.mono (fun D D' h => ?_) D D' h)
    rcases h with h | h | h
    · exact hR ▸ .rel _ _ (.inl h)
    · exact hR ▸ .rel _ _ (.inr (.inl h))
    · obtain ⟨s', t', r', h⟩ := isOmega3_iff.1 h
      exact h4 s' t' r' D D' h
  · refine Relation.EqvGen.mono (fun D D' h => ?_) D D'
    rcases h with h | h | h
    exacts [.inl h, .inr (.inl h), .inr (.inr (isOmega3_iff.2 ⟨s, t, r, h⟩))]

end Checks.ThirdMoves
