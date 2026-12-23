/-
A strand passes the pieces of a diagram.
-/
import Canon.Kirby.KerlerLyubashenko.Proofs.Words
import Canon.Lyubashenko.Proofs.Contraction.MovesStrand

/-!
# A strand passes a piece

The word of a strand that passes over or under the strands to its right acts as the slices of the
passing strand, so a piece may be carried across it by naturality of the braiding.  A minimum that
closes an arc is carried with its legs and with the element put in.

## Main definitions

* `Kirby.KL.passOps`: a strand passes its right neighbours.

## Main results

* `Kirby.KL.sim_crossingPair`: a crossing and its opposite cancel.
* `Kirby.KL.sim_pass_cross`, `Kirby.KL.sim_pass_cap`, `Kirby.KL.sim_pass_cup`,
  `Kirby.KL.sim_pass_ring`: a piece is carried across a passing strand.
-/

open CategoryTheory MonoidalCategory Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat
open Lyubashenko.Contraction

noncomputable section

namespace Kirby.KL

universe v u

/-- A strand at `i` passes the `m` strands to its right, over them when the flag holds. -/
def passOps (o : Bool) (i m : ℕ) : List Op := (List.range m).map fun k => Op.cross (i + k) o

theorem passOps_succ (o : Bool) (i m : ℕ) :
    passOps o i (m + 1) = Op.cross i o :: passOps o (i + 1) m := by
  simp [passOps, List.range_succ_eq_map, List.map_map, Function.comp_def, Nat.add_assoc,
    Nat.add_comm 1]

/-- The place above a passing strand of an end below it. -/
def passUp (i m x : ℕ) : ℕ :=
  if x = i then i + m else if i < x ∧ x ≤ i + m then x - 1 else x

/-- The place below a passing strand of an end above it. -/
def passDown (i m x : ℕ) : ℕ :=
  if x = i + m then i else if i ≤ x ∧ x < i + m then x + 1 else x

theorem swap_passDown (i m x : ℕ) :
    Equiv.swap i (i + 1) (passDown (i + 1) m x) = passDown i (m + 1) x := by
  simp only [passDown, Equiv.swap_apply_def]
  split_ifs <;> omega

theorem passUp_swap (i m x : ℕ) :
    passUp (i + 1) m (Equiv.swap i (i + 1) x) = passUp i (m + 1) x := by
  simp only [passUp, Equiv.swap_apply_def]
  split_ifs <;> omega

theorem exists_block {κ : Type*} {L : List κ} {i m : ℕ} (h : i + m < L.length) :
    ∃ l c u r, L = l ++ c :: (u ++ r) ∧ l.length = i ∧ u.length = m := by
  obtain ⟨l, r, e, e'⟩ := exists_split (L := L) (p := i) (a := L[i]'(by omega)) (by simp)
  refine ⟨l, _, r.take m, r.drop m, by rw [List.take_append_drop]; exact e, e', ?_⟩
  have := congrArg List.length e
  simp at this ⊢
  omega

theorem exists_two {κ : Type*} {u : List κ} (h : u.length = 2) : ∃ a b, u = [a, b] := by
  match u, h with
  | [a, b], _ => exact ⟨a, b, rfl⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F} {h : 𝟭 C ⟶ 𝟭 C}

theorem pre_pre (x : Sl C) (S : List (TangleEnd C) → Sl C) (K : Val C)
    (L : List (TangleEnd C)) :
    pre x (fun M => pre (S M) K M) L = pullW [x, S x.tgt] K L :=
  pre_congr x rfl

/-- The pairing below a passing strand. -/
theorem mate_passOps (o : Bool) : ∀ (m i : ℕ) (s : St C) (x : ℕ),
    (run j α h (passOps o i m) s).m x = passDown i m (s.m (passUp i m x))
  | 0, i, s, x => by
    show s.m x = _
    have e₁ : passUp i 0 x = x := by unfold passUp; split_ifs <;> omega
    rw [e₁]
    unfold passDown; split_ifs <;> omega
  | m + 1, i, s, x => by
    rw [passOps_succ]
    show crossM i (run j α h (passOps o (i + 1) m) s).m x = _
    rw [crossM, mate_passOps o m (i + 1) s, passUp_swap, swap_passDown]

/-- A passing strand pulls the family back along its slices. -/
theorem val_passOps (o : Bool) (s : St C) : ∀ (u l r : List (TangleEnd C)) (c : TangleEnd C),
    (run j α h (passOps o l.length u.length) s).val (l ++ c :: (u ++ r)) =
      pullW ((passRight c o u).map (Slice.whisker · l r)) s.val (l ++ c :: (u ++ r))
  | [], _, _, _ => rfl
  | a :: u, l, r, c => by
    rw [List.length_cons, passOps_succ]
    show pre (crossS _ _ o) (run j α h (passOps o (l.length + 1) u.length) s).val _ = _
    have hc := crossS_append l (u ++ r) c a o
    rw [List.cons_append, hc]
    have hw : (passRight c o (a :: u)).map (Slice.whisker · l r) =
        (⟨l, .crossing c a o, u ++ r⟩ : Sl C) ::
          (passRight c o u).map (Slice.whisker · (l ++ [a]) r) := by
      simp [passRight, Slice.whisker, List.map_map, Function.comp_def]
    rw [hw, pullW_cons]
    refine pre_congr _ ?_
    rw [show (⟨l, .crossing c a o, u ++ r⟩ : Sl C).tgt = (l ++ [a]) ++ c :: (u ++ r) by
        simp [Slice.tgt, Generator.tgt],
      show l.length + 1 = (l ++ [a]).length by simp]
    exact val_passOps o s u (l ++ [a]) r c

/-- A slice acts as the coupon of its value. -/
theorem pre_gen (g : Generator C (Box C)) (l r : List (TangleEnd C)) (K : Val C) :
    pre (⟨l, g, r⟩ : Sl C) K =
      pre ⟨l, .coupon (show Box C g.src g.tgt from g.eval id boxMap), r⟩ K := by
  funext L
  rfl

/-- A slice is carried across a passing strand. -/
theorem pullW_pass (g : Generator C (Box C)) (o : Bool) (l r : List (TangleEnd C))
    (c : TangleEnd C) (K : Val C) :
    pullW ((⟨l ++ [c], g, r⟩ : Sl C) :: (passRight c o g.tgt).map (Slice.whisker · l r)) K
        (l ++ c :: (g.src ++ r)) =
      pullW ((passRight c o g.src).map (Slice.whisker · l r) ++ [⟨l, g, c :: r⟩]) K
        (l ++ c :: (g.src ++ r)) := by
  let box : Box C g.src g.tgt := g.eval id boxMap
  have e := pullW_eq_of_evalEq (evalEq_slide id boxMap box c o) l r
    (L := l ++ c :: (g.src ++ r)) (t := l ++ (g.tgt ++ [c]) ++ r) (t' := l ++ (g.tgt ++ [c]) ++ r)
    (by
      have := ((passDiagram (Coupon := Box C) c o g.tgt).isPath.whisker l r)
      refine ⟨by simp [Slice.src, Slice.whisker, Generator.src], ?_⟩
      simpa [Slice.tgt, Slice.whisker, Generator.tgt] using this)
    (by
      have h₁ := ((passDiagram (Coupon := Box C) c o g.src).isPath.whisker l r)
      rw [List.map_append]
      refine IsPath.append (t := l ++ (g.src ++ [c]) ++ r) (by simpa using h₁) ?_
      exact ⟨by simp [Slice.src, Slice.whisker, Generator.src],
        by simp [IsPath, Slice.tgt, Slice.whisker, Generator.tgt]⟩) K
  simp only [List.map_cons, List.map_append, List.map_nil, Slice.whisker, List.append_nil,
    List.nil_append, List.singleton_append] at e
  rw [pullW_cons, pullW_append] at e ⊢
  simp only [pullW_cons, pullW_nil] at e ⊢
  rw [pre_gen g (l ++ [c]) r, pre_gen g l (c :: r)]
  exact e

/-- A crossing and the opposite crossing cancel. -/
theorem sim_crossingPair {n i : ℕ} (o : Bool) (hi : i + 1 < n) :
    Sim j α h n [.cross i o, .cross i (!o)] [] := by
  refine ⟨⟨hi, hi, trivial⟩, trivial, rfl, fun s _ hn => ?_⟩
  subst hn
  refine ⟨rfl, fun x _ => by simp [run, step, crossM], fun L hL => ?_⟩
  have hl := hL.1
  obtain ⟨l, c, u, r, rfl, rfl, hu⟩ := exists_block (L := L) (i := i) (m := 1)
    (lt_of_lt_of_le hi hl)
  obtain ⟨b, rfl⟩ : ∃ b, u = [b] := List.length_eq_one_iff.1 hu
  show pre (crossS _ _ o) (fun M => pre (crossS M l.length (!o)) s.val M) _ = _
  rw [List.singleton_append, pre_pre, crossS_append,
    show (⟨l, .crossing c b o, r⟩ : Sl C).tgt = l ++ b :: c :: r from rfl, crossS_append]
  have e := pullW_eq_of_evalEq (evalEq_crossingPair id boxMap c b o) l r
    (L := l ++ c :: b :: r) (t := l ++ c :: b :: r) (t' := l ++ c :: b :: r)
    (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt])
    (by simp [IsPath]) s.val
  simpa [Slice.whisker, run] using e

/-- A crossing is carried across a passing strand. -/
theorem sim_pass_cross {n i : ℕ} (o o' : Bool) (hi : i + 2 < n) :
    Sim j α h n (.cross (i + 1) o' :: passOps o i 2) (passOps o i 2 ++ [.cross i o']) := by
  have h₁ : OkW (passOps o i 2) n ∧ widthW (passOps o i 2) n = n := passOps_ok o i n 2 hi
  refine ⟨⟨?_, h₁.1⟩, (okW_append _ _ _).2 ⟨h₁.1, ⟨show i + 1 < n by omega, trivial⟩⟩, ?_,
    fun s _ hn => ?_⟩
  · rw [h₁.2]
    exact show i + 1 + 1 < n by omega
  · rw [widthW_append]
    exact h₁.2.trans h₁.2.symm
  subst hn
  refine ⟨?_, fun x hx => ?_, fun L hL => ?_⟩
  · simp [n_run, widthW, widthW_append, Op.width]
  · rw [append_run, mate_passOps]
    show crossM (i + 1) (run j α h (passOps o i 2) s).m x = _
    simp only [run, step, crossM, mate_passOps]
    have e₁ : ∀ y, passUp i 2 (Equiv.swap (i + 1) (i + 1 + 1) y) =
        Equiv.swap i (i + 1) (passUp i 2 y) := fun y => by
      simp only [passUp, Equiv.swap_apply_def]; split_ifs <;> omega
    have e₂ : ∀ y, Equiv.swap (i + 1) (i + 1 + 1) (passDown i 2 y) =
        passDown i 2 (Equiv.swap i (i + 1) y) := fun y => by
      simp only [passDown, Equiv.swap_apply_def]; split_ifs <;> omega
    rw [e₁, e₂]
  have hl := hL.1
  rw [n_run] at hl
  simp only [widthW] at hl
  rw [h₁.2] at hl
  obtain ⟨l, c, u, r, rfl, rfl, hu⟩ := exists_block (L := L) (i := i) (m := 2)
    (lt_of_lt_of_le hi hl)
  obtain ⟨a, b, rfl⟩ := exists_two hu
  rw [append_run]
  refine Eq.trans ?_ (val_passOps o _ [a, b] l r c).symm
  have hs : crossS (l ++ c :: ([a, b] ++ r)) (l.length + 1) o' =
      ⟨l ++ [c], .crossing a b o', r⟩ := by
    simpa using crossS_append (l ++ [c]) r a b o'
  show pre (crossS _ _ o') (run j α h (passOps o l.length [b, a].length) s).val _ = _
  rw [hs]
  have hB : pre (⟨l ++ [c], .crossing a b o', r⟩ : Sl C)
      (run j α h (passOps o l.length [b, a].length) s).val (l ++ c :: ([a, b] ++ r)) =
        pre ⟨l ++ [c], .crossing a b o', r⟩
          (pullW ((passRight c o [b, a]).map (Slice.whisker · l r)) s.val)
          (l ++ c :: ([a, b] ++ r)) := by
    refine pre_congr _ ?_
    refine eq_of_line_eq (L' := l ++ c :: ([b, a] ++ r))
      (by simp [Slice.tgt, Generator.tgt]) ?_
    exact val_passOps o s [b, a] l r c
  refine hB.trans ((pullW_pass (.crossing a b o') o l r c s.val).trans ?_)
  rw [pullW_append]
  have p := (passDiagram (Coupon := Box C) c o [a, b]).isPath.whisker l r
  refine pullW_congr (t := l ++ a :: b :: c :: r) 
    (by simpa [passDiagram, Generator.src] using p) ?_
  show pre _ _ _ = pre _ s.val _
  rw [crossS_append]
  rfl

/-- A maximum is carried across a passing strand. -/
theorem sim_pass_cap {n i : ℕ} (o : Bool) (hi : i < n) :
    Sim j α h n [.cap (i + 1)] (passOps o i 2 ++ [.cap i]) := by
  have h₁ : OkW (passOps o i 2) (n + 2) ∧ widthW (passOps o i 2) (n + 2) = n + 2 :=
    passOps_ok o i (n + 2) 2 (by omega)
  refine ⟨⟨show i + 1 ≤ n by omega, trivial⟩,
    (okW_append _ _ _).2 ⟨h₁.1, ⟨show i ≤ n by omega, trivial⟩⟩, ?_, fun s _ hn => ?_⟩
  · rw [widthW_append]
    exact h₁.2.symm
  subst hn
  refine ⟨?_, fun x hx => ?_, fun L hL => ?_⟩
  · rw [n_run, n_run, widthW_append]
    exact h₁.2.symm
  · rw [append_run, mate_passOps]
    show capM (i + 1) s.m x = passDown i 2 (capM i s.m (passUp i 2 x))
    by_cases h₀ : x = i + 1
    · subst h₀
      have e : passUp i 2 (i + 1) = i := by simp [passUp]
      simp [capM, e, passDown]
    by_cases h₁' : x = i + 1 + 1
    · subst h₁'
      have e : passUp i 2 (i + 1 + 1) = i + 1 := by unfold passUp; split_ifs <;> omega
      simp [capM, e, passDown]
    have e : passUp i 2 x ≠ i ∧ passUp i 2 x ≠ i + 1 ∧
        del2 i (passUp i 2 x) = del2 (i + 1) x := by
      simp only [passUp, del2]; split_ifs <;> omega
    simp only [capM, h₀, h₁', if_false, e.1, e.2.1, e.2.2]
    generalize s.m (del2 (i + 1) x) = y
    simp only [passDown, ins2]; split_ifs <;> omega
  have hl : s.n + 2 ≤ L.length := hL.1
  have hd : L[i + 1 + 1]? = L[i + 1]?.map TangleEnd.flip :=
    Fit.capEnds (n := s.n) (m := s.m) (show i + 1 ≤ s.n by omega) hL
  obtain ⟨l, c, u, r, rfl, rfl, hu⟩ := exists_block (L := L) (i := i) (m := 2) (by omega)
  obtain ⟨a, b, rfl⟩ := exists_two hu
  obtain rfl : b = a.flip := by
    simpa [List.getElem?_append_right, Nat.add_assoc] using hd
  rw [append_run]
  refine Eq.trans ?_ (val_passOps o _ [a, a.flip] l r c).symm
  have hs : capS (l ++ c :: ([a, a.flip] ++ r)) (l.length + 1) = ⟨l ++ [c], .cap a, r⟩ := by
    simpa using capS_append (l ++ [c]) r a a.flip
  show pre (capS _ _) s.val _ = _
  rw [hs]
  refine (pullW_pass (.cap a) o l r c s.val).trans ?_
  rw [pullW_append]
  have p := (passDiagram (Coupon := Box C) c o [a, a.flip]).isPath.whisker l r
  refine pullW_congr (t := l ++ a :: a.flip :: c :: r)
    (by simpa [passDiagram, Generator.src] using p) ?_
  show pre _ _ _ = pre _ s.val _
  rw [capS_append]
  rfl

/-- A dotted unknot is carried across a passing strand. -/
theorem sim_pass_ring {n i k : ℕ} (o : Bool) (hi : i + k < n) :
    Sim j α h n (.ring (i + 1) k :: passOps o i k) (passOps o i k ++ [.ring i k]) := by
  have h₁ : OkW (passOps o i k) n ∧ widthW (passOps o i k) n = n := passOps_ok o i n k hi
  refine ⟨⟨?_, h₁.1⟩, (okW_append _ _ _).2 ⟨h₁.1, ⟨show i + k ≤ n by omega, trivial⟩⟩, ?_,
    fun s _ hn => ?_⟩
  · rw [h₁.2]
    exact show i + 1 + k ≤ n by omega
  · rw [widthW_append]
    exact h₁.2.trans h₁.2.symm
  subst hn
  refine ⟨?_, fun x hx => ?_, fun L hL => ?_⟩
  · simp [n_run, widthW, widthW_append, Op.width]
  · rw [append_run, mate_passOps]
    show (run j α h (passOps o i k) s).m x = _
    rw [mate_passOps]
    rfl
  have hl := hL.1
  rw [n_run] at hl
  simp only [widthW] at hl
  rw [h₁.2] at hl
  obtain ⟨l, c, u, r, rfl, rfl, rfl⟩ := exists_block (L := L) (i := i) (m := k)
    (lt_of_lt_of_le hi hl)
  rw [append_run]
  refine Eq.trans ?_ (val_passOps o _ u l r c).symm
  have hs : ringS h (l ++ c :: (u ++ r)) (l.length + 1) u.length =
      (⟨l ++ [c], .coupon (show Box C u u from h.app _), r⟩ : Sl C) := by
    simpa [natS, Slice.whisker] using ringS_append h (l ++ [c]) u r
  show pre (ringS h _ _ _) (run j α h (passOps o l.length u.length) s).val _ = _
  rw [hs]
  refine (pre_congr _ (show _ = pullW ((passRight c o u).map (Slice.whisker · l r)) s.val _ from
    eq_of_line_eq (L' := l ++ c :: (u ++ r)) (by simp [Slice.tgt, Generator.tgt])
      (val_passOps o s u l r c))).trans ?_
  refine (pullW_pass (.coupon (show Box C u u from h.app _)) o l r c s.val).trans ?_
  rw [pullW_append]
  have p := (passDiagram (Coupon := Box C) c o u).isPath.whisker l r
  refine pullW_congr (t := l ++ (u ++ c :: r)) (by simpa [passDiagram, Generator.src] using p) ?_
  show pre _ _ _ = pre _ s.val _
  rw [ringS_append]
  simp [natS, Slice.whisker]

theorem del2_passDown {i y : ℕ} (h₀ : y ≠ i) (h₁ : y ≠ i + 1) :
    del2 (i + 1) (passDown i 2 y) = del2 i y := by
  simp only [passDown, del2]; split_ifs <;> omega

theorem passDown_two_eq_iff (i y : ℕ) :
    (passDown i 2 y = i + 1 ↔ y = i) ∧ (passDown i 2 y = i + 1 + 1 ↔ y = i + 1) := by
  simp only [passDown]; split_ifs <;> omega

/-- A minimum is carried across a passing strand. -/
theorem sim_pass_cup (hj : IsRightDualCoend F j) {n i : ℕ} (o : Bool) (hi : i + 2 < n) :
    Sim j α h n (.cup (i + 1) :: passOps o i 2) [.cup i] := by
  have h₁ : OkW (passOps o i 2) n ∧ widthW (passOps o i 2) n = n := passOps_ok o i n 2 hi
  refine ⟨⟨?_, h₁.1⟩, ⟨show i + 1 < n by omega, trivial⟩, ?_, fun s hs hn => ?_⟩
  · rw [h₁.2]
    exact show i + 1 + 1 < n by omega
  · show widthW (passOps o i 2) n - 2 = n - 2
    rw [h₁.2]
  subst hn
  have hi₁ : i + 1 < s.n := by omega
  set s' := run j α h (passOps o i 2) s with hs'
  have hup : ∀ x, passUp i 2 (ins2 (i + 1) x) = ins2 i x := fun x => by
    simp only [passUp, ins2]; split_ifs <;> omega
  have e₁ : s'.m (i + 1) = passDown i 2 (s.m i) := by
    rw [hs', mate_passOps, show passUp i 2 (i + 1) = i by simp [passUp]]
  have e₂ : s'.m (i + 1 + 1) = passDown i 2 (s.m (i + 1)) := by
    rw [hs', mate_passOps,
      show passUp i 2 (i + 1 + 1) = i + 1 by unfold passUp; split_ifs <;> omega]
  have hmate : ∀ x < s.n - 2, cupM (i + 1) s'.m x = cupM i s.m x := by
    intro x hx
    have hx' := ins2_lt hi₁ hx
    have e₀ : s'.m (ins2 (i + 1) x) = passDown i 2 (s.m (ins2 i x)) := by
      rw [hs', mate_passOps, hup]
    unfold cupM
    rw [e₀, e₁, e₂]
    have hinv := hs.pairing.inv _ hx'
    have hn₀ := ins2_ne' i x
    by_cases ha : s.m (ins2 i x) = i
    · rw [if_pos ((passDown_two_eq_iff i _).1.2 ha), if_pos ha]
      refine del2_passDown (fun e => ?_) (hs.pairing.ne _ hi₁)
      have := hs.pairing.inv _ hi₁
      rw [ha] at hinv
      rw [e] at this
      omega
    by_cases hb : s.m (ins2 i x) = i + 1
    · rw [if_neg (fun e => ha ((passDown_two_eq_iff i _).1.1 e)),
        if_pos ((passDown_two_eq_iff i _).2.2 hb), if_neg ha, if_pos hb]
      refine del2_passDown (hs.pairing.ne _ (by omega)) (fun e => ?_)
      have := hs.pairing.inv i (by omega)
      rw [hb] at hinv
      rw [e] at this
      omega
    rw [if_neg (fun e => ha ((passDown_two_eq_iff i _).1.1 e)),
      if_neg (fun e => hb ((passDown_two_eq_iff i _).2.1 e)), if_neg ha, if_neg hb]
    exact del2_passDown ha hb
  have hw : s'.n = s.n := (n_run j α h _ s).trans h₁.2
  refine ⟨congrArg (· - 2) hw, fun x hx => hmate x (by
    change x < s'.n - 2 at hx; rwa [hw] at hx), fun L hL => ?_⟩
  have hL' : Fit (s.n - 2) (cupM i s.m) L := by
    obtain ⟨hl, hL⟩ := hL
    change s'.n - 2 ≤ L.length at hl
    refine ⟨hw ▸ hl, fun x hx => ?_⟩
    have := hL x (show x < s'.n - 2 by rw [hw]; exact hx)
    change L[cupM (i + 1) s'.m x]? = _ at this
    rwa [hmate x hx] at this
  have hl : s.n - 2 ≤ L.length := hL'.1
  obtain ⟨l, r, hr, rfl⟩ := exists_split (L := L) (p := i)
    (List.getElem?_eq_getElem (show i < L.length by omega))
  generalize L[l.length]'(by omega) = c at hr
  subst hr
  show (if s'.m (l.length + 1) = l.length + 1 + 1 then closeV j α (l.length + 1) true s'.val
      else fun M => pre (cupS M (l.length + 1) (joinEnd (l.length + 1) s'.m M)) s'.val M)
      (l ++ c :: r) =
    (if s.m l.length = l.length + 1 then closeV j α l.length true s.val
      else fun M => pre (cupS M l.length (joinEnd l.length s.m M)) s.val M) (l ++ c :: r)
  have hval : ∀ a b : TangleEnd C, s'.val (l ++ c :: a :: b :: r) =
      pullW [⟨l, .crossing c a o, b :: r⟩, ⟨l ++ [a], .crossing c b o, r⟩] s.val
        (l ++ c :: a :: b :: r) := fun a b => by
    have := val_passOps (j := j) (α := α) (h := h) o s [a, b] l r c
    simpa [passRight, Slice.whisker, hs'] using this
  by_cases hc : s.m l.length = l.length + 1
  · -- the minimum closes an arc
    rw [if_pos hc, if_pos (by rw [e₁]; exact (passDown_two_eq_iff _ _).2.2 hc)]
    obtain ⟨H, hH⟩ := Good.exists_isLift hj hs (N := l ++ c :: r) hi₁ hc hl
      (fun y hy _ _ d => (Fit.insert2_close hs.pairing hi₁ hc hL' d).2 y hy)
    rw [(take_drop_length l (c :: r)).1, (take_drop_length l (c :: r)).2] at hH
    have hlift : IsLift j (l ++ [c]) r true s'.val
        (pullW [⟨l, .crossing c (F, true) o, r⟩] H) := by
      intro X
      have hp : l ++ [c] ++ (pairLine true X X ++ r) = l ++ c :: (X, true) :: (X, false) :: r := by
        simp
      refine eq_of_line_eq hp ?_
      rw [hval, pullW_run]
      have e := pullW_eq_of_evalEq (evalEq_slide id boxMap (legBox j true X) c o) l r
        (L := l ++ c :: (pairLine true X X ++ r)) (t := l ++ (F, true) :: c :: r)
        (t' := l ++ (F, true) :: c :: r)
        (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt,
          passRight])
        (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt,
          passRight]) H
      have e' : pullW [legS j (l ++ [c]) r true X, ⟨l, .crossing c (F, true) o, r⟩] H
          (l ++ c :: (pairLine true X X ++ r)) =
          pullW ([⟨l, .crossing c (X, true) o, (X, false) :: r⟩,
            ⟨l ++ [(X, true)], .crossing c (X, false) o, r⟩] ++ [legS j l (c :: r) true X]) H
          (l ++ c :: (pairLine true X X ++ r)) := by
        simpa [Slice.whisker, passRight, legS, pairLine_self] using e
      rw [show l ++ c :: (pairLine true X X ++ r) = l ++ c :: (X, true) :: (X, false) :: r by
        simp] at e'
      refine Eq.trans (by simp only [List.cons_append, List.nil_append]) (e'.trans ?_)
      rw [pullW_append]
      refine pullW_congr (t := l ++ (X, true) :: (X, false) :: c :: r) ?_ ?_
      · simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
      · exact eq_of_line_eq (by simp) (hH X)
    have hL₁ : closeV j α (l.length + 1) true s'.val (l ++ c :: r) =
        pullW [pointS (l ++ [c]) r α] (pullW [⟨l, .crossing c (F, true) o, r⟩] H)
          (l ++ c :: r) := by
      rw [show l ++ c :: r = (l ++ [c]) ++ r by simp,
        show l.length + 1 = (l ++ [c]).length by simp]
      exact closeV_eq hj hlift
    rw [hL₁, closeV_eq hj hH, pullW_run]
    have e := pullW_eq_of_evalEq (evalEq_slide id boxMap
      (show Box C [] [(F, true)] from α ≫ (ρ_ F).inv) c o) l r
      (L := l ++ c :: r) (t := l ++ (F, true) :: c :: r) (t' := l ++ (F, true) :: c :: r)
      (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt,
        passRight])
      (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt,
        passRight]) H
    simpa [Slice.whisker, passRight, pointS] using e
  · -- the minimum continues an arc
    have hne : s.m l.length ≠ l.length := hs.pairing.ne _ (by omega)
    rw [if_neg hc, if_neg (by rw [e₁]; exact fun e => hc ((passDown_two_eq_iff _ _).2.1 e))]
    have hje : joinEnd (l.length + 1) s'.m (l ++ c :: r) =
        joinEnd l.length s.m (l ++ c :: r) := by
      rw [joinEnd, joinEnd, e₁, del2_passDown hne hc]
    simp only [hje]
    generalize joinEnd l.length s.m (l ++ c :: r) = b
    have hs₁ : cupS (l ++ c :: r) (l.length + 1) b = ⟨l ++ [c], .cup b, r⟩ := by
      simpa using cupS_append (l ++ [c]) r b
    rw [hs₁, cupS_append]
    refine (pre_congr _ (show _ = pullW ((passRight c o [b, b.flip]).map
        (Slice.whisker · l r)) s.val _ from ?_)).trans
        ((pullW_pass (.cup b) o l r c s.val).trans ?_)
    · refine eq_of_line_eq (L' := l ++ c :: b :: b.flip :: r)
        (by simp [Slice.tgt, Generator.tgt]) ?_
      rw [hval]
      simp [passRight, Slice.whisker]
    · rfl

end Kirby.KL
