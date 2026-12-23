/-
Zigzags, curls and dotted unknots in the semantics of words of pieces.
-/
import Canon.Kirby.KerlerLyubashenko.Proofs.Words
import Canon.Lyubashenko.Proofs.Contraction.InterchangeStrand
import Canon.Lyubashenko.Proofs.Contraction.Moves

/-!
# Straightening, curls and the moves of dotted unknots

The words of the two sides of a straightened zigzag, of a curl changing sides, of a crossing, a
maximum or a minimum pushed through a disk, and of a disk sliding around nested maxima act alike.
A dotted unknot is the coupon of a natural endomorphism of the identity, so it passes whatever
runs between its strands; sliding around maxima needs that the two sides of any pairing see it
alike.

## Main results

* `Kirby.KL.sim_zigzagLeft`, `Kirby.KL.sim_zigzagRight`, `Kirby.KL.sim_kinkSide`
* `Kirby.KL.sim_ringCrossing`, `Kirby.KL.sim_ringTurn`
* `Kirby.KL.sim_ringPushCap`, `Kirby.KL.sim_ringPushCup`
-/

open CategoryTheory MonoidalCategory Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat
open Lyubashenko.Contraction

noncomputable section

namespace Kirby.KL

universe v u

/-- A minimum and a maximum to its right straighten the arc through them. -/
theorem cupM_capM_succ {n i x : ℕ} {m : ℕ → ℕ} (hm : Pairing n m) (hi : i < n) (hx : x < n) :
    cupM i (capM (i + 1) m) x = m x := by
  have e₀ : capM (i + 1) m i = ins2 (i + 1) (m i) := by
    simp [capM, del2, show i ≠ i + 1 + 1 by omega]
  have e₁ : capM (i + 1) m (i + 1) = i + 1 + 1 := by simp [capM]
  have h0 := hm.inv i hi
  have h0' := hm.ne i hi
  have hx' := hm.inv x hx
  have hx'' := hm.ne x hx
  rw [cupM, e₀, e₁]
  rcases lt_trichotomy x i with hlt | rfl | hgt
  · have e : capM (i + 1) m (ins2 i x) = ins2 (i + 1) (m x) := by
      simp only [capM, ins2, del2, hlt, if_true]
      split_ifs <;> omega
    rw [e]
    generalize m x = a at *
    generalize m i = b at *
    unfold ins2 del2; split_ifs <;> omega
  · have e : capM (x + 1) m (ins2 x x) = x + 1 := by
      simp [capM, ins2]
    rw [e]
    generalize m x = b at *
    unfold ins2 del2; split_ifs <;> omega
  · have e : capM (i + 1) m (ins2 i x) = ins2 (i + 1) (m x) := by
      have h₁ : ¬ x < i := by omega
      have h₂ : x + 2 ≠ i + 1 := by omega
      have h₄ : ¬ x + 2 < i + 1 := by omega
      simp [capM, ins2, del2, h₁, h₂, h₄, show x ≠ i by omega]
    rw [e]
    generalize m x = a at *
    generalize m i = b at *
    unfold ins2 del2; split_ifs <;> omega

/-- A minimum and a maximum to its left straighten the arc through them. -/
theorem cupM_succ_capM {n i x : ℕ} {m : ℕ → ℕ} (hm : Pairing n m) (hi : i < n) (hx : x < n) :
    cupM (i + 1) (capM i m) x = m x := by
  have e₀ : capM i m (i + 1) = i := by simp [capM]
  have e₁ : capM i m (i + 1 + 1) = ins2 i (m i) := by
    simp [capM, del2, show i + 1 + 1 ≠ i by omega, show ¬ i + 1 + 1 < i by omega]
  have h0 := hm.inv i hi
  have h0' := hm.ne i hi
  have hx' := hm.inv x hx
  have hx'' := hm.ne x hx
  rw [cupM, e₀, e₁]
  rcases eq_or_ne x i with rfl | hne
  · have e : capM x m (ins2 (x + 1) x) = x + 1 := by simp [capM, ins2]
    rw [e]
    generalize m x = b at *
    unfold ins2 del2; split_ifs <;> omega
  · have e : capM i m (ins2 (i + 1) x) = ins2 i (m x) := by
      have : ins2 (i + 1) x ≠ i ∧ ins2 (i + 1) x ≠ i + 1 ∧ del2 i (ins2 (i + 1) x) = x := by
        unfold ins2 del2; split_ifs <;> omega
      simp [capM, this.1, this.2.1, this.2.2]
    rw [e]
    generalize m x = a at *
    generalize m i = b at *
    unfold ins2 del2; split_ifs <;> omega

/-- The inner pairing of a curl to the right of its strand. -/
theorem crossM_capM_right {n i : ℕ} {m : ℕ → ℕ} (hm : Pairing n m) (hi : i < n) :
    crossM i (capM (i + 1) m) (i + 1) = ins2 (i + 1) (m i) := by
  have e : capM (i + 1) m i = ins2 (i + 1) (m i) := by
    simp [capM, del2, show i ≠ i + 1 + 1 by omega]
  rw [crossM, Equiv.swap_apply_right, e, Equiv.swap_apply_of_ne_of_ne _ (ins2_ne' _ _).1]
  have := hm.ne i hi
  unfold ins2; split_ifs <;> omega

/-- The inner pairing of a curl to the left of its strand. -/
theorem crossM_capM_left (i : ℕ) (m : ℕ → ℕ) :
    crossM (i + 1) (capM i m) i = i + 1 + 1 := by
  have h : Equiv.swap (i + 1) (i + 1 + 1) i = i :=
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  rw [crossM, h]
  simp [capM]

/-- A curl to the right of its strand keeps the pairing. -/
theorem cupM_crossM_capM_right {n i x : ℕ} {m : ℕ → ℕ} (hm : Pairing n m) (hi : i < n)
    (hx : x < n) : cupM (i + 1) (crossM i (capM (i + 1) m)) x = m x := by
  have e₁ : crossM i (capM (i + 1) m) (i + 1 + 1) = i := by
    simp [crossM, capM, Equiv.swap_apply_def, show i + 1 + 1 ≠ i by omega]
  have h0 := hm.inv i hi
  have h0' := hm.ne i hi
  have hx' := hm.inv x hx
  have hx'' := hm.ne x hx
  rw [cupM, crossM_capM_right hm hi, e₁]
  rcases eq_or_ne x i with rfl | hne
  · have e : crossM x (capM (x + 1) m) (ins2 (x + 1) x) = x + 1 + 1 := by
      simp [crossM, capM, ins2, Equiv.swap_apply_def, show x + 1 + 1 ≠ x by omega]
    rw [e]
    generalize m x = b at *
    unfold ins2 del2; split_ifs <;> omega
  · have e : crossM i (capM (i + 1) m) (ins2 (i + 1) x) =
        Equiv.swap i (i + 1) (ins2 (i + 1) (m x)) := by
      have h : Equiv.swap i (i + 1) (ins2 (i + 1) x) = ins2 (i + 1) x := by
        simp only [Equiv.swap_apply_def, ins2]; split_ifs <;> omega
      rw [crossM, h]
      simp [capM, ins2_ne', del2_ins2']
    rw [e]
    generalize m x = a at *
    generalize m i = b at *
    simp only [Equiv.swap_apply_def, ins2, del2]
    split_ifs <;> omega

/-- A curl to the left of its strand keeps the pairing. -/
theorem cupM_crossM_capM_left {n i x : ℕ} {m : ℕ → ℕ} (hm : Pairing n m) (hi : i < n)
    (hx : x < n) : cupM i (crossM (i + 1) (capM i m)) x = m x := by
  have e₁ : crossM (i + 1) (capM i m) (i + 1) =
      Equiv.swap (i + 1) (i + 1 + 1) (ins2 i (m i)) := by
    simp [crossM, capM, del2, show i + 1 + 1 ≠ i by omega, show ¬ i + 1 + 1 < i by omega]
  have h0 := hm.inv i hi
  have h0' := hm.ne i hi
  have hx' := hm.inv x hx
  have hx'' := hm.ne x hx
  rw [cupM, crossM_capM_left, e₁]
  rcases eq_or_ne x i with rfl | hne
  · have e : crossM (x + 1) (capM x m) (ins2 x x) = x := by
      simp [crossM, capM, ins2, Equiv.swap_apply_def, show x ≠ x + 1 + 1 by omega]
    rw [e]
    generalize m x = b at *
    simp only [Equiv.swap_apply_def, ins2, del2]
    split_ifs <;> omega
  · have e : crossM (i + 1) (capM i m) (ins2 i x) =
        Equiv.swap (i + 1) (i + 1 + 1) (ins2 i (m x)) := by
      have h : Equiv.swap (i + 1) (i + 1 + 1) (ins2 i x) = ins2 i x := by
        simp only [Equiv.swap_apply_def, ins2]; split_ifs <;> omega
      rw [crossM, h]
      simp [capM, ins2_ne', del2_ins2']
    rw [e]
    generalize m x = a at *
    generalize m i = b at *
    simp only [Equiv.swap_apply_def, ins2, del2]
    split_ifs <;> omega

section Slices

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

theorem crossS_at (l r : List (TangleEnd C)) (a b : TangleEnd C) (o : Bool) :
    crossS (l ++ a :: b :: r) l.length o = ⟨l, .crossing a b o, r⟩ := by
  simp [crossS, endAt, List.getD_eq_getElem?_getD]

theorem capS_at (l r : List (TangleEnd C)) (a b : TangleEnd C) :
    capS (l ++ a :: b :: r) l.length = ⟨l, .cap a, r⟩ := by
  simp [capS, endAt, List.getD_eq_getElem?_getD]

theorem cupS_at (l r : List (TangleEnd C)) (a : TangleEnd C) :
    cupS (l ++ r) l.length a = ⟨l, .cup a, r⟩ := by
  simp [cupS]

omit [RightRigidCategory C] in
/-- The colours on the two sides of an arc through a place of a line. -/
theorem Fit.joinColours {n i : ℕ} {m : ℕ → ℕ} {l r : List (TangleEnd C)} {c : TangleEnd C}
    (hL : Fit n m (l ++ c :: r)) (hl : l.length = i) (hi : i < n) :
    endAt (l ++ c :: r) i = c ∧ endAt (l ++ c :: r) (m i) = c.flip := by
  subst hl
  have h := hL.2 l.length hi
  rw [List.getElem?_append_right le_rfl, Nat.sub_self] at h
  exact ⟨endAt_of_getElem? (by simp), endAt_of_getElem? (by simpa using h)⟩

end Slices

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F} {h : 𝟭 C ⟶ 𝟭 C}

/-- Two diagrams whose words act alike on good states have similar words. -/
theorem sim_ops {a b : ℕ} {f g : KirbyDiagram a b} {o r : ℕ}
    (he : ∀ s : St C, Good s → s.n = o + b + r →
      Eqv (run j α h (ops f o) s) (run j α h (ops g o) s)) :
    Sim j α h (o + b + r) (ops f o) (ops g o) :=
  ⟨(ops_ok f o r).1, (ops_ok g o r).1, (ops_ok f o r).2.trans (ops_ok g o r).2.symm, he⟩

/-- The family below a minimum that continues an arc. -/
theorem val_cup_of_ne {i : ℕ} {s : St C} (hi : s.m i ≠ i + 1) :
    (step j α h (.cup i) s).val = fun L => pre (cupS L i (joinEnd i s.m L)) s.val L := by
  simp [step, hi]

/-- The family below a minimum that closes an arc. -/
theorem val_cup_of_eq {i : ℕ} {s : St C} (hi : s.m i = i + 1) :
    (step j α h (.cup i) s).val = closeV j α i true s.val := by
  simp [step, hi]

/-- A maximum to the right of a minimum straightens. -/
theorem sim_zigzagLeft (o r : ℕ) :
    Sim j α h (o + 1 + r)
      (ops ((KirbyDiagram.cup.tensor (KirbyDiagram.id 1)).comp
        ((KirbyDiagram.id 1).tensor KirbyDiagram.cap)) o)
      (ops (KirbyDiagram.id 1) o) := by
  refine sim_ops fun s hs hn => ?_
  have hi : o < s.n := by omega
  show Eqv (step j α h (.cup o) (step j α h (.cap (o + 1)) s)) s
  refine ⟨by show s.n + 2 - 2 = s.n; omega,
    fun x hx => cupM_capM_succ hs.pairing hi (by change x < s.n + 2 - 2 at hx; omega),
    fun L hL => ?_⟩
  have hLs : Fit s.n s.m L := by
    refine ⟨by simpa [step] using hL.1, fun x hx => ?_⟩
    rw [← cupM_capM_succ hs.pairing hi hx]
    exact hL.2 x (by simp [step]; omega)
  have e₀ : (step j α h (.cap (o + 1)) s).m o = ins2 (o + 1) (s.m o) := by
    simp [step, capM, del2, show o ≠ o + 1 + 1 by omega]
  obtain ⟨l, r', e, hl⟩ := exists_split (L := L) (p := o)
    (a := L[o]'(by have := hLs.1; omega)) (by simp)
  generalize L[o]'(by have := hLs.1; omega) = c at e
  subst e
  obtain ⟨-, hc⟩ := hLs.joinColours hl hi
  rw [val_cup_of_ne (by rw [e₀]; exact (ins2_ne' _ _).1)]
  have hje : joinEnd o (step j α h (.cap (o + 1)) s).m (l ++ c :: r') = c := by
    rw [joinEnd, e₀, show del2 o (ins2 (o + 1) (s.m o)) = s.m o by
      have := hs.pairing.ne o hi
      unfold ins2 del2; split_ifs <;> omega, hc, TangleEnd.flip_flip]
  beta_reduce
  rw [hje]
  subst hl
  rw [cupS_at]
  refine (pre_congr _ (K' := pre ⟨l ++ [c], .cap c.flip, r'⟩ s.val) ?_).trans ?_
  · have ht : (⟨l, .cup c, c :: r'⟩ : Sl C).tgt = (l ++ [c]) ++ c.flip :: c :: r' := by
      simp [Slice.tgt, Generator.tgt]
    rw [ht]
    show pre (capS _ (l.length + 1)) s.val _ = _
    rw [show l.length + 1 = (l ++ [c]).length by simp, capS_at]
  · have e := pullW_eq_of_evalEq (evalEq_zigzagRight id boxMap c) l r'
      (L := l ++ c :: r') (t := l ++ c :: r') (t' := l ++ c :: r')
      (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt])
      (by simp [IsPath]) s.val
    simpa [Slice.whisker] using e

/-- A maximum to the left of a minimum straightens. -/
theorem sim_zigzagRight (o r : ℕ) :
    Sim j α h (o + 1 + r)
      (ops (((KirbyDiagram.id 1).tensor KirbyDiagram.cup).comp
        (KirbyDiagram.cap.tensor (KirbyDiagram.id 1))) o)
      (ops (KirbyDiagram.id 1) o) := by
  refine sim_ops fun s hs hn => ?_
  have hi : o < s.n := by omega
  show Eqv (step j α h (.cup (o + 1)) (step j α h (.cap o) s)) s
  refine ⟨by show s.n + 2 - 2 = s.n; omega,
    fun x hx => cupM_succ_capM hs.pairing hi (by change x < s.n + 2 - 2 at hx; omega),
    fun L hL => ?_⟩
  have hlen : s.n ≤ L.length := by simpa [step] using hL.1
  have e₀ : (step j α h (.cap o) s).m (o + 1) = o := by simp [step, capM]
  obtain ⟨l, r', e, hl⟩ := exists_split (L := L) (p := o) (a := L[o]'(by omega)) (by simp)
  generalize L[o]'(by omega) = c at e
  subst e
  rw [val_cup_of_ne (by rw [e₀]; omega)]
  have hje : joinEnd (o + 1) (step j α h (.cap o) s).m (l ++ c :: r') = c.flip := by
    rw [joinEnd, e₀, show del2 (o + 1) o = o by simp [del2],
      endAt_of_getElem? (a := c) (by simp [← hl])]
  beta_reduce
  rw [hje]
  subst hl
  rw [show l ++ c :: r' = (l ++ [c]) ++ r' by simp, show l.length + 1 = (l ++ [c]).length by simp,
    cupS_at]
  refine (pre_congr _ (K' := pre ⟨l, .cap c, c :: r'⟩ s.val) ?_).trans ?_
  · have ht : (⟨l ++ [c], .cup c.flip, r'⟩ : Sl C).tgt = l ++ c :: c.flip :: c :: r' := by
      simp [Slice.tgt, Generator.tgt]
    rw [ht]
    show pre (capS _ l.length) s.val _ = _
    rw [capS_at]
  · have e := pullW_eq_of_evalEq (evalEq_zigzagLeft id boxMap c) l r'
      (L := l ++ c :: r') (t := l ++ c :: r') (t' := l ++ c :: r')
      (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt])
      (by simp [IsPath]) s.val
    exact eq_of_line_eq (L' := l ++ c :: r') (by simp) (by simpa [Slice.whisker] using e)

theorem ops_bundleKink (o : ℕ) :
    ops (KirbyDiagram.bundleKink true 1) o = [.cup (o + 1), .cross o true, .cap (o + 1)] := by
  simp [KirbyDiagram.bundleKink, KirbyDiagram.bundleCrossing, KirbyDiagram.nestedCup,
    KirbyDiagram.nestedCap, ops, ops_strands, crossOps]

theorem ops_kinkLeft (o : ℕ) :
    ops KirbyDiagram.kinkLeft o = [.cup o, .cross (o + 1) true, .cap o] := by
  simp [KirbyDiagram.kinkLeft, ops, crossOps]

/-- A curl changes sides. -/
theorem sim_kinkSide (o r : ℕ) :
    Sim j α h (o + 1 + r) (ops (KirbyDiagram.bundleKink true 1) o)
      (ops KirbyDiagram.kinkLeft o) := by
  refine sim_ops fun s hs hn => ?_
  have hi : o < s.n := by omega
  rw [ops_bundleKink, ops_kinkLeft]
  show Eqv (step j α h (.cup (o + 1)) (step j α h (.cross o true) (step j α h (.cap (o + 1)) s)))
    (step j α h (.cup o) (step j α h (.cross (o + 1) true) (step j α h (.cap o) s)))
  refine ⟨rfl, fun x hx => ?_, fun L hL => ?_⟩
  · change x < s.n + 2 - 2 at hx
    exact (cupM_crossM_capM_right hs.pairing hi (by omega)).trans
      (cupM_crossM_capM_left hs.pairing hi (by omega)).symm
  have hLs : Fit s.n s.m L := by
    refine ⟨by simpa [step] using hL.1, fun x hx => ?_⟩
    rw [← cupM_crossM_capM_right hs.pairing hi hx]
    exact hL.2 x (by simp [step]; omega)
  have hne := hs.pairing.ne o hi
  have e₀ : (step j α h (.cross o true) (step j α h (.cap (o + 1)) s)).m (o + 1) =
      ins2 (o + 1) (s.m o) := crossM_capM_right hs.pairing hi
  have e₁ : (step j α h (.cross (o + 1) true) (step j α h (.cap o) s)).m o = o + 1 + 1 :=
    crossM_capM_left o s.m
  obtain ⟨l, r', e, hl⟩ := exists_split (L := L) (p := o)
    (a := L[o]'(by have := hLs.1; omega)) (by simp)
  generalize L[o]'(by have := hLs.1; omega) = c at e
  subst e
  obtain ⟨hc₀, hc⟩ := hLs.joinColours hl hi
  rw [val_cup_of_ne (by rw [e₀]; exact (ins2_ne' _ _).2),
    val_cup_of_ne (i := o) (by rw [e₁]; omega)]
  have hje : joinEnd (o + 1) (step j α h (.cross o true) (step j α h (.cap (o + 1)) s)).m
      (l ++ c :: r') = c := by
    rw [joinEnd, e₀, del2_ins2', hc, TangleEnd.flip_flip]
  have hje' : joinEnd o (step j α h (.cross (o + 1) true) (step j α h (.cap o) s)).m
      (l ++ c :: r') = c.flip := by
    rw [joinEnd, e₁, show del2 o (o + 1 + 1) = o by
      unfold del2; split_ifs <;> omega, hc₀]
  beta_reduce
  rw [hje, hje']
  subst hl
  have hcup : cupS (l ++ c :: r') (l.length + 1) c = ⟨l ++ [c], .cup c, r'⟩ := by
    rw [show l ++ c :: r' = (l ++ [c]) ++ r' by simp, show l.length + 1 = (l ++ [c]).length by simp,
      cupS_at]
  rw [hcup, cupS_at]
  refine (pre_congr _ (K' := pullW [⟨l, .crossing c c true, c.flip :: r'⟩,
      ⟨l ++ [c], .cap c, r'⟩] s.val) ?_).trans
    (Eq.trans ?_ (pre_congr _ (K' := pullW [⟨l ++ [c.flip], .crossing c c true, r'⟩,
      ⟨l, .cap c.flip, c :: r'⟩] s.val) ?_).symm)
  · have ht : (⟨l ++ [c], .cup c, r'⟩ : Sl C).tgt = l ++ c :: c :: c.flip :: r' := by
      simp [Slice.tgt, Generator.tgt]
    rw [ht]
    show pre (crossS _ l.length true) _ _ = _
    rw [crossS_at]
    refine pre_congr _ ?_
    show pre (capS _ (l.length + 1)) s.val _ = _
    rw [show (⟨l, .crossing c c true, c.flip :: r'⟩ : Sl C).tgt = (l ++ [c]) ++ c :: c.flip :: r' by
      simp [Slice.tgt, Generator.tgt], show l.length + 1 = (l ++ [c]).length by simp, capS_at]
    rfl
  · have e := pullW_eq_of_evalEq (evalEq_curl id boxMap c true) l r'
      (L := l ++ c :: r') (t := l ++ c :: r') (t' := l ++ c :: r')
      (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt])
      (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt])
      s.val
    simpa [Slice.whisker] using e
  · have ht : (⟨l, .cup c.flip, c :: r'⟩ : Sl C).tgt = (l ++ [c.flip]) ++ c :: c :: r' := by
      simp [Slice.tgt, Generator.tgt]
    rw [ht]
    show pre (crossS _ (l.length + 1) true) _ _ = _
    rw [show l.length + 1 = (l ++ [c.flip]).length by simp, crossS_at]
    refine pre_congr _ ?_
    show pre (capS _ l.length) s.val _ = _
    rw [show (⟨l ++ [c.flip], .crossing c c true, r'⟩ : Sl C).tgt = l ++ c.flip :: c :: c :: r' by
      simp [Slice.tgt, Generator.tgt], capS_at]
    rfl

/-- A slice between the strands of a dotted unknot passes it. -/
theorem pre_ringS_slice (x : Sl C) (l r : List (TangleEnd C)) {f : List (TangleEnd C) → Sl C}
    (hf : f (l ++ (x.src ++ r)) = x.whisker l r) (K : Val C) :
    pre (ringS h (l ++ (x.src ++ r)) l.length x.src.length) (fun L => pre (f L) K L)
        (l ++ (x.src ++ r)) =
      pre (f (l ++ (x.src ++ r))) (fun L => pre (ringS h L l.length x.tgt.length) K L)
        (l ++ (x.src ++ r)) := by
  have e := pullW_natural h (u := [x]) (show IsPath x.src [x] x.tgt from ⟨rfl, rfl⟩) l r K
  simp only [List.map_cons, List.map_nil, List.singleton_append, pullW_cons, pullW_nil] at e
  rw [hf, ringS_append]
  refine (pre_congr _ (K' := pre (x.whisker l r) K) ?_).trans (e.symm.trans (pre_congr _ ?_))
  · rw [show ((natS h x.src).whisker l r).tgt = l ++ (x.src ++ r) by
      simp [natS, Slice.tgt, Slice.whisker, Generator.tgt]]
    show pre (f _) K _ = _
    rw [hf]
  · rw [x.tgt_whisker l r]
    show _ = pre (ringS h _ _ _) K _
    rw [ringS_append]

theorem ops_ringCrossing (a b o : ℕ) :
    ops ((KirbyDiagram.ring (a + 2 + b)).comp
        (((KirbyDiagram.id a).tensor (KirbyDiagram.crossing 1 1)).tensor
          (KirbyDiagram.id b))) o = [.ring o (a + 2 + b), .cross (o + a) true] ∧
      ops ((((KirbyDiagram.id a).tensor (KirbyDiagram.crossing 1 1)).tensor
        (KirbyDiagram.id b)).comp (KirbyDiagram.ring (a + 2 + b))) o =
          [.cross (o + a) true, .ring o (a + 2 + b)] := by
  simp [ops, crossOps]

/-- A crossing passes through a disk. -/
theorem sim_ringCrossing (a b o r : ℕ) :
    Sim j α h (o + (a + 2 + b) + r)
      (ops ((KirbyDiagram.ring (a + 2 + b)).comp
        (((KirbyDiagram.id a).tensor (KirbyDiagram.crossing 1 1)).tensor (KirbyDiagram.id b))) o)
      (ops ((((KirbyDiagram.id a).tensor (KirbyDiagram.crossing 1 1)).tensor
        (KirbyDiagram.id b)).comp (KirbyDiagram.ring (a + 2 + b))) o) := by
  refine sim_ops fun s _ hn => ?_
  rw [(ops_ringCrossing a b o).1, (ops_ringCrossing a b o).2]
  refine ⟨rfl, fun _ _ => rfl, fun L hL => ?_⟩
  have hlen : o + (a + 2 + b) ≤ L.length := by
    have := hL.1
    simp [run, step] at this
    omega
  obtain ⟨l, p, x, y, q, r', rfl, rfl, rfl, rfl⟩ : ∃ l p x y q r',
      L = l ++ ((p ++ x :: y :: q) ++ r') ∧ l.length = o ∧ p.length = a ∧ q.length = b := by
    obtain ⟨l₀, x, y, r₀, rfl, hl⟩ := exists_split_two (L := L) (i := o + a) (by omega)
    simp at hlen
    exact ⟨l₀.take o, l₀.drop o, x, y, r₀.take b, r₀.drop b, by
      rw [List.append_assoc, List.cons_append, List.cons_append, List.take_append_drop,
        ← List.append_assoc, List.take_append_drop], by simp; omega, by simp; omega,
      by simp; omega⟩
  have hf : crossS (l ++ ((p ++ x :: y :: q) ++ r')) (l.length + p.length) true =
      (⟨p, .crossing x y true, q⟩ : Sl C).whisker l r' := by
    rw [show l.length + p.length = (l ++ p).length by simp,
      show l ++ ((p ++ x :: y :: q) ++ r') = (l ++ p) ++ x :: y :: (q ++ r') by simp, crossS_at]
    rfl
  have e := pre_ringS_slice (h := h) ⟨p, .crossing x y true, q⟩ l r'
    (f := fun L => crossS L (l.length + p.length) true)
    (by simpa [Slice.src, Generator.src] using hf) s.val
  simpa [run, step, Slice.src, Slice.tgt, Generator.src, Generator.tgt, Nat.add_assoc,
    Nat.add_comm, Nat.add_left_comm] using e

theorem ops_ringPushCap (a b o : ℕ) :
    ops ((KirbyDiagram.ring (a + 2 + b)).comp
        (((KirbyDiagram.id a).tensor KirbyDiagram.cap).tensor (KirbyDiagram.id b))) o =
        [.ring o (a + 2 + b), .cap (o + a)] ∧
      ops ((((KirbyDiagram.id a).tensor KirbyDiagram.cap).tensor (KirbyDiagram.id b)).comp
        (KirbyDiagram.ring (a + b))) o = [.cap (o + a), .ring o (a + b)] := by
  simp [ops]

/-- A maximum is pushed through a disk. -/
theorem sim_ringPushCap (a b o r : ℕ) :
    Sim j α h (o + (a + b) + r)
      (ops ((KirbyDiagram.ring (a + 2 + b)).comp
        (((KirbyDiagram.id a).tensor KirbyDiagram.cap).tensor (KirbyDiagram.id b))) o)
      (ops ((((KirbyDiagram.id a).tensor KirbyDiagram.cap).tensor (KirbyDiagram.id b)).comp
        (KirbyDiagram.ring (a + b))) o) := by
  refine sim_ops fun s _ hn => ?_
  rw [(ops_ringPushCap a b o).1, (ops_ringPushCap a b o).2]
  refine ⟨rfl, fun _ _ => rfl, fun L hL => ?_⟩
  have hlen : o + (a + 2 + b) ≤ L.length := by
    have := hL.1
    simp [run, step] at this
    omega
  obtain ⟨l, p, x, y, q, r', rfl, rfl, rfl, rfl⟩ : ∃ l p x y q r',
      L = l ++ ((p ++ x :: y :: q) ++ r') ∧ l.length = o ∧ p.length = a ∧ q.length = b := by
    obtain ⟨l₀, x, y, r₀, rfl, hl⟩ := exists_split_two (L := L) (i := o + a) (by omega)
    simp at hlen
    exact ⟨l₀.take o, l₀.drop o, x, y, r₀.take b, r₀.drop b, by
      rw [List.append_assoc, List.cons_append, List.cons_append, List.take_append_drop,
        ← List.append_assoc, List.take_append_drop], by simp; omega, by simp; omega,
      by simp; omega⟩
  obtain rfl : y = x.flip := by
    have := Fit.capEnds (n := s.n) (i := l.length + p.length) (m := s.m) (by omega)
      (show Fit (s.n + 2) (capM (l.length + p.length) s.m)
        (l ++ ((p ++ x :: y :: q) ++ r')) from hL)
    rw [show l ++ ((p ++ x :: y :: q) ++ r') = (l ++ p) ++ x :: y :: (q ++ r') by simp,
      show l.length + p.length = (l ++ p).length by simp,
      List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)] at this
    simpa using this
  have hf : capS (l ++ ((p ++ x :: x.flip :: q) ++ r')) (l.length + p.length) =
      (⟨p, .cap x, q⟩ : Sl C).whisker l r' := by
    rw [show l.length + p.length = (l ++ p).length by simp,
      show l ++ ((p ++ x :: x.flip :: q) ++ r') = (l ++ p) ++ x :: x.flip :: (q ++ r') by simp,
      capS_at]
    rfl
  have e := pre_ringS_slice (h := h) ⟨p, .cap x, q⟩ l r'
    (f := fun L => capS L (l.length + p.length))
    (by simpa [Slice.src, Generator.src] using hf) s.val
  simpa [run, step, Slice.src, Slice.tgt, Generator.src, Generator.tgt, Nat.add_assoc,
    Nat.add_comm, Nat.add_left_comm] using e

theorem ops_ringPushCup (a b o : ℕ) :
    ops ((((KirbyDiagram.id a).tensor KirbyDiagram.cup).tensor (KirbyDiagram.id b)).comp
        (KirbyDiagram.ring (a + 2 + b))) o = [.cup (o + a), .ring o (a + 2 + b)] ∧
      ops ((KirbyDiagram.ring (a + b)).comp
        (((KirbyDiagram.id a).tensor KirbyDiagram.cup).tensor (KirbyDiagram.id b))) o =
        [.ring o (a + b), .cup (o + a)] := by
  simp [ops]

/-- A minimum is pushed through a disk. -/
theorem sim_ringPushCup (hj : IsRightDualCoend F j) (a b o r : ℕ) :
    Sim j α h (o + (a + 2 + b) + r)
      (ops ((((KirbyDiagram.id a).tensor KirbyDiagram.cup).tensor (KirbyDiagram.id b)).comp
        (KirbyDiagram.ring (a + 2 + b))) o)
      (ops ((KirbyDiagram.ring (a + b)).comp
        (((KirbyDiagram.id a).tensor KirbyDiagram.cup).tensor (KirbyDiagram.id b))) o) := by
  refine sim_ops fun s hs hn => ?_
  rw [(ops_ringPushCup a b o).1, (ops_ringPushCup a b o).2]
  refine ⟨rfl, fun _ _ => rfl, fun L hL => ?_⟩
  have hi : o + a + 1 < s.n := by omega
  have hlen : o + (a + b) ≤ L.length := by
    have := hL.1
    simp [run, step] at this
    omega
  obtain ⟨l, p, q, r', rfl, rfl, rfl, rfl⟩ : ∃ l p q r',
      L = l ++ ((p ++ q) ++ r') ∧ l.length = o ∧ p.length = a ∧ q.length = b :=
    ⟨L.take o, (L.drop o).take a, (L.drop (o + a)).take b, L.drop (o + a + b), by
      have e : ∀ i k, (L.drop k).take i ++ L.drop (k + i) = L.drop k := fun i k => by
        rw [← List.drop_drop, List.take_append_drop]
      rw [List.append_assoc, e, e, List.take_append_drop],
      by simp; omega, by simp; omega, by simp; omega⟩
  show (step j α h (.cup (l.length + p.length)) (step j α h
      (.ring l.length (p.length + 2 + q.length)) s)).val (l ++ ((p ++ q) ++ r')) =
    pre (ringS h (l ++ ((p ++ q) ++ r')) l.length (p.length + q.length))
      (step j α h (.cup (l.length + p.length)) s).val (l ++ ((p ++ q) ++ r'))
  by_cases hc : s.m (l.length + p.length) = l.length + p.length + 1
  · rw [val_cup_of_eq (s := s) hc,
      val_cup_of_eq (s := step j α h (.ring l.length (p.length + 2 + q.length)) s) hc]
    have hspl : (l ++ ((p ++ q) ++ r')).take (l.length + p.length) = l ++ p ∧
        (l ++ ((p ++ q) ++ r')).drop (l.length + p.length) = q ++ r' := by
      rw [show l ++ ((p ++ q) ++ r') = (l ++ p) ++ (q ++ r') by simp,
        show l.length + p.length = (l ++ p).length by simp]
      exact ⟨List.take_left, List.drop_left⟩
    have hLs : Fit (s.n - 2) (cupM (l.length + p.length) s.m) (l ++ ((p ++ q) ++ r')) := hL
    obtain ⟨H, hH⟩ := Good.exists_isLift hj hs hi hc (N := l ++ ((p ++ q) ++ r')) hLs.1
      fun y hy _ _ c => (Fit.insert2_close hs.pairing hi hc hLs c).2 y hy
    rw [hspl.1, hspl.2] at hH
    have hlift : IsLift j (l ++ p) (q ++ r') true
        (fun L => pre (ringS h L l.length (p.length + 2 + q.length)) s.val L)
        (fun L => pre (ringS h L l.length (p.length + 1 + q.length)) H L) := fun X => by
      let x : Sl C := ⟨p, .coupon (legBox j true X), q⟩
      have e := pre_ringS_slice (h := h) x l r'
        (f := fun _ => legS j (l ++ p) (q ++ r') true X) (by simp [x, legS, Slice.whisker]) H
      rw [show x.src.length = p.length + 2 + q.length by
          simp [x, Slice.src, Generator.src, Nat.add_comm,
            Nat.add_left_comm],
        show x.tgt.length = p.length + 1 + q.length by
          simp [x, Slice.tgt, Generator.tgt, Nat.add_comm, Nat.add_left_comm]] at e
      have hx : l ++ p ++ (pairLine true X X ++ (q ++ r')) = l ++ (x.src ++ r') := by
        simp [x, Slice.src, Generator.src]
      refine eq_of_line_eq hx (e.symm.trans ?_)
      rw [hx]
      refine pre_congr _ ?_
      rw [show p.length + 2 + q.length = x.src.length by
          simp [x, Slice.src, Generator.src, Nat.add_comm,
            Nat.add_left_comm], ringS_append, (natS h x.src).tgt_whisker l r',
        show (natS h x.src).tgt = x.src by simp [natS, Slice.tgt, Generator.tgt]]
      exact eq_of_line_eq hx.symm (hH X)
    rw [show l.length + p.length = (l ++ p).length by simp,
      show l ++ ((p ++ q) ++ r') = (l ++ p) ++ (q ++ r') by simp]
    refine (closeV_eq hj hlift).trans (Eq.trans ?_ (pre_congr _
      (K := pullW [pointS (l ++ p) (q ++ r') α] H) ?_))
    · let x : Sl C := ⟨p, .coupon (show Box C [] [(F, true)] from α ≫ (ρ_ F).inv), q⟩
      have e := pre_ringS_slice (h := h) x l r'
        (f := fun _ => pointS (l ++ p) (q ++ r') α) (by simp [x, pointS, Slice.whisker]) H
      rw [show x.src.length = p.length + q.length by simp [x, Slice.src, Generator.src],
        show x.tgt.length = p.length + 1 + q.length by
          simp [x, Slice.tgt, Generator.tgt, Nat.add_comm, Nat.add_left_comm]] at e
      have hx : l ++ p ++ (q ++ r') = l ++ (x.src ++ r') := by simp [x, Slice.src, Generator.src]
      refine eq_of_line_eq hx ?_
      rw [hx]
      exact e.symm
    · rw [show (l ++ p) ++ (q ++ r') = l ++ ((p ++ q) ++ r') by simp,
        show p.length + q.length = (p ++ q).length by simp, ringS_append,
        show ((natS h (p ++ q)).whisker l r').tgt = (l ++ p) ++ (q ++ r') by
          simp [natS, Slice.tgt, Slice.whisker, Generator.tgt]]
      exact (closeV_eq hj hH).symm
  · rw [val_cup_of_ne (s := s) hc,
      val_cup_of_ne (s := step j α h (.ring l.length (p.length + 2 + q.length)) s) hc]
    set c := joinEnd (l.length + p.length) s.m (l ++ ((p ++ q) ++ r'))
    have hf : cupS (l ++ ((p ++ q) ++ r')) (l.length + p.length) c =
        (⟨p, .cup c, q⟩ : Sl C).whisker l r' := by
      rw [show l.length + p.length = (l ++ p).length by simp,
        show l ++ ((p ++ q) ++ r') = (l ++ p) ++ (q ++ r') by simp, cupS_at]
      rfl
    let x : Sl C := ⟨p, .cup c, q⟩
    have hx : x.src = p ++ q := by simp [x, Slice.src, Generator.src]
    have e := pre_ringS_slice (h := h) x l r'
      (f := fun L => cupS L (l.length + p.length) (joinEnd (l.length + p.length) s.m L))
      (by rw [hx]; exact hf) s.val
    rw [hx, List.length_append, show x.tgt.length = p.length + 2 + q.length by
      simp [x, Slice.tgt, Generator.tgt, Nat.add_comm, Nat.add_left_comm]] at e
    exact e.symm

omit [HasZeroMorphisms C] in
/-- Both sides of a word that closes a line see a turned endomorphism alike. -/
theorem same_turn (hturn : ∀ (U V : C) (p : U ⊗ V ⟶ 𝟙_ C),
      h.app U ▷ V ≫ p = U ◁ h.app V ≫ p) {s s' : List (TangleEnd C)} {u : List (Sl C)}
    (hu : IsPath (s ++ s') u []) :
    Same ((natS h s).whisker [] s' :: u) ((natS h s').whisker s [] :: u) := by
  have ps : ∀ t : List (TangleEnd C), IsPath t [natS h t] t := fun t =>
    ⟨by simp [natS, Slice.src, Generator.src], by simp [IsPath, natS, Slice.tgt, Generator.tgt]⟩
  let d : ∀ t : List (TangleEnd C), SlicedTangle C (Box C) t t := fun t => ⟨[natS h t], ps t⟩
  let du : SlicedTangle C (Box C) (s ++ s') [] := ⟨u, hu⟩
  let e₁ := ((d s).whiskerRight s').comp du
  let e₂ := ((d s').whiskerLeft s).comp du
  refine ⟨s ++ s', [], e₁.isPath, e₂.isPath, ?_⟩
  change e₁.eval id boxMap = e₂.eval id boxMap
  simp only [e₁, e₂, eval_comp, eval_whiskerLeft, eval_whiskerRight,
    show ∀ t, (d t).eval id boxMap = h.app (lineObj t) from fun t => evalPath_natS h t (ps t),
    padLeft, padRight, Category.assoc]
  exact congrArg ((tensorListAppendIso (endObject id) s s').hom ≫ ·)
    (hturn (lineObj s) (lineObj s') ((tensorListAppendIso (endObject id) s s').inv ≫
      du.eval id boxMap))

theorem ops_nestedCap_succ (k o : ℕ) :
    ops (KirbyDiagram.nestedCap (k + 1)) o =
      .cap (o + k) :: ops (KirbyDiagram.nestedCap k) o := by
  simp [KirbyDiagram.nestedCap, ops, ops_strands]

/-- Nested maxima pull a family back along a word that closes the strands under them. -/
theorem exists_path_nestedCap (s : St C) {o r : ℕ} (hn : s.n = o + r)
    {l r' : List (TangleEnd C)} (hl : l.length = o) :
    ∀ (k : ℕ) {mid : List (TangleEnd C)}, mid.length = k + k →
      Fit (o + (k + k) + r) (run j α h (ops (KirbyDiagram.nestedCap k) o) s).m
        (l ++ (mid ++ r')) →
      ∃ u, IsPath mid u [] ∧
        (run j α h (ops (KirbyDiagram.nestedCap k) o) s).val (l ++ (mid ++ r')) =
          pullW (u.map (Slice.whisker · l r')) s.val (l ++ (mid ++ r'))
  | 0, mid, hk, _ => by
    obtain rfl := List.length_eq_zero_iff.1 hk
    exact ⟨[], rfl, rfl⟩
  | k + 1, mid, hk, hL => by
    subst hl
    have hw : (run j α h (ops (KirbyDiagram.nestedCap k) l.length) s).n =
        l.length + (k + k) + r := by
      rw [n_run, show s.n = l.length + 0 + r by omega,
        (ops_ok (KirbyDiagram.nestedCap k) l.length r).2]
    rw [ops_nestedCap_succ] at hL ⊢
    change Fit _ (capM (l.length + k) _) _ at hL
    rw [show l.length + (k + 1 + (k + 1)) + r = l.length + (k + k) + r + 2 by omega] at hL
    obtain ⟨p, c, c', q, rfl, rfl⟩ := exists_split_two (L := mid) (i := k) (by omega)
    obtain rfl : c' = c.flip := by
      have := Fit.capEnds (by omega) hL
      rw [show l ++ ((p ++ c :: c' :: q) ++ r') = (l ++ p) ++ c :: c' :: (q ++ r') by simp,
        show l.length + p.length = (l ++ p).length by simp,
        List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)] at this
      simpa using this
    have hL' := Fit.erase2 (by omega) hL
    have he : Lyubashenko.Contraction.erase2 (l ++ ((p ++ c :: c.flip :: q) ++ r'))
        (l.length + p.length) = l ++ ((p ++ q) ++ r') := by
      rw [show l.length + p.length = (l ++ p).length by simp,
        show l ++ ((p ++ c :: c.flip :: q) ++ r') = (l ++ p) ++ c :: c.flip :: (q ++ r') by simp,
        erase2_append]
      simp
    rw [he] at hL'
    obtain ⟨u, hu, hval⟩ := exists_path_nestedCap s hn rfl p.length (mid := p ++ q)
      (by simp at hk ⊢; omega) hL'
    refine ⟨(⟨p, .cap c, q⟩ : Sl C) :: u, ⟨by simp [Slice.src, Generator.src],
      by simpa [Slice.tgt, Generator.tgt] using hu⟩, ?_⟩
    change pre (capS _ (l.length + p.length)) _ _ = _
    rw [show capS (l ++ ((p ++ c :: c.flip :: q) ++ r')) (l.length + p.length) =
        (⟨p, .cap c, q⟩ : Sl C).whisker l r' by
      rw [show l.length + p.length = (l ++ p).length by simp,
        show l ++ ((p ++ c :: c.flip :: q) ++ r') = (l ++ p) ++ c :: c.flip :: (q ++ r') by simp,
        capS_at]
      rfl]
    refine pre_congr _ ?_
    rw [show ((⟨p, .cap c, q⟩ : Sl C).whisker l r').tgt = l ++ ((p ++ q) ++ r') by
      simp [Slice.tgt, Slice.whisker, Generator.tgt]]
    exact hval

/-- A disk slides around nested maxima. -/
theorem sim_ringTurn (hturn : ∀ (U V : C) (p : U ⊗ V ⟶ 𝟙_ C),
      h.app U ▷ V ≫ p = U ◁ h.app V ≫ p) (n o r : ℕ) :
    Sim j α h (o + 0 + r)
      (ops (((KirbyDiagram.ring n).tensor (KirbyDiagram.id n)).comp
        (KirbyDiagram.nestedCap n)) o)
      (ops (((KirbyDiagram.id n).tensor (KirbyDiagram.ring n)).comp
        (KirbyDiagram.nestedCap n)) o) := by
  refine sim_ops fun s _ hn => ?_
  simp only [ops, List.nil_append, List.append_nil, List.singleton_append]
  refine ⟨rfl, fun _ _ => rfl, fun L hL => ?_⟩
  have hw : (run j α h (ops (KirbyDiagram.nestedCap n) o) s).n = o + (n + n) + r := by
    rw [n_run, hn, (ops_ok (KirbyDiagram.nestedCap n) o r).2]
  change Fit (run j α h (ops (KirbyDiagram.nestedCap n) o) s).n _ L at hL
  rw [hw] at hL
  have hlen := hL.1
  obtain ⟨l, a, b, r', rfl, rfl, ha, hb⟩ : ∃ l a b r',
      L = l ++ ((a ++ b) ++ r') ∧ l.length = o ∧ a.length = n ∧ b.length = n :=
    ⟨L.take o, (L.drop o).take n, (L.drop (o + n)).take n, L.drop (o + n + n), by
      have e : ∀ i k, (L.drop k).take i ++ L.drop (k + i) = L.drop k := fun i k => by
        rw [← List.drop_drop, List.take_append_drop]
      rw [List.append_assoc, e, e, List.take_append_drop],
      by simp; omega, by simp; omega, by simp; omega⟩
  obtain ⟨u, hu, hval⟩ := exists_path_nestedCap s (r := r) (by omega) rfl n (mid := a ++ b)
    (by simp; omega) hL
  show pre (ringS h _ l.length n) _ _ = pre (ringS h _ (l.length + n) n) _ _
  have e₁ : ringS h (l ++ ((a ++ b) ++ r')) l.length n =
      ((natS h a).whisker [] b).whisker l r' := by
    rw [← ha, List.append_assoc, ringS_append]
    simp [Slice.whisker, natS]
  have e₂ : ringS h (l ++ ((a ++ b) ++ r')) (l.length + n) n =
      ((natS h b).whisker a []).whisker l r' := by
    conv_lhs => rw [show l.length + n = (l ++ a).length by simp [ha], ← hb,
      show l ++ ((a ++ b) ++ r') = (l ++ a) ++ (b ++ r') by simp, ringS_append]
    simp [Slice.whisker, natS]
  have ht : ∀ x : Sl C, x.tgt = a ++ b →
      pre (x.whisker l r') (run j α h (ops (KirbyDiagram.nestedCap n) l.length) s).val
          (l ++ ((a ++ b) ++ r')) =
        pullW ((x :: u).map (Slice.whisker · l r')) s.val (l ++ ((a ++ b) ++ r')) := fun x hx => by
    refine pre_congr _ ?_
    rw [x.tgt_whisker l r', hx]
    exact hval
  rw [e₁, e₂, ht _ (by simp [natS, Slice.tgt, Slice.whisker, Generator.tgt]),
    ht _ (by simp [natS, Slice.tgt, Slice.whisker, Generator.tgt])]
  exact pullW_eq_of_evalEq (same_turn hturn hu) l r'
    (IsPath.whisker (show IsPath (a ++ b) (_ :: u) [] from
      ⟨by simp [natS, Slice.src, Slice.whisker, Generator.src],
        by simpa [natS, Slice.tgt, Slice.whisker, Generator.tgt] using hu⟩) l r')
    (IsPath.whisker (show IsPath (a ++ b) (_ :: u) [] from
      ⟨by simp [natS, Slice.src, Slice.whisker, Generator.src],
        by simpa [natS, Slice.tgt, Slice.whisker, Generator.tgt] using hu⟩) l r') s.val

end Kirby.KL

end
