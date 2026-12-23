/-
Two remote pieces whose arcs do not form one loop commute.
-/
import Canon.Kirby.KerlerLyubashenko.Proofs.Readings

/-!
# Two remote pieces

A piece and another one to the right of it act alike in either order, except that two minima
whose arcs form one loop are left to the moves of minima.  Pieces that close nothing are slices of
distant generators, a closing passes a distant slice, and two closings are made one after the
other.

## Main definitions

* `Kirby.KL.Loop`: two minima whose arcs form one loop.

## Main results

* `Kirby.KL.mate_exchange`: either order pairs the ends alike.
* `Kirby.KL.eqv_exchange_of_not_loop`: either order acts alike off the loops.
-/

open CategoryTheory MonoidalCategory Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat
open Lyubashenko.Contraction

noncomputable section

namespace Kirby.KL

universe v u

/-- Two minima whose arcs form one loop. -/
def Loop : Op → Op → (ℕ → ℕ) → Prop
  | .cup i, .cup k, m => m i = k + 1 ∧ m (i + 1) = k ∨ m i = k ∧ m (i + 1) = k + 1
  | _, _, _ => False

/-- The piece `y` to the right of `x` at its place below `x`. -/
def Op.past (x y : Op) : Op := y.at' (y.pos + x.bot - x.top)

/-- A line splits after a segment that ends before another one. -/
theorem exists_mid {β : Type*} {l t R l' s r : List β} (e : l ++ (t ++ R) = l' ++ (s ++ r))
    (h : l.length + t.length ≤ l'.length) :
    ∃ mid, l' = l ++ (t ++ mid) ∧ R = mid ++ (s ++ r) := by
  rw [← List.append_assoc] at e
  rcases List.append_eq_append_iff.1 e with ⟨a, ha, hb⟩ | ⟨a, ha, hb⟩
  · exact ⟨a, by rw [ha, List.append_assoc], hb⟩
  · obtain rfl : a = [] := by
      have := congrArg List.length ha
      simp at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨[], by simpa using ha.symm, by simpa using hb.symm⟩

section Places

variable {x y : Op} {n : ℕ} {m : ℕ → ℕ}

theorem past_ok (hxy : x.pos + x.top ≤ y.pos) (hy : y.Ok n) :
    x.Ok (y.width n) ∧ x.Ok n ∧ (x.past y).Ok (x.width n) ∧
      (x.past y).width (x.width n) = x.width (y.width n) := by
  have hy' := (Op.ok_iff y n).1 hy
  have ey := Op.width_eq hy
  have hx : x.Ok n := (Op.ok_iff x n).2 (by omega)
  have hx' : x.Ok (y.width n) := (Op.ok_iff x _).2 (by omega)
  have ex := Op.width_eq hx
  have ex' := Op.width_eq hx'
  have hp : (x.past y).Ok (x.width n) := (Op.ok_iff _ _).2 (by
    rw [Op.past, Op.pos_at', Op.top_at']; omega)
  have ep := Op.width_eq hp
  rw [Op.past, Op.top_at', Op.bot_at'] at ep
  exact ⟨hx', hx, hp, by rw [Op.past]; omega⟩

/-- Either order of two remote pieces pairs the ends alike. -/
theorem mate_exchange (hm : Pairing n m) (hxy : x.pos + x.top ≤ y.pos) (hy : y.Ok n) :
    ∀ z < x.width (y.width n), x.mate (y.mate m) z = (x.past y).mate (x.mate m) z := by
  obtain ⟨hx', hx, hp, hw⟩ := past_ok hxy hy
  refine Pairing.ext_fit ((hm.opMate hy).opMate hx') (hw ▸ (hm.opMate hx).opMate hp) fun L hL => ?_
  obtain ⟨l, s, t, R, rfl, hl, hs, hT₁⟩ := Op.fit_above (0, true) hx' (hm.opMate hy) hL
  obtain ⟨l', s', t', r, e, hl', hs', hT⟩ := Op.fit_above (0, true) hy hm hT₁
  obtain ⟨mid, rfl, rfl⟩ := exists_mid e (by rw [hl, hs.length.2, hl']; exact hxy)
  simp only [List.append_assoc] at hT
  have h₁ : Fit (x.width n) (x.mate m) (l ++ (s ++ (mid ++ (t' ++ r)))) :=
    Op.fit_below hx hm hl hs hT
  have h₂ := Op.fit_below (l := l ++ (s ++ mid)) hp (hm.opMate hx)
    (by
      simp only [List.length_append, Op.past, Op.pos_at', hs.length.1, hl] at hl' ⊢
      rw [hs.length.2] at hl'
      omega)
    (hs'.at' _) (by simpa only [List.append_assoc] using h₁)
  rw [hw] at h₂
  simpa only [List.append_assoc] using h₂

/-- A minimum that closes an arc does so also above a piece to its right. -/
theorem closes_mate_left (hm : Pairing n m) (hxy : x.pos + x.top ≤ y.pos) (hy : y.Ok n)
    (h : x.Closes m) : x.Closes (y.mate m) := by
  obtain ⟨hx', hx, -, -⟩ := past_ok hxy hy
  cases x with
  | cup i =>
    change i + 1 < y.width n at hx'
    change i + 1 < n at hx
    change i + 2 ≤ y.pos at hxy
    refine (hm.opMate hy).eq_of_forall_fit (p := i) (by omega) hx' fun L hL => ?_
    obtain ⟨l, s, t, r, rfl, hl, hs, hT⟩ := Op.fit_above (0, true) hy hm hL
    have e := hT.2 i (by omega)
    rw [show m i = i + 1 from h, List.getElem?_append_left (by omega),
      List.getElem?_append_left (by omega)] at e
    rwa [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
  | _ => exact h.elim

/-- A minimum that closes an arc does so also above a piece to its left. -/
theorem closes_mate_right (hm : Pairing n m) (hxy : x.pos + x.top ≤ y.pos) (hy : y.Ok n)
    (h : y.Closes m) : (x.past y).Closes (x.mate m) := by
  obtain ⟨-, hx, hp, -⟩ := past_ok hxy hy
  cases y with
  | cup k =>
    change k + 1 < n at hy
    change x.pos + x.top ≤ k at hxy
    simp only [Op.past, Op.pos, Op.at', Op.Ok, Op.Closes] at hp ⊢
    refine (hm.opMate hx).eq_of_forall_fit (p := k + x.bot - x.top) (by omega) hp fun L hL => ?_
    obtain ⟨l, s, t, r, rfl, hl, hs, hT⟩ := Op.fit_above (0, true) hx hm hL
    obtain ⟨hs₁, ht₁⟩ := hs.length
    have e := hT.2 k (by omega)
    rw [show m k = k + 1 from h, ← List.append_assoc, List.getElem?_append_right (by simp; omega),
      List.getElem?_append_right (by simp; omega)] at e
    rw [← List.append_assoc, List.getElem?_append_right (by simp; omega),
      List.getElem?_append_right (by simp; omega)]
    simp only [List.length_append] at e ⊢
    rw [show k + x.bot - x.top + 1 - (l.length + s.length) = k + 1 - (l.length + t.length) by omega,
      show k + x.bot - x.top - (l.length + s.length) = k - (l.length + t.length) by omega]
    exact e
  | _ => exact h.elim

/-- A minimum closes above a piece to its right only if it closes or they form a loop. -/
theorem closes_of_mate_left (hm : Pairing n m) (hxy : x.pos + x.top ≤ y.pos) (hy : y.Ok n)
    (hl : ¬ Loop x y m) (h : x.Closes (y.mate m)) : x.Closes m := by
  cases x with
  | cup i =>
    change i + 2 ≤ y.pos at hxy
    simp only [Op.Closes] at h ⊢
    cases y with
    | ring k q => exact h
    | cross k o =>
      simp only [Op.mate, crossM, Op.pos, Equiv.swap_apply_def] at h hxy
      grind
    | cap k =>
      simp only [Op.mate, capM, Op.pos, del2, ins2] at h hxy
      grind
    | cup k =>
      change k + 1 < n at hy
      simp only [Op.pos] at hxy
      simp only [Loop] at hl
      have := hm.inv i (by omega)
      have := hm.inv (i + 1) (by omega)
      have := hm.inv k (by omega)
      have := hm.inv (k + 1) hy
      have := hm.ne i (by omega)
      have := hm.ne k (by omega)
      have := hm.ne (k + 1) hy
      simp only [Op.mate, cupM, ins2, if_pos (show i < k by omega), del2] at h
      grind
  | _ => exact h.elim

/-- A minimum closes above a piece to its left only if it closes or they form a loop. -/
theorem closes_of_mate_right (hm : Pairing n m) (hxy : x.pos + x.top ≤ y.pos) (hy : y.Ok n)
    (hl : ¬ Loop x y m) (h : (x.past y).Closes (x.mate m)) : y.Closes m := by
  cases y with
  | cup k =>
    change k + 1 < n at hy
    change x.pos + x.top ≤ k at hxy
    simp only [Op.past, Op.pos, Op.at', Op.Closes] at h ⊢
    have := hm.ne k (by omega)
    cases x with
    | ring i q => simpa [Op.mate, Op.bot, Op.top] using h
    | cross i o =>
      simp only [Op.mate, crossM, Op.pos, Op.top, Op.bot, Equiv.swap_apply_def] at h hxy
      grind
    | cap i =>
      simp only [Op.mate, capM, Op.pos, Op.top, Op.bot, del2, ins2] at h hxy
      grind
    | cup i =>
      simp only [Op.pos, Op.top, Op.bot] at hxy h
      simp only [Loop] at hl
      have := hm.inv i (by omega)
      have := hm.inv (i + 1) (by omega)
      have := hm.inv k (by omega)
      have := hm.inv (k + 1) hy
      have := hm.ne i (by omega)
      have := hm.ne (i + 1) (by omega)
      have := hm.ne (k + 1) hy
      simp only [Op.mate, cupM, ins2, if_neg (show ¬ k + 0 - 2 < i by omega),
        show k + 0 - 2 + 2 = k by omega, del2] at h
      grind
  | _ => exact h.elim

/-- Lines that agree off an arc fit off it alike. -/
theorem Fit.fitExcept_congr {κ : Type u} {n x : ℕ} {m : ℕ → ℕ} {L M : List (TangleEnd κ)}
    (hm : Pairing n m) (hx : x < n) (hL : Fit n m L) (hl : M.length = L.length)
    (h : ∀ y, y ≠ x → y ≠ m x → M[y]? = L[y]?) : FitExcept n m x M :=
  ⟨hl.symm ▸ hL.1, fun y hy h₀ h₁ => by
    rw [h y h₀ h₁, h _ (fun e => h₁ (by rw [← e, hm.inv y hy]))
      (fun e => h₀ ((hm.inv y hy).symm.trans ((congrArg m e).trans (hm.inv x hx))))]
    exact hL.2 y hy⟩

/-- The line with the ends of one arc in other colours fits off that arc. -/
theorem Fit.fitExcept_pair {κ : Type u} {n p : ℕ} {m : ℕ → ℕ} {l r : List (TangleEnd κ)}
    {a b a' b' : TangleEnd κ} (hm : Pairing n m) (hp : p = l.length) (hp' : p + 1 < n)
    (h : m p = p + 1) (hL : Fit n m (l ++ a :: b :: r)) :
    FitExcept n m p (l ++ a' :: b' :: r) := by
  subst hp
  refine Fit.fitExcept_congr hm (by omega) hL (by simp) fun y h₀ h₁ => ?_
  rw [h] at h₁
  rcases Nat.lt_or_ge y l.length with hy | hy
  · rw [List.getElem?_append_left hy, List.getElem?_append_left hy]
  · obtain ⟨q, rfl⟩ : ∃ q, y = l.length + (q + 2) := ⟨y - l.length - 2, by omega⟩
    simp [List.getElem?_append_right, List.getElem?_cons_succ]

end Places

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F} {h : 𝟭 C ⟶ 𝟭 C}

omit [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C] in
theorem reads_of_at' {x : Op} {p : ℕ} {G : Generator C (Box C)} (hG : (x.at' p).Reads h G) :
    x.Reads h G := by cases x <;> exact hG

theorem val_cup_close {i : ℕ} {s : St C} (hc : s.m i = i + 1) :
    (step j α h (.cup i) s).val = closeV j α i true s.val := if_pos hc

/-- The family in the colour of a closed arc factors through the legs. -/
theorem Good.exists_lift_close (hj : IsRightDualCoend F j) {s : St C} (hs : Good s)
    {l r : List (TangleEnd C)} (hi : l.length + 1 < s.n) (hc : s.m l.length = l.length + 1)
    (hN : Fit (s.n - 2) (cupM l.length s.m) (l ++ r)) :
    ∃ H, IsLift j l r true s.val H := by
  have := Good.exists_isLift hj hs hi hc hN.1 fun y hy _ _ c =>
    (Fit.insert2_close hs.pairing hi hc hN c).2 y hy
  obtain ⟨e₁, e₂⟩ := take_drop_length l r
  rwa [e₁, e₂] at this

/-- Two closings may be made in either order. -/
theorem closeV_closeV (hj : IsRightDualCoend F j) {s : St C} (hs : Good s)
    {l u r : List (TangleEnd C)} {p q : ℕ} (hp : p = l.length + 2 + u.length) (hq : q + 2 = p)
    (hn : p + 1 < s.n) (hP : s.m l.length = l.length + 1) (hQ : s.m p = p + 1)
    (hN : ∀ Y : C, Fit (s.n - 2) (cupM l.length s.m)
      (l ++ (u ++ (pairLine true Y Y ++ r)))) :
    closeV j α l.length true (closeV j α p true s.val) (l ++ (u ++ r)) =
      closeV j α q true (closeV j α l.length true s.val) (l ++ (u ++ r)) := by
  obtain rfl : q = (l ++ ([] ++ u)).length := by simp; omega
  have hi : l.length + 1 < s.n := by omega
  have hspec : ∀ Y : C, IsLift j l (u ++ (pairLine true Y Y ++ r)) true s.val
      (liftV j l true s.val) := fun Y => isLift_liftV (hs.exists_lift_close hj hi hP (hN Y))
  -- the family behind the first legs is dinatural in the colour of the second arc
  obtain ⟨H, hH⟩ : ∃ H, IsLift j (l ++ (F, true) :: u) r true (liftV j l true s.val) H := by
    refine exists_isLift hj _ _ _ _ fun A B g => ?_
    have up := isLift_arrV (j := j) (a := (A, true)) (b := (B, true)) (u := u)
      (r := (B, false) :: r) g (by simpa using hspec B) (p := p) hp
    have down := isLift_arrV (j := j) (a := (B, false)) (b := (A, false)) (u := u ++ [(A, true)])
      (r := r) (rightAdjointMate g) (by simpa using hspec A) (p := p + 1) (by simp; omega)
    simp only [List.append_assoc, List.singleton_append] at down
    have hd : IsLift j l (u ++ (A, true) :: (B, false) :: r) true
        (arrV (p + 1) (a := (B, false)) (b := (A, false)) (rightAdjointMate g) s.val)
        (pullW [upS (l ++ (F, true) :: u) ((B, false) :: r) g] (liftV j l true s.val)) := by
      intro X
      refine (up X).trans ?_
      have hT : Fit s.n s.m
          ((l ++ (pairLine true X X ++ u)) ++ (A, true) :: (A, false) :: r) := by
        have := Fit.insert2_close hs.pairing hi hP (hN A) (X, true)
        rw [insert2_append] at this
        simpa [TangleEnd.flip] using this
      have hp₂ : p = (l ++ (pairLine true X X ++ u)).length := by simp; omega
      have hF : FitExcept s.n s.m p
          (l ++ (pairLine true X X ++ (u ++ (A, true) :: (B, false) :: r))) := by
        have := Fit.fitExcept_pair (a' := (A, true)) (b' := (B, false)) hs.pairing hp₂ hn hQ hT
        simpa using this
      have hp₃ : p - l.length = u.length + 2 := by omega
      have key := hs.dinat (a := (A, true)) (b := (B, true)) g (rightAdjointMate g)
        (turns_arrow g) p (by omega) _ hF
        (by rw [List.getElem?_append_right (by omega)]; simp [hp₃])
        (by
          rw [hQ, List.getElem?_append_right (by omega),
            show p + 1 - l.length = u.length + 1 + 2 by omega]
          simp [TangleEnd.flip])
      rw [hQ] at key
      exact key
    have := hd.ext hj down
    simp [upW, downW, upS, downS, arrowS, Slice.whisker] at this ⊢
    exact eq_of_line_eq (by simp) this
  -- the inner closing factors through the first legs
  have hlift : IsLift j l (u ++ r) true (closeV j α p true s.val)
      (closeV j α (l ++ ([(F, true)] ++ u)).length true (liftV j l true s.val)) := by
    intro X
    have ep : p = (l ++ ((Generator.coupon (legBox j true X)).src ++ u)).length := by
      simp [Generator.src]; omega
    rw [ep]
    have e' := closeV_slice_left (α := α) hj (.coupon (legBox j true X)) l u r true
      (K := liftV j l true s.val) (K₀ := s.val) (fun Y => (hspec Y X).symm) hH
    exact e'.symm
  rw [closeV_eq hj hlift]
  refine (closeV_slice_left (α := α) hj
    (.coupon (show Box C [] [(F, true)] from α ≫ (ρ_ F).inv)) l u r true
    (K := liftV j l true s.val) (K₀ := closeV j α l.length true s.val) (fun Y => ?_) hH).symm
  exact closeV_eq hj (hspec Y)

/-- Two remote pieces act alike in either order when they are not two minima on one loop. -/
theorem eqv_exchange_of_not_loop (hj : IsRightDualCoend F j) {x y : Op} {s : St C} (hs : Good s)
    (hxy : x.pos + x.top ≤ y.pos) (hy : y.Ok s.n) (hl : ¬ Loop x y s.m) :
    Eqv (run j α h [x, y] s) (run j α h [x.past y, x] s) := by
  obtain ⟨hx', hx, hp, hw⟩ := past_ok hxy hy
  have hm := hs.pairing
  have hmy : (step j α h y s).m = y.mate s.m := mate_step y s
  have hmx : (step j α h x s).m = x.mate s.m := mate_step x s
  refine ⟨?_, fun z hz => ?_, fun L hL => ?_⟩
  · simp only [run, n_step]
    exact hw.symm
  · simp only [run, n_step] at hz
    simp only [run, mate_step]
    exact mate_exchange hm hxy hy z hz
  simp only [run, n_step, mate_step] at hL
  have hsy : Good (step j α h y s) := hs.step hj hy
  have hsx : Good (step j α h x s) := hs.step hj hx
  have hL' : Fit ((x.past y).width (x.width s.n)) ((x.past y).mate (x.mate s.m)) L := by
    refine ⟨hw ▸ hL.1, fun z hz => ?_⟩
    rw [hw] at hz
    rw [← mate_exchange hm hxy hy z hz]
    exact hL.2 z hz
  show (step j α h x (step j α h y s)).val L = (step j α h (x.past y) (step j α h x s)).val L
  have hny : (step j α h y s).n = y.width s.n := n_step j α h y s
  have hnx : (step j α h x s).n = x.width s.n := n_step j α h x s
  by_cases cx : x.Closes s.m
  · cases x with
    | cup i =>
      have cx' := closes_mate_left hm hxy hy cx
      change i + 2 ≤ y.pos at hxy
      rw [val_cup_close (hmy ▸ cx')]
      by_cases cy : y.Closes s.m
      · -- both close
        cases y with
        | cup k =>
          have cy' := closes_mate_right hm (x := .cup i) hxy hy cy
          simp only [Op.past, Op.at', Op.pos, Op.top, Op.bot, Nat.add_zero] at cy' hp hxy ⊢
          rw [val_cup_close cy, val_cup_close (hmx ▸ cy'), val_cup_close cx]
          change k - 2 + 1 < s.n - 2 at hp
          change Fit (s.n - 2 - 2) (cupM (k - 2) (cupM i s.m)) L at hL'
          obtain ⟨l, u, r, rfl, rfl, hu⟩ : ∃ l u r, L = l ++ (u ++ r) ∧ l.length = i ∧
              u.length = k - 2 - i := by
            have := hL'.1
            exact ⟨L.take i, (L.drop i).take (k - 2 - i), (L.drop i).drop (k - 2 - i),
              by rw [List.take_append_drop, List.take_append_drop], by simp; omega,
              by simp; omega⟩
          refine closeV_closeV hj hs (p := k) (q := k - 2) (by omega) (by omega) hy cx cy
            fun Y => ?_
          have hins := Fit.insert2_close (hm.cupM (show l.length + 1 < s.n from hx)) hp cy' hL'
            (Y, true)
          rw [show k - 2 = (l ++ u).length by simp; omega, ← List.append_assoc,
            insert2_append] at hins
          simpa [TangleEnd.flip] using hins
        | _ => exact cy.elim
      · -- the left one closes
        have cy' : ¬ ((Op.cup i).past y).Closes (step j α h (.cup i) s).m := fun e =>
          cy (closes_of_mate_right hm (x := .cup i) hxy hy hl (hmx ▸ e))
        obtain ⟨l'', G, r, rfl, hl'', hG, hT⟩ := Op.exists_slice (h := h) hp (hm.opMate hx) hL'
        simp only [Op.past, Op.pos_at', Op.top, Op.bot, Nat.add_zero] at hl''
        obtain ⟨l, mid, rfl, rfl⟩ : ∃ l mid, l'' = l ++ mid ∧ l.length = i :=
          ⟨l''.take i, l''.drop i, (List.take_append_drop _ _).symm, by simp; omega⟩
        rw [Op.val_eq_pullW hsx.pairing (hnx ▸ hp) cy' hG
          (by simp only [Op.past, Op.pos_at', Op.top, Op.bot, Nat.add_zero]; exact hl'')
          (by rwa [hnx, hmx]), val_cup_close cx]
        have hG' : y.Reads h G := reads_of_at' hG
        change Fit (s.n - 2) (cupM l.length s.m) ((l ++ mid) ++ (G.tgt ++ r)) at hT
        rw [List.append_assoc] at hT
        change l.length + 1 < s.n at hx
        obtain ⟨H, hH⟩ := hs.exists_lift_close hj hx cx hT
        refine eq_of_line_eq (List.append_assoc _ _ _) (Eq.trans ?_ (eq_of_line_eq
          (List.append_assoc _ _ _).symm rfl))
        refine closeV_slice_right (α := α) hj G l mid r true (fun X => ?_) hH
        have hins := Fit.insert2_close hm hx cx hT (X, true)
        rw [insert2_append] at hins
        have hlen : (l ++ (pairLine true X X ++ mid)).length = y.pos := by
          simp only [List.length_append, List.length_cons, List.length_nil] at hl'' ⊢
          omega
        have e := Op.val_eq_pullW (j := j) (α := α) hm hy cy hG' hlen
          (by simpa [TangleEnd.flip] using hins)
        refine eq_of_line_eq (L' := (l ++ (pairLine true X X ++ mid)) ++ (G.src ++ r)) (by simp) ?_
        exact e
    | _ => exact cx.elim
  · have cx' : ¬ x.Closes (step j α h y s).m := fun e =>
      cx (closes_of_mate_left hm hxy hy hl (hmy ▸ e))
    obtain ⟨l, G, R, rfl, hl₀, hG, hT₁⟩ := Op.exists_slice (h := h) hx' (hm.opMate hy) hL
    rw [Op.val_eq_pullW hsy.pairing (hny ▸ hx') cx' hG hl₀ (by rwa [hny, hmy])]
    have hsl := hG.shape.length
    by_cases cy : y.Closes s.m
    · -- the right one closes
      cases y with
      | cup k =>
        have cy' := closes_mate_right hm hxy hy cy
        change x.pos + x.top ≤ k at hxy
        change k + 1 < s.n at hy
        change Fit (s.n - 2) (cupM k s.m) _ at hT₁
        simp only [Op.past, Op.at', Op.pos] at cy' ⊢
        rw [val_cup_close cy, val_cup_close (hmx ▸ cy')]
        have hlen := hT₁.1
        simp only [List.length_append, hsl.2, hl₀] at hlen
        obtain ⟨mid, r, rfl, hmid⟩ : ∃ mid r, R = mid ++ r ∧ mid.length = k - x.pos - x.top :=
          ⟨R.take (k - x.pos - x.top), R.drop (k - x.pos - x.top),
            (List.take_append_drop _ _).symm, by simp; omega⟩
        obtain rfl : k = (l ++ (G.tgt ++ mid)).length := by simp; omega
        have hT₂ : Fit (s.n - 2) (cupM (l ++ (G.tgt ++ mid)).length s.m)
            ((l ++ (G.tgt ++ mid)) ++ r) := by simpa [List.append_assoc] using hT₁
        obtain ⟨H, hH⟩ := hs.exists_lift_close hj hy cy hT₂
        rw [show (l ++ (G.tgt ++ mid)).length + x.bot - x.top = (l ++ (G.src ++ mid)).length by
          simp; omega]
        refine (closeV_slice_left (α := α) hj G l mid r true (fun X => ?_) hH).symm
        have hins := Fit.insert2_close hm hy cy hT₂ (X, true)
        rw [insert2_append] at hins
        exact Op.val_eq_pullW hm hx cx hG hl₀
          (by simpa [TangleEnd.flip, List.append_assoc] using hins)
      | _ => exact cy.elim
    · -- neither closes
      obtain ⟨l', G', r, e, hl', hG', hT⟩ := Op.exists_slice (h := h) hy hm hT₁
      obtain ⟨mid, rfl, rfl⟩ := exists_mid e (by rw [hl₀, hsl.2, hl']; exact hxy)
      simp only [List.append_assoc] at hT
      have hT' : Fit (x.width s.n) (x.mate s.m) ((l ++ (G.src ++ mid)) ++ (G'.tgt ++ r)) := by
        simpa only [List.append_assoc] using Op.fit_below hx hm hl₀ hG.shape hT
      have cy' : ¬ (x.past y).Closes (step j α h x s).m := fun e =>
        cy (closes_of_mate_right hm hxy hy hl (hmx ▸ e))
      have hlp : (l ++ (G.src ++ mid)).length = (x.past y).pos := by
        simp only [List.length_append, hl₀, hsl.2] at hl'
        simp only [Op.past, Op.pos_at', List.length_append, hl₀, hsl.1]
        omega
      have e₁ := Op.val_eq_pullW (j := j) (α := α) hm hy cy hG' hl'
        (by simpa only [List.append_assoc] using hT)
      have e₂ := Op.val_eq_pullW (j := j) (α := α) hsx.pairing (hnx ▸ hp) cy' (hG'.at' _) hlp
        (by rwa [hnx, hmx])
      have e₃ := Op.val_eq_pullW (j := j) (α := α) hm hx cx hG hl₀ hT
      replace e₁ : (step j α h y s).val (l ++ (G.tgt ++ (mid ++ (G'.src ++ r)))) =
          pullW [⟨l ++ (G.tgt ++ mid), G', r⟩] s.val (l ++ (G.tgt ++ (mid ++ (G'.src ++ r)))) :=
        eq_of_line_eq (by simp) e₁
      refine Eq.trans ?_ (eq_of_line_eq (L' := (l ++ (G.src ++ mid)) ++ (G'.src ++ r))
        (by simp) e₂).symm
      have p₁ : IsPath (l ++ (G.src ++ (mid ++ (G'.src ++ r))))
          [(⟨l, G, mid ++ (G'.src ++ r)⟩ : Sl C)] (l ++ (G.tgt ++ (mid ++ (G'.src ++ r)))) :=
        ⟨rfl, rfl⟩
      have p₂ : IsPath (l ++ (G.src ++ (mid ++ (G'.src ++ r))))
          [(⟨l ++ (G.src ++ mid), G', r⟩ : Sl C)] (l ++ (G.src ++ (mid ++ (G'.tgt ++ r)))) :=
        ⟨by simp [Slice.src], by simp [IsPath, Slice.tgt]⟩
      refine (pullW_congr p₁ e₁).trans (Eq.trans ?_ (pullW_congr p₂ e₃).symm)
      rw [pullW_run, pullW_run]
      exact pullW_interchange G G' l mid r s.val

end Kirby.KL
