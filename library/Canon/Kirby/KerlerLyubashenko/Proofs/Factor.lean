/-
Good states on pairs of ends are top states.
-/
import Canon.Kirby.KerlerLyubashenko.Proofs.TopFamilies
import Canon.Kirby.KerlerLyubashenko.Proofs.Reversed

/-!
# Good states on pairs of ends

A good state whose ends are paired with their neighbours is the top state of a family: the pairs
factor through the legs one after the other from the right.

## Main results

* `Kirby.KL.Good.exists_eqv_top`: the factorisation.
-/

open CategoryTheory MonoidalCategory Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat
open Lyubashenko.Contraction

noncomputable section

namespace Kirby.KL

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F}

/-- Two morphisms on a strand that compose to the identity pull back to nothing. -/
theorem pullW_arrow_id {a b : TangleEnd C} (g : endObject id a ⟶ endObject id b)
    (g' : endObject id b ⟶ endObject id a) (e : g ≫ g' = 𝟙 _) (l r : List (TangleEnd C))
    (K : Val C) :
    pullW [arrowS l r g, arrowS l r g'] K (l ++ a :: r) = K (l ++ a :: r) := by
  refine (pullW_of_isPath (show IsPath (l ++ a :: r) [arrowS l r g, arrowS l r g'] (l ++ a :: r)
    from ⟨rfl, rfl, rfl⟩) K).trans ?_
  refine (congrArg (· ≫ K _) ?_).trans (Category.id_comp _)
  change 𝟙 (endsObject id (l ++ a :: r)) ≫ Slice.eval id boxMap (arrowS l r g) ≫
      𝟙 (endsObject id (l ++ b :: r)) ≫ Slice.eval id boxMap (arrowS l r g') ≫
      𝟙 (endsObject id (l ++ a :: r)) = 𝟙 (endsObject id (l ++ a :: r))
  refine (Category.id_comp _).trans ?_
  refine (congrArg (Slice.eval id boxMap (arrowS l r g) ≫ ·) (Category.id_comp _)).trans ?_
  change padEnds id l r (boxMap (arrow g)) ≫ padEnds id l r (boxMap (arrow g')) ≫ 𝟙 _ = _
  have k : ∀ {s t : List (TangleEnd C)} (u : lineObj s ⟶ lineObj t) (v : lineObj t ⟶ lineObj s),
      u ≫ v = 𝟙 _ → padEnds id l r u ≫ padEnds id l r v ≫ 𝟙 _ = 𝟙 _ := by
    intro s t u v huv
    simp only [padEnds, Category.assoc, Category.comp_id, Iso.inv_hom_id_assoc]
    rw [← whiskerLeft_comp_assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
      ← comp_whiskerRight_assoc, huv, id_whiskerRight, Category.id_comp, Iso.hom_inv_id,
      whiskerLeft_id, Category.id_comp, Iso.hom_inv_id]
  refine k (s := [a]) (t := [b]) _ _ ?_
  change g ▷ 𝟙_ C ≫ g' ▷ 𝟙_ C = 𝟙 (endObject id a ⊗ 𝟙_ C)
  rw [← comp_whiskerRight, e, id_whiskerRight]

/-- The last pair of a good state factors through the leg. -/
theorem Good.exists_legStep (hj : IsRightDualCoend F j) {s : St C} (hs : Good s) {n : ℕ}
    (hn : s.n = n + 2) (hm : s.m n = n + 1) :
    ∃ s₀ : St C, Good s₀ ∧ s₀.n = n ∧ (∀ x < n, s₀.m x = s.m x) ∧ Eqv s (KL.legStep j s₀) := by
  classical
  have hm' : s.m (n + 1) = n := by rw [← hm, hs.pairing.inv n (by omega)]
  have hlow : ∀ x < n, s.m x < n := fun x hx => by
    have h₁ := hs.pairing.lt x (by omega)
    have h₂ := hs.pairing.inv x (by omega)
    rcases Nat.lt_or_ge (s.m x) n with h | h
    · exact h
    · rcases (show s.m x = n ∨ s.m x = n + 1 by omega) with e | e <;> rw [e] at h₂ <;> omega
  have hp₀ : Pairing n s.m := ⟨hlow, fun x hx => hs.pairing.inv x (by omega),
    fun x hx => hs.pairing.ne x (by omega)⟩
  let K₀ : Val C := fun L =>
    if L[n]? = some (F, true) then liftV j (L.take n) true s.val L else 0
  have hlift : ∀ p : List (TangleEnd C), p.length = n → Fit n s.m p → ∀ r : List (TangleEnd C),
      IsLift j p r true s.val K₀ := by
    intro p hp hfit r
    subst hp
    obtain ⟨H, hH⟩ := hs.exists_isLift hj (i := p.length) (N := p ++ r) (by omega)
      hm (by simp; omega) fun y hy h₀ h₁ c => by
        have hy' : y < p.length := by omega
        rw [show insert2 (p ++ r) p.length c c.flip = p ++ c :: c.flip :: r by simp [insert2],
          List.getElem?_append_left (hlow y hy'), List.getElem?_append_left hy']
        exact hfit.2 y hy'
    rw [List.take_left, List.drop_left] at hH
    intro X
    refine Eq.trans (pullW_congr (show IsPath (p ++ (pairLine true X X ++ r)) [legS j p r true X]
      (p ++ (F, true) :: r) from ⟨rfl, rfl⟩) ?_) (isLift_liftV ⟨H, hH⟩ X)
    simp [K₀]
  have hgood : Good (⟨n, s.m, K₀⟩ : St C) := by
    refine ⟨hp₀, fun a b f f' hf x hx M hM hxa hxb => ?_⟩
    change x < n at hx
    change M[s.m x]? = some b.flip at hxb
    have hl : n ≤ M.length := hM.1
    have hmx := hlow x hx
    change arrV x f K₀ M = arrV (s.m x) f' K₀ M
    by_cases hF : M[n]? = some (F, true)
    swap
    · have hset : ∀ y < n, ∀ c : TangleEnd C, K₀ (M.set y c) = 0 := fun y hy c => by
        simp only [K₀]
        rw [if_neg]
        rwa [getElem?_set_of_ne (by omega)]
      rw [arrV_eq_zero f hxa (hset x hx b), arrV_eq_zero f' hxb (hset (s.m x) hmx a.flip)]
    obtain ⟨p, r, rfl, hp⟩ := exists_split hF
    rw [List.getElem?_append_left (by omega)] at hxa hxb
    have key : ∀ {y : ℕ} {c d : TangleEnd C} (g : endObject id c ⟶ endObject id d),
        y < n → p[y]? = some c → Fit n s.m (p.set y d) →
          IsLift j p r true (arrV y g s.val) (arrV y g K₀) := by
      intro y c d g hy hyc hfit X
      obtain ⟨l, m, rfl, rfl⟩ := exists_split hyc
      rw [show (l ++ c :: m).set l.length d = l ++ d :: m by simp] at hfit
      have e : ∀ z : List (TangleEnd C), (l ++ c :: m) ++ z = l ++ c :: (m ++ z) := fun z => by simp
      refine (pre_arrV g K₀ (legS j (l ++ c :: m) r true X) (l := l) (r := m ++ (F, true) :: r)
        (by simp [legS, Slice.src, Generator.src]) (by simp [legS, Slice.tgt, Generator.tgt])
        rfl).trans ?_
      refine Eq.trans ?_ (eq_of_line_eq (e (pairLine true X X ++ r)) (arrV_append g s.val l _)).symm
      refine (eq_of_line_eq (e _) (pullW_interchange (.coupon (arrow g)) (.coupon (legBox j true X))
        l m r K₀).symm).trans ?_
      refine eq_of_line_eq (e _) ?_
      refine Eq.trans (congrFun (pullW_append [_] [_] K₀) _) (pullW_congr
        (show IsPath (l ++ c :: (m ++ (pairLine true X X ++ r))) [arrowS l _ g]
          (l ++ d :: (m ++ (pairLine true X X ++ r))) from ⟨rfl, rfl⟩) ?_)
      refine eq_of_line_eq (show l ++ d :: (m ++ (pairLine true X X ++ r)) =
        (l ++ d :: m) ++ (pairLine true X X ++ r) by simp) ?_
      exact hlift _ (by simp at hp ⊢; omega) hfit r X
    have hfit : ∀ (y : ℕ) (d : TangleEnd C), (y = x ∧ d = b) ∨ (y = s.m x ∧ d = a.flip) →
        Fit n s.m (p.set y d) := by
      intro y d hyd
      refine ⟨by rw [List.length_set]; omega, fun z hz => ?_⟩
      have hi := hs.pairing.inv x (by omega)
      have hne := hs.pairing.ne x (by omega)
      have hxs := hp₀.inv z hz
      rcases hyd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · by_cases h₁ : z = y
        · subst h₁
          rw [getElem?_set_of_ne hne.symm, hxb]
          simp [hp ▸ hx]
        by_cases h₂ : z = s.m y
        · subst h₂
          rw [hi, getElem?_set_of_ne hne.symm, hxb]
          simp [hp ▸ hx]
        rw [getElem?_set_of_ne (fun e => h₂ (by rw [e, hxs])), getElem?_set_of_ne (Ne.symm h₁)]
        have := hM.2 z hz h₁ h₂
        change (p ++ _)[s.m z]? = _ at this
        rwa [List.getElem?_append_left (by have := hlow z hz; omega),
          List.getElem?_append_left (by omega)] at this
      · by_cases h₁ : z = x
        · subst h₁
          rw [getElem?_set_of_ne hne, hxa]
          simp [hp ▸ hmx]
        by_cases h₂ : z = s.m x
        · subst h₂
          rw [hi, getElem?_set_of_ne hne, hxa]
          simp [hp ▸ hmx]
        rw [getElem?_set_of_ne (fun e => h₁ (by rw [← hxs, ← e, hi])),
          getElem?_set_of_ne (Ne.symm h₂)]
        have := hM.2 z hz h₁ h₂
        change (p ++ _)[s.m z]? = _ at this
        rwa [List.getElem?_append_left (by have := hlow z hz; omega),
          List.getElem?_append_left (by omega)] at this
    have l₁ := key f hx hxa (hfit x b (Or.inl ⟨rfl, rfl⟩))
    have l₂ := key f' hmx hxb (hfit (s.m x) a.flip (Or.inr ⟨rfl, rfl⟩))
    have agree : ∀ X : C, arrV x f s.val (p ++ (pairLine true X X ++ r)) =
        arrV (s.m x) f' s.val (p ++ (pairLine true X X ++ r)) := fun X => by
      refine hs.dinat f f' hf x (by omega) _ ⟨by simp; omega, fun y hy h₀ h₁ => ?_⟩
        (by rw [List.getElem?_append_left (by omega), hxa])
        (by rw [List.getElem?_append_left (by omega), hxb])
      rw [hn] at hy
      rcases Nat.lt_or_ge y n with hy' | hy'
      · have := hM.2 y hy' h₀ h₁
        change (p ++ _)[s.m y]? = _ at this
        have hmy := hlow y hy'
        rwa [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)] at this ⊢
      · rcases (show y = p.length ∨ y = p.length + 1 by omega) with rfl | rfl
        · simp [hp, hm, TangleEnd.flip]
        · simp [hp, hm', TangleEnd.flip]
    exact l₁.ext hj fun X => (l₂ X).trans (agree X).symm
  have hcap : ∀ x < n + 2, capM n s.m x = s.m x := fun x hx => by
    rcases (show x = n ∨ x = n + 1 ∨ x < n by omega) with rfl | rfl | hx'
    · simp [capM, hm]
    · simp [capM, hm']
    · simp only [capM, if_neg (show x ≠ n by omega), if_neg (show x ≠ n + 1 by omega), del2,
        if_pos hx', ins2, if_pos (hlow x hx')]
  refine ⟨⟨n, s.m, K₀⟩, hgood, rfl, fun x _ => rfl, ⟨hn, fun x hx => ?_, fun L hL => ?_⟩⟩
  · exact (hcap x (hn ▸ hx)).symm
  -- the families agree on lines that fit
  have hL' : Fit (n + 2) (capM n s.m) L := by
    refine ⟨hn ▸ hL.1, fun x hx => ?_⟩
    rw [hcap x hx]
    exact hL.2 x (by omega)
  obtain ⟨p, c, r, rfl, hp, hfit⟩ := exists_lastPair hp₀ hL'
  have hup : ∀ X : C, s.val (p ++ (X, true) :: (X, false) :: r) =
      (KL.legStep j (⟨n, s.m, K₀⟩ : St C)).val (p ++ (X, true) :: (X, false) :: r) := fun X => by
    show _ = pre (legT j _ n) K₀ _
    rw [← hp, legT_append, pairLeg_up]
    exact (hlift p hp hfit r X).symm
  obtain ⟨X, _ | _⟩ := c
  swap
  · exact hup X
  -- a downward left end: pass to the dual colour
  let M := p ++ (X, false) :: ((Xᘁ : C), false) :: r
  have hd : ∀ u : St C, Good u → u.n = n + 2 → (∀ x < n + 2, u.m x = s.m x) →
      u.val (p ++ (X, false) :: (X, true) :: r) =
        pullW [arrowS (a := (X, true)) (b := ((Xᘁ : C), false)) (p ++ [(X, false)]) r
            (doubleDualBackIso X).inv,
          arrowS (a := (X, false)) (b := ((Xᘁ : C), true)) p (((Xᘁ : C), false) :: r)
            (𝟙 (Xᘁ : C))] u.val (p ++ (X, false) :: (X, true) :: r) := by
    intro u hu hun hum
    have hfx : FitExcept u.n u.m n M := by
      refine ⟨by simp [M]; omega, fun y hy h₀ h₁ => ?_⟩
      rw [hum n (by omega), hm] at h₁
      rw [hun] at hy
      have hy' : y < n := by omega
      rw [hum y (by omega), List.getElem?_append_left (hp.symm ▸ hlow y hy'),
        List.getElem?_append_left (by omega)]
      exact hfit.2 y hy'
    have e := hu.dinat _ _ (turns_reverse X) n (by omega) M hfx (by simp [M, ← hp])
      (by rw [hum n (by omega), hm]; simp [M, ← hp, TangleEnd.flip])
    rw [hum n (by omega), hm] at e
    simp only [M] at e
    have e₁ := arrV_append (a := (X, false)) (b := ((Xᘁ : C), true)) (𝟙 (Xᘁ : C)) u.val p
      (((Xᘁ : C), false) :: r)
    have e₂ := arrV_append (a := ((Xᘁ : C), false)) (b := (X, true)) (doubleDualBackIso X).hom
      u.val (p ++ [(X, false)]) r
    rw [hp] at e₁
    rw [show (p ++ [(X, false)]).length = n + 1 by simp [hp]] at e₂
    have e' := (eq_of_line_eq (show (p ++ [(X, false)]) ++ ((Xᘁ : C), false) :: r =
      p ++ (X, false) :: ((Xᘁ : C), false) :: r by simp) ((e₁.symm.trans e))).trans e₂
    refine Eq.trans ?_ (congrFun (pullW_append [_] [_] u.val) _).symm
    refine Eq.trans ?_ (pullW_congr (show IsPath (p ++ (X, false) :: (X, true) :: r)
      [arrowS (a := (X, true)) (b := ((Xᘁ : C), false)) (p ++ [(X, false)]) r
        (doubleDualBackIso X).inv] ((p ++ [(X, false)]) ++ ((Xᘁ : C), false) :: r) from
      ⟨by simp [arrowS, Slice.src, Generator.src],
        by simp [IsPath, arrowS, Slice.tgt, Generator.tgt]⟩) e').symm
    rw [pullW_run]
    exact eq_of_line_eq (show p ++ (X, false) :: (X, true) :: r =
      (p ++ [(X, false)]) ++ (X, true) :: r by simp)
      (pullW_arrow_id (a := (X, true)) (b := ((Xᘁ : C), false)) _ _
        (doubleDualBackIso X).inv_hom_id _ _ _).symm
  refine (hd s hs hn fun x _ => rfl).trans (Eq.trans (pullW_congr (t := p ++ ((Xᘁ : C), true) ::
    ((Xᘁ : C), false) :: r) ?_ (hup _)) (hd (KL.legStep j ⟨n, s.m, K₀⟩) (hgood.legStep hj) rfl
      fun x hx => ?_).symm)
  · simp [IsPath, arrowS, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  · exact hcap x hx

/-- One more pair respects agreement of states. -/
theorem Eqv.legStep {s s' : St C} (hs : Pairing s.n s.m) (e : Eqv s s') :
    Eqv (KL.legStep j s) (KL.legStep j s') := by
  have hn := e.width
  refine ⟨by show s.n + 2 = s'.n + 2; rw [hn], fun x hx => ?_, fun L hL => ?_⟩
  · change x < s.n + 2 at hx
    change capM s.n s.m x = capM s'.n s'.m x
    rw [← hn]
    unfold capM
    split_ifs
    · rfl
    · rfl
    · rw [e.mate _ (by unfold del2; split_ifs <;> omega)]
  · obtain ⟨p, c, r, rfl, hp, hfit⟩ := exists_lastPair hs hL
    show pre (legT j _ s.n) _ _ = pre (legT j _ s'.n) _ _
    rw [← hn, ← hp, legT_append]
    refine pre_congr _ ?_
    refine eq_of_line_eq (show _ = p ++ (F, true) :: r by simp [Slice.tgt, Generator.tgt]) ?_
    exact e.val_eq _ ((fit_append hs hp _).2 hfit)

/-- A good state with its ends paired with their neighbours is a top state. -/
theorem Good.exists_eqv_top (hj : IsRightDualCoend F j) : ∀ (g : ℕ) {s : St C}, Good s →
    s.n = 2 * g → (∀ i < g, s.m (2 * i) = 2 * i + 1) → ∃ K : Val C, Eqv s (top j g K)
  | 0, s, _, hn, _ => ⟨s.val, hn, fun x hx => absurd (hn ▸ hx) (Nat.not_lt_zero _), fun _ _ => rfl⟩
  | g + 1, s, hs, hn, hm => by
    obtain ⟨s₀, hs₀, hn₀, hm₀, e⟩ := hs.exists_legStep hj (n := 2 * g) (by omega)
      (hm g (by omega))
    obtain ⟨K, eK⟩ := Good.exists_eqv_top hj g hs₀ hn₀ fun i hi => by
      rw [hm₀ _ (by omega)]
      exact hm i (by omega)
    exact ⟨K, e.trans (eK.legStep hs₀.pairing)⟩

end Kirby.KL
