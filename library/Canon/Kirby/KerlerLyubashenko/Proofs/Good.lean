/-
The pieces keep states good.
-/
import Canon.Kirby.KerlerLyubashenko.Proofs.Natural
import Canon.Kirby.KerlerLyubashenko.Proofs.Pairings

/-!
# States stay dinatural

Below each piece the pairing is a pairing again and the family is dinatural along every arc.

## Main results

* `Kirby.KL.Good.step`, `Kirby.KL.Good.run`: goodness goes down.
* `Kirby.KL.Good.exists_isLift`: a closed arc between neighbours factors through the legs.
-/

open CategoryTheory MonoidalCategory Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat
open Lyubashenko.Contraction

noncomputable section

namespace Kirby.KL

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

theorem getElem?_set_of_ne {κ : Type*} {M : List κ} {p y : ℕ} {c : κ} (h : p ≠ y) :
    (M.set p c)[y]? = M[y]? := by
  simp [h]

/-- The line above a crossing. -/
theorem FitExcept.swapAt {κ : Type u} {n i x : ℕ} {m : ℕ → ℕ} {M : List (TangleEnd κ)}
    (hi : i + 1 < n) (hM : FitExcept n (crossM i m) x M) :
    FitExcept n m (Equiv.swap i (i + 1) x) (swapAt M i) := by
  have hl := hM.1
  refine ⟨by rw [length_swapAt]; exact hl, fun y hy hx hmx => ?_⟩
  rw [getElem?_swapAt _ _ _ (by omega), getElem?_swapAt _ _ _ (by omega)]
  have := hM.2 _ (swap_lt hi hy) (fun e => hx (by rw [← e, Equiv.swap_apply_self]))
    (fun e => hmx ((Equiv.swap i (i + 1)).injective e))
  simpa [crossM] using this

/-- The line above a maximum away from its arc. -/
theorem FitExcept.erase2 {κ : Type u} {n i x : ℕ} {m : ℕ → ℕ} {M : List (TangleEnd κ)}
    (hi : i ≤ n) (h₀ : x ≠ i) (h₁ : x ≠ i + 1) (hM : FitExcept (n + 2) (capM i m) x M) :
    FitExcept n m (del2 i x) (erase2 M i) := by
  have hl := hM.1
  refine ⟨by rw [length_erase2 (by omega)]; omega, fun y hy hx hmx => ?_⟩
  rw [getElem?_erase2 (by omega), getElem?_erase2 (by omega)]
  have hy' : ins2 i y < n + 2 := by unfold ins2; split_ifs <;> omega
  have hne := ins2_ne' i y
  have := hM.2 _ hy' (fun e => hx (by rw [← e, del2_ins2']))
    (fun e => hmx (by
      simp only [capM, if_neg h₀, if_neg h₁] at e
      exact ins2_injective i e))
  simpa [capM, hne.1, hne.2, del2_ins2'] using this

theorem endAt_of_getElem? {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {M : List (TangleEnd C)} {p : ℕ} {a : TangleEnd C}
    (hp : M[p]? = some a) : endAt M p = a := by
  simp [endAt, List.getD_eq_getElem?_getD, hp]

/-- The colour of the other end of an arc that is not the given one. -/
theorem getElem?_mate_of_fitExcept {κ : Type u} {n x y : ℕ} {m : ℕ → ℕ} {M : List (TangleEnd κ)}
    (hM : FitExcept n m x M) (hy : y < n) (h : y ≠ x) (h' : y ≠ m x) :
    ∃ c, M[y]? = some c ∧ M[m y]? = some c.flip := by
  obtain ⟨hl, hM⟩ := hM
  have := hM y hy h h'
  refine ⟨M[y]'(by omega), List.getElem?_eq_getElem _, ?_⟩
  rw [this, List.getElem?_eq_getElem (by omega)]
  rfl

/-- The line above a minimum away from which the line below fits. -/
theorem fit_insert2 {κ : Type u} {n i x : ℕ} {m : ℕ → ℕ} (hi : i + 1 < n)
    {M : List (TangleEnd κ)} (hM : FitExcept (n - 2) (cupM i m) x M) {y : ℕ} (hy : y < n - 2)
    (h : m (ins2 i y) = ins2 i (cupM i m y)) (h₀ : y ≠ x) (h₁ : y ≠ cupM i m x)
    (a b : TangleEnd κ) :
    (insert2 M i a b)[m (ins2 i y)]? = (insert2 M i a b)[ins2 i y]?.map TangleEnd.flip := by
  have hl := hM.1
  rw [h, getElem?_insert2 (by omega), getElem?_insert2 (by omega)]
  exact hM.2 y hy h₀ h₁

variable [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F} {h : 𝟭 C ⟶ 𝟭 C}

theorem Good.crossStep {s : St C} (hs : Good s) {i : ℕ} (o : Bool) (hi : i + 1 < s.n) :
    Good (step j α h (.cross i o) s) := by
  refine ⟨hs.pairing.crossM hi, fun a b f f' hf x hx M hM hxa hxb => ?_⟩
  have hl : s.n ≤ M.length := hM.1
  refine (arrV_crossS f s.val o (by omega) hxa).trans (Eq.trans ?_
    (arrV_crossS f' s.val o (by omega) hxb).symm)
  refine pre_congr _ ?_
  rw [tgt_crossS o (by omega)]
  have e : Equiv.swap i (i + 1) (crossM i s.m x) = s.m (Equiv.swap i (i + 1) x) := by
    simp [crossM]
  rw [show (step j α h (.cross i o) s).m x = crossM i s.m x from rfl, e]
  refine hs.dinat f f' hf _ (swap_lt hi hx) _ (hM.swapAt hi) ?_ ?_
  · rw [getElem?_swapAt _ _ _ (by omega), Equiv.swap_apply_self, hxa]
  · rw [getElem?_swapAt _ _ _ (by omega)]
    exact hxb

theorem Good.capStep {s : St C} (hs : Good s) {i : ℕ} (hi : i ≤ s.n) :
    Good (step j α h (.cap i) s) := by
  refine ⟨hs.pairing.capM hi, fun a b f f' hf x hx M hM hxa hxb => ?_⟩
  have hl : s.n + 2 ≤ M.length := hM.1
  change M[capM i s.m x]? = some b.flip at hxb
  change arrV x f (fun L => pre (capS L i) s.val L) M =
    arrV (capM i s.m x) f' (fun L => pre (capS L i) s.val L) M
  by_cases h₀ : x = i
  · subst h₀
    simp only [capM, if_pos] at hxb ⊢
    obtain ⟨l, r, rfl, rfl⟩ := exists_split hxa
    obtain ⟨r, rfl⟩ : ∃ r', r = b.flip :: r' := by
      cases r with
      | nil => simp at hl; omega
      | cons y r => simp at hxb; exact ⟨r, by rw [hxb]⟩
    rw [arrV_pre, capS_append, show l ++ a :: b.flip :: r = (l ++ [a]) ++ b.flip :: r by simp,
      show l.length + 1 = (l ++ [a]).length by simp, arrV_pre,
      show (l ++ [a]) ++ a.flip :: r = l ++ a :: a.flip :: r by simp, capS_append]
    have e := pullW_eq_of_evalEq hf.capL l r (L := l ++ a :: b.flip :: r) (t := l ++ r)
      (t' := l ++ r)
      (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt, arrowS])
      (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt, arrowS])
      s.val
    refine eq_of_line_eq (show (l ++ [a]) ++ b.flip :: r = l ++ a :: b.flip :: r by simp) ?_
    simpa [Slice.whisker, arrowS] using e
  by_cases h₁ : x = i + 1
  · subst h₁
    simp only [capM, if_neg h₀, if_pos] at hxb ⊢
    obtain ⟨l, r, rfl, rfl⟩ := exists_split hxb
    obtain ⟨r, rfl⟩ : ∃ r', r = a :: r' := by
      cases r with
      | nil => simp at hl; omega
      | cons y r => simp at hxa; exact ⟨r, by rw [hxa]⟩
    rw [show l ++ b.flip :: a :: r = (l ++ [b.flip]) ++ a :: r by simp,
      show l.length + 1 = (l ++ [b.flip]).length by simp, arrV_pre,
      show (l ++ [b.flip]) ++ b :: r = l ++ b.flip :: b :: r by simp, capS_append,
      show (l ++ [b.flip]) ++ a :: r = l ++ b.flip :: a :: r by simp, arrV_pre, capS_append]
    have e := pullW_eq_of_evalEq hf.capR l r (L := l ++ b.flip :: a :: r) (t := l ++ r)
      (t' := l ++ r)
      (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt, arrowS])
      (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt, arrowS])
      s.val
    simpa [Slice.whisker, arrowS] using e
  have hd : M[i + 1]? = M[i]?.map TangleEnd.flip := by
    have := hM.2 i (show i < s.n + 2 by omega) (Ne.symm h₀) (fun e => by
      simp only [show (step j α h (.cap i) s).m x = capM i s.m x from rfl, capM, if_neg h₀,
        if_neg h₁] at e
      exact (ins2_ne' i _).1 e.symm)
    simpa [step, capM] using this
  have hq : capM i s.m x = ins2 i (s.m (del2 i x)) := by simp [capM, h₀, h₁]
  rw [hq] at hxb ⊢
  have hdl : del2 i x < s.n := by
    change x < s.n + 2 at hx
    unfold del2; split_ifs <;> omega
  refine (arrV_capS f s.val (by omega) hxa h₀ h₁ hd).trans (Eq.trans ?_
    (arrV_capS f' s.val (by omega) hxb (ins2_ne' i _).1 (ins2_ne' i _).2 hd).symm)
  refine pre_congr _ ?_
  rw [show (capS M i).tgt = erase2 M i by simp [capS, Slice.tgt, Generator.tgt, erase2],
    del2_ins2']
  refine hs.dinat f f' hf _ hdl _ (FitExcept.erase2 hi h₀ h₁ hM) ?_ ?_
  · rw [getElem?_erase2 (by omega), ins2_del2' h₀ h₁, hxa]
  · rw [getElem?_erase2 (by omega), hxb]

theorem Good.ringStep {s : St C} (hs : Good s) {i k : ℕ} (hi : i + k ≤ s.n) :
    Good (step j α h (.ring i k) s) := by
  refine ⟨hs.pairing, fun a b f f' hf x hx M hM hxa hxb => ?_⟩
  have hl : s.n ≤ M.length := hM.1
  refine (arrV_ringS f h s.val (by omega) hxa).trans (Eq.trans ?_
    (arrV_ringS f' h s.val (by omega) hxb).symm)
  refine pre_congr _ ?_
  rw [show (ringS h M i k).tgt = M by
    simp [ringS, Slice.tgt, Generator.tgt, ← List.drop_drop]]
  exact hs.dinat f f' hf x hx M hM hxa hxb

/-- The family in the colour of an arc between neighbours factors through the legs. -/
theorem Good.exists_isLift (hj : IsRightDualCoend F j) {s : St C} (hs : Good s) {i : ℕ}
    (hi : i + 1 < s.n) (hm : s.m i = i + 1) {N : List (TangleEnd C)}
    (hN : s.n - 2 ≤ N.length)
    (hfit : ∀ y < s.n, y ≠ i → y ≠ i + 1 → ∀ c : TangleEnd C,
      (insert2 N i c c.flip)[s.m y]? = (insert2 N i c c.flip)[y]?.map TangleEnd.flip) :
    ∃ H, IsLift j (N.take i) (N.drop i) true s.val H := by
  refine exists_isLift_of_slide hj fun {A B} g => ?_
  have hl : (N.take i).length = i := by simp; omega
  simp only [hl, if_true]
  have key := hs.dinat (a := (A, true)) (b := (B, true)) g (rightAdjointMate g) (turns_arrow g) i
    (by omega) (N.take i ++ (A, true) :: (B, false) :: N.drop i)
  rw [hm] at key
  refine key ⟨by simp; omega, fun y hy h₀ h₁ => ?_⟩ ?_ ?_
  · have h₁' : y ≠ i + 1 := hm ▸ h₁
    have hy₂ : s.m y ≠ i ∧ s.m y ≠ i + 1 := by
      constructor <;> intro e <;> have h' := hs.pairing.inv y hy <;> rw [e] at h'
      · exact h₁' (h'.symm.trans hm)
      · have := hs.pairing.inv i (by omega)
        rw [hm, h'] at this
        exact h₀ this
    have e := hfit y hy h₀ h₁' (A, true)
    have hins : ∀ z, z ≠ i → z ≠ i + 1 → ∀ a b : TangleEnd C,
        (N.take i ++ a :: b :: N.drop i)[z]? = N[del2 i z]? := by
      intro z hz hz' a b
      conv_lhs => rw [← ins2_del2' hz hz']
      exact getElem?_insert2 (by omega) a b _
    rw [hins _ hy₂.1 hy₂.2, hins _ h₀ h₁']
    rw [show insert2 N i (A, true) (TangleEnd.flip (A, true)) =
      N.take i ++ (A, true) :: (TangleEnd.flip (A, true)) :: N.drop i from rfl, hins _ hy₂.1 hy₂.2,
      hins _ h₀ h₁'] at e
    exact e
  · exact getElem?_insert2_left (by omega) _ _
  · exact getElem?_insert2_right (by omega) _ _

theorem Good.cupStep (hj : IsRightDualCoend F j) {s : St C} (hs : Good s) {i : ℕ}
    (hi : i + 1 < s.n) : Good (step j α h (.cup i) s) := by
  have hp := hs.pairing.cupM hi
  refine ⟨hp, fun a b f f' hf x hx M hM hxa hxb => ?_⟩
  change x < s.n - 2 at hx
  change FitExcept (s.n - 2) (cupM i s.m) x M at hM
  change M[cupM i s.m x]? = some b.flip at hxb
  have hl := hM.1
  have hiM : i ≤ M.length := by omega
  have hx' := ins2_lt hi hx
  have hq := hp.lt x hx
  have hqx : cupM i s.m x ≠ x := hp.ne x hx
  have hqq : cupM i s.m (cupM i s.m x) = x := hp.inv x hx
  change arrV x f (if s.m i = i + 1 then closeV j α i true s.val
      else fun L => pre (cupS L i (joinEnd i s.m L)) s.val L) M =
    arrV (cupM i s.m x) f' (if s.m i = i + 1 then closeV j α i true s.val
      else fun L => pre (cupS L i (joinEnd i s.m L)) s.val L) M
  by_cases hc : s.m i = i + 1
  · rw [if_pos hc]
    have hc' : s.m (i + 1) = i := by
      have := hs.pairing.inv i (by omega)
      rwa [hc] at this
    have hthrough : ∀ y < s.n - 2, s.m (ins2 i y) = ins2 i (cupM i s.m y) := fun y hy => by
      rcases cupM_cases hs.pairing hi hy with e | ⟨-, e, -⟩ | ⟨-, e, -⟩
      · exact e
      · exact absurd (hc.symm.trans e).symm (ins2_ne' i y).2
      · exact absurd (hc'.symm.trans e).symm (ins2_ne' i y).1
    have hlift : ∀ (p : ℕ) (c : TangleEnd C), (M.set p c).length = M.length →
        (∀ y < s.n - 2, (M.set p c)[cupM i s.m y]? = (M.set p c)[y]?.map TangleEnd.flip) →
        ∃ H, IsLift j ((M.set p c).take i) ((M.set p c).drop i) true s.val H := by
      intro p c hlen hall
      refine Good.exists_isLift hj hs hi hc (by omega) fun y hy h₀ h₁ d => ?_
      obtain ⟨z, hz, rfl⟩ : ∃ z < s.n - 2, y = ins2 i z :=
        ⟨del2 i y, del2_lt hi hy h₀ h₁, (ins2_del2' h₀ h₁).symm⟩
      rw [hthrough z hz, getElem?_insert2 (by omega), getElem?_insert2 (by omega)]
      exact hall z hz
    refine (arrV_closeV hj f s.val true hiM hxa (hlift x b (by simp) fun y hy => ?_)).trans
      (Eq.trans ?_ (arrV_closeV hj f' s.val true hiM hxb
        (hlift _ a.flip (by simp) fun y hy => ?_)).symm)
    · by_cases h₀ : y = x
      · subst h₀
        rw [getElem?_set_of_ne hqx.symm, hxb, List.getElem?_set]
        simp; omega
      by_cases h₁ : y = cupM i s.m x
      · subst h₁
        rw [hqq, getElem?_set_of_ne hqx.symm, hxb, List.getElem?_set]
        simp; omega
      · rw [getElem?_set_of_ne, getElem?_set_of_ne (Ne.symm h₀)]
        · exact hM.2 y hy h₀ h₁
        · exact fun e => h₁ (by rw [e, hp.inv y hy])
    · refine closeV_congr i true fun X => ?_
      rw [pairLine_self]
      change arrV (ins2 i x) f s.val (insert2 M i (X, true) (TangleEnd.flip (X, true))) =
        arrV (ins2 i (cupM i s.m x)) f' s.val (insert2 M i (X, true) (TangleEnd.flip (X, true)))
      rw [← hthrough x hx]
      refine hs.dinat f f' hf _ hx' _ ⟨by rw [length_insert2 hiM]; omega, fun y hy h₀ h₁ => ?_⟩
        (by rw [getElem?_insert2 hiM, hxa]) (by rw [hthrough x hx, getElem?_insert2 hiM, hxb])
      by_cases e₀ : y = i
      · subst e₀
        rw [hc, getElem?_insert2_left hiM, getElem?_insert2_right hiM]; rfl
      by_cases e₁ : y = i + 1
      · subst e₁
        rw [hc', getElem?_insert2_left hiM, getElem?_insert2_right hiM]; rfl
      obtain ⟨z, hz, rfl⟩ : ∃ z < s.n - 2, y = ins2 i z :=
        ⟨del2 i y, del2_lt hi hy e₀ e₁, (ins2_del2' e₀ e₁).symm⟩
      exact fit_insert2 hi hM hz (hthrough z hz) (fun e => h₀ (by rw [e]))
        (fun e => h₁ (by rw [e, hthrough x hx])) _ _
    · by_cases h₀ : y = x
      · subst h₀
        rw [getElem?_set_of_ne hqx, hxa, List.getElem?_set]
        simp; omega
      by_cases h₁ : y = cupM i s.m x
      · subst h₁
        rw [hqq, getElem?_set_of_ne hqx, hxa, List.getElem?_set]
        simp; omega
      · rw [getElem?_set_of_ne, getElem?_set_of_ne (Ne.symm h₁)]
        · exact hM.2 y hy h₀ h₁
        · exact fun e => h₀ ((hp.inv y hy).symm.trans ((congrArg _ e.symm).trans hqq))
  rw [if_neg hc]
  have hi' : i < s.n := by omega
  have hmi : s.m i ≠ i := hs.pairing.ne i hi'
  -- the colour at the minimum decides the slice
  have key : ∀ {p : ℕ} {c d : TangleEnd C} (g : endObject id c ⟶ endObject id d) (e : TangleEnd C),
      M[p]? = some c → joinEnd i s.m (M.set p d) = e →
      arrV p g (fun L => pre (cupS L i (joinEnd i s.m L)) s.val L) M =
        pre (cupS M i e) (arrV (ins2 i p) g s.val) M := by
    intro p c d g e hp he
    refine Eq.trans (arrV_congr g (K' := fun L => pre (cupS L i e) s.val L) hp ?_)
      (arrV_cupS g _ e hiM hp)
    simp only [he]
  have htgt : ∀ e : TangleEnd C, (cupS M i e).tgt = insert2 M i e e.flip := fun e => by
    simp [cupS, Slice.tgt, Generator.tgt, insert2]
  -- arcs other than those through the minimum fit above it
  have hrest : ∀ (c d : TangleEnd C) (y : ℕ), y < s.n → y ≠ i → y ≠ i + 1 → s.m y ≠ i →
      s.m y ≠ i + 1 → del2 i y ≠ x → del2 i y ≠ cupM i s.m x →
      (insert2 M i c d)[s.m y]? = (insert2 M i c d)[y]?.map TangleEnd.flip := by
    intro c d y hy h₀ h₁ h₂ h₃ h₄ h₅
    obtain ⟨z, hz, rfl⟩ : ∃ z < s.n - 2, y = ins2 i z :=
      ⟨del2 i y, del2_lt hi hy h₀ h₁, (ins2_del2' h₀ h₁).symm⟩
    rw [del2_ins2'] at h₄ h₅
    refine fit_insert2 hi hM hz ?_ h₄ h₅ _ _
    rcases cupM_cases hs.pairing hi hz with e | ⟨e, -, -⟩ | ⟨e, -, -⟩
    · exact e
    · exact absurd e h₂
    · exact absurd e h₃
  rcases cupM_cases hs.pairing hi hx with hr | ⟨hr, hmi', hmi₁⟩ | ⟨hr, hmi₁, hmi'⟩
  · -- the arc is beside the minimum
    have hpx : del2 i (s.m i) ≠ x := fun e => by
      have h' := hs.pairing.inv i hi'
      rw [← ins2_del2' hmi hc, e, hr] at h'
      exact (ins2_ne' i _).1 h'
    have hpq : del2 i (s.m i) ≠ cupM i s.m x := fun e => by
      have h' := hs.pairing.inv i hi'
      rw [← ins2_del2' hmi hc, e, ← hr, hs.pairing.inv _ hx'] at h'
      exact (ins2_ne' i _).1 h'
    obtain ⟨c, hc₀, hc₁⟩ : ∃ c, M[del2 i (s.m i)]? = some c ∧
        M[cupM i s.m (del2 i (s.m i))]? = some c.flip :=
      getElem?_mate_of_fitExcept hM (del2_lt hi (hs.pairing.lt i hi') hmi hc) hpx hpq
    have hjoin : ∀ p d, p ≠ del2 i (s.m i) → joinEnd i s.m (M.set p d) = c.flip := fun p d hpd => by
      rw [joinEnd, endAt_of_getElem? (by rw [getElem?_set_of_ne hpd, hc₀])]
    refine (key f c.flip hxa (hjoin x b hpx.symm)).trans (Eq.trans ?_
      (key f' c.flip hxb (hjoin _ a.flip hpq.symm)).symm)
    refine pre_congr _ ?_
    rw [htgt, ← hr]
    refine hs.dinat f f' hf _ hx' _ ⟨by rw [length_insert2 hiM]; omega, fun y hy h₀ h₁ => ?_⟩
      (by rw [getElem?_insert2 hiM, hxa]) (by rw [hr, getElem?_insert2 hiM, hxb])
    -- the ends at the minimum carry the colour of their arc
    have hi₁ : s.m (i + 1) ≠ i := fun e => hc ((congrArg s.m e.symm).trans (hs.pairing.inv _ hi))
    have hmi₁ : s.m (i + 1) ≠ i + 1 := hs.pairing.ne _ hi
    have hc₂ : M[del2 i (s.m (i + 1))]? = some c.flip := by
      have hz := del2_lt hi (hs.pairing.lt i hi') hmi hc
      rw [← hc₁]
      congr 1
      rcases cupM_cases hs.pairing hi hz with e | ⟨e, -, e'⟩ | ⟨e, -, -⟩
      · rw [ins2_del2' hmi hc, hs.pairing.inv i hi'] at e
        exact absurd e.symm (ins2_ne' i _).1
      · rw [e', del2_ins2']
      · rw [ins2_del2' hmi hc, hs.pairing.inv i hi'] at e
        omega
    by_cases e₀ : y = i
    · subst e₀
      rw [getElem?_insert2_left hiM]
      conv_lhs => rw [← ins2_del2' hmi hc, getElem?_insert2 hiM, hc₀]
      simp
    by_cases e₁ : y = i + 1
    · subst e₁
      rw [getElem?_insert2_right hiM]
      conv_lhs => rw [← ins2_del2' hi₁ hmi₁, getElem?_insert2 hiM, hc₂]
      simp
    by_cases e₂ : s.m y = i
    · rw [e₂, getElem?_insert2_left hiM,
        show y = ins2 i (del2 i (s.m i)) by
          rw [(congrArg s.m e₂.symm).trans (hs.pairing.inv y hy), ins2_del2' e₀ e₁],
        getElem?_insert2 hiM, hc₀]
      simp
    by_cases e₃ : s.m y = i + 1
    · rw [e₃, getElem?_insert2_right hiM,
        show y = ins2 i (del2 i (s.m (i + 1))) by
          rw [(congrArg s.m e₃.symm).trans (hs.pairing.inv y hy), ins2_del2' e₀ e₁],
        getElem?_insert2 hiM, hc₂]
      simp
    refine hrest _ _ y hy e₀ e₁ e₂ e₃ (fun e => h₀ ?_) (fun e => h₁ ?_)
    · rw [← e, ins2_del2' e₀ e₁]
    · rw [hr, ← e, ins2_del2' e₀ e₁]
  all_goals
    have hqi : ins2 i (cupM i s.m x) < s.n := ins2_lt hi hq
  · -- the arc through the left end of the minimum
    have hpx : del2 i (s.m i) = x := by rw [hmi', del2_ins2']
    have hL : joinEnd i s.m (M.set x b) = b.flip := by
      rw [joinEnd, endAt_of_getElem? (a := b) (by rw [hpx, List.getElem?_set]; simp; omega)]
    have hR : joinEnd i s.m (M.set (cupM i s.m x) a.flip) = a.flip := by
      rw [joinEnd, endAt_of_getElem? (a := a) (by rw [hpx, getElem?_set_of_ne hqx, hxa])]
    refine (key f _ hxa hL).trans (Eq.trans ?_ (key f' _ hxb hR).symm)
    have hline : ∀ e : TangleEnd C, ∀ y < s.n, y ≠ i → y ≠ i + 1 → y ≠ ins2 i x →
        y ≠ ins2 i (cupM i s.m x) →
        (insert2 M i e e.flip)[s.m y]? = (insert2 M i e e.flip)[y]?.map TangleEnd.flip := by
      intro e y hy h₀ h₁ h₂ h₃
      refine hrest _ _ y hy h₀ h₁ (fun e₂ => h₂ ?_) (fun e₂ => h₃ ?_) (fun e₂ => h₂ ?_)
        (fun e₂ => h₃ ?_)
      · rw [← hmi', ← e₂, hs.pairing.inv y hy]
      · rw [← hmi₁, ← e₂, hs.pairing.inv y hy]
      · rw [← e₂, ins2_del2' h₀ h₁]
      · rw [← e₂, ins2_del2' h₀ h₁]
    have s₁ : pre (cupS M i b.flip) (arrV (ins2 i x) f s.val) M =
        pre (cupS M i b.flip) (arrV i f' s.val) M := by
      refine pre_congr _ ?_
      rw [htgt]
      have hd := hs.dinat f f' hf (ins2 i x) hx' (insert2 M i b.flip b.flip.flip)
        ⟨by rw [length_insert2 hiM]; omega, fun y hy h₀ h₁ => ?_⟩
        (by rw [getElem?_insert2 hiM, hxa]) (by rw [hr, getElem?_insert2_left hiM])
      · rwa [hr] at hd
      · rw [hr] at h₁
        by_cases e₁ : y = i + 1
        · subst e₁
          rw [hmi₁, getElem?_insert2 hiM, getElem?_insert2_right hiM, hxb]
          simp
        by_cases e₂ : y = ins2 i (cupM i s.m x)
        · subst e₂
          rw [← hmi₁, hs.pairing.inv _ hi, hmi₁, getElem?_insert2 hiM,
            getElem?_insert2_right hiM, hxb]
          simp
        exact hline _ y hy h₁ e₁ h₀ e₂
    have s₂ : pre (cupS M i a.flip) (arrV (i + 1) f s.val) M =
        pre (cupS M i a.flip) (arrV (ins2 i (cupM i s.m x)) f' s.val) M := by
      refine pre_congr _ ?_
      rw [htgt, ← hmi₁]
      refine hs.dinat f f' hf (i + 1) hi (insert2 M i a.flip a.flip.flip)
        ⟨by rw [length_insert2 hiM]; omega, fun y hy h₀ h₁ => ?_⟩
        (by rw [getElem?_insert2_right hiM, TangleEnd.flip_flip])
        (by rw [hmi₁, getElem?_insert2 hiM, hxb])
      rw [hmi₁] at h₁
      by_cases e₁ : y = i
      · subst e₁
        rw [hmi', getElem?_insert2 hiM, getElem?_insert2_left hiM, hxa]
        simp
      by_cases e₂ : y = ins2 i x
      · subst e₂
        rw [hr, getElem?_insert2 hiM, getElem?_insert2_left hiM, hxa]
        simp
      exact hline _ y hy e₁ h₀ e₂ h₁
    refine s₁.trans (Eq.trans ?_ s₂)
    refine (pre_arrV f' s.val (cupS M i b.flip) (L := M) (l := M.take i)
        (r := b.flip.flip :: M.drop i) (by simp [cupS, Slice.src, Generator.src])
        (by simp [cupS, Slice.tgt, Generator.tgt]) (by simp; omega)).trans
      (Eq.trans ?_ (pre_arrV f s.val (cupS M i a.flip) (L := M) (l := M.take i ++ [a.flip])
        (r := M.drop i) (by simp [cupS, Slice.src, Generator.src])
        (by simp [cupS, Slice.tgt, Generator.tgt]) (by simp; omega)).symm)
    have e := pullW_eq_of_evalEq (same_symm hf.cupR) (M.take i) (M.drop i)
      (L := M) (t := M.take i ++ a.flip :: b :: M.drop i)
      (t' := M.take i ++ a.flip :: b :: M.drop i)
      (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt, arrowS])
      (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt, arrowS])
      s.val
    simpa [Slice.whisker, cupS, arrowS] using e
  · -- the arc through the right end of the minimum
    have hpq : del2 i (s.m i) = cupM i s.m x := by rw [hmi', del2_ins2']
    have hL : joinEnd i s.m (M.set x b) = b := by
      rw [joinEnd, endAt_of_getElem? (a := b.flip)
        (by rw [hpq, getElem?_set_of_ne hqx.symm, hxb]), TangleEnd.flip_flip]
    have hR : joinEnd i s.m (M.set (cupM i s.m x) a.flip) = a := by
      rw [joinEnd, endAt_of_getElem? (a := a.flip)
        (by rw [hpq, List.getElem?_set]; simp; omega), TangleEnd.flip_flip]
    refine (key f _ hxa hL).trans (Eq.trans ?_ (key f' _ hxb hR).symm)
    have hline : ∀ e : TangleEnd C, ∀ y < s.n, y ≠ i → y ≠ i + 1 → y ≠ ins2 i x →
        y ≠ ins2 i (cupM i s.m x) →
        (insert2 M i e e.flip)[s.m y]? = (insert2 M i e e.flip)[y]?.map TangleEnd.flip := by
      intro e y hy h₀ h₁ h₂ h₃
      refine hrest _ _ y hy h₀ h₁ (fun e₂ => h₃ ?_) (fun e₂ => h₂ ?_) (fun e₂ => h₂ ?_)
        (fun e₂ => h₃ ?_)
      · rw [← hmi', ← e₂, hs.pairing.inv y hy]
      · rw [← hmi₁, ← e₂, hs.pairing.inv y hy]
      · rw [← e₂, ins2_del2' h₀ h₁]
      · rw [← e₂, ins2_del2' h₀ h₁]
    have s₁ : pre (cupS M i b) (arrV (ins2 i x) f s.val) M =
        pre (cupS M i b) (arrV (i + 1) f' s.val) M := by
      refine pre_congr _ ?_
      rw [htgt]
      have hd := hs.dinat f f' hf (ins2 i x) hx' (insert2 M i b b.flip)
        ⟨by rw [length_insert2 hiM]; omega, fun y hy h₀ h₁ => ?_⟩
        (by rw [getElem?_insert2 hiM, hxa]) (by rw [hr, getElem?_insert2_right hiM])
      · rwa [hr] at hd
      · rw [hr] at h₁
        by_cases e₁ : y = i
        · subst e₁
          rw [hmi', getElem?_insert2 hiM, getElem?_insert2_left hiM, hxb]
          rfl
        by_cases e₂ : y = ins2 i (cupM i s.m x)
        · subst e₂
          rw [← hmi', hs.pairing.inv _ hi', hmi', getElem?_insert2 hiM,
            getElem?_insert2_left hiM, hxb]
          simp
        exact hline _ y hy e₁ h₁ h₀ e₂
    have s₂ : pre (cupS M i a) (arrV i f s.val) M =
        pre (cupS M i a) (arrV (ins2 i (cupM i s.m x)) f' s.val) M := by
      refine pre_congr _ ?_
      rw [htgt, ← hmi']
      refine hs.dinat f f' hf i hi' (insert2 M i a a.flip)
        ⟨by rw [length_insert2 hiM]; omega, fun y hy h₀ h₁ => ?_⟩
        (by rw [getElem?_insert2_left hiM]) (by rw [hmi', getElem?_insert2 hiM, hxb])
      rw [hmi'] at h₁
      by_cases e₁ : y = i + 1
      · subst e₁
        rw [hmi₁, getElem?_insert2 hiM, getElem?_insert2_right hiM, hxa]
        simp
      by_cases e₂ : y = ins2 i x
      · subst e₂
        rw [hr, getElem?_insert2 hiM, getElem?_insert2_right hiM, hxa]
        rfl
      exact hline _ y hy h₀ e₁ e₂ h₁
    refine s₁.trans (Eq.trans ?_ s₂)
    refine (pre_arrV f' s.val (cupS M i b) (L := M) (l := M.take i ++ [b])
        (r := M.drop i) (by simp [cupS, Slice.src, Generator.src])
        (by simp [cupS, Slice.tgt, Generator.tgt]) (by simp; omega)).trans
      (Eq.trans ?_ (pre_arrV f s.val (cupS M i a) (L := M) (l := M.take i)
        (r := a.flip :: M.drop i) (by simp [cupS, Slice.src, Generator.src])
        (by simp [cupS, Slice.tgt, Generator.tgt]) (by simp; omega)).symm)
    have e := pullW_eq_of_evalEq (same_symm hf.cupL) (M.take i) (M.drop i)
      (L := M) (t := M.take i ++ b :: a.flip :: M.drop i)
      (t' := M.take i ++ b :: a.flip :: M.drop i)
      (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt, arrowS])
      (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt, arrowS])
      s.val
    simpa [Slice.whisker, cupS, arrowS] using e

/-- Goodness goes down through a piece. -/
theorem Good.step (hj : IsRightDualCoend F j) {s : St C} (hs : Good s) :
    ∀ {x : Op}, x.Ok s.n → Good (step j α h x s)
  | .cross _ o, hx => hs.crossStep o hx
  | .cap _, hx => hs.capStep hx
  | .cup _, hx => hs.cupStep hj hx
  | .ring _ _, hx => hs.ringStep hx

/-- Goodness goes down through a word. -/
theorem Good.run (hj : IsRightDualCoend F j) : ∀ {w : List Op} {s : St C}, Good s → OkW w s.n →
    Good (run j α h w s)
  | [], _, hs, _ => hs
  | x :: w, s, hs, hw => by
    refine (Good.run hj (w := w) hs hw.2).step hj ?_
    rw [n_run]
    exact hw.1

end Kirby.KL
