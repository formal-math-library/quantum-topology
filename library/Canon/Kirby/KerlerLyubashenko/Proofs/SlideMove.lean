/-
Slides of a strand over a closed component act alike.
-/
import Canon.Kirby.KerlerLyubashenko.Proofs.Band
import Canon.Kirby.KerlerLyubashenko.Proofs.BundleKink
import Canon.Kirby.KerlerLyubashenko.Proofs.Exchange
import Canon.Kirby.KerlerLyubashenko.Proofs.SlideCore

/-!
# Slides

A loop to the left of a strand, and the loop with a parallel copy joined to the strand by a band,
act alike when the words of the loop and of the doubled loop carry one bundle to another along the
coupons of a band.

## Main results

* `Kirby.KL.eqv_slide`: the slide on the level of states.
-/

open CategoryTheory MonoidalCategory Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat
open Lyubashenko.Contraction

noncomputable section

namespace Kirby.KL

universe v u

/-- Pairings below a minimum followed by a maximum at one place. -/
theorem capM_cupM {n i x : ℕ} {m : ℕ → ℕ} (hm : Pairing n m) (hi : i + 1 < n) (hne : m i ≠ i + 1)
    (hx : x < n) :
    capM i (cupM i m) x = if x = i then i + 1 else if x = i + 1 then i else
      if m x = i then m (i + 1) else if m x = i + 1 then m i else m x := by
  by_cases h₀ : x = i
  · simp [capM, h₀]
  by_cases h₁ : x = i + 1
  · simp [capM, h₁]
  have hinv := hm.inv x hx
  rw [capM, if_neg h₀, if_neg h₁, if_neg h₀, if_neg h₁, cupM, ins2_del2' h₀ h₁]
  have hi₀ := hm.inv i (by omega)
  have hi₁ := hm.inv (i + 1) hi
  have a := hm.ne i (by omega)
  have b := hm.ne (i + 1) hi
  split_ifs with e e'
  · refine ins2_del2' (fun q => ?_) b
    rw [q] at hi₁
    omega
  · exact ins2_del2' a hne
  · exact ins2_del2' e e'

theorem spreadPos_two (p x : ℕ) :
    spreadPos 2 p 0 x = if x ≤ p then x else x + 2 := by
  unfold spreadPos
  split_ifs <;> omega

/-- The pairings below the two sides of a slide agree. -/
theorem mate_slide {n y x : ℕ} {m mk : ℕ → ℕ} (hm : Pairing (n + 2) m) (hk : Pairing (n + 4) mk)
    (hy : y < n) (h₁ : m y = y + 1) (hb₀ : mk y = y + 3) (hb₁ : mk (y + 1) = y + 2)
    (hmate : ∀ z < n + 2, Beside y 0 z → mk (spreadPos 2 y 0 z) = spreadPos 2 y 0 (m z))
    (hx : x < n) :
    cupM y (cupM (y + 1) (capM (y + 3) (cupM (y + 3) mk))) x = cupM y m x := by
  have h₂ : m (y + 1) = y := by rw [← h₁, hm.inv y (by omega)]
  have hne : mk (y + 3) ≠ y + 4 := by
    rw [← hb₀, hk.inv y (by omega)]
    omega
  have hb₃ : mk (y + 3) = y := by rw [← hb₀, hk.inv y (by omega)]
  have hb₂ : mk (y + 2) = y + 1 := by rw [← hb₁, hk.inv (y + 1) (by omega)]
  -- away from the loop the pairing is that of the loop's side
  have hout : ∀ z < n + 2, z ≠ y → z ≠ y + 1 → m z ≠ y ∧ m z ≠ y + 1 := fun z hz a b =>
    ⟨fun e => b (by rw [← hm.inv z hz, e, h₁]), fun e => a (by rw [← hm.inv z hz, e, h₂])⟩
  obtain ⟨hs₀, hs₁⟩ := hout (y + 2) (by omega) (by omega) (by omega)
  have hs₂ := hm.ne (y + 2) (by omega)
  have hP : ∀ u < n + 4, capM (y + 3) (cupM (y + 3) mk) u = if u = y + 3 then y + 4 else
      if u = y + 4 then y + 3 else if mk u = y + 3 then mk (y + 4) else
        if mk u = y + 4 then mk (y + 3) else mk u := fun u hu =>
    capM_cupM hk (by omega) hne hu
  have hK : ∀ z < n + 2, z ≠ y → z ≠ y + 1 →
      mk (if z ≤ y then z else z + 2) = if m z ≤ y then m z else m z + 2 := fun z hz a b => by
    have := hmate z hz ⟨a, by omega⟩
    simpa only [spreadPos_two] using this
  -- the pairing after the band and the inner loop
  have hQy : cupM (y + 1) (capM (y + 3) (cupM (y + 3) mk)) y = m (y + 2) := by
    have e : capM (y + 3) (cupM (y + 3) mk) y = if m (y + 2) ≤ y then m (y + 2) else m (y + 2) + 2
        := by
      rw [hP y (by omega), if_neg (by omega), if_neg (by omega), if_pos hb₀, ← hK (y + 2)
        (by omega) (by omega) (by omega), if_neg (by omega)]
    rw [cupM, show ins2 (y + 1) y = y by simp [ins2], e, if_neg (by split_ifs <;> omega),
      if_neg (by split_ifs <;> omega)]
    unfold del2
    split_ifs <;> omega
  have hQ₁ : cupM (y + 1) (capM (y + 3) (cupM (y + 3) mk)) (y + 1) = y + 2 := by
    rw [cupM, show ins2 (y + 1) (y + 1) = y + 3 by simp [ins2], hP (y + 3) (by omega), if_pos rfl,
      if_neg (by omega), if_neg (by omega)]
    simp [del2]
  have hQ : ∀ z < n + 2, z ≠ y → z ≠ y + 1 →
      cupM (y + 1) (capM (y + 3) (cupM (y + 3) mk)) z =
        if z = y + 2 then y + 1 else if m z = y + 2 then y else m z := by
    intro z hz a b
    obtain ⟨c, d⟩ := hout z hz a b
    have hins : ins2 (y + 1) z = if z ≤ y then z else z + 2 := by
      unfold ins2; split_ifs <;> omega
    have hlt : (if z ≤ y then z else z + 2) < n + 4 := by split_ifs <;> omega
    have e : capM (y + 3) (cupM (y + 3) mk) (if z ≤ y then z else z + 2) =
        if z = y + 2 then y + 3 else
          if m z = y + 2 then y else if m z ≤ y then m z else m z + 2 := by
      have k := hK z hz a b
      rw [hP _ hlt, k]
      by_cases hz₂ : z = y + 2
      · subst hz₂
        simp
      have e₁ : (if z ≤ y then z else z + 2) ≠ y + 3 ∧ (if z ≤ y then z else z + 2) ≠ y + 4 := by
        split_ifs <;> omega
      rw [if_neg e₁.1, if_neg e₁.2, if_neg hz₂]
      by_cases hq : m z = y + 2
      · rw [if_pos hq, hq, if_neg (show ¬ y + 2 ≤ y by omega),
          if_neg (show ¬ y + 2 + 2 = y + 3 by omega), if_pos rfl, hb₃]
      · have e₂ : (if m z ≤ y then m z else m z + 2) ≠ y + 3 ∧
            (if m z ≤ y then m z else m z + 2) ≠ y + 4 := by
          split_ifs <;> omega
        rw [if_neg e₂.1, if_neg e₂.2, if_neg hq]
    rw [cupM, hins, e]
    by_cases hz₂ : z = y + 2
    · simp [hz₂, del2]
    by_cases hq : m z = y + 2
    · rw [if_neg hz₂, if_pos hq, if_neg (show ¬ y = y + 1 by omega),
        if_neg (show ¬ y = y + 1 + 1 by omega), if_neg hz₂, if_pos hq]
      simp [del2]
    have e₂ : (if m z ≤ y then m z else m z + 2) ≠ y + 1 ∧
        (if m z ≤ y then m z else m z + 2) ≠ y + 1 + 1 := by
      split_ifs <;> omega
    rw [if_neg hz₂, if_neg hq, if_neg e₂.1, if_neg e₂.2, if_neg hz₂, if_neg hq]
    unfold del2
    split_ifs <;> omega
  have hz : ins2 y x < n + 2 ∧ ins2 y x ≠ y ∧ ins2 y x ≠ y + 1 := by
    unfold ins2; split_ifs <;> omega
  obtain ⟨hz, a, b⟩ := hz
  obtain ⟨c, d⟩ := hout _ hz a b
  show del2 y _ = del2 y _
  rw [hQ _ hz a b, hQy, hQ₁, if_neg c, if_neg d]
  have hinv := hm.inv _ hz
  generalize ins2 y x = z at hinv hz a b c d ⊢
  by_cases hz₂ : z = y + 2
  · subst hz₂
    simp
  by_cases hq : m z = y + 2
  · simp [hz₂, hq]
  · simp [hz₂, hq, c, d]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F} {h : 𝟭 C ⟶ 𝟭 C}

/-- **The slide of states.**  When a state with a band and its return corresponds to a state with
a loop at the same place for every colour of the band, joining the band to the strand on the right
and closing the inner loop gives what closing the loop gives. -/
theorem eqv_slide (hj : IsRightDualCoend F j) (habs : IsAbsorbing j α) {n y : ℕ} {Sk S₁ : St C}
    (hk : Good Sk) (h₁ : Good S₁) (hn : S₁.n = n + 2) (hy : y < n)
    (hT : ∀ (c : TangleEnd C) (U : C), Trans (bandBundle c U) y 0 Sk S₁) :
    Eqv (run j α h [.cup y] S₁)
      (run j α h [.cup y, .cup (y + 1), .cap (y + 3), .cup (y + 3)] Sk) := by
  have hT₀ := hT noEnd (𝟙_ C)
  have hw : Sk.n = n + 4 := by
    have := hT₀.width
    simp [bandBundle] at this
    omega
  have hm₁ : Pairing (n + 2) S₁.m := hn ▸ h₁.pairing
  have hmk : Pairing (n + 4) Sk.m := hw ▸ hk.pairing
  have e₁ : S₁.m y = y + 1 := by simpa using hT₀.mate_one
  have b₀ : Sk.m y = y + 3 := by simpa [bandBundle] using hT₀.mate_bundle 0 (by simp [bandBundle])
  have b₁ : Sk.m (y + 1) = y + 2 := by
    simpa [bandBundle] using hT₀.mate_bundle 1 (by simp [bandBundle])
  have hmate : ∀ z < n + 2, Beside y 0 z → Sk.m (spreadPos 2 y 0 z) = spreadPos 2 y 0 (S₁.m z) :=
    fun z hz hb => by simpa [bandBundle] using hT₀.mate z (hn ▸ hz) hb
  have hmeq := fun x (hx : x < n) => mate_slide hm₁ hmk hy e₁ b₀ b₁ hmate hx
  refine ⟨?_, fun x hx => ?_, fun L hL => ?_⟩
  · simp [n_run, widthW, Op.width]
    omega
  · simp [n_run, widthW, Op.width, hn] at hx
    exact (hmeq x hx).symm
  change Fit (S₁.n - 2) (cupM y S₁.m) L at hL
  rw [hn, Nat.add_sub_cancel] at hL
  have hLl := hL.1
  obtain ⟨l, r, hlr, hy'⟩ := exists_split (L := L) (p := y)
    (List.getElem?_eq_getElem (show y < L.length by omega))
  generalize L[y]'(by omega) = c at hlr
  subst hlr
  subst hy'
  have hK : (run j α h [.cup l.length] S₁).val = closeV j α l.length true S₁.val := val_cup_close e₁
  -- the state below the band
  have hb₃ : Sk.m (l.length + 3) = l.length := by rw [← b₀, hmk.inv l.length (by omega)]
  have hne : Sk.m (l.length + 3) ≠ l.length + 3 + 1 := by omega
  let P := run j α h [.cap (l.length + 3), .cup (l.length + 3)] Sk
  have hPm : P.m = capM (l.length + 3) (cupM (l.length + 3) Sk.m) := rfl
  have hP₁ : P.m (l.length + 1) = l.length + 1 + 1 := by
    rw [hPm, capM_cupM hmk (by omega) hne (by omega), if_neg (by omega), if_neg (by omega), b₁,
      if_neg (by omega), if_neg (by omega)]
  let Q := step j α h (.cup (l.length + 1)) P
  have hQm : Q.m l.length ≠ l.length + 1 ∧ del2 l.length (Q.m l.length) < n ∧
      (l ++ c :: r)[del2 l.length (Q.m l.length)]? = some c.flip := by
    have e := hmeq l.length hy
    have hQy : Q.m l.length = cupM (l.length + 1) (capM (l.length + 3) (cupM (l.length + 3) Sk.m))
        l.length := rfl
    have h2 : S₁.m (l.length + 2) ≠ l.length ∧ S₁.m (l.length + 2) ≠ l.length + 1 := by
      constructor <;> intro a <;> have := hm₁.inv (l.length + 2) (by omega) <;> rw [a] at this
      · omega
      · rw [← e₁, hm₁.inv l.length (by omega)] at this
        omega
    have e' : cupM l.length S₁.m l.length = del2 l.length (S₁.m (l.length + 2)) := by
      rw [cupM, show ins2 l.length l.length = l.length + 2 by simp [ins2], if_neg h2.1, if_neg h2.2]
    have hQ₂ : Q.m l.length = S₁.m (l.length + 2) := by
      have := hmate (l.length + 2) (by omega) ⟨by omega, by omega⟩
      simp only [spreadPos_two, if_neg (show ¬ l.length + 2 ≤ l.length by omega)] at this
      have eP : capM (l.length + 3) (cupM (l.length + 3) Sk.m) l.length =
          if S₁.m (l.length + 2) ≤ l.length then S₁.m (l.length + 2)
          else S₁.m (l.length + 2) + 2 := by
        rw [capM_cupM hmk (by omega) hne (show l.length < n + 4 by omega),
          if_neg (show l.length ≠ l.length + 3 by omega),
          if_neg (show l.length ≠ l.length + 3 + 1 by omega), if_pos b₀]
        exact this
      have hs := hm₁.ne (l.length + 2) (by omega)
      rw [hQy, cupM, show ins2 (l.length + 1) l.length = l.length by simp [ins2], eP,
        if_neg (by split_ifs <;> omega), if_neg (by split_ifs <;> omega)]
      unfold del2
      split_ifs <;> omega
    rw [hQ₂, ← e']
    refine ⟨h2.2, (hm₁.cupM (show l.length + 1 < n + 2 by omega)).lt l.length hy, ?_⟩
    rw [hL.2 l.length hy]
    simp
  have hje : joinEnd l.length Q.m (l ++ c :: r) = c := by
    rw [joinEnd, endAt_of_getElem? hQm.2.2, TangleEnd.flip_flip]
  have hR : (run j α h [.cup l.length, .cup (l.length + 1), .cap (l.length + 3), .cup (l.length +
      3)] Sk).val (l ++ c :: r) =
      pullW [⟨l, .cup c, c :: r⟩] (closeV j α (l.length + 1) true P.val) (l ++ c :: r) := by
    show (if Q.m l.length = l.length + 1 then closeV j α l.length true Q.val
      else fun L => pre (cupS L l.length (joinEnd l.length Q.m L)) Q.val L) _ = _
    rw [if_neg hQm.1]
    simp only [hje]
    rw [show Q.val = closeV j α (l.length + 1) true P.val from val_cup_close hP₁, cupS_append]
    rfl
  rw [hK, hR]
  -- the families
  have hins : ∀ a : TangleEnd C, Fit (n + 2) S₁.m (l ++ a :: a.flip :: c :: r) := fun a => by
    have := Fit.insert2_close hm₁ (show l.length + 1 < n + 2 by omega) e₁
      (by rw [Nat.add_sub_cancel]; exact hL) a
    rwa [insert2_append] at this
  let B := endObject id c
  let M : Val C := fun L' => pullW (mergeW l (c :: r) B (endAt L' (l.length + 1)).1) S₁.val L'
  have hM : ∀ U : C, M (l ++ (B, true) :: (U, true) :: (U, false) :: (B, false) :: c :: r) =
      pullW (mergeW l (c :: r) B U) S₁.val
        (l ++ (B, true) :: (U, true) :: (U, false) :: (B, false) :: c :: r) := fun U => by
    have e : endAt (l ++ (B, true) :: (U, true) :: (U, false) :: (B, false) :: c :: r) (l.length +
        1) =
        (U, true) := endAt_of_getElem? (by simp)
    simp only [M, e]
  have hN : ∀ U : C, Sk.val (l ++ c :: (U, true) :: (U, false) :: c.flip :: c :: r) =
      pullW [arrowS l ((U, true) :: (U, false) :: c.flip :: c :: r) (b := (B, true))
          (Iso.refl B).hom,
        arrowS (l ++ [(B, true), (U, true), (U, false)]) (c :: r) (flipDualIso c).hom] M
        (l ++ c :: (U, true) :: (U, false) :: c.flip :: c :: r) := fun U => by
    have e := (hT c U).val l [] (c :: r) rfl rfl
      (by rw [hn]; simpa [Bundle.merged, bandBundle, TangleEnd.flip] using hins ((bandBundle c
          U).col, true))
    have e' := pullW_eq_of_evalEq (evalEq_band_deco c U) l (c :: r)
      (L := l ++ c :: (U, true) :: (U, false) :: c.flip :: c :: r)
      (t := l ++ (B ⊗ U, true) :: (B ⊗ U, false) :: c :: r)
      (t' := l ++ (B ⊗ U, true) :: (B ⊗ U, false) :: c :: r)
      (by simp [IsPath, bandBundle, Slice.src, Slice.tgt, Slice.whisker, Generator.src,
        Generator.tgt, B])
      (by simp [IsPath, mergeW, arrowS, Slice.src, Slice.tgt, Slice.whisker, Generator.src,
        Generator.tgt, B]) S₁.val
    have hp : IsPath (l ++ c :: (U, true) :: (U, false) :: c.flip :: c :: r)
        [arrowS l ((U, true) :: (U, false) :: c.flip :: c :: r) (b := (B, true)) (Iso.refl B).hom,
          arrowS (l ++ [(B, true), (U, true), (U, false)]) (c :: r) (flipDualIso c).hom]
        (l ++ (B, true) :: (U, true) :: (U, false) :: (B, false) :: c :: r) := by
      simp [IsPath, arrowS, Slice.src, Slice.tgt, Generator.src, Generator.tgt, B]
    rw [pullW_congr hp (hM U), pullW_run]
    refine Eq.trans (eq_of_line_eq (by simp [Bundle.spread, bandBundle]) e) ?_
    simpa [Bundle.deco, bandBundle, mergeW, Slice.whisker, arrowS, B] using e'
  have hP : ∀ U : C, P.val (l ++ c :: (U, true) :: (U, false) :: c.flip :: c :: r) =
      pullW [⟨l ++ [c, (U, true), (U, false)], .cap c.flip, r⟩,
        ⟨l ++ [c, (U, true), (U, false)], .cup c.flip, r⟩] Sk.val
        (l ++ c :: (U, true) :: (U, false) :: c.flip :: c :: r) := fun U => by
    have hlen : (l ++ [c, (U, true), (U, false)]).length = l.length + 3 := by simp
    show pre (capS _ (l.length + 3)) (step j α h (.cup (l.length + 3)) Sk).val _ = _
    have hc₁ : capS (l ++ c :: (U, true) :: (U, false) :: c.flip :: c :: r) (l.length + 3) =
        ⟨l ++ [c, (U, true), (U, false)], .cap c.flip, r⟩ := by
      rw [← hlen]
      simpa using capS_append (l ++ [c, (U, true), (U, false)]) r c.flip c
    rw [hc₁, pullW_cons]
    refine pre_congr _ ?_
    refine eq_of_line_eq (L' := (l ++ [c, (U, true), (U, false)]) ++ r)
      (by simp [Slice.tgt, Generator.tgt]) ?_
    show (if Sk.m (l.length + 3) = l.length + 3 + 1 then closeV j α (l.length + 3) true Sk.val
      else fun L => pre (cupS L (l.length + 3) (joinEnd (l.length + 3) Sk.m L)) Sk.val L) _ = _
    rw [if_neg hne]
    have hj' : joinEnd (l.length + 3) Sk.m (l ++ [c, (U, true), (U, false)] ++ r) = c.flip := by
      rw [joinEnd, endAt_of_getElem? (a := c)]
      rw [hb₃, show del2 (l.length + 3) l.length = l.length by simp [del2]]
      simp
    rw [← hlen] at hj' ⊢
    simp only [cupS_append, hj', pullW_cons, pullW_nil]
  -- the factorisations through the legs
  have hLK : Fit (S₁.n - 2) (cupM l.length S₁.m) (l ++ c :: r) := by
    rw [hn, Nat.add_sub_cancel]; exact hL
  obtain ⟨HK, hHK⟩ := h₁.exists_lift_close hj (show l.length + 1 < S₁.n by omega) e₁ hLK
  have hLk : Fit (Sk.n - 2) (cupM (l.length + 1) Sk.m) ((l ++ [c]) ++ c.flip :: c :: r) := by
    have hs : Fit (n + 4) Sk.m (l ++ c :: (c.1, true) :: (c.1, false) :: c.flip :: c :: r) := by
      have := (hT c c.1).fit_spread (dualEnds_band c c.1) h₁ hk.pairing (A := l) (M := [])
        (Z := c :: r) rfl rfl
        (by rw [hn]; simpa [Bundle.merged, bandBundle, TangleEnd.flip] using
          hins ((bandBundle c c.1).col, true))
      rw [hw] at this
      simpa [Bundle.spread, bandBundle] using this
    rw [hw]
    have := Op.fit_below (x := .cup (l.length + 1)) (n := n + 4) (show l.length + 1 + 1 < n + 4 by
        omega) hmk
      (l := l ++ [c]) (s := []) (t := [(c.1, true), (c.1, false)]) (r := c.flip :: c :: r)
      (by simp [Op.pos]) ⟨rfl, (c.1, true), rfl⟩ (by simpa using hs)
    simpa [Op.mate, Op.width] using this
  obtain ⟨HN, hHN⟩ := hk.exists_lift_close hj (l := l ++ [c]) (r := c.flip :: c :: r)
    (by simp; omega) (by simpa using b₁) (by simpa using hLk)
  exact (closeV_slide (c := c) (B := B) hj habs (Iso.refl _) (flipDualIso c) (evalEq_flip_cap c)
      hM hN hP hHK
    hHN).symm

end Kirby.KL
