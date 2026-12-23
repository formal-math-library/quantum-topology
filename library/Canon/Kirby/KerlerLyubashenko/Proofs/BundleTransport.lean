/-
A bundle of parallel strands that stands for one strand, beside the pieces of a diagram.
-/
import Canon.Kirby.KerlerLyubashenko.Proofs.Window

/-!
# Transport along a morphism of a bundle

A bundle of strands with its return bundle stands for one arc when two coupons carry the ends of
the bundles to the two ends of the arc: the family with the bundles is the family with the arc
pulled back along the coupons, and away from them the pairings agree.  Pieces on the left of the
bundle, and between it and the return bundle, keep this relation.

## Main definitions

* `Kirby.KL.Bundle`: the colour, the ends and the two coupons.
* `Kirby.KL.Trans`: a state with the bundles and a state with the arc correspond.

## Main results

* `Kirby.KL.Trans.leftStep`, `Kirby.KL.Trans.midStep`: pieces beside the bundles.
* `Kirby.KL.Trans.leftRun`, `Kirby.KL.Trans.midRun`: words beside the bundles.
-/

open CategoryTheory MonoidalCategory Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat
open Lyubashenko.Contraction

noncomputable section

namespace Kirby.KL

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A bundle and its return bundle, and morphisms to one strand and its return. -/
structure Bundle (C : Type u) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] where
  /-- The colour of the strand. -/
  col : C
  /-- The ends of the bundle. -/
  ends : List (TangleEnd C)
  /-- The ends of the return bundle. -/
  ends' : List (TangleEnd C)
  /-- The morphism of the bundle. -/
  merge : Box C ends [(col, true)]
  /-- The morphism of the return bundle. -/
  merge' : Box C ends' [(col, false)]
  /-- The bundles are equally wide. -/
  length_eq : ends'.length = ends.length

/-- A word that fits on a line fits on a longer one, which it changes by as much. -/
theorem okW_mono : ∀ {w : List Op} {n : ℕ}, OkW w n → ∀ c,
    OkW w (n + c) ∧ widthW w (n + c) = widthW w n + c
  | [], _, _, _ => ⟨trivial, rfl⟩
  | x :: w, n, hw, c => by
    obtain ⟨h₁, h₂⟩ := okW_mono hw.2 c
    refine ⟨⟨?_, h₁⟩, ?_⟩
    · have := hw.1
      rw [h₂]
      cases x <;> simp only [Op.Ok] at this ⊢ <;> omega
    · have := hw.1
      rw [widthW, widthW, h₂]
      cases x <;> simp only [Op.Ok, Op.width] at this ⊢ <;> omega

/-- A word that fits moved to the right fits on the longer line. -/
theorem okW_shift : ∀ {w : List Op} {n : ℕ}, OkW w n → ∀ c,
    OkW (w.map (Op.shift c)) (c + n) ∧ widthW (w.map (Op.shift c)) (c + n) = c + widthW w n
  | [], _, _, _ => ⟨trivial, rfl⟩
  | x :: w, n, hw, c => by
    obtain ⟨h₁, h₂⟩ := okW_shift hw.2 c
    refine ⟨⟨?_, h₁⟩, ?_⟩
    · have := hw.1
      rw [h₂]
      cases x <;> simp only [Op.Ok, Op.shift] at this ⊢ <;> omega
    · have := hw.1
      simp only [List.map_cons, widthW, h₂]
      cases x <;> simp only [Op.Ok, Op.width, Op.shift] at this ⊢ <;> omega

/-- The place among bundles of `k` strands of a place beside the strand at `p` and its return at
`p + r + 1`. -/
def spreadPos (k p r x : ℕ) : ℕ :=
  if x ≤ p then x else if x ≤ p + r then x + k - 1 else x + 2 * k - 2

/-- A place beside the two ends of the marked arc. -/
def Beside (p r x : ℕ) : Prop := x ≠ p ∧ x ≠ p + r + 1

theorem spreadPos_inj {k p r x y : ℕ} (hx : Beside p r x) (hy : Beside p r y)
    (h : spreadPos k p r x = spreadPos k p r y) : x = y := by
  obtain ⟨h₁, h₂⟩ := hx
  obtain ⟨h₃, h₄⟩ := hy
  unfold spreadPos at h
  split_ifs at h <;> omega

variable (B : Bundle C)

/-- A line with the arc. -/
abbrev Bundle.merged (A M Z : List (TangleEnd C)) : List (TangleEnd C) :=
  A ++ (B.col, true) :: (M ++ (B.col, false) :: Z)

/-- A line with the bundles. -/
abbrev Bundle.spread (A M Z : List (TangleEnd C)) : List (TangleEnd C) :=
  A ++ (B.ends ++ (M ++ (B.ends' ++ Z)))

/-- The coupons from the line with the bundles to the line with the arc. -/
abbrev Bundle.deco (A M Z : List (TangleEnd C)) : List (Sl C) :=
  [⟨A, .coupon B.merge, M ++ (B.ends' ++ Z)⟩, ⟨A ++ (B.col, true) :: M, .coupon B.merge', Z⟩]

theorem Bundle.isPath_deco (A M Z : List (TangleEnd C)) :
    IsPath (B.spread A M Z) (B.deco A M Z) (B.merged A M Z) := by
  simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]

theorem Bundle.getElem?_spread {A M Z : List (TangleEnd C)} {x : ℕ}
    (hx : Beside A.length M.length x) :
    (B.spread A M Z)[spreadPos B.ends.length A.length M.length x]? =
      (B.merged A M Z)[x]? := by
  obtain ⟨h₀, h₁⟩ := hx
  have hl := B.length_eq
  unfold spreadPos
  simp only [List.getElem?_append, List.getElem?_cons]
  split_ifs <;> first
    | omega
    | rfl
    | (congr 1; omega)

variable [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C]

/-- A state with the bundles at `p` and after `r` more places corresponds to a state with one
arc. -/
structure Trans (p r : ℕ) (Sk S₁ : St C) : Prop where
  /-- The numbers of ends. -/
  width : Sk.n + 2 = S₁.n + 2 * B.ends.length
  /-- The arc lies in the line. -/
  bound : p + r + 2 ≤ S₁.n
  /-- The strand and its return are one arc. -/
  mate_one : S₁.m p = p + r + 1
  /-- The bundle and its return are nested arcs. -/
  mate_bundle : ∀ d < B.ends.length,
    Sk.m (p + d) = p + B.ends.length + r + (B.ends.length - 1 - d)
  /-- Elsewhere the pairings agree. -/
  mate : ∀ x < S₁.n, Beside p r x →
    Sk.m (spreadPos B.ends.length p r x) = spreadPos B.ends.length p r (S₁.m x)
  /-- The families agree through the coupons. -/
  val : ∀ A M Z, A.length = p → M.length = r → Fit S₁.n S₁.m (B.merged A M Z) →
    Sk.val (B.spread A M Z) = pullW (B.deco A M Z) S₁.val (B.spread A M Z)

variable {B} {p r : ℕ} {Sk S₁ : St C}

theorem Trans.mate_two (hT : Trans B p r Sk S₁) (h₁ : Good S₁) : S₁.m (p + r + 1) = p := by
  have := hT.bound
  rw [← hT.mate_one, h₁.pairing.inv p (by omega)]

theorem Trans.beside_mate (hT : Trans B p r Sk S₁) (h₁ : Good S₁) {x : ℕ} (hx : x < S₁.n)
    (h : Beside p r x) : Beside p r (S₁.m x) := by
  have := hT.bound
  refine ⟨fun e => h.2 ?_, fun e => h.1 ?_⟩
  · rw [← h₁.pairing.inv x hx, e, hT.mate_one]
  · rw [← h₁.pairing.inv x hx, e, hT.mate_two h₁]

variable {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F} {h : 𝟭 C ⟶ 𝟭 C}

/-- The colour at a minimum beside the bundles. -/
theorem Trans.joinEnd_eq (hT : Trans B p r Sk S₁) (h₁ : Good S₁) {i i' p' r' : ℕ}
    {A M Z : List (TangleEnd C)} (hA : A.length = p') (hM : M.length = r')
    (hi : i + 1 < S₁.n) (hS : Beside p r i) (hS₁ : Beside p r (i + 1))
    (hi' : spreadPos B.ends.length p r i = i')
    (hins : ∀ y < S₁.n - 2, Beside p r (ins2 i y) → Beside p' r' y ∧
      spreadPos B.ends.length p r (ins2 i y) = ins2 i' (spreadPos B.ends.length p' r' y))
    (hi₁ : spreadPos B.ends.length p r (i + 1) = i' + 1) :
    (Sk.m i' = i' + 1 ↔ S₁.m i = i + 1) ∧
      (S₁.m i ≠ i + 1 →
        joinEnd i' Sk.m (B.spread A M Z) = joinEnd i S₁.m (B.merged A M Z)) := by
  have hz := hT.beside_mate h₁ (by omega) hS
  have e : Sk.m i' = spreadPos B.ends.length p r (S₁.m i) := by
    rw [← hi']
    exact hT.mate i (by omega) hS
  refine ⟨⟨fun e' => spreadPos_inj hz hS₁ (by rw [← e, e', hi₁]), fun e' => by rw [e, e', hi₁]⟩,
    fun hne => ?_⟩
  have hlt := del2_lt hi (h₁.pairing.lt i (by omega)) (h₁.pairing.ne i (by omega)) hne
  have heq := ins2_del2' (h₁.pairing.ne i (show i < S₁.n by omega)) hne
  obtain ⟨hb, hpos⟩ := hins _ hlt (by rw [heq]; exact hz)
  rw [heq, ← e] at hpos
  unfold joinEnd
  rw [hpos, del2_ins2']
  simp only [endAt, List.getD_eq_getElem?_getD]
  subst hA hM
  rw [B.getElem?_spread hb]

/-- A piece left of the bundle keeps the correspondence. -/
theorem Trans.leftStep (hj : IsRightDualCoend F j) (hT : Trans B p r Sk S₁) (h₁ : Good S₁) :
    ∀ {x : Op}, x.Ok p → Trans B (x.width p) r (step j α h x Sk) (step j α h x S₁) := by
  intro x hx
  have hb := hT.bound
  have hw := hT.width
  have hval : ∀ A M Z, A.length = x.width p → M.length = r →
      Fit (step j α h x S₁).n (step j α h x S₁).m (B.merged A M Z) →
      (∀ i, x = .cup i → (Sk.m i = i + 1 ↔ S₁.m i = i + 1) ∧
        (S₁.m i ≠ i + 1 → joinEnd i Sk.m (B.spread A M Z) = joinEnd i S₁.m (B.merged A M Z))) →
      (step j α h x Sk).val (B.spread A M Z) =
        pullW (B.deco A M Z) (step j α h x S₁).val (B.spread A M Z) := by
    intro A M Z hA hM hfit hcup
    have e0 : x.shift 0 = x := by cases x <;> simp [Op.shift]
    have := window_step (α := α) (h := h) hj (P := []) (P' := []) (u := []) rfl
      (B.isPath_deco [] M Z) (Sk := Sk) h₁ hx (by simp; omega) hA
      (by simpa [e0] using hfit) (fun i hi => by simpa using hcup i hi)
      fun A' hA' hf => by
        simpa [Slice.whisker] using hT.val A' M Z hA' hM (by simpa using hf)
    simpa [Slice.whisker, e0] using this
  cases x with
  | cross i o =>
    change i + 1 < p at hx
    have hs : ∀ x, Beside p r x → spreadPos B.ends.length p r (Equiv.swap i (i + 1) x) =
        Equiv.swap i (i + 1) (spreadPos B.ends.length p r x) := fun x hx₀ => by
      obtain ⟨h₂, h₃⟩ := hx₀
      unfold spreadPos
      simp only [Equiv.swap_apply_def]
      split_ifs <;> omega
    refine ⟨hw, hb, ?_, fun d hd => ?_, fun x hx' hB => ?_,
      fun A M Z hA hM hf => hval A M Z hA hM hf (fun _ e => by cases e)⟩
    · show crossM i S₁.m p = _
      simp only [Op.width, crossM]
      rw [Equiv.swap_apply_of_ne_of_ne (by omega : p ≠ i) (by omega), hT.mate_one,
        Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    · show crossM i Sk.m (p + d) = _
      simp only [Op.width, crossM]
      rw [Equiv.swap_apply_of_ne_of_ne (by omega : p + d ≠ i) (by omega), hT.mate_bundle d hd,
        Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    · have hBs : Beside p r (Equiv.swap i (i + 1) x) := by
        obtain ⟨h₂, h₃⟩ := hB
        simp only [Op.width] at h₂ h₃
        unfold Beside
        simp only [Equiv.swap_apply_def]
        split_ifs <;> omega
      have hlt := swap_lt (i := i) (by omega) (show x < S₁.n from hx')
      exact crossM_map (hs x hB) (hs _ (hT.beside_mate h₁ hlt hBs)) (hT.mate _ hlt hBs)
  | cap i =>
    change i ≤ p at hx
    refine ⟨show Sk.n + 2 + 2 = _ by simp only [step]; omega, show p + 2 + r + 2 ≤ S₁.n + 2 by
        omega,
      ?_, fun d hd => ?_, fun x hx' hB => ?_,
      fun A M Z hA hM hf => hval A M Z hA hM hf (fun _ e => by cases e)⟩
    · show capM i S₁.m (p + 2) = p + 2 + r + 1
      rw [capM, if_neg (by omega), if_neg (by omega),
        show del2 i (p + 2) = p by unfold del2; split_ifs <;> omega, hT.mate_one]
      unfold ins2; split_ifs <;> omega
    · show capM i Sk.m (p + 2 + d) = p + 2 + B.ends.length + r + (B.ends.length - 1 - d)
      rw [capM, if_neg (by omega), if_neg (by omega),
        show del2 i (p + 2 + d) = p + d by unfold del2; split_ifs <;> omega, hT.mate_bundle d hd]
      unfold ins2; split_ifs <;> omega
    · refine capM_map (ι := spreadPos B.ends.length p r)
        (show spreadPos _ (p + 2) r i = i by unfold spreadPos; split_ifs <;> omega)
        (show spreadPos _ (p + 2) r (i + 1) = i + 1 by unfold spreadPos; split_ifs <;> omega)
        fun h₀ h₁' => ?_
      obtain ⟨h₂, h₃⟩ := hB
      change x < S₁.n + 2 at hx'
      change x ≠ p + 2 at h₂
      change x ≠ p + 2 + r + 1 at h₃
      have hd : del2 i x < S₁.n := by unfold del2; split_ifs <;> omega
      have hbd : Beside p r (del2 i x) := by unfold Beside del2; split_ifs <;> omega
      obtain ⟨h₄, h₅⟩ := hT.beside_mate h₁ hd hbd
      refine ⟨?_, ?_, hT.mate _ hd hbd⟩
      · show spreadPos _ (p + 2) r x = _
        unfold spreadPos ins2 del2; split_ifs <;> omega
      · show spreadPos _ (p + 2) r _ = _
        unfold spreadPos ins2; split_ifs <;> omega
  | cup i =>
    change i + 1 < p at hx
    have hins : ∀ y < S₁.n - 2, Beside p r (ins2 i y) → Beside (p - 2) r y ∧
        spreadPos B.ends.length p r (ins2 i y) =
          ins2 i (spreadPos B.ends.length (p - 2) r y) := fun y _ hy => by
      obtain ⟨h₂, h₃⟩ := hy
      unfold Beside spreadPos
      unfold ins2 at h₂ h₃ ⊢
      split_ifs at h₂ h₃ ⊢ <;> omega
    have hi₀ : spreadPos B.ends.length p r i = i := by unfold spreadPos; split_ifs <;> omega
    have hi₁ : spreadPos B.ends.length p r (i + 1) = i + 1 := by
      unfold spreadPos; split_ifs <;> omega
    have hS : Beside p r i := ⟨by omega, by omega⟩
    have hS₁ : Beside p r (i + 1) := ⟨by omega, by omega⟩
    refine ⟨show Sk.n - 2 + 2 = _ by simp only [step]; omega,
      show p - 2 + r + 2 ≤ S₁.n - 2 by omega, ?_, fun d hd => ?_, fun x hx' hB => ?_,
      fun A M Z hA hM hf => hval A M Z hA hM hf fun i' e => ?_⟩
    · show cupM i S₁.m (p - 2) = p - 2 + r + 1
      rw [cupM, show ins2 i (p - 2) = p by unfold ins2; split_ifs <;> omega, hT.mate_one,
        if_neg (by omega), if_neg (by omega)]
      unfold del2; split_ifs <;> omega
    · show cupM i Sk.m (p - 2 + d) = p - 2 + B.ends.length + r + (B.ends.length - 1 - d)
      rw [cupM, show ins2 i (p - 2 + d) = p + d by unfold ins2; split_ifs <;> omega,
        hT.mate_bundle d hd, if_neg (by omega), if_neg (by omega)]
      unfold del2; split_ifs <;> omega
    · refine cupM_map (S := Beside p r) h₁.pairing (by omega)
        (fun y hy => hT.beside_mate h₁ hy) hS hS₁ (fun y hy => hT.mate y hy) hi₀ hi₁
        (fun y hy hy' => (hins y hy hy').2) hx' ?_
      obtain ⟨h₂, h₃⟩ := hB
      change x ≠ p - 2 at h₂
      change x ≠ p - 2 + r + 1 at h₃
      unfold Beside ins2; split_ifs <;> omega
    · obtain rfl : i = i' := by cases e; rfl
      exact hT.joinEnd_eq h₁ hA hM (by omega) hS hS₁ hi₀ hins hi₁
  | ring i k =>
    exact ⟨hw, hb, hT.mate_one, hT.mate_bundle, hT.mate,
      fun A M Z hA hM hf => hval A M Z hA hM hf (fun _ e => by cases e)⟩

/-- A piece between the bundle and its return keeps the correspondence. -/
theorem Trans.midStep (hj : IsRightDualCoend F j) (hT : Trans B p r Sk S₁) (h₁ : Good S₁) :
    ∀ {x : Op}, x.Ok r → Trans B p (x.width r) (step j α h (x.shift (p + B.ends.length)) Sk)
      (step j α h (x.shift (p + 1)) S₁) := by
  intro x hx
  have hb := hT.bound
  have hw := hT.width
  have hval : ∀ A M Z, A.length = p → M.length = x.width r →
      Fit (step j α h (x.shift (p + 1)) S₁).n (step j α h (x.shift (p + 1)) S₁).m
        (B.merged A M Z) →
      (∀ i, x = .cup i →
        (Sk.m (p + B.ends.length + i) = p + B.ends.length + i + 1 ↔
          S₁.m (p + 1 + i) = p + 1 + i + 1) ∧
        (S₁.m (p + 1 + i) ≠ p + 1 + i + 1 →
          joinEnd (p + B.ends.length + i) Sk.m (B.spread A M Z) =
            joinEnd (p + 1 + i) S₁.m (B.merged A M Z))) →
      (step j α h (x.shift (p + B.ends.length)) Sk).val (B.spread A M Z) =
        pullW (B.deco A M Z) (step j α h (x.shift (p + 1)) S₁).val (B.spread A M Z) := by
    rintro A M Z rfl hM hfit hcup
    have := window_step (α := α) (h := h) hj (P' := A ++ B.ends) (P := A ++ [(B.col, true)])
      (Q' := B.ends' ++ Z) (Q := (B.col, false) :: Z)
      (u := [⟨A, .coupon B.merge, []⟩]) (v := [⟨[], .coupon B.merge', Z⟩])
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
      (Sk := Sk) h₁ hx (by simp; omega) hM (by simpa using hfit)
      (fun i hi => by simpa using hcup i hi)
      fun M' hM' hf => by
        refine eq_of_line_eq (L' := B.spread A M' Z) (by simp) ?_
        simpa [Slice.whisker] using hT.val A M' Z rfl hM' (by simpa using hf)
    refine eq_of_line_eq (L' := (A ++ B.ends) ++ (M ++ (B.ends' ++ Z))) (by simp) ?_
    simpa [Slice.whisker] using this
  cases x with
  | cross i o =>
    change i + 1 < r at hx
    have hs : ∀ x, Beside p r x →
        spreadPos B.ends.length p r (Equiv.swap (p + 1 + i) (p + 1 + i + 1) x) =
          Equiv.swap (p + B.ends.length + i) (p + B.ends.length + i + 1)
            (spreadPos B.ends.length p r x) := fun x hx₀ => by
      obtain ⟨h₂, h₃⟩ := hx₀
      unfold spreadPos
      simp only [Equiv.swap_apply_def]
      split_ifs <;> omega
    refine ⟨hw, hb, ?_, fun d hd => ?_, fun x hx' hB => ?_,
      fun A M Z hA hM hf => hval A M Z hA hM hf (fun _ e => by cases e)⟩
    · show crossM (p + 1 + i) S₁.m p = _
      simp only [Op.width, crossM]
      rw [Equiv.swap_apply_of_ne_of_ne (by omega : p ≠ p + 1 + i) (by omega), hT.mate_one,
        Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    · show crossM (p + B.ends.length + i) Sk.m (p + d) = _
      simp only [Op.width, crossM]
      rw [Equiv.swap_apply_of_ne_of_ne (by omega : p + d ≠ p + B.ends.length + i) (by omega),
        hT.mate_bundle d hd, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    · have hBs : Beside p r (Equiv.swap (p + 1 + i) (p + 1 + i + 1) x) := by
        obtain ⟨h₂, h₃⟩ := hB
        simp only [Op.width] at h₂ h₃
        unfold Beside
        simp only [Equiv.swap_apply_def]
        split_ifs <;> omega
      have hlt := swap_lt (i := p + 1 + i) (by omega) (show x < S₁.n from hx')
      exact crossM_map (hs x hB) (hs _ (hT.beside_mate h₁ hlt hBs)) (hT.mate _ hlt hBs)
  | cap i =>
    change i ≤ r at hx
    refine ⟨show Sk.n + 2 + 2 = _ by simp only [step, Op.shift]; omega,
      show p + (r + 2) + 2 ≤ S₁.n + 2 by omega,
      ?_, fun d hd => ?_, fun x hx' hB => ?_,
      fun A M Z hA hM hf => hval A M Z hA hM hf (fun _ e => by cases e)⟩
    · show capM (p + 1 + i) S₁.m p = p + (r + 2) + 1
      rw [capM, if_neg (by omega), if_neg (by omega),
        show del2 (p + 1 + i) p = p by unfold del2; split_ifs <;> omega, hT.mate_one]
      unfold ins2; split_ifs <;> omega
    · show capM (p + B.ends.length + i) Sk.m (p + d) =
        p + B.ends.length + (r + 2) + (B.ends.length - 1 - d)
      rw [capM, if_neg (by omega), if_neg (by omega),
        show del2 (p + B.ends.length + i) (p + d) = p + d by unfold del2; split_ifs <;> omega,
        hT.mate_bundle d hd]
      unfold ins2; split_ifs <;> omega
    · refine capM_map (ι := spreadPos B.ends.length p r)
        (show spreadPos _ p (r + 2) (p + 1 + i) = p + B.ends.length + i by
          unfold spreadPos; split_ifs <;> omega)
        (show spreadPos _ p (r + 2) (p + 1 + i + 1) = p + B.ends.length + i + 1 by
          unfold spreadPos; split_ifs <;> omega)
        fun h₀ h₁' => ?_
      obtain ⟨h₂, h₃⟩ := hB
      change x < S₁.n + 2 at hx'
      change x ≠ p + (r + 2) + 1 at h₃
      have hd : del2 (p + 1 + i) x < S₁.n := by unfold del2; split_ifs <;> omega
      have hbd : Beside p r (del2 (p + 1 + i) x) := by
        unfold Beside del2; split_ifs <;> omega
      obtain ⟨h₄, h₅⟩ := hT.beside_mate h₁ hd hbd
      refine ⟨?_, ?_, hT.mate _ hd hbd⟩
      · show spreadPos _ p (r + 2) x = _
        unfold spreadPos ins2 del2; split_ifs <;> omega
      · show spreadPos _ p (r + 2) _ = _
        unfold spreadPos ins2; split_ifs <;> omega
  | cup i =>
    change i + 1 < r at hx
    have hins : ∀ y < S₁.n - 2, Beside p r (ins2 (p + 1 + i) y) → Beside p (r - 2) y ∧
        spreadPos B.ends.length p r (ins2 (p + 1 + i) y) =
          ins2 (p + B.ends.length + i) (spreadPos B.ends.length p (r - 2) y) := fun y _ hy => by
      obtain ⟨h₂, h₃⟩ := hy
      unfold Beside spreadPos
      unfold ins2 at h₂ h₃ ⊢
      split_ifs at h₂ h₃ ⊢ <;> omega
    have hi₀ : spreadPos B.ends.length p r (p + 1 + i) = p + B.ends.length + i := by
      unfold spreadPos; split_ifs <;> omega
    have hi₁ : spreadPos B.ends.length p r (p + 1 + i + 1) = p + B.ends.length + i + 1 := by
      unfold spreadPos; split_ifs <;> omega
    have hS : Beside p r (p + 1 + i) := ⟨by omega, by omega⟩
    have hS₁ : Beside p r (p + 1 + i + 1) := ⟨by omega, by omega⟩
    refine ⟨show Sk.n - 2 + 2 = _ by simp only [step, Op.shift]; omega,
      show p + (r - 2) + 2 ≤ S₁.n - 2 by omega, ?_, fun d hd => ?_, fun x hx' hB => ?_,
      fun A M Z hA hM hf => hval A M Z hA hM hf fun i' e => ?_⟩
    · show cupM (p + 1 + i) S₁.m p = p + (r - 2) + 1
      rw [cupM, show ins2 (p + 1 + i) p = p by unfold ins2; split_ifs <;> omega, hT.mate_one,
        if_neg (by omega), if_neg (by omega)]
      unfold del2; split_ifs <;> omega
    · show cupM (p + B.ends.length + i) Sk.m (p + d) =
        p + B.ends.length + (r - 2) + (B.ends.length - 1 - d)
      rw [cupM,
        show ins2 (p + B.ends.length + i) (p + d) = p + d by unfold ins2; split_ifs <;> omega,
        hT.mate_bundle d hd, if_neg (by omega), if_neg (by omega)]
      unfold del2; split_ifs <;> omega
    · refine cupM_map (S := Beside p r) h₁.pairing (by omega)
        (fun y hy => hT.beside_mate h₁ hy) hS hS₁ (fun y hy => hT.mate y hy) hi₀ hi₁
        (fun y hy hy' => (hins y hy hy').2) hx' ?_
      obtain ⟨h₂, h₃⟩ := hB
      change x ≠ p + (r - 2) + 1 at h₃
      unfold Beside ins2; split_ifs <;> omega
    · obtain rfl : i = i' := by cases e; rfl
      exact hT.joinEnd_eq h₁ hA hM (by omega) hS hS₁ hi₀ hins hi₁
  | ring i k =>
    exact ⟨hw, hb, hT.mate_one, hT.mate_bundle, hT.mate,
      fun A M Z hA hM hf => hval A M Z hA hM hf (fun _ e => by cases e)⟩

/-- A word left of the bundle keeps the correspondence. -/
theorem Trans.leftRun (hj : IsRightDualCoend F j) (hT : Trans B p r Sk S₁) (h₁ : Good S₁) :
    ∀ {w : List Op}, OkW w p → Trans B (widthW w p) r (run j α h w Sk) (run j α h w S₁)
  | [], _ => hT
  | x :: w, hw => by
    obtain ⟨c, hc⟩ : ∃ c, S₁.n = p + c := ⟨S₁.n - p, by have := hT.bound; omega⟩
    exact (Trans.leftRun hj hT h₁ (w := w) hw.2).leftStep hj
      (h₁.run hj (hc ▸ (okW_mono hw.2 c).1)) hw.1

/-- A word between the bundle and its return keeps the correspondence. -/
theorem Trans.midRun (hj : IsRightDualCoend F j) (hT : Trans B p r Sk S₁) (h₁ : Good S₁) :
    ∀ {w : List Op}, OkW w r → Trans B p (widthW w r)
      (run j α h (w.map (Op.shift (p + B.ends.length))) Sk)
      (run j α h (w.map (Op.shift (p + 1))) S₁)
  | [], _ => hT
  | x :: w, hw => by
    obtain ⟨c, hc⟩ : ∃ c, S₁.n = p + 1 + r + c :=
      ⟨S₁.n - (p + 1 + r), by have := hT.bound; omega⟩
    exact (Trans.midRun hj hT h₁ (w := w) hw.2).midStep hj
      (h₁.run hj (hc ▸ (okW_mono (okW_shift hw.2 (p + 1)).1 c).1)) hw.1

end Kirby.KL

end
