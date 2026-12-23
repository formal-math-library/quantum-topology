/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.CrossingPatterns
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BookChain
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.TransferWindows
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.CouponBlocks

/-!
# The value of a letter from its windows

Between two flips of a letter the picture shows the transfer above the lower flip, the stretch
between the two windows, which turns once in a letter, and the transfer below the upper flip:
these are one word of crossings of blocks.  The germ of a flip is its coupon, under or over one
crossing for the two saddles.  So the bands and germs of the windows give the picture of the
letter.

## Main results

* `RibbonGraphB.Diagram.hasBlockValue_between`, `hasBlockValue_betweenBack`: the stretches
  between two flips.
* `RibbonGraphB.Diagram.hasBlockValue_letterPicture_windows`,
  `hasBlockValue_letterPictureBack_windows`: the letters.
* `RibbonGraphB.Diagram.Germ.HasSpanValue.hasBlockValue_windowPair`: the coupon of a window from
  the value of its germ.
-/

open CategoryTheory MonoidalCategory Autonomous
open DefectTQFT.BookPicture
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
open TangleB.RibbonCat (signedObj)

universe w v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Stages

/-- The rows of two stretches between the flips of a letter. -/
theorem band_join : ∀ k : Fin 8,
    (bandBottom false k.castSucc true = braidList (if k.val = 3 then turnWord else [])
      (bandTop false k.succ false)) ∧
    bandBottom true k.castSucc true =
      braidList (if k.val = 4 then turnWord.reverse.map (fun s => (s.1, !s.2)) else [])
        (bandTop true k.succ false) := by
  decide +kernel

/-- The word between the flips `k` and `k + 1` of a letter with the slit from the left below
carries the inner row over the lower flip to that under the upper one. -/
theorem between_braidList (k : Fin 8) :
    braidList (transferWord false k.succ false ++ (if k.val = 3 then turnWord else []) ++
      transferWord false k.castSucc true) (bandBottom false k.succ false) =
        bandTop false k.castSucc true := by
  rw [braidList_append, braidList_append, (transferWord_braidList false k.succ false).1,
    ← (band_join k).1, (transferWord_braidList false k.castSucc true).1]

/-- The same with the slit from the left above. -/
theorem betweenBack_braidList (k : Fin 8) :
    braidList (transferWord true k.succ false ++
      (if k.val = 4 then turnWord.reverse.map (fun s => (s.1, !s.2)) else []) ++
      transferWord true k.castSucc true) (bandBottom true k.succ false) =
        bandTop true k.castSucc true := by
  rw [braidList_append, braidList_append, (transferWord_braidList true k.succ false).1,
    ← (band_join k).2, (transferWord_braidList true k.castSucc true).1]

end DefectTQFT.SurgeryHQFT.OpenBook.Stages

namespace RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {hθ : TensorCat.IsRibbon θ} {A B : Boundary C} {D : Diagram A B} {W : Finset (ℝ × ℝ)}
  {L : Set ℝ} {L₁ : Type*} {E : L₁ → List (C × Bool)} {P Q R T : D.Row}

/-- An identity is the word without crossings. -/
theorem HasBlockValue.braid_nil {l : List L₁}
    (h : HasBlockValue hθ D W L E P Q (𝟙 (listObj (fun x => listObj signedObj (E x)) l))) :
    HasBlockValue hθ D W L E P Q (braidTo (fun x => listObj signedObj (E x)) [] (m := l) rfl) := by
  have e : braidTo (fun x => listObj signedObj (E x)) [] (m := l) rfl =
      𝟙 (listObj (fun x => listObj signedObj (E x)) l) := Category.comp_id _
  exact (congrArg (HasBlockValue hθ D W L E P Q) e).mpr h

/-- A word of crossings of blocks between named rows. -/
theorem HasBlockValue.braid_cast {w w' : List (ℕ × Bool)} {l l' m m' : List L₁}
    {h : braidList w l = m}
    (hf : HasBlockValue hθ D W L E P Q (braidTo (fun x => listObj signedObj (E x)) w h))
    (hw : w = w') (hl : l = l') (hm : m = m') (h' : braidList w' l' = m') :
    HasBlockValue hθ D W L E P Q (braidTo (fun x => listObj signedObj (E x)) w' h') := by
  subst hw hl hm
  exact hf

/-- Three bands of crossings of blocks are one. -/
theorem HasBlockValue.trans_braid_three {w₁ w₂ w₃ : List (ℕ × Bool)}
    {l l₁ l₁' l₂ l₂' m : List L₁} {h₁ : braidList w₁ l = l₁} {h₂ : braidList w₂ l₁' = l₂}
    {h₃ : braidList w₃ l₂' = m}
    (hf : HasBlockValue hθ D W L E P Q (braidTo (fun x => listObj signedObj (E x)) w₁ h₁))
    (hg : HasBlockValue hθ D W L E Q R (braidTo (fun x => listObj signedObj (E x)) w₂ h₂))
    (hk : HasBlockValue hθ D W L E R T (braidTo (fun x => listObj signedObj (E x)) w₃ h₃))
    (e₁ : l₁ = l₁') (e₂ : l₂ = l₂') (hQ : Q.height ∈ L) (hR : R.height ∈ L)
    (hP : P.height ∈ insert 0 L) (hT : T.height ∈ insert 1 L) (hL : L ⊆ Set.Ioo 0 1)
    (hPQ : P.height < Q.height) (hQR : Q.height < R.height) (hRT : R.height < T.height)
    (h : braidList (w₁ ++ w₂ ++ w₃) l = m) :
    HasBlockValue hθ D W L E P T
      (braidTo (fun x => listObj signedObj (E x)) (w₁ ++ w₂ ++ w₃) h) := by
  subst e₁ e₂
  have h' : braidList (w₁ ++ w₂) l = l₂ := by rw [braidList_append, h₁, h₂]
  exact (hf.trans_braid hg hQ hP (Or.inr hR) hL hPQ hQR h').trans_braid hk hR hP hT hL
    (hPQ.trans hQR) hRT h

section Windows

variable {E : Strand → List (C × Bool)}

/-- **A stretch between two flips**: the transfer above the lower one, the level stretch, the
transfer below the upper one. -/
theorem hasBlockValue_between (k : Fin 8) {l m : List Strand}
    (hf : HasBlockValue hθ D W L E P Q (braidTo (blockObj E) (transferWord false k.succ false)
      (transferWord_braidList false k.succ false).1))
    {h₂ : braidList (if k.val = 3 then turnWord else []) l = m}
    (hg : HasBlockValue hθ D W L E Q R (braidTo (blockObj E) _ h₂))
    (hk : HasBlockValue hθ D W L E R T (braidTo (blockObj E) (transferWord false k.castSucc true)
      (transferWord_braidList false k.castSucc true).1))
    (hl : l = bandTop false k.succ false) (hQ : Q.height ∈ L) (hR : R.height ∈ L)
    (hP : P.height ∈ insert 0 L) (hT : T.height ∈ insert 1 L) (hL : L ⊆ Set.Ioo 0 1)
    (hPQ : P.height < Q.height) (hQR : Q.height < R.height) (hRT : R.height < T.height) :
    HasBlockValue hθ D W L E P T (braidTo (blockObj E) _ (between_braidList k)) := by
  subst hl
  exact hf.trans_braid_three hg hk rfl (h₂.symm.trans (band_join k).1.symm) hQ hR hP hT hL hPQ hQR
    hRT _

/-- **A stretch between two flips of a letter run backwards.** -/
theorem hasBlockValue_betweenBack (k : Fin 8) {l m : List Strand}
    (hf : HasBlockValue hθ D W L E P Q (braidTo (blockObj E) (transferWord true k.succ false)
      (transferWord_braidList true k.succ false).1))
    {h₂ : braidList (if k.val = 4 then turnWord.reverse.map (fun s => (s.1, !s.2)) else []) l = m}
    (hg : HasBlockValue hθ D W L E Q R (braidTo (blockObj E) _ h₂))
    (hk : HasBlockValue hθ D W L E R T (braidTo (blockObj E) (transferWord true k.castSucc true)
      (transferWord_braidList true k.castSucc true).1))
    (hl : l = bandTop true k.succ false) (hQ : Q.height ∈ L) (hR : R.height ∈ L)
    (hP : P.height ∈ insert 0 L) (hT : T.height ∈ insert 1 L) (hL : L ⊆ Set.Ioo 0 1)
    (hPQ : P.height < Q.height) (hQR : Q.height < R.height) (hRT : R.height < T.height) :
    HasBlockValue hθ D W L E P T (braidTo (blockObj E) _ (betweenBack_braidList k)) := by
  subst hl
  exact hf.trans_braid_three hg hk rfl (h₂.symm.trans (band_join k).2.symm) hQ hR hP hT hL hPQ hQR
    hRT _

/-- A step of a letter below what is above it. -/
private theorem window_step {P' : ℕ → D.Row} {N j : ℕ} {l m n : List Strand}
    {f : listObj (blockObj E) l ⟶ listObj (blockObj E) m}
    {g : listObj (blockObj E) m ⟶ listObj (blockObj E) n}
    (hL : L ⊆ Set.Ioo 0 1) (hbot : (P' 0).height ∈ insert 0 L)
    (htop : (P' N).height ∈ insert 1 L) (hmid : ∀ i, 0 < i → i < N → (P' i).height ∈ L)
    (hlt : ∀ i < N, (P' i).height < (P' (i + 1)).height) (hj : j + 1 < N)
    (hf : HasBlockValue hθ D W L E (P' j) (P' (j + 1)) f)
    (hg : HasBlockValue hθ D W L E (P' (j + 1)) (P' N) g) :
    HasBlockValue hθ D W L E (P' j) (P' N) (f ≫ g) := by
  have hup : ∀ i, j + 1 < i → i ≤ N → (P' (j + 1)).height < (P' i).height := fun i hi => by
    induction i, hi using Nat.le_induction with
    | base => exact fun _ => hlt _ hj
    | succ i _ ih => exact fun h => (ih (by omega)).trans (hlt i (by omega))
  refine hf.trans hg (hmid _ j.succ_pos hj) ?_ htop hL (hlt j (by omega)) (hup N hj le_rfl)
  rcases Nat.eq_zero_or_pos j with rfl | h
  exacts [hbot, Or.inr (hmid j h (by omega))]

variable {P : ℕ → D.Row} (hL : L ⊆ Set.Ioo 0 1) (hbot : (P 0).height ∈ insert 0 L)
  (htop : (P 17).height ∈ insert 1 L) (hmid : ∀ j, 0 < j → j < 17 → (P j).height ∈ L)
  (hlt : ∀ j < 17, (P j).height < (P (j + 1)).height)
include hL hbot htop hmid hlt

/-- **The windows of a letter give its picture.**  The germ of the flip `k` is between the rows
`16 - 2 k` and `17 - 2 k`; the two saddles stand over their crossings. -/
theorem hasBlockValue_letterPicture_windows
    {f₀ : blockObj E (.new 0 false) ⊗ blockObj E (.new 0 true) ⟶
      blockObj E (.old 4) ⊗ blockObj E (.old 6)}
    {f₁ : blockObj E (.new 1 true) ⊗ blockObj E (.new 1 false) ⟶
      blockObj E (.old 3) ⊗ blockObj E (.old 5)}
    {f₂ : blockObj E (.new 2 true) ⊗ blockObj E (.new 2 false) ⟶
      blockObj E (.old 1) ⊗ blockObj E (.new 1 true)}
    {f₃ : blockObj E (.new 3 false) ⊗ blockObj E (.new 3 true) ⟶
      blockObj E (.new 0 true) ⊗ blockObj E (.old 8)}
    {f₄ : blockObj E (.new 4 true) ⊗ blockObj E (.new 4 false) ⟶
      blockObj E (.new 0 false) ⊗ blockObj E (.new 1 false)}
    {f₅ : blockObj E (.new 5 false) ⊗ blockObj E (.new 5 true) ⟶
      blockObj E (.new 3 true) ⊗ blockObj E (.old 9)}
    {f₆ : blockObj E (.new 6 true) ⊗ blockObj E (.new 6 false) ⟶
      blockObj E (.new 4 false) ⊗ blockObj E (.new 5 false)}
    {f₇ : blockObj E (.new 7 true) ⊗ blockObj E (.new 7 false) ⟶
      blockObj E (.old 0) ⊗ blockObj E (.new 2 true)}
    {f₈ : blockObj E (.new 8 false) ⊗ blockObj E (.new 8 true) ⟶
      blockObj E (.new 7 false) ⊗ blockObj E (.new 4 true)}
    (c₈ : HasBlockValue hθ D W L E (P 0) (P 1) (pairAct (blockObj E) f₈ (pairAt 2 (letterRow 8))))
    (c₇ : HasBlockValue hθ D W L E (P 2) (P 3) (pairAct (blockObj E) f₇ (pairAt 1 (letterRow 7))))
    (c₆ : HasBlockValue hθ D W L E (P 4) (P 5) (pairAct (blockObj E) f₆ (pairAt 14 (letterRow 6))))
    (c₅ : HasBlockValue hθ D W L E (P 6) (P 7) (pairAct (blockObj E) f₅ (pairAt 15 (letterRow 5))))
    (c₄ : HasBlockValue hθ D W L E (P 8) (P 9) (pairAct (blockObj E) f₄ (pairAt 8 (letterRow 4))))
    (c₃ : HasBlockValue hθ D W L E (P 10) (P 11)
      (pairAct (blockObj E) f₃ (pairAt 3 (letterRow 3))))
    (c₂ : HasBlockValue hθ D W L E (P 12) (P 13)
      (pairAct (blockObj E) f₂ (pairAt 13 (letterRow 2))))
    (c₁ : HasBlockValue hθ D W L E (P 14) (P 15) (braidTo (blockObj E) [(13, true)]
      (l := bandTop false 1 true) (m := letterRow 1) rfl ≫
        pairAct (blockObj E) f₁ (pairAt 13 (letterRow 1))))
    (c₀ : HasBlockValue hθ D W L E (P 16) (P 17) (braidTo (blockObj E) [(3, true)]
      (l := bandTop false 0 true) (m := letterRow 0) rfl ≫
        pairAct (blockObj E) f₀ (pairAt 3 (letterRow 0))))
    (b : ∀ k : Fin 8, HasBlockValue hθ D W L E (P (15 - 2 * k)) (P (16 - 2 * k))
      (braidTo (blockObj E) _ (between_braidList k))) :
    HasBlockValue hθ D W L E (P 0) (P 17)
      (letterPicture (blockObj E) f₀ f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈) := by
  have t : ∀ {j : ℕ} {l m n : List Strand} {f : listObj (blockObj E) l ⟶ listObj (blockObj E) m}
      {g : listObj (blockObj E) m ⟶ listObj (blockObj E) n}, j + 1 < 17 →
      HasBlockValue hθ D W L E (P j) (P (j + 1)) f →
        HasBlockValue hθ D W L E (P (j + 1)) (P 17) g →
          HasBlockValue hθ D W L E (P j) (P 17) (f ≫ g) :=
    fun hj hf hg => window_step hL hbot htop hmid hlt hj hf hg
  have s₀ : braidTo (blockObj E) [(7, false), (6, false), (5, true), (4, true), (3, true)]
      (m := letterRow 0) (l := replaced (.old 3) (.old 5) 13 (letterRow 1)) rfl =
      braidTo (blockObj E) [(7, false), (6, false), (5, true), (4, true)]
          (m := bandTop false 0 true) (l := replaced (.old 3) (.old 5) 13 (letterRow 1)) rfl ≫
        braidTo (blockObj E) [(3, true)] rfl :=
    (braidTo_comp (blockObj E) (w := [(7, false), (6, false), (5, true), (4, true)]) rfl rfl rfl).symm
  have s₁ : braidTo (blockObj E)
      [(8, false), (9, false), (10, false), (11, true), (12, true), (13, true)]
      (m := letterRow 1) (l := replaced (.old 1) (.new 1 true) 13 (letterRow 2)) rfl =
      braidTo (blockObj E) [(8, false), (9, false), (10, false), (11, true), (12, true)]
          (m := bandTop false 1 true) (l := replaced (.old 1) (.new 1 true) 13 (letterRow 2)) rfl ≫
        braidTo (blockObj E) [(13, true)] rfl :=
    (braidTo_comp (blockObj E) (w := [(8, false), (9, false), (10, false), (11, true), (12, true)]) rfl rfl rfl).symm
  unfold letterPicture
  rw [s₀, s₁]
  have t' : ∀ {j : ℕ} {l m n p : List Strand} {f : listObj (blockObj E) l ⟶ listObj (blockObj E) m}
      {σ : listObj (blockObj E) m ⟶ listObj (blockObj E) n}
      {g : listObj (blockObj E) n ⟶ listObj (blockObj E) p}, j + 1 < 17 →
      HasBlockValue hθ D W L E (P j) (P (j + 1)) f →
        HasBlockValue hθ D W L E (P (j + 1)) (P 17) (σ ≫ g) →
          HasBlockValue hθ D W L E (P j) (P 17) ((f ≫ σ) ≫ g) := fun hj hf hg => by
    rw [Category.assoc]
    exact t hj hf hg
  have t₁ : ∀ {j : ℕ} {l m n p : List Strand} {f : listObj (blockObj E) l ⟶ listObj (blockObj E) m}
      {σ : listObj (blockObj E) m ⟶ listObj (blockObj E) n}
      {g : listObj (blockObj E) n ⟶ listObj (blockObj E) p}, j + 1 < 17 →
      HasBlockValue hθ D W L E (P j) (P (j + 1)) (f ≫ σ) →
        HasBlockValue hθ D W L E (P (j + 1)) (P 17) g →
          HasBlockValue hθ D W L E (P j) (P 17) (f ≫ σ ≫ g) := fun hj hf hg => by
    rw [← Category.assoc]
    exact t hj hf hg
  exact t (by omega) c₈ <| t (by omega) ((b 7).braid_cast (by decide) rfl rfl _) <|
    t (by omega) c₇ <| t (by omega) ((b 6).braid_cast (by decide) rfl rfl _) <|
    t (by omega) c₆ <| t (by omega) ((b 5).braid_cast (by decide) rfl rfl _) <|
    t (by omega) c₅ <| t (by omega) ((b 4).braid_cast (by decide) rfl rfl _) <|
    t (by omega) c₄ <| t (by omega) ((b 3).braid_cast (by decide) rfl rfl _) <|
    t (by omega) c₃ <| t (by omega) ((b 2).braid_cast (by decide) rfl rfl _) <|
    t (by omega) c₂ <| t' (by omega) ((b 1).braid_cast (by decide) rfl rfl _) <|
    t₁ (by omega) c₁ <| t' (by omega) ((b 0).braid_cast (by decide) rfl rfl _) c₀

/-- **The windows of a letter run backwards give its picture.**  The germ of the flip `k` is
between the rows `2 k` and `2 k + 1`; the two saddles stand under their crossings. -/
theorem hasBlockValue_letterPictureBack_windows
    {g₀ : blockObj E (.old 4) ⊗ blockObj E (.old 6) ⟶
      blockObj E (.new 0 false) ⊗ blockObj E (.new 0 true)}
    {g₁ : blockObj E (.old 3) ⊗ blockObj E (.old 5) ⟶
      blockObj E (.new 1 true) ⊗ blockObj E (.new 1 false)}
    {g₂ : blockObj E (.old 1) ⊗ blockObj E (.new 1 true) ⟶
      blockObj E (.new 2 true) ⊗ blockObj E (.new 2 false)}
    {g₃ : blockObj E (.new 0 true) ⊗ blockObj E (.old 8) ⟶
      blockObj E (.new 3 false) ⊗ blockObj E (.new 3 true)}
    {g₄ : blockObj E (.new 0 false) ⊗ blockObj E (.new 1 false) ⟶
      blockObj E (.new 4 true) ⊗ blockObj E (.new 4 false)}
    {g₅ : blockObj E (.new 3 true) ⊗ blockObj E (.old 9) ⟶
      blockObj E (.new 5 false) ⊗ blockObj E (.new 5 true)}
    {g₆ : blockObj E (.new 4 false) ⊗ blockObj E (.new 5 false) ⟶
      blockObj E (.new 6 true) ⊗ blockObj E (.new 6 false)}
    {g₇ : blockObj E (.old 0) ⊗ blockObj E (.new 2 true) ⟶
      blockObj E (.new 7 true) ⊗ blockObj E (.new 7 false)}
    {g₈ : blockObj E (.new 7 false) ⊗ blockObj E (.new 4 true) ⟶
      blockObj E (.new 8 false) ⊗ blockObj E (.new 8 true)}
    (c₀ : HasBlockValue hθ D W L E (P 0) (P 1)
      (pairAct (blockObj E) g₀ (pairAt 3 (letterRow 0)) ≫ braidTo (blockObj E) [(3, false)]
        (l := replaced (.new 0 false) (.new 0 true) 3 (letterRow 0))
        (m := bandBottom true 8 false) rfl))
    (c₁ : HasBlockValue hθ D W L E (P 2) (P 3)
      (pairAct (blockObj E) g₁ (pairAt 13 (letterRow 1)) ≫ braidTo (blockObj E) [(13, false)]
        (l := replaced (.new 1 true) (.new 1 false) 13 (letterRow 1))
        (m := bandBottom true 7 false) rfl))
    (c₂ : HasBlockValue hθ D W L E (P 4) (P 5) (pairAct (blockObj E) g₂ (pairAt 13 (letterRow 2))))
    (c₃ : HasBlockValue hθ D W L E (P 6) (P 7) (pairAct (blockObj E) g₃ (pairAt 3 (letterRow 3))))
    (c₄ : HasBlockValue hθ D W L E (P 8) (P 9) (pairAct (blockObj E) g₄ (pairAt 8 (letterRow 4))))
    (c₅ : HasBlockValue hθ D W L E (P 10) (P 11)
      (pairAct (blockObj E) g₅ (pairAt 15 (letterRow 5))))
    (c₆ : HasBlockValue hθ D W L E (P 12) (P 13)
      (pairAct (blockObj E) g₆ (pairAt 14 (letterRow 6))))
    (c₇ : HasBlockValue hθ D W L E (P 14) (P 15)
      (pairAct (blockObj E) g₇ (pairAt 1 (letterRow 7))))
    (c₈ : HasBlockValue hθ D W L E (P 16) (P 17)
      (pairAct (blockObj E) g₈ (pairAt 2 (letterRow 8))))
    (b : ∀ k : Fin 8, HasBlockValue hθ D W L E (P (15 - 2 * k)) (P (16 - 2 * k))
      (braidTo (blockObj E) _ (betweenBack_braidList k))) :
    HasBlockValue hθ D W L E (P 0) (P 17)
      (letterPictureBack (blockObj E) g₀ g₁ g₂ g₃ g₄ g₅ g₆ g₇ g₈) := by
  have t : ∀ {j : ℕ} {l m n : List Strand} {f : listObj (blockObj E) l ⟶ listObj (blockObj E) m}
      {g : listObj (blockObj E) m ⟶ listObj (blockObj E) n}, j + 1 < 17 →
      HasBlockValue hθ D W L E (P j) (P (j + 1)) f →
        HasBlockValue hθ D W L E (P (j + 1)) (P 17) g →
          HasBlockValue hθ D W L E (P j) (P 17) (f ≫ g) :=
    fun hj hf hg => window_step hL hbot htop hmid hlt hj hf hg
  have s₁ : braidTo (blockObj E) [(3, false), (4, false), (5, false), (6, true), (7, true)]
      (l := replaced (.new 0 false) (.new 0 true) 3 (letterRow 0))
      (m := replaced (.old 3) (.old 5) 13 (letterRow 1)) rfl =
      braidTo (blockObj E) [(3, false)] (m := bandBottom true 8 false)
          (l := replaced (.new 0 false) (.new 0 true) 3 (letterRow 0)) rfl ≫
        braidTo (blockObj E) [(4, false), (5, false), (6, true), (7, true)] rfl :=
    (braidTo_comp (blockObj E) (w := [(3, false)]) rfl rfl rfl).symm
  have s₂ : braidTo (blockObj E)
      [(13, false), (12, false), (11, false), (10, true), (9, true), (8, true)]
      (l := replaced (.new 1 true) (.new 1 false) 13 (letterRow 1))
      (m := replaced (.old 1) (.new 1 true) 13 (letterRow 2)) rfl =
      braidTo (blockObj E) [(13, false)] (m := bandBottom true 7 false)
          (l := replaced (.new 1 true) (.new 1 false) 13 (letterRow 1)) rfl ≫
        braidTo (blockObj E) [(12, false), (11, false), (10, true), (9, true), (8, true)] rfl :=
    (braidTo_comp (blockObj E) (w := [(13, false)]) rfl rfl rfl).symm
  unfold letterPictureBack
  rw [s₁, s₂]
  have t' : ∀ {j : ℕ} {l m n p q : List Strand}
      {f : listObj (blockObj E) l ⟶ listObj (blockObj E) m}
      {σ : listObj (blockObj E) m ⟶ listObj (blockObj E) n}
      {g : listObj (blockObj E) n ⟶ listObj (blockObj E) p}
      {g' : listObj (blockObj E) p ⟶ listObj (blockObj E) q}, j + 2 < 17 →
      HasBlockValue hθ D W L E (P j) (P (j + 1)) (f ≫ σ) →
        HasBlockValue hθ D W L E (P (j + 1)) (P (j + 2)) g →
          HasBlockValue hθ D W L E (P (j + 2)) (P 17) g' →
            HasBlockValue hθ D W L E (P j) (P 17) (f ≫ (σ ≫ g) ≫ g') := fun hj hf hg hg' => by
    rw [Category.assoc, ← Category.assoc]
    exact t (by omega) hf (t hj hg hg')
  exact t' (by omega) c₀ ((b 7).braid_cast (by decide) rfl rfl _) <|
    t' (by omega) c₁ ((b 6).braid_cast (by decide) rfl rfl _) <|
    t (by omega) c₂ <| t (by omega) ((b 5).braid_cast (by decide) rfl rfl _) <|
    t (by omega) c₃ <| t (by omega) ((b 4).braid_cast (by decide) rfl rfl _) <|
    t (by omega) c₄ <| t (by omega) ((b 3).braid_cast (by decide) rfl rfl _) <|
    t (by omega) c₅ <| t (by omega) ((b 2).braid_cast (by decide) rfl rfl _) <|
    t (by omega) c₆ <| t (by omega) ((b 1).braid_cast (by decide) rfl rfl _) <|
    t (by omega) c₇ <| t (by omega) ((b 0).braid_cast (by decide) rfl rfl _) c₈

end Windows

section Coupons

variable {M : Type w} {o : M → C} {d : M → ℕ} {pre post : List M} {lab : Strand → M}
  {E : Strand → List (C × Bool)}
  {hE : ∀ s, (E s).map signedObj = (rowLabels d pre post lab s).map o}

/-- **The coupon of a window from the value of its germ.** -/
theorem Germ.HasSpanValue.hasBlockValue_windowPair {lo up : ℝ} {ι : Type*}
    {G : Germ D lo up ι} {z z' : ℝ} {l es es' r : List ι} {a b a' b' : Strand}
    {x y x' y' : C × Bool} {i : ℕ} {row : List Strand}
    {g : signedObj x ⊗ signedObj y ⟶ signedObj x' ⊗ signedObj y'}
    (h : G.HasSpanValue hθ W L z z' l es es' r (Mc := [x, y]) (Mc' := [x', y']) g)
    (hP : P.height = z) (hQ : Q.height = z')
    (hr : ∀ s ∈ [a, b, a', b'], ∀ blk c, s ≠ .rest blk c) (ha : E a = [x]) (hb : E b = [y])
    (ha' : E a' = [x']) (hb' : E b' = [y'])
    (pa : signedObj x = rowObj o d pre post lab a) (pb : signedObj y = rowObj o d pre post lab b)
    (pa' : signedObj x' = rowObj o d pre post lab a')
    (pb' : signedObj y' = rowObj o d pre post lab b')
    (eL : G.leftWord ++ l.map G.letter = flatMap' E (row.take i))
    (eR : r.map G.letter ++ G.rightWord = flatMap' E (row.drop (i + 2)))
    {f : rowObj o d pre post lab a ⊗ rowObj o d pre post lab b ⟶
      rowObj o d pre post lab a' ⊗ rowObj o d pre post lab b'}
    (hg : g = (eqToHom pa ⊗ₘ eqToHom pb) ≫ f ≫ (eqToHom pa'.symm ⊗ₘ eqToHom pb'.symm)) :
    HasBlockValue hθ D W L E P Q
      (pairAct (blockObj E) (windowPair o d pre post lab hE f) (pairAt i row)) := by
  rw [windowPair_eq_blockPair o d pre post lab hE hr ha hb ha' hb' pa pb pa' pb' f, ← hg]
  exact h.hasBlockValue hP hQ ha hb ha' hb' eL eR

end Coupons

end RibbonGraphB.Diagram

end
