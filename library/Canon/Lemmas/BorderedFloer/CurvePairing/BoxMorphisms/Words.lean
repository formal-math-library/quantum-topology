/-
The arc system of one word: its exchange, the absence of closed runs, and turning words.
-/
import Canon.Lemmas.BorderedFloer.CurvePairing.BoxMorphisms.Strands
import Canon.Lemmas.BorderedFloer.CurvePairing.Turning
import Canon.Lemmas.BorderedFloer.CurveTwist.Duality
import Canon.Lemmas.BorderedFloer.CurveUniqueness.Merge

/-!
# One word

The exchanged arc system of a word is the one of the word with the directions `d` replaced by
`3 - d` and the contragredient local system.  A run that closes up turns the same way at every
step, and a word that does so does not change when each direction is replaced by the opposite
one.

## Main definitions

* `BorderedFloer.CurvePairing.wordPiece`: the type D structure of one word.

## Main statements

* `BorderedFloer.CurvePairing.isDefined_exchange_wordPiece`: the exchange of a word.
* `BorderedFloer.CurvePairing.isAcyclic_wordSystem`: words that do not turn.
* `BorderedFloer.CurvePairing.isHomotopyEquivalent_wordPiece_add_two`: turning words.
-/

noncomputable section

namespace BorderedFloer.CurvePairing

open CurveUniqueness CurveClassification CurveTwist

variable {k n : ℕ} {w : Fin (k + 1) → ZMod 4}

/-- The type D structure of one reduced word. -/
def wordPiece (hw : IsReducedWord w) (Φ : GL (Fin n) (ZMod 2)) :
    TypeD (Fin (k + 1) × Fin n) where
  idem x := ((w x.1).val : ZMod 2) + 1
  δ := wordArrows w Φ
  idem_mul_δ_mul_idem x y := Subtype.ext (Matrix.ext fun a b => by
    rw [coe_ι_mul_mul_ι_apply]
    split_ifs with h
    · rfl
    · exact (not_not.1 fun hne => h (coe_wordArrows_idem hw _ _ _ _ _ hne)).symm)
  δ_mul_δ := wordArrows_mul_self hw Φ

/-- The structure of a word is the one of its arc system. -/
theorem isDefined_wordPiece (hw : IsReducedWord w) (Φ : GL (Fin n) (ZMod 2)) :
    (wordSystem w hw Φ).IsDefined (wordPiece hw Φ) :=
  isDefined_wordSystem hw Φ _ (fun _ => rfl) rfl

/-- **The exchange of a word.** -/
theorem isDefined_exchange_wordPiece (hw : IsReducedWord w) (Φ : GL (Fin n) (ZMod 2))
    (hw' : IsReducedWord fun i => 3 - w i) :
    (wordSystem w hw Φ).exchange.IsDefined (wordPiece hw' (transposeUnit Φ⁻¹)) := by
  let B := wordSystem w hw Φ
  have hB : (wordSystem (fun i => 3 - w i) hw' (transposeUnit Φ⁻¹)).IsDefined
      (wordPiece hw' (transposeUnit Φ⁻¹)) := isDefined_wordPiece hw' _
  have hside : ∀ z : Fin (k + 1) × Bool,
      exchangeSide (letterSide w z) = letterSide (fun i => 3 - w i) z := by
    have key : ∀ (d : ZMod 4) (b : Bool), exchangeSide (if b then inSide d else outSide d) =
        if b then inSide (3 - d) else outSide (3 - d) := by decide
    exact fun z => key _ _
  have hflip : ∀ p, B.flips p =
      if isRising w p then !isRising (fun i => 3 - w i) p else isRising (fun i => 3 - w i) p := by
    intro p
    have key : ∀ a b : ZMod 4, b ≠ a + 2 →
        decide (exchangeSide (if decide (inSide a < outSide b) then outSide b else inSide a) <
          exchangeSide (if decide (inSide a < outSide b) then inSide a else outSide b)) =
        if decide (inSide a < outSide b) then !decide (inSide (3 - a) < outSide (3 - b))
          else decide (inSide (3 - a) < outSide (3 - b)) := by decide
    refine Eq.trans ?_ (key (w p) (w (p + 1)) (hw p))
    unfold ArcSystem.flips ArcSystem.endSideAt
    by_cases h : inSide (w p) < outSide (w (p + 1)) <;>
      simp [B, wordSystem, letterEnd, letterSide, isRising, h]
  have hend : ∀ e : Fin (k + 1) × Bool, B.endpoint (e.1, e.2 != B.flips e.1) =
      letterEnd (fun i => 3 - w i) e := by
    rintro ⟨p, x⟩
    rw [hflip]
    by_cases h : isRising w p <;> cases x <;> cases h' : isRising (fun i => 3 - w i) p <;>
      simp [B, wordSystem, letterEnd, h, h']
  have htinv : ∀ A : GL (Fin n) (ZMod 2), (transposeUnit A)⁻¹ = transposeUnit A⁻¹ :=
    fun A => Units.ext rfl
  have hA : ∀ i : Fin (k + 1), arcMatrix (transposeUnit Φ⁻¹) i =
      transposeUnit (arcMatrix Φ i)⁻¹ := fun i => by
    unfold arcMatrix
    split_ifs
    · rfl
    · rw [inv_one]; exact Units.ext Matrix.transpose_one.symm
  have hlink : ∀ p : B.Arc, transposeUnit (if B.flips p then B.link p else (B.link p)⁻¹) =
      (wordSystem (fun i => 3 - w i) hw' (transposeUnit Φ⁻¹)).link p := fun p => by
    rw [hflip]
    by_cases h : isRising w p <;> cases h' : isRising (fun i => 3 - w i) p <;>
      simp [B, h, h', hA, htinv]
  refine ⟨fun z => ?_, fun z y s t => (hB.2 z y s t).trans (Finset.sum_congr rfl fun p _ => ?_)⟩
  · rw [hB.1 z]
    exact congrArg sideIdem (hside (z.1, false)).symm
  · have e₀ : letterEnd (fun i => 3 - w i) (p, false) = B.exchange.endpoint (p, false) :=
      (hend (p, false)).symm
    have e₁ : letterEnd (fun i => 3 - w i) (p, true) = B.exchange.endpoint (p, true) :=
      (hend (p, true)).symm
    have s₀ : letterSide (fun i => 3 - w i) (letterEnd (fun i => 3 - w i) (p, false)) =
        B.exchange.side (B.exchange.endpoint (p, false)) := by rw [← hside, e₀]; rfl
    have s₁ : letterSide (fun i => 3 - w i) (letterEnd (fun i => 3 - w i) (p, true)) =
        B.exchange.side (B.exchange.endpoint (p, true)) := by rw [← hside, e₁]; rfl
    exact if_congr (Iff.of_eq (congrArg₂ And (congrArg (fun u => z.1 = u) (congrArg Prod.fst e₀))
      (congrArg₂ And (congrArg (fun u => s = u) s₀)
        (congrArg₂ And (congrArg (fun u => y.1 = u) (congrArg Prod.fst e₁))
          (congrArg (fun u => t = u) s₁)))))
      (congrArg (fun L : GL (Fin n) (ZMod 2) => L.1 z.2 y.2) (hlink p).symm) rfl

/-- **A word that does not turn has no closed runs.** -/
theorem isAcyclic_wordSystem (hw : IsReducedWord w) (Φ : GL (Fin n) (ZMod 2))
    (hT : ¬ IsTurning w) : (wordSystem w hw Φ).IsAcyclic := by
  set B := wordSystem w hw Φ with hB
  intro e₀ K hK
  have hadd : ∀ a b e, B.stepsEnd (a + b) e = (B.stepsEnd a e).bind (B.stepsEnd b) := by
    intro a b e
    induction b with
    | zero => cases h : B.stepsEnd a e <;> simp [ArcSystem.stepsEnd]
    | succ b ih =>
      show (B.stepsEnd (a + b) e).bind B.nextEnd = _
      rw [ih, Option.bind_assoc]
      rfl
  have hall : ∀ m, ∃ f, B.stepsEnd m e₀ = some f := by
    intro m
    have hper : ∀ q, B.stepsEnd (q * (K + 1)) e₀ = some e₀ := by
      intro q
      induction q with
      | zero => rw [Nat.zero_mul]; rfl
      | succ q ih => rw [Nat.succ_mul, hadd, ih]; exact hK
    cases h : B.stepsEnd m e₀ with
    | some f => exact ⟨f, rfl⟩
    | none =>
      have hle : m ≤ m * (K + 1) := Nat.le_mul_of_pos_right m K.succ_pos
      have hcontra := hadd m (m * (K + 1) - m) e₀
      rw [Nat.add_sub_cancel' hle, hper, h] at hcontra
      exact absurd hcontra (by simp)
  obtain ⟨i₀, b, hb⟩ : ∃ i₀ b, letterEnd w e₀ = (i₀, b) := ⟨_, _, rfl⟩
  -- a step moves one letter in the direction of the end
  have hstep : ∀ f g : Fin (k + 1) × Bool, B.nextEnd f = some g → ∀ i b, letterEnd w f = (i, b) →
      letterEnd w g = (if b then i + 1 else i - 1, b) ∧
        if b then outSide (w (i + 1)) = inSide (w i) + 1
          else inSide (w (i - 1)) = outSide (w i) + 1 := by
    intro f g hg i b hi
    simp only [ArcSystem.nextEnd, Option.map_eq_some_iff] at hg
    obtain ⟨⟨g', M⟩, hg, rfl⟩ := hg
    obtain ⟨hs, hg', -⟩ := B.strandStep_eq_some hg
    have hother : letterEnd w (f.1, !f.2) = (if b then i + 1 else i - 1, !b) := by
      have hf : f = (letterEnd w).symm (i, b) := by rw [← hi, Equiv.symm_apply_apply]
      subst hf
      cases b <;> simp [letterEnd]
    refine ⟨?_, ?_⟩
    · show letterEnd w g' = _
      rw [hg']
      show letterEnd w ((letterEnd w).symm (_, !_)) = _
      rw [Equiv.apply_symm_apply]
      show ((letterEnd w (f.1, !f.2)).1, !(letterEnd w (f.1, !f.2)).2) = _
      rw [hother, Bool.not_not]
    · change letterSide w (letterEnd w (f.1, !f.2)) = letterSide w (letterEnd w f) + 1 at hs
      rw [hother, hi] at hs
      cases b <;> simpa [letterSide] using hs
  -- every letter is passed
  have hcover : ∀ j, ∃ m f, B.stepsEnd m e₀ = some f ∧ letterEnd w f = (j, b) := by
    have hclosed : ∀ j, (∃ m f, B.stepsEnd m e₀ = some f ∧ letterEnd w f = (j, b)) →
        ∃ m f, B.stepsEnd m e₀ = some f ∧ letterEnd w f = (if b then j + 1 else j - 1, b) := by
      rintro j ⟨m, f, hm, hf⟩
      obtain ⟨g, hg⟩ := hall (m + 1)
      refine ⟨m + 1, g, hg, (hstep f g ?_ j b hf).1⟩
      change (B.stepsEnd m e₀).bind B.nextEnd = some g at hg
      rwa [hm] at hg
    intro j
    have hshift : ∀ d : Fin (k + 1), ∃ m f, B.stepsEnd m e₀ = some f ∧
        letterEnd w f = (if b then i₀ + d else i₀ - d, b) := by
      intro d
      induction d using Fin.induction with
      | zero => exact ⟨0, e₀, rfl, by cases b <;> simp [hb]⟩
      | succ d ih =>
        have := hclosed _ ih
        rw [← Fin.coeSucc_eq_succ]
        cases b
        · simpa [sub_sub] using this
        · simpa [add_assoc] using this
    cases b
    · simpa using hshift (i₀ - j)
    · simpa using hshift (j - i₀)
  have hnext : ∀ j, if b then outSide (w (j + 1)) = inSide (w j) + 1
      else inSide (w (j - 1)) = outSide (w j) + 1 := by
    intro j
    obtain ⟨m, f, hm, hf⟩ := hcover j
    obtain ⟨g, hg⟩ := hall (m + 1)
    change (B.stepsEnd m e₀).bind B.nextEnd = some g at hg
    rw [hm] at hg
    exact (hstep f g hg j b hf).2
  cases b
  · refine hT ⟨1, Or.inl rfl, fun i => ?_⟩
    have key : ∀ a c : ZMod 4, inSide a = outSide c + 1 → c = a + 1 := by decide
    have h := hnext (i + 1)
    simp only [Bool.false_eq_true, if_false, add_sub_cancel_right] at h
    exact key _ _ h
  · refine hT ⟨-1, Or.inr rfl, fun i => ?_⟩
    have key : ∀ a c : ZMod 4, outSide c = inSide a + 1 → c = a + -1 := by decide
    exact key _ _ (by simpa using hnext i)

/-- The dual of a word. -/
theorem isHomotopyEquivalent_dual_wordPiece (hw : IsReducedWord w) (Φ : GL (Fin n) (ZMod 2)) :
    (dual (wordPiece hw Φ)).IsHomotopyEquivalent
      (wordPiece (isReducedWord_exchange hw) (transposeUnit Φ⁻¹)) := by
  refine isHomotopyEquivalent_of_renaming (Equiv.refl _) (fun x => ?_) fun x y => ?_
  · have key : ∀ d : ZMod 4, ((1 - d : ZMod 4).val : ZMod 2) + 1 = ((d.val : ZMod 2) + 1) + 1 := by
      decide
    exact key _
  · exact (congrFun (congrFun (dualMatrix_wordArrows hw Φ) x) y).symm

/-- The opposite directions keep a word reduced. -/
theorem isReducedWord_add_two (hw : IsReducedWord w) : IsReducedWord fun i => w i + 2 :=
  fun i h => hw i (add_right_cancel h)

/-- **A turning word does not see the opposite directions.** -/
theorem isHomotopyEquivalent_wordPiece_add_two (hw : IsReducedWord w) (hT : IsTurning w)
    (Φ : GL (Fin n) (ZMod 2)) :
    (wordPiece (isReducedWord_add_two hw) Φ).IsHomotopyEquivalent (wordPiece hw Φ) := by
  obtain ⟨ε, hε, hT⟩ := hT
  have hletter : ∀ i, w (i + 1 + 1) = w i + 2 := fun i => by
    rw [hT, hT, add_assoc]
    rcases hε with rfl | rfl <;> exact congrArg _ (by decide)
  let u : ∀ _ : Fin 1, Fin (k + 1) → ZMod 4 := fun _ i => w i + 2
  let v : ∀ _ : Fin 1, Fin (k + 1) → ZMod 4 := fun _ => w
  let F : WordFold (k := fun _ : Fin 1 => k) (rk := fun _ : Fin 1 => n)
      (k' := fun _ : Fin 1 => k) (rk' := fun _ : Fin 1 => n) u (fun _ => Φ) v fun _ => Φ :=
    { image := id
      dir := fun _ => true
      pos := fun _ => (Equiv.addRight (1 : Fin (k + 1))).trans (Equiv.addRight 1)
      letter := fun _ i => hletter i
      pos_add_one := fun _ i => by simp
      mark := fun _ => ((Equiv.addRight (1 : Fin (k + 1))).trans (Equiv.addRight 1)).symm (Fin.last k)
      pos_mark := fun _ => Equiv.apply_symm_apply _ _
      sum := fun b =>
        { toFun := fun x => x ⟨b, rfl⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun x _ => x
          left_inv := fun x => funext fun c => congrArg x (Subtype.ext c.2.symm)
          right_inv := fun _ => rfl }
      sum_single := fun b c x => by
        obtain rfl : c = ⟨b, rfl⟩ := Subtype.ext c.2
        simp }
  let e : ((c : Fin 1) × (Fin (k + 1) × Fin n)) ≃ Fin (k + 1) × Fin n :=
    { toFun := fun x => x.2
      invFun := fun x => ⟨0, x⟩
      left_inv := fun ⟨c, x⟩ => by obtain rfl := Subsingleton.elim c 0; rfl
      right_inv := fun _ => rfl }
  have hsum := F.isHomotopyEquivalent (fun _ => isReducedWord_add_two hw) (fun _ => hw)
    (wordTypeD u (fun _ => isReducedWord_add_two hw) fun _ => Φ) (fun _ => rfl) rfl
    (wordTypeD v (fun _ => hw) fun _ => Φ) (fun _ => rfl) rfl
  have hr : ∀ (x : Fin (k + 1) → ZMod 4) (hx : IsReducedWord x),
      (wordTypeD (fun _ : Fin 1 => x) (fun _ => hx) fun _ => Φ).IsHomotopyEquivalent
        (wordPiece hx Φ) := fun x hx => by
    refine isHomotopyEquivalent_of_renaming e (fun _ => rfl) ?_
    rintro ⟨c, a⟩ ⟨d, b⟩
    obtain rfl := Subsingleton.elim c d
    exact (Matrix.blockDiagonal'_apply_eq (fun _ : Fin 1 => wordArrows x Φ) c a b).symm
  exact CurveExistence.isHomotopyEquivalent_trans
    (CurveExistence.isHomotopyEquivalent_symm (hr _ (isReducedWord_add_two hw)))
    (CurveExistence.isHomotopyEquivalent_trans hsum (hr _ hw))

/-- Turning is kept by the exchange of the two directions. -/
theorem isTurning_one_sub (hT : IsTurning w) : IsTurning fun i => 1 - w i := by
  obtain ⟨ε, hε, hT⟩ := hT
  refine ⟨-ε, ?_, fun i => ?_⟩
  · rcases hε with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (by decide)
  · simp only [hT i]
    ring

end BorderedFloer.CurvePairing
