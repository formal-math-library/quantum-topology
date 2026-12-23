/-
Words with parallel local systems give the type D structure of one word with their sum.
-/
import Canon.Lemmas.BorderedFloer.CurveUniqueness.Gauge
import Canon.Lemmas.BorderedFloer.CurveUniqueness.Words

/-!
# Merging parallel words

Every family of reduced words with local systems has a type D structure.  If each word of a family
is a rotation or the reversal of a word of a second family, and the local systems over each word
of the second family add up to its local system, inverted for reversed words, then the two type D
structures are homotopy equivalent.

## Main definitions

* `BorderedFloer.CurveUniqueness.wordTypeD`: the type D structure of a family of words.
* `BorderedFloer.CurveUniqueness.WordFold`: a family of words lying over a second one.

## Main statements

* `BorderedFloer.CurveUniqueness.WordFold.isHomotopyEquivalent`: the structures of the two
  families of a fold are homotopy equivalent.
-/

noncomputable section

namespace BorderedFloer.CurveUniqueness

open TorusAlgebra CurveClassification

variable {r : ℕ} {k rk : Fin r → ℕ}

/-- The entries of a word matrix are between the idempotents of their generators. -/
theorem coe_wordArrows_idem {k n : ℕ} {w : Fin (k + 1) → ZMod 4} (hw : IsReducedWord w)
    (Φ : GL (Fin n) (ZMod 2)) (x y : Fin (k + 1) × Fin n) (a b : Fin 4)
    (h : (wordArrows w Φ x y).1 a b ≠ 0) :
    sideIdem a = ((w x.1).val : ZMod 2) + 1 ∧ sideIdem b = ((w y.1).val : ZMod 2) + 1 := by
  have hin : ∀ d : ZMod 4, sideIdem (inSide d) = ((d.val : ZMod 2)) + 1 := by decide
  have hout : ∀ d : ZMod 4, sideIdem (outSide d) = ((d.val : ZMod 2)) + 1 := by decide
  rw [coe_wordArrows hw] at h
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  by_contra hbad
  apply hi
  rw [if_neg, if_neg, add_zero]
  · rintro ⟨e1, e2, rfl, rfl, -⟩
    exact hbad ⟨e1 ▸ hout _, e2 ▸ hin _⟩
  · rintro ⟨e1, e2, rfl, rfl, -⟩
    exact hbad ⟨e1 ▸ hin _, e2 ▸ hout _⟩

/-- Two arrows of a reduced word do not compose. -/
theorem wordArrows_mul_self {k n : ℕ} {w : Fin (k + 1) → ZMod 4} (hw : IsReducedWord w)
    (Φ : GL (Fin n) (ZMod 2)) : wordArrows w Φ * wordArrows w Φ = 0 := by
  refine Matrix.ext fun x z => Subtype.ext (Matrix.ext fun a b => ?_)
  rw [coe_mul_matrix_apply]
  refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun m _ => ?_
  rw [coe_wordArrows hw, coe_wordArrows hw, Finset.sum_mul]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hsel : ∀ (P Q : Prop) [Decidable P] [Decidable Q] (p q : ZMod 2),
      (if P then p else 0) + (if Q then q else 0) ≠ 0 → P ∨ Q := fun P Q _ _ p q h => by
    by_contra hbad
    obtain ⟨hP, hQ⟩ := not_or.1 hbad
    simp [hP, hQ] at h
  have opp : ∀ d : ZMod 4, inSide d ≠ outSide d := by decide
  by_contra hne
  have h1 := left_ne_zero_of_mul hne
  have h2 := right_ne_zero_of_mul hne
  rcases hsel _ _ _ _ h1 with ⟨-, e, e', f, hlt⟩ | ⟨-, e, e', f, hlt⟩ <;>
    rcases hsel _ _ _ _ h2 with ⟨g, -, g', f', hlt'⟩ | ⟨g, -, g', f', hlt'⟩
  · -- the middle end would lie on both sides of one letter
    rw [g] at e
    rw [g', e] at f
    exact opp _ f
  · obtain rfl : j = i := add_right_cancel (g.symm.trans e)
    exact hlt.not_gt (e' ▸ f' ▸ hlt')
  · obtain rfl : i = j := e.symm.trans g
    exact hlt.not_gt (e' ▸ f' ▸ hlt')
  · rw [e] at g
    rw [g', ← g] at f
    exact opp _ f.symm

/-- The type D structure of a family of reduced words with local systems. -/
def wordTypeD (w : ∀ c, Fin (k c + 1) → ZMod 4) (hw : ∀ c, IsReducedWord (w c))
    (Φ : ∀ c, GL (Fin (rk c)) (ZMod 2)) :
    TypeD ((c : Fin r) × (Fin (k c + 1) × Fin (rk c))) where
  idem x := ((w x.1 x.2.1).val : ZMod 2) + 1
  δ := Matrix.blockDiagonal' fun c => wordArrows (w c) (Φ c)
  idem_mul_δ_mul_idem := by
    rintro ⟨c, x⟩ ⟨d, y⟩
    rcases eq_or_ne c d with rfl | hcd
    · rw [Matrix.blockDiagonal'_apply_eq]
      refine Subtype.ext (Matrix.ext fun a b => ?_)
      rw [coe_ι_mul_mul_ι_apply]
      split_ifs with h
      · rfl
      · exact (not_not.1 fun hne => h (coe_wordArrows_idem (hw c) _ _ _ _ _ hne)).symm
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hcd]
      simp
  δ_mul_δ := by
    rw [← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_zero]
    exact congrArg _ (funext fun c => wordArrows_mul_self (hw c) (Φ c))

/-- A family of words over a second one: each word is a rotation (`dir = true`) or a reversal
(`dir = false`) of its image, the letter after which the image turns around is marked, and the
local systems over each image add up to its own. -/
structure WordFold {r' : ℕ} {k' rk' : Fin r' → ℕ} (w : ∀ c, Fin (k c + 1) → ZMod 4)
    (Φ : ∀ c, GL (Fin (rk c)) (ZMod 2)) (w' : ∀ c, Fin (k' c + 1) → ZMod 4)
    (Φ' : ∀ c, GL (Fin (rk' c)) (ZMod 2)) where
  /-- The image of a word. -/
  image : Fin r → Fin r'
  /-- Whether the word runs as its image. -/
  dir : Fin r → Bool
  /-- The positions of the letters in the image. -/
  pos : ∀ c, Fin (k c + 1) ≃ Fin (k' (image c) + 1)
  /-- The letters agree, up to a half turn for reversed words. -/
  letter : ∀ c i, w' (image c) (pos c i) = if dir c then w c i else w c i + 2
  /-- Consecutive letters stay consecutive. -/
  pos_add_one : ∀ c i, pos c (i + 1) = if dir c then pos c i + 1 else pos c i - 1
  /-- The letter that goes to the marked end of the image. -/
  mark : ∀ c, Fin (k c + 1)
  /-- The marked letter. -/
  pos_mark : ∀ c, pos c (mark c) = if dir c then Fin.last _ else 0
  /-- The sum of the local systems over an image. -/
  sum : ∀ b, ((c : {c // image c = b}) → Fin (rk c) → ZMod 2) ≃ₗ[ZMod 2] (Fin (rk' b) → ZMod 2)
  /-- The local systems add up to that of the image. -/
  sum_single : ∀ b (c : {c // image c = b}) u, sum b (Pi.single c ((Φ c).1.mulVec u)) =
    if dir c.1 then (Φ' b).1.mulVec (sum b (Pi.single c u))
      else ((Φ' b)⁻¹).1.mulVec (sum b (Pi.single c u))

namespace WordFold

variable {r' : ℕ} {k' rk' : Fin r' → ℕ} {w : ∀ c, Fin (k c + 1) → ZMod 4}
  {Φ : ∀ c, GL (Fin (rk c)) (ZMod 2)} {w' : ∀ c, Fin (k' c + 1) → ZMod 4}
  {Φ' : ∀ c, GL (Fin (rk' c)) (ZMod 2)} (F : WordFold w Φ w' Φ')

/-- The change of basis at a letter: the local system after the marked letter. -/
def factor (c : Fin r) (i : Fin (k c + 1)) : GL (Fin (rk c)) (ZMod 2) :=
  if F.mark c < i then Φ c else 1

/-- The change of basis along an arc. -/
theorem factor_add_one (c : Fin r) (i : Fin (k c + 1)) :
    F.factor c (i + 1) * arcMatrix (Φ c) i =
      (if i = F.mark c then Φ c else 1) * F.factor c i := by
  unfold factor arcMatrix
  rcases eq_or_ne i (Fin.last (k c)) with rfl | hi
  · rw [Fin.last_add_one, if_neg (Fin.zero_le _).not_gt, if_pos rfl, one_mul]
    rcases eq_or_lt_of_le (Fin.le_last (F.mark c)) with h | h
    · rw [if_pos h.symm, if_neg h.not_lt, mul_one]
    · rw [if_neg h.ne', if_pos h, one_mul]
  · rw [if_neg hi, mul_one]
    have hv := Fin.val_add_one_of_lt (Fin.val_lt_last hi)
    have hlt : i < i + 1 := Fin.lt_def.2 (hv.symm ▸ Nat.lt_succ_self _)
    rcases lt_trichotomy (F.mark c) i with h | h | h
    · rw [if_pos (h.trans hlt), if_neg h.ne', if_pos h, one_mul]
    · rw [if_pos (h ▸ hlt), if_pos h.symm, if_neg h.not_lt, mul_one]
    · rw [if_neg (not_lt.2 (Fin.le_def.2 (by rw [hv]; exact h))), if_neg h.ne,
        if_neg h.not_gt, one_mul]

/-- The letter of a word over a letter of its image. -/
def letterOver {b : Fin r'} (c : {c // F.image c = b}) (j : Fin (k' b + 1)) : Fin (k c.1 + 1) :=
  (F.pos c.1).symm (Fin.cast (by rw [c.2]) j)

/-- The changed parts over one letter of the image. -/
def partsOver (v : ((c : Fin r) × (Fin (k c + 1) × Fin (rk c))) → ZMod 2) (b : Fin r')
    (j : Fin (k' b + 1)) (c : {c // F.image c = b}) : Fin (rk c.1) → ZMod 2 :=
  (F.factor c.1 (F.letterOver c j)).1.mulVec fun p => v ⟨c.1, (F.letterOver c j, p)⟩

/-- A vector of the first family carried to the second. -/
def sumVector (v : ((c : Fin r) × (Fin (k c + 1) × Fin (rk c))) → ZMod 2) :
    ((c : Fin r') × (Fin (k' c + 1) × Fin (rk' c))) → ZMod 2 :=
  fun z => F.sum z.1 (F.partsOver v z.1 z.2.1) z.2.2

/-- A vector of the second family carried to the first. -/
def splitVector (v : ((c : Fin r') × (Fin (k' c + 1) × Fin (rk' c))) → ZMod 2) :
    ((c : Fin r) × (Fin (k c + 1) × Fin (rk c))) → ZMod 2 :=
  fun x =>
    ((F.factor x.1 x.2.1)⁻¹).1.mulVec
      ((F.sum (F.image x.1)).symm (fun q => v ⟨F.image x.1, (F.pos x.1 x.2.1, q)⟩) ⟨x.1, rfl⟩) x.2.2

/-- The letter over the image of a letter. -/
theorem letterOver_pos (c : Fin r) (i : Fin (k c + 1)) :
    F.letterOver (b := F.image c) ⟨c, rfl⟩ (F.pos c i) = i := by
  simp [letterOver]

/-- Splitting undoes summing. -/
theorem splitVector_sumVector (v : ((c : Fin r) × (Fin (k c + 1) × Fin (rk c))) → ZMod 2) :
    F.splitVector (F.sumVector v) = v := by
  funext ⟨c, i, p⟩
  have h : ((F.sum (F.image c)).symm fun q =>
      F.sum (F.image c) (F.partsOver v (F.image c) (F.pos c i)) q) =
      F.partsOver v (F.image c) (F.pos c i) :=
    (F.sum (F.image c)).symm_apply_apply _
  show ((F.factor c i)⁻¹).1.mulVec (((F.sum (F.image c)).symm fun q =>
      F.sum (F.image c) (F.partsOver v (F.image c) (F.pos c i)) q) ⟨c, rfl⟩) p = v ⟨c, (i, p)⟩
  rw [h]
  unfold partsOver
  rw [F.letterOver_pos, Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    Matrix.one_mulVec]

/-- Summing undoes splitting. -/
theorem sumVector_splitVector (v : ((c : Fin r') × (Fin (k' c + 1) × Fin (rk' c))) → ZMod 2) :
    F.sumVector (F.splitVector v) = v := by
  funext ⟨b, j, q⟩
  have h : F.partsOver (F.splitVector v) b j = (F.sum b).symm fun q => v ⟨b, (j, q)⟩ := by
    funext ⟨c, hc⟩
    subst hc
    obtain ⟨i, rfl⟩ := (F.pos c).surjective j
    unfold partsOver
    rw [F.letterOver_pos]
    show (F.factor c i).1.mulVec (((F.factor c i)⁻¹).1.mulVec
      ((F.sum (F.image c)).symm (fun q => v ⟨F.image c, (F.pos c i, q)⟩) ⟨c, rfl⟩)) = _
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  show F.sum b (F.partsOver (F.splitVector v) b j) q = _
  rw [h, LinearEquiv.apply_symm_apply]

/-- The linear equivalence of the vectors of the two families. -/
def sumEquiv : (((c : Fin r) × (Fin (k c + 1) × Fin (rk c))) → ZMod 2) ≃ₗ[ZMod 2]
    (((c : Fin r') × (Fin (k' c + 1) × Fin (rk' c))) → ZMod 2) where
  toFun := F.sumVector
  map_add' v v' := by
    funext z
    have h : F.partsOver (v + v') z.1 z.2.1 =
        F.partsOver v z.1 z.2.1 + F.partsOver v' z.1 z.2.1 := funext fun c =>
      Matrix.mulVec_add (F.factor c.1 (F.letterOver c z.2.1)).1
        (fun p => v ⟨c.1, (F.letterOver c z.2.1, p)⟩)
        (fun p => v' ⟨c.1, (F.letterOver c z.2.1, p)⟩)
    show F.sum z.1 (F.partsOver (v + v') z.1 z.2.1) z.2.2 = _
    rw [h, map_add]
    rfl
  map_smul' a v := by
    funext z
    have h : F.partsOver (a • v) z.1 z.2.1 = a • F.partsOver v z.1 z.2.1 := funext fun c =>
      Matrix.mulVec_smul (F.factor c.1 (F.letterOver c z.2.1)).1 a
        (fun p => v ⟨c.1, (F.letterOver c z.2.1, p)⟩)
    show F.sum z.1 (F.partsOver (a • v) z.1 z.2.1) z.2.2 = _
    rw [h, map_smul]
    rfl
  invFun := F.splitVector
  left_inv := F.splitVector_sumVector
  right_inv := F.sumVector_splitVector

/-- The end of the image under an end. -/
def endImage (e : LetterEnd k) : LetterEnd k' :=
  (⟨F.image e.1.1, F.pos e.1.1 e.1.2⟩, e.2 == F.dir e.1.1)

/-- The change of basis carries an arc in the direction of the word to its image. -/
theorem core (c : Fin r) (i : Fin (k c + 1)) (u : Fin (rk c) → ZMod 2) :
    (endMatrix Φ' (⟨F.image c, F.pos c i⟩, true == F.dir c)).1.mulVec
        (F.sum (F.image c) (Pi.single ⟨c, rfl⟩ ((F.factor c i).1.mulVec u))) =
      F.sum (F.image c) (Pi.single ⟨c, rfl⟩
        ((F.factor c (i + 1)).1.mulVec ((endMatrix Φ (⟨c, i⟩, true)).1.mulVec u))) := by
  show _ = F.sum (F.image c) (Pi.single ⟨c, rfl⟩
    ((F.factor c (i + 1)).1.mulVec ((arcMatrix (Φ c) i).1.mulVec u)))
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, F.factor_add_one, Units.val_mul,
    ← Matrix.mulVec_mulVec]
  generalize (F.factor c i).1.mulVec u = z
  have hsum := F.sum_single (F.image c) ⟨c, rfl⟩ z
  rcases Bool.eq_false_or_eq_true (F.dir c) with hd | hd
  · rw [hd]
    have hm : i = F.mark c ↔ F.pos c i = Fin.last _ := by
      rw [← (F.pos c).injective.eq_iff, F.pos_mark c, if_pos hd]
    simp only [endMatrix, arcMatrix, BEq.rfl, if_true, ← hm]
    split_ifs
    · rw [hsum, if_pos hd]
    · simp
  · rw [hd]
    have hm : i = F.mark c ↔ F.pos c i - 1 = Fin.last _ := by
      rw [← (F.pos c).injective.eq_iff, F.pos_mark c, if_neg (by simp [hd]), sub_eq_iff_eq_add,
        Fin.last_add_one]
    simp only [endMatrix, arcMatrix, show (true == false) = false from rfl, Bool.false_eq_true,
      if_false, ← hm]
    split_ifs
    · rw [hsum, if_neg (by simp [hd])]
    · simp

/-- The change of basis carries an arc against the direction of the word to its image. -/
theorem core_inv (c : Fin r) (i : Fin (k c + 1)) (u : Fin (rk c) → ZMod 2) :
    (endMatrix Φ' (⟨F.image c, F.pos c i⟩, false == F.dir c)).1.mulVec
        (F.sum (F.image c) (Pi.single ⟨c, rfl⟩ ((F.factor c i).1.mulVec u))) =
      F.sum (F.image c) (Pi.single ⟨c, rfl⟩
        ((F.factor c (i - 1)).1.mulVec ((endMatrix Φ (⟨c, i⟩, false)).1.mulVec u))) := by
  let v := ((arcMatrix (Φ c) (i - 1))⁻¹).1.mulVec u
  have h := F.core c (i - 1) v
  rw [sub_add_cancel] at h
  have hu : (arcMatrix (Φ c) (i - 1)).1.mulVec v = u := by
    simp only [v, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.one_mulVec]
  have h' : (endMatrix Φ' (⟨F.image c, F.pos c (i - 1)⟩, true == F.dir c)).1.mulVec
      (F.sum (F.image c) (Pi.single ⟨c, rfl⟩ ((F.factor c (i - 1)).1.mulVec v))) =
      F.sum (F.image c) (Pi.single ⟨c, rfl⟩ ((F.factor c i).1.mulVec u)) := by
    refine h.trans ?_
    show F.sum (F.image c) (Pi.single ⟨c, rfl⟩
      ((F.factor c i).1.mulVec ((arcMatrix (Φ c) (i - 1)).1.mulVec v))) = _
    rw [hu]
  show _ = F.sum (F.image c) (Pi.single ⟨c, rfl⟩ ((F.factor c (i - 1)).1.mulVec v))
  rw [← h', Matrix.mulVec_mulVec, ← Units.val_mul]
  have hend : endMatrix Φ' (⟨F.image c, F.pos c i⟩, false == F.dir c) *
      endMatrix Φ' (⟨F.image c, F.pos c (i - 1)⟩, true == F.dir c) = 1 := by
    have hs := F.pos_add_one c (i - 1)
    rw [sub_add_cancel] at hs
    rcases Bool.eq_false_or_eq_true (F.dir c) with hd | hd <;>
      · simp only [hd, if_true, Bool.false_eq_true, if_false] at hs
        simp [endMatrix, hd, hs]
  rw [hend, Units.val_one, Matrix.one_mulVec]

include F in
/-- The two families of a fold have homotopy equivalent structures. -/
theorem isHomotopyEquivalent (hw : ∀ c, IsReducedWord (w c)) (hw' : ∀ c, IsReducedWord (w' c))
    (N : TypeD ((c : Fin r) × (Fin (k c + 1) × Fin (rk c))))
    (hidem : ∀ x, N.idem x = ((w x.1 x.2.1).val : ZMod 2) + 1)
    (hδ : N.δ = Matrix.blockDiagonal' fun c => wordArrows (w c) (Φ c))
    (N' : TypeD ((c : Fin r') × (Fin (k' c + 1) × Fin (rk' c))))
    (hidem' : ∀ x, N'.idem x = ((w' x.1 x.2.1).val : ZMod 2) + 1)
    (hδ' : N'.δ = Matrix.blockDiagonal' fun c => wordArrows (w' c) (Φ' c)) :
    N.IsHomotopyEquivalent N' := by
  let B := wordBands w hw Φ N hidem hδ
  let B' := wordBands w' hw' Φ' N' hidem' hδ'
  -- the image of a vector with one part
  have hval : ∀ (c : Fin r) (i : Fin (k c + 1)) (u : Fin (rk c) → ZMod 2),
      F.sumEquiv (B.single ⟨c, i⟩ u) = B'.single ⟨F.image c, F.pos c i⟩
        (F.sum (F.image c) (Pi.single ⟨c, rfl⟩ ((F.factor c i).1.mulVec u))) := by
    intro c i u
    refine B'.ext_part ?_
    rintro ⟨b, j⟩
    have hd : ∀ d : {d // F.image d = b}, ¬ ((d : Fin r) = c ∧
        HEq (F.letterOver d j) i) → (fun p => B.single ⟨c, i⟩ u ⟨d.1, (F.letterOver d j, p)⟩) = 0 :=
      fun d h => B.part_single_ne (x := ⟨c, i⟩) (y := ⟨d.1, F.letterOver d j⟩)
        (fun e => h ⟨(Sigma.mk.inj e).1, (Sigma.mk.inj e).2⟩) u
    show (fun q => F.sum b (fun d => (F.factor d.1 (F.letterOver d j)).1.mulVec
      fun p => B.single ⟨c, i⟩ u ⟨d.1, (F.letterOver d j, p)⟩) q) = _
    by_cases hb : (⟨b, j⟩ : (d : Fin r') × Fin (k' d + 1)) = ⟨F.image c, F.pos c i⟩
    · obtain ⟨rfl, hj⟩ := Sigma.mk.inj hb
      obtain rfl := eq_of_heq hj
      refine Eq.trans ?_ (B'.part_single_self ⟨F.image c, F.pos c i⟩
        (F.sum (F.image c) (Pi.single ⟨c, rfl⟩ ((F.factor c i).1.mulVec u)))).symm
      refine congrArg (F.sum (F.image c)) (funext fun d => ?_)
      by_cases hdc : d = ⟨c, rfl⟩
      · subst hdc
        rw [Pi.single_eq_same]
        have h : F.letterOver (b := F.image c) ⟨c, rfl⟩ (F.pos c i) = i := by simp [letterOver]
        rw [h]
        exact congrArg _ (B.part_single_self ⟨c, i⟩ u)
      · rw [Pi.single_eq_of_ne hdc, hd d fun h => hdc (Subtype.ext h.1), Matrix.mulVec_zero]
    · refine Eq.trans ?_ (B'.part_single_ne hb
        (F.sum (F.image c) (Pi.single ⟨c, rfl⟩ ((F.factor c i).1.mulVec u)))).symm
      have h0 : ∀ d : {d // F.image d = b}, (F.factor d.1 (F.letterOver d j)).1.mulVec
          (fun p => B.single ⟨c, i⟩ u ⟨d.1, (F.letterOver d j, p)⟩) = 0 := by
        rintro ⟨d, hd'⟩
        rw [hd ⟨d, hd'⟩, Matrix.mulVec_zero]
        rintro ⟨rfl, he⟩
        subst hd'
        exact hb (by rw [← eq_of_heq he]; simp [letterOver])
      simp only [h0]
      exact map_zero (F.sum b)
  have hloc : ∀ e u, B'.part (F.sumEquiv (B.single e.1 u)) (F.endImage e).1 =
      F.sum (F.image e.1.1) (Pi.single ⟨e.1.1, rfl⟩ ((F.factor e.1.1 e.1.2).1.mulVec u)) :=
    fun e u => (congrArg (fun z => B'.part z (F.endImage e).1) (hval e.1.1 e.1.2 u)).trans
      (B'.part_single_self _ _)
  have hlink : ∀ e, F.endImage (B.link e) = B'.link (F.endImage e) := by
    rintro ⟨⟨c, i⟩, b⟩
    have hpred : F.pos c (i - 1) = if F.dir c then F.pos c i - 1 else F.pos c i + 1 := by
      have h := F.pos_add_one c (i - 1)
      rw [sub_add_cancel] at h
      rcases Bool.eq_false_or_eq_true (F.dir c) with hd | hd <;>
        simp [hd] at h ⊢ <;> rw [h] <;> simp
    have hsucc := F.pos_add_one c i
    show F.endImage (letterLink (⟨c, i⟩, b)) = letterLink (F.endImage (⟨c, i⟩, b))
    rcases Bool.eq_false_or_eq_true (F.dir c) with hd | hd <;> cases b <;>
      simp [endImage, letterLink, hd] at hsucc hpred ⊢ <;> assumption
  refine B.isHomotopyEquivalent_of_gauge B' F.sumEquiv F.endImage ?_ hlink
    (fun e u => (hval e.1.1 e.1.2 u).trans (congrArg _ (hloc e u).symm)) ?_
  · rintro ⟨⟨c, i⟩, b⟩
    have hio : ∀ d : ZMod 4, inSide (d + 2) = outSide d ∧ outSide (d + 2) = inSide d := by decide
    show (if (b == F.dir c) then inSide (w' (F.image c) (F.pos c i))
      else outSide (w' (F.image c) (F.pos c i))) = if b then inSide (w c i) else outSide (w c i)
    rw [F.letter]
    rcases Bool.eq_false_or_eq_true (F.dir c) with hd | hd <;> cases b <;>
      simp [hd, (hio _).1, (hio _).2]
  · -- both sides are vectors with one part at the image of the far end
    have fin : ∀ (c : Fin r) (i j : Fin (k c + 1)) (b b' : Bool) (u : Fin (rk c) → ZMod 2),
        B'.link (F.endImage (⟨c, i⟩, b)) = F.endImage (⟨c, j⟩, b') →
        (endMatrix Φ' (F.endImage (⟨c, i⟩, b))).1.mulVec
            (F.sum (F.image c) (Pi.single ⟨c, rfl⟩ ((F.factor c i).1.mulVec u))) =
          F.sum (F.image c) (Pi.single ⟨c, rfl⟩
            ((F.factor c j).1.mulVec ((endMatrix Φ (⟨c, i⟩, b)).1.mulVec u))) →
        F.sumEquiv (B.single ⟨c, j⟩ (B.transport (⟨c, i⟩, b) (⟨c, j⟩, b') u)) =
          B'.single (B'.link (F.endImage (⟨c, i⟩, b))).1
            (B'.transport (F.endImage (⟨c, i⟩, b)) (B'.link (F.endImage (⟨c, i⟩, b)))
              (B'.part (F.sumEquiv (B.single ⟨c, i⟩ u)) (F.endImage (⟨c, i⟩, b)).1)) := by
      intro c i j b b' u hl h
      rw [hl]
      refine (hval c j (endMap Φ (⟨c, i⟩, b) (⟨c, j⟩, b') u)).trans
        (congrArg (B'.single ⟨F.image c, F.pos c j⟩) ?_)
      refine Eq.trans ?_ (congrArg (endMap Φ' (F.endImage (⟨c, i⟩, b)) (F.endImage (⟨c, j⟩, b')))
        (hloc (⟨c, i⟩, b) u).symm)
      refine Eq.trans ?_ (endMap_apply Φ' (F.image c) (F.pos c i) (F.pos c j) _ _ _).symm
      rw [endMap_apply]
      exact h.symm
    rintro ⟨⟨c, i⟩, b⟩ u
    cases b with
    | true => exact fin c i (i + 1) true false u (hlink (⟨c, i⟩, true)).symm (F.core c i u)
    | false => exact fin c i (i - 1) false true u (hlink (⟨c, i⟩, false)).symm (F.core_inv c i u)

end WordFold

end BorderedFloer.CurveUniqueness
