import Canon.KhovanovRozansky.CobordismMap.Witnesses.SaddleClass

/-!
# The saddle that joins two circles

Its step and matching, the map `η` on it, and that this map is not zero on homology, for the tests
of the maps assigned to movies.
-/

noncomputable section

namespace KhovanovRozansky.Test

open CategoryTheory MatrixFactorization MvPolynomial

open scoped DirectSum

attribute [local instance] isEmpty_position uniquePosition isEmpty_markVar isEmpty_minimalVar
    isEmpty_dart_circles

variable (n : ℕ)

section Merge

local instance isEmpty_crossing_circles (k : ℕ) : IsEmpty (circles k).1.Crossing :=
    ⟨fun c => c.elim0⟩

/-- The saddle that joins two circles. -/
abbrev mergeStep : Knot.MovieStep (circles 2) (circles 1) :=
  (Knot.MoveKind.saddle, fun _ _ => False, fun _ _ => False, fun _ _ => False, fun _ _ => False)

/-- The four marks of the two circles as the marks of the circle. -/
def joinNumber : Fin 4 → Fin 4 := ![2, 1, 0, 3]

/-- The second end of each arc of the two circles, as a mark of the circle. -/
def joinNext : Fin 4 → Fin 4 := ![1, 2, 3, 0]

/-- The four marks are numbered once each. -/
theorem tgt_bijective : Function.Bijective tgt := by
  refine ⟨tgt_injective, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := saddleMarks.surjective y
  obtain ⟨i, rfl⟩ := mark_cases x
  exact ⟨i, rfl⟩

/-- The marks of the two circles go to those of the circle where the bands are glued. -/
def mergeMarks : twoCircles.MarkVar ≃ fourMarks.MarkVar :=
  (Equiv.ofBijective tgt tgt_bijective).symm.trans (Equiv.ofBijective (src ∘ joinNumber) (by
    refine ⟨fun i j h => ?_, fun x => ?_⟩
    · have h' := congrArg (fun p : Σ _ : Fin 1, Fin 4 => p.2)
        (Sum.inr_injective (Sum.inr_injective h))
      exact (by decide : Function.Injective joinNumber) h'
    · obtain ⟨i, rfl⟩ := mark_cases x
      exact ⟨joinNumber i, congrArg src (by revert i; decide)⟩))

/-- The value of the matching at a numbered mark. -/
theorem mergeMarks_tgt (i : Fin 4) : mergeMarks (tgt i) = src (joinNumber i) := by
  show (src ∘ joinNumber) ((Equiv.ofBijective tgt tgt_bijective).symm (tgt i)) = _
  rw [Equiv.ofBijective_symm_apply_apply]
  rfl

/-- The matching of the factors: the arcs `1` and `3` are outside. -/
def mergePositions : twoCircles.Position ≃. fourMarks.Position :=
  (Equiv.ofBijective _ tgtPos_bijective).symm.toPEquiv.trans
    ((PEquiv.ofSet {i : Fin 4 | i = 1 ∨ i = 3}).trans
      (Equiv.ofBijective _ srcPos_bijective).toPEquiv)

/-- The arcs `1` and `3` of the two circles are outside. -/
theorem mem_mergePositions (i : Fin 4) :
    mergePositions (tgtPos i) = if i = 1 ∨ i = 3 then some (srcPos i) else none := by
  have h : (Equiv.ofBijective _ tgtPos_bijective).symm (tgtPos i) = i :=
    (Equiv.ofBijective _ tgtPos_bijective).symm_apply_apply i
  rcases em (i = 1 ∨ i = 3) with hi | hi <;>
    simp [mergePositions, PEquiv.trans, PEquiv.ofSet, Equiv.toPEquiv, h, hi]

/-- The arcs `1` and `3` of the circle are outside. -/
theorem mem_mergePositions_symm (i : Fin 4) :
    mergePositions.symm (srcPos i) = if i = 1 ∨ i = 3 then some (tgtPos i) else none := by
  have h : (Equiv.ofBijective _ srcPos_bijective).symm (srcPos i) = i :=
    (Equiv.ofBijective _ srcPos_bijective).symm_apply_apply i
  rcases em (i = 1 ∨ i = 3) with hi | hi <;>
    simp [mergePositions, PEquiv.trans, PEquiv.ofSet, PEquiv.symm, Equiv.toPEquiv, h, hi]

/-- The matching of the saddle that joins the circles. -/
abbrev mergeMatching : DiscMatching (circles 2) (circles 1) :=
  ⟨twoCircles, fourMarks, mergePositions, mergeMarks.toPEquiv⟩

/-- The matrices of `η` in the marks of the circle: `x₁, x₂, x₃, x₄` are the marks `1, 0, 3, 2`. -/
def mergeMatrices : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 4) ℚ) ×
    Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 4) ℚ) :=
  saddleShape (saddlePoly n) 1 0 (X 1) (X 0) (X 3) (X 2)

/-- They are those of `saddleMatrices` with the marks renamed. -/
theorem mergeMatrices_eq (i j : Fin 2) :
    rename ![1, 0, 3, 2] ((saddleMatrices n 0).1 i j) = (mergeMatrices n).1 i j ∧
      rename ![1, 0, 3, 2] ((saddleMatrices n 0).2 i j) = (mergeMatrices n).2 i j := by
  fin_cases i <;> fin_cases j <;>
    simp [saddleMatrices, mergeMatrices, saddleShape, saddlePoly, map_sum]

/-- The entry of `η` from the choices at the arcs `(0, 2)` inside before to those inside after. -/
def mergeInner (e o : Fin 4 → Fin 2) : MvPolynomial (Fin 4) ℚ :=
  let M := mergeMatrices n
  match e 0, e 2, o 0, o 2 with
  | 0, 0, 1, 0 => M.1 0 0
  | 0, 0, 0, 1 => M.1 1 0
  | 1, 1, 1, 0 => -M.1 0 1
  | 1, 1, 0, 1 => -M.1 1 1
  | 1, 0, 0, 0 => M.2 0 0
  | 1, 0, 1, 1 => -M.2 1 0
  | 0, 1, 0, 0 => M.2 0 1
  | 0, 1, 1, 1 => -M.2 1 1
  | _, _, _, _ => 0

/-- The sign with which the odd map inside passes the odd generators outside. -/
def mergeSign (e o : Fin 4 → Fin 2) : ℤ :=
  paritySign ((e 1 : ℕ) * (1 + (e 0 : ℕ) + (o 0 : ℕ)) : ZMod 2)

/-- The entries of `η` tensored with the identity outside. -/
def mergeEntry (e o : Fin 4 → Fin 2) : MvPolynomial (Fin 4) ℚ :=
  if o 1 = e 1 ∧ o 3 = e 3 then mergeSign e o • mergeInner n e o else 0

/-- The entries in terms of the eight choices. -/
theorem mergeEntry_four (a b c d a' b' c' d' : Fin 2) :
    mergeEntry n ![a, b, c, d] ![a', b', c', d'] = if b' = b ∧ d' = d then
      paritySign (((b : ℕ) : ZMod 2) * (1 + (a : ℕ) + (a' : ℕ))) •
        mergeInner n ![a, 0, c, 0] ![a', 0, c', 0] else 0 :=
  rfl

set_option maxHeartbeats 8000000 in
/-- The entries anticommute with those of the factors of the arcs. -/
theorem merge_entries_commute (a b c d a' b' c' d' : Fin 2) :
    (∑ i : Fin 4, paritySign (before ![a', b', c', d'] i) •
      ∑ h : Fin 2, arcEntry n i (i + 1) (![a', b', c', d'] i) h *
        mergeEntry n ![a, b, c, d] (Function.update ![a', b', c', d'] i h)) =
    -∑ i : Fin 4, paritySign (before ![a, b, c, d] i) •
      ∑ h : Fin 2, arcEntry n (joinNumber i) (joinNext i) h (![a, b, c, d] i) *
        mergeEntry n (Function.update ![a, b, c, d] i h) ![a', b', c', d'] := by
  have two0 : (1 : ZMod 2) + 1 = 0 := rfl
  have hs := arcPoly_comm n (X 0 : MvPolynomial (Fin 4) ℚ) (X 3)
  have hs' := arcPoly_comm n (X 1 : MvPolynomial (Fin 4) ℚ) (X 2)
  have hA := saddleShape_snd_mul n (saddlePoly n) (C (1 / 2)) 1 two_mul_C_half (fun _ _ _ => rfl)
    (0 : MvPolynomial (Fin 4) ℚ) (X 1) (X 0) (X 3) (X 2)
  have hB := saddleShape_fst_mul n (saddlePoly n) (C (1 / 2)) 1 two_mul_C_half (fun _ _ _ => rfl)
    (0 : MvPolynomial (Fin 4) ℚ) (X 1) (X 0) (X 3) (X 2)
  rw [← mergeMatrices] at hA hB
  have k₀₀ := congrFun (congrFun hA 0) 0
  have k₀₁ := congrFun (congrFun hA 0) 1
  have k₁₀ := congrFun (congrFun hA 1) 0
  have k₁₁ := congrFun (congrFun hA 1) 1
  have l₀₀ := congrFun (congrFun hB 0) 0
  have l₀₁ := congrFun (congrFun hB 0) 1
  have l₁₀ := congrFun (congrFun hB 1) 0
  have l₁₁ := congrFun (congrFun hB 1) 1
  simp [resolutionZeroMatrices, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul,
    dotProduct] at k₀₀ k₀₁ k₁₀ k₁₁ l₀₀ l₀₁ l₁₀ l₁₁
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [Fin.sum_univ_two, (update_four _ _ _ _ _).1, (update_four _ _ _ _ _).2.1,
    (update_four _ _ _ _ _).2.2.1, (update_four _ _ _ _ _).2.2.2, (before_four _ _ _ _).1,
    (before_four _ _ _ _).2.1, (before_four _ _ _ _).2.2.1, (before_four _ _ _ _).2.2.2,
    mergeEntry_four]
  by_cases hb : b' = b <;> by_cases hd : d' = d
  · subst hb hd
    have e1 : ![a', b', c', d'] 1 = b' := rfl
    have e3 : ![a', b', c', d'] 3 = d' := rfl
    have e1' : ![a, b', c, d'] 1 = b' := rfl
    have e3' : ![a, b', c, d'] 3 = d' := rfl
    simp only [true_and, and_true, if_true, e1, e3, e1', e3', (arcEntry_diag n _ _ _ _ _).1,
      (arcEntry_diag n _ _ _ _ _).2, smul_zero, add_zero]
    fin_cases b' <;> fin_cases a <;> fin_cases c <;> fin_cases a' <;> fin_cases c' <;>
        simp [arcEntry, mergeInner, joinNumber, joinNext, paritySign, two0] <;>
      first
        | ring1
        | linear_combination k₀₀ | linear_combination k₀₁ | linear_combination k₁₀
        | linear_combination k₁₁ | linear_combination l₀₀ | linear_combination l₀₁
        | linear_combination l₁₀ | linear_combination l₁₁
        | linear_combination -k₀₀ | linear_combination -k₀₁ | linear_combination -k₁₀
        | linear_combination -k₁₁ | linear_combination -l₀₀ | linear_combination -l₀₁
        | linear_combination -l₁₀
  · subst hb
    simp only [hd, and_false, if_false, mul_zero, smul_zero, add_zero, zero_add, true_and]
    clear hA hB k₀₀ k₀₁ k₁₀ k₁₁ l₀₀ l₀₁ l₁₀ l₁₁
    fin_cases d <;> fin_cases d' <;> first | exact absurd rfl hd | skip
    all_goals fin_cases b' <;> fin_cases a <;> fin_cases c <;> fin_cases a' <;> fin_cases c' <;>
      simp [arcEntry, joinNumber, joinNext, mergeInner, paritySign, two0]
  · subst hd
    generalize mergeInner n ![a, 0, c, 0] ![a', 0, c', 0] = I
    simp only [hb, false_and, if_false, mul_zero, smul_zero, add_zero, zero_add, and_true]
    clear hA hB k₀₀ k₀₁ k₁₀ k₁₁ l₀₀ l₀₁ l₁₀ l₁₁
    fin_cases b <;> fin_cases b' <;> first | exact absurd rfl hb | skip
    all_goals fin_cases a <;> fin_cases a' <;> simp [arcEntry, joinNumber, joinNext,
      paritySign, two0]
  · simp [hb, hd]

/-- The values at the four arcs of the two circles. -/
def tgtVal (γ : twoCircles.Index n) (i : Fin 4) : Fin 2 := γ (tgtPos i)

/-- The image of a choice. -/
def mergeImage (e : Fin 4 → Fin 2) : fourMarks.Chain n :=
  ∑ o : Fin 4 → Fin 2, Finsupp.single (srcGen n o) (rename src (mergeEntry n e o))

/-- The coefficients of the image of a choice. -/
theorem mergeImage_apply (e o : Fin 4 → Fin 2) :
    mergeImage n e (srcGen n o) = rename src (mergeEntry n e o) := by
  classical
  have hinj : Function.Injective (srcGen n) := fun u v h => funext fun i => congrFun h (srcPos i)
  rw [mergeImage, Finsupp.finsetSum_apply, Finset.sum_eq_single o]
  · rw [Finsupp.single_eq_same]
  · exact fun o' _ h => Finsupp.single_eq_of_ne fun h' => h (hinj h').symm
  · exact fun h => absurd (Finset.mem_univ _) h

/-- `η` on the two circles, tensored with the identity of the two arcs outside. -/
def mergeChainMap : twoCircles.Chain n →ₗ[ℚ] fourMarks.Chain n :=
  Finsupp.lsum ℚ fun γ =>
    ((LinearMap.id : MvPolynomial fourMarks.MarkVar ℚ →ₗ[MvPolynomial fourMarks.MarkVar ℚ]
        _).smulRight (mergeImage n (tgtVal n γ))).restrictScalars ℚ ∘ₗ
      (rename mergeMarks : MvPolynomial twoCircles.MarkVar ℚ →ₐ[ℚ] _).toLinearMap

/-- Its value on a basis element. -/
theorem mergeChainMap_single (e : Fin 4 → Fin 2) (p : MvPolynomial twoCircles.MarkVar ℚ) :
    mergeChainMap n (Finsupp.single (tgtGen n e) p) =
      rename mergeMarks p • mergeImage n e := by
  rw [mergeChainMap, Finsupp.lsum_single]
  rfl

/-- It is linear over the marks. -/
theorem mergeChainMap_smul (q : MvPolynomial twoCircles.MarkVar ℚ) (v : twoCircles.Chain n) :
    mergeChainMap n (q • v) = rename mergeMarks q • mergeChainMap n v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp only [smul_add, map_add, hv, hw]
  | single γ p =>
    rw [eq_tgtGen n γ, Finsupp.smul_single, mergeChainMap_single, mergeChainMap_single,
      smul_eq_mul, map_mul, mul_smul]

/-- The signs of exchanges outside. -/
theorem merge_sign_identity : ∀ (e o : Fin 4 → Fin 2) (b : Fin 2), ∀ i ∈ ([1, 3] : List (Fin 4)),
    o 1 = e 1 → o 3 = e 3 →
      ((o 0 : ℕ) : ZMod 2) + ((o 2 : ℕ) : ZMod 2) = ((e 0 : ℕ) : ZMod 2) +
      ((e 2 : ℕ) : ZMod 2) + 1 →
      paritySign (((e i : ℕ) + (b : ℕ)) * before e i : ZMod 2) *
          mergeSign (Function.update e i b) (Function.update o i b) =
        paritySign ((e i : ℕ) + (b : ℕ) : ZMod 2) *
          (paritySign (((e i : ℕ) + (b : ℕ)) * before o i : ZMod 2) * mergeSign e o) := by
  decide +kernel

/-- An exchange outside does not touch the inside. -/
theorem mergeInner_update (e o : Fin 4 → Fin 2) (b : Fin 2) {i : Fin 4} (hi : i = 1 ∨ i = 3) :
    mergeInner n (Function.update e i b) (Function.update o i b) = mergeInner n e o := by
  rcases hi with rfl | rfl <;> simp [mergeInner, Function.update]

/-- The entries have the parity and degree of an odd map of internal degree `n - 1`. -/
theorem mergeInner_degree (e o : Fin 4 → Fin 2) (h : mergeInner n e o ≠ 0) :
    (((o 0 : ℕ) : ZMod 2) + ((o 2 : ℕ) : ZMod 2) = ((e 0 : ℕ) : ZMod 2) +
      ((e 2 : ℕ) : ZMod 2) + 1) ∧
      ∃ d, (mergeInner n e o).IsHomogeneous d ∧
        ((1 - (n : ℤ)) * ((o 0 : ℕ) + (o 2 : ℕ)) + 2 * (d : ℤ) =
        (1 - (n : ℤ)) * ((e 0 : ℕ) + (e 2 : ℕ)) + ((n : ℤ) - 1)) := by
  have two : (1 : ZMod 2) + 1 = 0 := rfl
  have hp := isHomogeneous_saddlePoly n
  have hone : (1 : MvPolynomial (Fin 4) ℚ).IsHomogeneous 0 := isHomogeneous_one _ _
  revert h
  unfold mergeInner
  generalize e 0 = a, e 2 = b, o 0 = c, o 2 = d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    intro h <;> first | exact absurd rfl h | refine ⟨by simp [two], ?_⟩
  all_goals simp [mergeMatrices, saddleShape] at h ⊢
  all_goals first
    | exact ⟨0, hone.neg, by ring⟩
    | exact hone
    | exact hone.neg
    | skip
  all_goals rcases Nat.eq_zero_or_pos n with rfl | hn
  all_goals first
    | (refine absurd ?_ h; simp [saddlePoly]; done)
    | exact ⟨n - 1, (hp _ _ _).add (hp _ _ _), by rw [Nat.cast_sub hn]; push_cast; ring⟩
    | exact ⟨n - 1, (hp _ _ _).neg.sub (hp _ _ _), by rw [Nat.cast_sub hn]; push_cast; ring⟩

/-- The map is the identity outside tensored with a map inside. -/
theorem isOutsideLinear_mergeChainMap :
    mergeMatching.IsOutsideLinear n 1 0 (mergeChainMap n) := by
  refine ⟨fun x x' hx v => ?_, fun r r' hr h a b v => ?_⟩
  · obtain rfl : mergeMarks x = x' := Option.some.inj hx
    rw [mergeChainMap_smul, rename_X]
  obtain ⟨i, hi, rfl, rfl⟩ : ∃ i, (i = 1 ∨ i = 3) ∧ r = tgtPos i ∧ r' = srcPos i := by
    obtain ⟨i, rfl⟩ := tgtPos_surjective r
    have hr' : mergePositions (tgtPos i) = some r' := hr
    rw [mem_mergePositions] at hr'
    split_ifs at hr' with hi
    exact ⟨i, hi, rfl, (Option.some.inj hr').symm⟩
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp only [map_add, smul_add, hv, hw]
  | single γ p =>
    rw [eq_tgtGen n γ]
    generalize (fun i => (show Fin 2 from γ (tgtPos i))) = e
    change mergeChainMap n (twoCircles.replaceGen n (tgtPos i) (a : Fin 2) (b : Fin 2) _) =
      (paritySign (1 * (((show Fin 2 from a) : ℕ) + ((show Fin 2 from b) : ℕ) : ZMod 2)) *
        (0 * (0 - 0) : ℤ).negOnePow : ℤ) •
        fourMarks.replaceGen n (srcPos i) (a : Fin 2) (b : Fin 2) _
    rw [replaceGen_tgtPos, mergeChainMap_single, map_smul, mergeImage, map_sum]
    simp only [replaceGen_srcPos, one_mul, zero_mul, Int.negOnePow_zero, Units.val_one, mul_one]
    have hkeep : ∀ o : Fin 4 → Fin 2, mergeEntry n e o ≠ 0 → o i = e i := fun o ho => by
      by_contra hne
      refine ho (if_neg fun hh => hne ?_)
      rcases hi with rfl | rfl
      exacts [hh.1, hh.2]
    by_cases he : e i = a
    · subst he
      simp only [if_pos, map_zsmul, mergeChainMap_single]
      refine Finsupp.ext fun μ => ?_
      rw [eq_srcGen n μ]
      generalize srcVal n μ = w
      simp only [Finsupp.smul_apply, mergeImage_apply, Finsupp.finsetSum_apply]
      rw [Finset.sum_eq_single (Function.update w i (e i))]
      · by_cases hw : w i = b
        · obtain ⟨o, hoi, rfl⟩ : ∃ o : Fin 4 → Fin 2, o i = e i ∧ w = Function.update o i b :=
            ⟨Function.update w i (e i), Function.update_self .., by
              rw [Function.update_idem, ← hw, Function.update_eq_self]⟩
          rw [if_pos (Function.update_self ..), Finsupp.smul_apply, Function.update_idem,
            ← hoi, Function.update_eq_self, hoi, Finsupp.single_eq_same]
          by_cases hc : o 1 = e 1 ∧ o 3 = e 3
          · have hc' : Function.update o i b 1 = Function.update e i b 1 ∧
                Function.update o i b 3 = Function.update e i b 3 := by
              rcases hi with rfl | rfl <;> simp [Function.update, hc.1, hc.2]
            rw [mergeEntry, if_pos hc', mergeEntry, if_pos hc, mergeInner_update n e o b hi]
            by_cases hz : mergeInner n e o = 0
            · simp [hz]
            have hs := merge_sign_identity e o b i (by simpa using hi) hc.1 hc.2
              (mergeInner_degree n e o hz).1
            simp only [zsmul_eq_mul, map_mul, map_intCast, smul_eq_mul]
            linear_combination (norm := (push_cast; ring))
              (rename mergeMarks p * rename src (mergeInner n e o)) *
                congrArg (fun z : ℤ => (z : MvPolynomial fourMarks.MarkVar ℚ)) hs
          · have hc' : ¬(Function.update o i b 1 = Function.update e i b 1 ∧
                Function.update o i b 3 = Function.update e i b 3) := fun hh => hc (by
              rcases hi with rfl | rfl <;> simp [Function.update] at hh <;>
                simp [hoi, hh])
            simp [mergeEntry, if_neg hc, if_neg hc']
        · have h0 : mergeEntry n (Function.update e i b) w = 0 := if_neg fun hh => hw (by
            rcases hi with rfl | rfl <;> simp [Function.update] at hh <;> simp [hh])
          have hne : srcGen n w ≠ srcGen n (Function.update (Function.update w i (e i)) i b) :=
            fun hh => hw ((congrFun hh (srcPos i)).trans (Function.update_self ..))
          rw [if_pos (Function.update_self ..), h0, map_zero, Finsupp.smul_apply,
            Finsupp.single_eq_of_ne hne]
          simp
      · intro o _ ho
        by_cases hoi : o i = e i
        · rw [if_pos hoi, Finsupp.smul_apply, Finsupp.single_eq_of_ne, smul_zero]
          intro h
          refine ho ?_
          have hw : w = Function.update o i b := funext fun k => congrFun h (srcPos k)
          rw [hw, Function.update_idem, ← hoi, Function.update_eq_self]
        · simp [if_neg hoi]
      · exact fun h => absurd (Finset.mem_univ _) h
    · simp only [if_neg he, map_zero]
      symm
      rw [Finset.sum_eq_zero, smul_zero, smul_zero]
      intro o _
      by_cases ho : mergeEntry n e o = 0
      · simp [ho]
      · rw [if_neg (by rw [hkeep o ho]; exact he)]

/-- The entries of the factors of the arcs. -/
theorem dEntry_merge (i : Fin 4) (h g : Fin 2) :
    rename mergeMarks (twoCircles.dEntry n (tgtPos i) h g) =
        rename src (arcEntry n (joinNumber i) (joinNext i) h g) ∧
      fourMarks.dEntry n (srcPos i) h g = rename src (arcEntry n i (i + 1) h g) := by
  refine ⟨?_, dEntry_src n i h g⟩
  rw [LinkMarking.dEntry, (linkArcs_get_pos i).2]
  fin_cases i <;> fin_cases h <;> fin_cases g <;>
    simp [arcEntry, arcPoly, map_sum, mergeMarks_tgt, joinNumber, joinNext]

/-- The differential of the factorizations of the two circles at a choice. -/
theorem factorDifferential_tgt (v : twoCircles.Chain n) (e : Fin 4 → Fin 2) :
    twoCircles.factorDifferential n v (tgtGen n e) =
      ∑ i : Fin 4, paritySign (before e i) • ∑ h : Fin 2,
        rename tgt (arcEntry n i (![1, 0, 3, 2] i) (e i) h) *
          v (tgtGen n (Function.update e i h)) := by
  classical
  rw [LinkMarking.factorDifferential_apply, ← tgtPos_bijective.sum_comp]
  refine Finset.sum_congr rfl fun i _ => congrArg₂ (fun (s : ℤ) x => s • x) (congrArg paritySign ?_)
    (Finset.sum_congr rfl fun h _ => ?_)
  · exact (Fintype.sum_bijective (M := ZMod 2) tgtPos tgtPos_bijective
      (fun j => if j < i then ((e j : ℕ) : ZMod 2) else 0) _ fun j =>
        if_congr (show j.val < i.val ↔ 0 + j.val < 0 + i.val by omega) rfl rfl).symm
  · exact congrArg₂ (· * ·) (dEntry_pos n i _ h).2 (congrArg v (tgtGen_update n e i h))

/-- The map anticommutes with the differentials of the factorizations. -/
theorem mergeChainMap_anticommutes (v : twoCircles.Chain n) :
    fourMarks.factorDifferential n (mergeChainMap n v) =
      -mergeChainMap n (twoCircles.factorDifferential n v) := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp only [map_add, hv, hw, neg_add]
  | single γ p =>
    rw [← mul_one p, ← smul_eq_mul, ← Finsupp.smul_single, mergeChainMap_smul, map_smul,
      map_smul, mergeChainMap_smul, ← smul_neg]
    refine congrArg (_ • ·) (Finsupp.ext fun γ' => ?_)
    obtain ⟨e, rfl⟩ : ∃ e, γ = tgtGen n e := ⟨_, eq_tgtGen n γ⟩
    obtain ⟨o, rfl⟩ : ∃ o, γ' = srcGen n o := ⟨_, eq_srcGen n γ'⟩
    obtain ⟨a', b', c', d', rfl⟩ : ∃ a' b' c' d', o = ![a', b', c', d'] :=
      ⟨o 0, o 1, o 2, o 3, by funext i; fin_cases i <;> rfl⟩
    obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, e = ![a, b, c, d] :=
      ⟨e 0, e 1, e 2, e 3, by funext i; fin_cases i <;> rfl⟩
    have key := congrArg (rename src) (merge_entries_commute n a b c d a' b' c' d')
    simp only [map_sum, map_neg, map_zsmul, map_mul] at key
    rw [factorDifferential_src, LinkMarking.factorDifferential_single, map_sum,
      Finsupp.neg_apply, Finsupp.finsetSum_apply, ← tgtPos_bijective.sum_comp]
    refine Eq.trans ?_ (key.trans (congrArg Neg.neg ?_))
    · refine Finset.sum_congr rfl fun i _ => congrArg _ (Finset.sum_congr rfl fun h _ => ?_)
      rw [mergeChainMap_single, map_one, one_smul, mergeImage_apply]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul, map_sum, Finsupp.smul_apply, Finsupp.finsetSum_apply]
      refine congrArg₂ (fun (s : ℤ) x => s • x) (congrArg paritySign ?_)
        (Finset.sum_congr rfl fun h _ => ?_)
      · exact (Fintype.sum_bijective (M := ZMod 2) tgtPos tgtPos_bijective
          (fun j => if j < i then ((![a, b, c, d] j : ℕ) : ZMod 2) else 0) _ fun j =>
            if_congr (show j.val < i.val ↔ 0 + j.val < 0 + i.val by omega) rfl rfl)
      · rw [tgtGen_update, mergeChainMap_single, Finsupp.smul_apply, smul_eq_mul,
          mergeImage_apply]
        exact congrArg (· * _) (dEntry_merge n i h _).1.symm

/-- The map has parity `1` and internal degree `n - 1`. -/
theorem isHomogeneous_mergeChainMap :
    mergeMatching.IsHomogeneous n 1 0 ((n : ℤ) - 1) (mergeChainMap n) := by
  classical
  intro ε i j v hv γ' a ha
  obtain ⟨o, rfl⟩ : ∃ o, γ' = srcGen n o := ⟨_, eq_srcGen n γ'⟩
  conv at ha => rw [← Finsupp.sum_single v, Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
  obtain ⟨γ, -, hγ⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum ha)
  obtain ⟨e, rfl⟩ : ∃ e, γ = tgtGen n e := ⟨_, eq_tgtGen n γ⟩
  rw [mergeChainMap_single, Finsupp.smul_apply, smul_eq_mul, mergeImage_apply, mergeEntry] at hγ
  split_ifs at hγ with hout
  swap
  · simp at hγ
  obtain ⟨s, hs, t, ht, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul _ _ hγ)
  obtain ⟨s₀, rfl, hs₀⟩ : ∃ s₀, Finsupp.mapDomain mergeMarks s₀ = s ∧
      s₀ ∈ (v (tgtGen n e)).support := by
    rw [MvPolynomial.support_rename_of_injective mergeMarks.injective] at hs
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hs
    exact ⟨u, rfl, hu⟩
  rw [map_zsmul] at ht
  replace ht := MvPolynomial.support_smul ht
  have hne : mergeInner n e o ≠ 0 := fun h0 => by simp [h0] at ht
  obtain ⟨hpar, d, hd, hdeg⟩ := mergeInner_degree n e o hne
  obtain ⟨e1, e2, e3⟩ := hv _ _ hs₀
  obtain ⟨p1, p2, p3⟩ := degrees_tgtGen n e
  obtain ⟨q1, q2, q3⟩ := degrees_srcGen n o
  have htd : t.degree = d :=
    (DFunLike.congr_fun Finsupp.degree_eq_weight_one t).trans
      (hd.rename_isHomogeneous (MvPolynomial.mem_support_iff.1 ht))
  refine ⟨?_, ?_, ?_⟩
  · rw [q1, ← e1, p1, Fin.sum_univ_four, Fin.sum_univ_four, hout.1, hout.2]
    linear_combination hpar
  · rw [q2, ← e2, p2, add_zero]
  · rw [q3, ← e3, p3, map_add, htd, Finsupp.degree_mapDomain, degreeOf, degreeOf,
      Fin.sum_univ_four, Fin.sum_univ_four, hout.1, hout.2]
    push_cast
    linear_combination hdeg

/-- The map is a morphism of the complexes, the identity outside. -/
theorem isInsideMap_mergeChainMap :
    mergeMatching.IsInsideMap n 1 0 ((n : ℤ) - 1) (mergeChainMap n) := by
  refine DiscMatching.isInsideMap_zero_iff.2 ⟨isOutsideLinear_mergeChainMap n,
    isHomogeneous_mergeChainMap n, fun v => ?_,
    0, isOutsideLinear_zero n _ _ _, isHomogeneous_zero n _ _ _ _, fun v => ?_⟩
  · rw [mergeChainMap_anticommutes, show paritySign (1 : ZMod 2) = -1 from rfl, neg_one_zsmul]
  · rw [edgeDifferential_twoCircles, edgeDifferential_fourMarks, map_zero, sub_zero,
      LinearMap.zero_apply, LinearMap.zero_apply, map_zero, smul_zero, add_zero]

/-- The values of `η` with `1` outside. -/
theorem mergeChainMap_inner :
    (mergeChainMap n (Finsupp.single (tgtGen n ![0, 0, 0, 0]) 1) =
      Finsupp.single (srcGen n ![1, 0, 0, 0]) (rename src ((mergeMatrices n).1 0 0)) +
        Finsupp.single (srcGen n ![0, 0, 1, 0]) (rename src ((mergeMatrices n).1 1 0))) ∧
    (-mergeChainMap n (Finsupp.single (tgtGen n ![1, 0, 1, 0]) 1) =
      Finsupp.single (srcGen n ![1, 0, 0, 0]) (rename src ((mergeMatrices n).1 0 1)) +
        Finsupp.single (srcGen n ![0, 0, 1, 0]) (rename src ((mergeMatrices n).1 1 1))) ∧
    (mergeChainMap n (Finsupp.single (tgtGen n ![1, 0, 0, 0]) 1) =
      Finsupp.single (srcGen n ![0, 0, 0, 0]) (rename src ((mergeMatrices n).2 0 0)) +
        -Finsupp.single (srcGen n ![1, 0, 1, 0]) (rename src ((mergeMatrices n).2 1 0))) ∧
    (mergeChainMap n (Finsupp.single (tgtGen n ![0, 0, 1, 0]) 1) =
      Finsupp.single (srcGen n ![0, 0, 0, 0]) (rename src ((mergeMatrices n).2 0 1)) +
        -Finsupp.single (srcGen n ![1, 0, 1, 0]) (rename src ((mergeMatrices n).2 1 1))) := by
  classical
  have hinj : Function.Injective (srcGen n) := fun u v h => funext fun i => congrFun h (srcPos i)
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · refine Finsupp.ext fun μ => ?_
    rw [eq_srcGen n μ]
    generalize srcVal n μ = w
    simp only [mergeChainMap_single, map_one, one_smul, Finsupp.neg_apply,
      Finsupp.add_apply, mergeImage_apply, Finsupp.single_apply, hinj.eq_iff]
    obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, w = ![a, b, c, d] :=
      ⟨w 0, w 1, w 2, w 3, by funext i; fin_cases i <;> rfl⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp [mergeEntry, mergeInner, mergeSign, paritySign, _root_.funext_iff, Fin.forall_fin_succ]

/-- The choices of a lift: on each circle the odd generator of one of its arcs. -/
def twoCoeff (e : Fin 4 → Fin 2) : MvPolynomial (Fin 4) ℚ :=
  if (e 0 : ℕ) + (e 1 : ℕ) = 1 ∧ (e 2 : ℕ) + (e 3 : ℕ) = 1 then 1 else 0

/-- A cycle over the class `p` of the two circles with two marks each. -/
def twoLift (p : MvPolynomial (Fin 4) ℚ) : twoCircles.Chain n :=
  ∑ e : Fin 4 → Fin 2, Finsupp.single (tgtGen n e) (rename tgt (p * twoCoeff e))

/-- Its coefficients. -/
theorem twoLift_apply (p : MvPolynomial (Fin 4) ℚ) (e : Fin 4 → Fin 2) :
    twoLift n p (tgtGen n e) = rename tgt (p * twoCoeff e) := by
  classical
  have hinj : Function.Injective (tgtGen n) := fun u v h => funext fun i => congrFun h (tgtPos i)
  rw [twoLift, Finsupp.finsetSum_apply, Finset.sum_eq_single e]
  · rw [Finsupp.single_eq_same]
  · exact fun e' _ h => Finsupp.single_eq_of_ne fun e'' => h (hinj e'').symm
  · exact fun h => absurd (Finset.mem_univ _) h

/-- It is a cycle. -/
theorem factorDifferential_twoLift (p : MvPolynomial (Fin 4) ℚ) :
    twoCircles.factorDifferential n (twoLift n p) = 0 := by
  refine Finsupp.ext fun γ => ?_
  rw [eq_tgtGen n γ]
  generalize (fun i => (show Fin 2 from γ (tgtPos i))) = e
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, e = ![a, b, c, d] :=
    ⟨e 0, e 1, e 2, e 3, by funext i; fin_cases i <;> rfl⟩
  rw [factorDifferential_tgt, Finsupp.zero_apply]
  simp only [twoLift_apply, ← map_mul, ← map_sum, ← map_zsmul]
  refine (congrArg (rename tgt) ?_).trans (map_zero _)
  have two0 : (1 : ZMod 2) + 1 = 0 := rfl
  have h01 := arcPoly_comm n (X 0 : MvPolynomial (Fin 4) ℚ) (X 1)
  have h23 := arcPoly_comm n (X 2 : MvPolynomial (Fin 4) ℚ) (X 3)
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Fin.sum_univ_four, Fin.sum_univ_two, arcEntry, before, paritySign, two0, twoCoeff,
      Function.update] <;>
    first
      | ring1
      | linear_combination p * h01 | linear_combination -p * h01
      | linear_combination p * h23

/-- A lift of a homogeneous class has its tridegree. -/
theorem hasTridegree_twoLift {p : MvPolynomial (Fin 4) ℚ} {j : ℤ}
    (hp : ∀ d ∈ p.support, 2 * (1 - (n : ℤ)) + 2 * (d.degree : ℕ) = j) :
    twoCircles.HasTridegree n 0 0 j (twoLift n p) := by
  classical
  intro γ a ha
  rw [eq_tgtGen n γ, twoLift_apply] at ha
  rw [eq_tgtGen n γ]
  generalize (fun i => (show Fin 2 from γ (tgtPos i))) = e at ha ⊢
  obtain ⟨d1, d2, d3⟩ := degrees_tgtGen n e
  rw [twoCoeff] at ha
  split_ifs at ha with hc
  swap
  · simp at ha
  rw [mul_one, MvPolynomial.support_rename_of_injective tgt_injective] at ha
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 ha
  have h1 : ∑ i, ((e i : ℕ) : ℤ) = 2 := by rw [Fin.sum_univ_four]; omega
  refine ⟨d1.trans ?_, d2, ?_⟩
  · rw [← Nat.cast_sum, show ∑ i, (e i : ℕ) = 2 by rw [Fin.sum_univ_four]; omega]
    decide
  · rw [d3, degreeOf, h1, Finsupp.degree_mapDomain, ← hp d hd]
    ring

/-- The loop exponents of the two circles, on the four marks. -/
def loopVar : Fin 2 → Fin 4 := ![0, 2]

/-- Every cycle of the two circles without marks lifts to two marks on each. -/
theorem lift_twoCircles {ε : ZMod 2} {i j : ℤ} {v : (minimalMarking (circles 2)).Chain n}
    (hv : (minimalMarking (circles 2)).IsCycle n ε i j v) :
    ∃ u, twoCircles.IsCycle n ε i j u ∧ twoCircles.forget n u = v := by
  classical
  by_cases h0 : v = 0
  · exact ⟨0, ⟨fun γ a ha => by simp at ha, map_zero _, by rw [map_zero]; exact zero_mem _⟩,
      by rw [h0, map_zero]⟩
  have := LinkMarking.isEmpty_markVar_minimal (X := circles 2)
  let S : MvPolynomial (Fin 2) ℚ :=
    ∑ μ ∈ v.support, monomial (LinkMarking.loopExponent n μ) (constantCoeff (v μ))
  have hpair : pairUp (rename loopVar S) = S := by
    rw [pairUp, aeval_rename]
    convert aeval_X_left_apply S
    funext i; fin_cases i <;> rfl
  have hconst : ∀ μ, C (constantCoeff (v μ)) = v μ := fun μ => (eq_C_of_isEmpty _).symm
  have hdeg : ∀ μ, constantCoeff (v μ) ≠ 0 → (0 : ZMod 2) = ε ∧ 0 = i ∧
      2 * (1 - (n : ℤ)) + 2 * ((LinkMarking.loopExponent n μ).degree : ℕ) = j := fun μ hμ => by
    obtain ⟨h₁, h₂, h₃⟩ := hv.1 μ 0 (mem_support_iff.2 hμ)
    obtain ⟨g₁, g₂, g₃⟩ := LinkMarking.degrees_minimal_crossingless μ
    refine ⟨(show (0 : ZMod 2) = ((2 : ℕ) : ZMod 2) by decide).trans (g₁.symm.trans h₁),
      g₂.symm.trans h₂, ?_⟩
    rw [← h₃, map_zero, Nat.cast_zero, mul_zero, add_zero]
    exact g₃.symm
  obtain ⟨μ₀, hμ₀⟩ : ∃ μ, v μ ≠ 0 := by
    by_contra hne
    exact h0 (Finsupp.ext fun μ => by simpa using not_exists.1 hne μ)
  obtain ⟨rfl, rfl, -⟩ := hdeg μ₀ fun h => hμ₀ (by rw [← hconst, h, map_zero])
  have hS : ∀ d ∈ (rename loopVar S).support, 2 * (1 - (n : ℤ)) + 2 * (d.degree : ℕ) = j := by
    intro d hd
    rw [MvPolynomial.support_rename_of_injective (by decide)] at hd
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hd
    obtain ⟨μ, -, hμ⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hu)
    rw [support_monomial] at hμ
    split_ifs at hμ with hc
    · simp at hμ
    rw [Finset.mem_singleton] at hμ
    rw [Finsupp.degree_mapDomain, hμ]
    exact (hdeg μ hc).2.2
  refine ⟨twoLift n (rename loopVar S), ⟨hasTridegree_twoLift n hS,
    factorDifferential_twoLift n _, by rw [edgeDifferential_twoCircles]; exact zero_mem _⟩,
    Finsupp.ext fun μ => ?_⟩
  rw [forget_twoCircles n _ _ (twoLift_apply n _ _) μ,
    show twoCoeff (![0, 1, 0, 1] : Fin 4 → Fin 2) = 1 by simp [twoCoeff], mul_one, hpair,
    coeff_sum, Finset.sum_eq_single μ, coeff_monomial, if_pos rfl, hconst]
  · intro μ' _ hne
    rw [coeff_monomial, if_neg fun h => hne (LinkMarking.loopExponent_injective h)]
  · intro h
    rw [coeff_monomial, if_pos rfl, Finsupp.notMem_support_iff.1 h, map_zero]

/-- What is left after the circles are joined: two coefficients of the chain before. -/
theorem mergeChainMap_survivor (v : twoCircles.Chain n) :
    mergeChainMap n v (srcGen n ![0, 0, 0, 1]) =
      rename mergeMarks (v (tgtGen n ![0, 0, 1, 1])) -
        rename mergeMarks (v (tgtGen n ![1, 0, 0, 1])) := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp only [map_add, Finsupp.add_apply, hv, hw]; ring
  | single γ p =>
    have hinj : Function.Injective (tgtGen n) := fun u v h => funext fun i => congrFun h (tgtPos i)
    rw [eq_tgtGen n γ, mergeChainMap_single, Finsupp.smul_apply, mergeImage_apply, smul_eq_mul]
    simp only [Finsupp.single_apply, hinj.eq_iff]
    generalize (fun i => (show Fin 2 from γ (tgtPos i))) = e
    obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, e = ![a, b, c, d] :=
      ⟨e 0, e 1, e 2, e 3, by funext i; fin_cases i <;> rfl⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp [mergeEntry, mergeInner, mergeSign, paritySign, mergeMatrices, saddleShape,
        _root_.funext_iff, Fin.forall_fin_succ]

/-- A polynomial all of whose terms have degree zero is constant. -/
theorem eq_C_of_degree_eq_zero {σ : Type*} (p : MvPolynomial σ ℚ)
    (h : ∀ d ∈ p.support, d.degree = 0) : p = C (coeff 0 p) := by
  classical
  refine MvPolynomial.ext _ _ fun d => ?_
  rw [coeff_C]
  by_cases hd : d = 0
  · subst hd; rw [if_pos rfl]
  · rw [if_neg (Ne.symm hd)]
    by_contra hne
    exact hd ((Finsupp.degree_eq_zero_iff _).1 (h d (mem_support_iff.2 hne)))

/-- The map takes a cycle over zero to one that erases to zero. -/
theorem forget_mergeChainMap_eq_zero {ε : ZMod 2} {i j : ℤ} {v : twoCircles.Chain n}
    (ht : twoCircles.HasTridegree n ε i j v) (hd : twoCircles.factorDifferential n v = 0)
    (h0 : twoCircles.forget n v = 0) :
    fourMarks.forget n (mergeChainMap n v) = 0 := by
  classical
  have hsurj : ∀ e, ∃ q, v (tgtGen n e) = rename tgt q := fun e =>
    (rename_surjective tgt tgt_bijective.2 _).imp fun _ h => h.symm
  choose q hq using hsurj
  have hdeg : ∀ e, ∀ d ∈ (q e).support, degreeOf n e + 2 * (d.degree : ℕ) = j := fun e d hd' => by
    have hmem : Finsupp.mapDomain tgt d ∈ (v (tgtGen n e)).support := by
      rw [hq, MvPolynomial.support_rename_of_injective tgt_injective]
      exact Finset.mem_image_of_mem _ hd'
    rw [← (ht _ _ hmem).2.2, (degrees_tgtGen n e).2.2, Finsupp.degree_mapDomain]
  have hsum : ∀ e : Fin 4 → Fin 2, degreeOf n e = (1 - (n : ℤ)) *
      ((e 0 : ℕ) + (e 1 : ℕ) + (e 2 : ℕ) + (e 3 : ℕ) : ℕ) := fun e => by
    rw [degreeOf, Fin.sum_univ_four]; push_cast; ring
  have hline : ∀ p : MvPolynomial (Fin 4) ℚ, ∀ k : ℕ, (∀ d ∈ p.support, d.degree ≠ k) →
      (oneUp (pairUp p)).coeff k = 0 := fun p k h => by
    rw [oneUp, pairUp, ← AlgHom.comp_apply, MvPolynomial.comp_aeval, p.as_sum, map_sum,
      Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun d hd' => ?_
    rw [aeval_monomial, Finsupp.prod, Finset.prod_congr rfl (g := fun x => Polynomial.X ^ d x)
      fun x _ => by fin_cases x <;> simp, Finset.prod_pow_eq_pow_sum, ← Polynomial.C_eq_algebraMap,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg, mul_zero]
    exact fun e => h d hd' ((Finsupp.degree_apply d).trans e.symm)
  refine Finsupp.ext fun μ => ?_
  rw [eq_circleGen n μ, forget_fourMarks_coeff n _
    (rename joinNumber (q ![0, 0, 1, 1] - q ![1, 0, 0, 1]))
    (by
      have hc : ∀ r : MvPolynomial (Fin 4) ℚ,
          rename mergeMarks (rename tgt r) = rename src (rename joinNumber r) := fun r => by
        rw [rename_rename, rename_rename]
        exact congrArg (fun f => rename f r) (funext mergeMarks_tgt)
      rw [mergeChainMap_survivor, hq, hq, hc, hc, ← map_sub, ← map_sub]),
    Finsupp.zero_apply]
  generalize (show Fin n from μ (.inr (.inr ⟨0, by decide +kernel⟩))) = k
  have hall : ∀ p : MvPolynomial (Fin 4) ℚ,
      oneUp (pairUp (rename joinNumber p)) = oneUp (pairUp p) := fun p => by
    have : (oneUp.comp pairUp).comp (rename joinNumber) = oneUp.comp pairUp :=
      MvPolynomial.algHom_ext fun x => by fin_cases x <;> simp [oneUp, pairUp, joinNumber]
    exact DFunLike.congr_fun this p
  rw [hall, map_sub, map_sub, Polynomial.coeff_sub]
  by_cases hj : j = 2 * (1 - (n : ℤ)) + 2 * (k : ℕ)
  swap
  · rw [hline _ _ fun d hd' e => hj ?_, hline _ _ fun d hd' e => hj ?_, sub_zero, map_zero]
    all_goals
      have := hdeg _ d hd'
      rw [hsum, e] at this
      simp at this
      linarith
  -- the coefficient without odd generators is a constant, and zero
  have hk : (k : ℕ) < n := k.isLt
  have hq0 : q ![0, 0, 0, 0] = C (coeff 0 (q ![0, 0, 0, 0])) :=
    eq_C_of_degree_eq_zero _ fun d hd' => by
      have := hdeg _ d hd'
      rw [hsum] at this
      simp at this
      omega
  have htgt : Function.Injective (rename tgt : MvPolynomial (Fin 4) ℚ →ₐ[ℚ] _) :=
    rename_injective _ tgt_injective
  have heq : ∀ e, (∑ a : Fin 4, paritySign (before e a) • ∑ h : Fin 2,
      arcEntry n a (![1, 0, 3, 2] a) (e a) h * q (Function.update e a h)) = 0 := fun e => by
    refine htgt (Eq.trans ?_ (map_zero _).symm)
    have h := (factorDifferential_tgt n v e).symm.trans
      ((DFunLike.congr_fun hd (tgtGen n e)).trans Finsupp.zero_apply)
    simpa only [hq, map_sum, map_zsmul, map_mul] using h
  have hP : ∀ y : MvPolynomial (Fin 2) ℚ, arcPoly n y y = (n + 1 : ℕ) • y ^ n := fun y => by
    rw [arcPoly, Finset.sum_congr rfl (g := fun _ => y ^ n) fun a ha => by
      rw [← pow_add]; congr 1; simp only [Finset.mem_range] at ha; omega]
    simp
  have hne : (X 1 - X 0 : MvPolynomial (Fin 2) ℚ) ≠ 0 :=
    sub_ne_zero.2 fun e => absurd (X_injective e) (by decide)
  have z : Function.update (![1, 0, 0, 0] : Fin 4 → Fin 2) 0 0 = ![0, 0, 0, 0] := by decide
  have hc0 : q ![0, 0, 0, 0] = 0 := by
    have h := congrArg pairUp (heq ![1, 0, 0, 0])
    simp [Fin.sum_univ_four, Fin.sum_univ_two, arcEntry, before, paritySign, pairUp, arcPoly, z,
      map_sum] at h
    rw [hq0] at h
    simp [← pow_add] at h
    rw [hq0]
    rcases h with h | h
    · exact absurd h (by
        rw [Finset.sum_congr rfl (g := fun _ => (X 0 : MvPolynomial (Fin 2) ℚ) ^ n) fun a ha => by
          congr 1; simp only [Finset.mem_range] at ha; omega]
        simp [X_ne_zero]; exact_mod_cast Nat.succ_ne_zero n)
    · rw [h, map_zero]
  -- so the coefficients that are left agree
  let e₁ : MvPolynomial (Fin 4) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ := aeval ![X 0, X 1, X 0, X 0]
  let e₂ : MvPolynomial (Fin 4) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ := aeval ![X 0, X 0, X 0, X 1]
  have h13 := congrArg e₁ (heq ![0, 0, 0, 1])
  have h23 := congrArg e₂ (heq ![0, 0, 0, 1])
  have z3 : Function.update (![0, 0, 0, 1] : Fin 4 → Fin 2) 3 0 = ![0, 0, 0, 0] := by decide
  have z0 : Function.update (![0, 0, 0, 1] : Fin 4 → Fin 2) 0 1 = ![1, 0, 0, 1] := by decide
  have z1 : Function.update (![0, 0, 0, 1] : Fin 4 → Fin 2) 1 1 = ![0, 1, 0, 1] := by decide
  have z2 : Function.update (![0, 0, 0, 1] : Fin 4 → Fin 2) 2 1 = ![0, 0, 1, 1] := by decide
  simp [Fin.sum_univ_four, Fin.sum_univ_two, arcEntry, before, paritySign, z0, z1, z2, z3,
    hc0, e₁, e₂] at h13 h23
  have a13 : aeval ![X 0, X 1, X 0, X 0] (q ![1, 0, 0, 1]) =
      (aeval ![X 0, X 1, X 0, X 0] (q ![0, 1, 0, 1]) : MvPolynomial (Fin 2) ℚ) :=
    mul_left_cancel₀ hne (by simp only [aeval_eq_bind₁]; linear_combination h13)
  have a23 : (aeval ![X 0, X 0, X 0, X 1] (q ![0, 0, 1, 1]) : MvPolynomial (Fin 2) ℚ) = 0 :=
    by simpa [aeval_eq_bind₁] using h23.resolve_left hne
  have hone : ∀ (f : Fin 4 → MvPolynomial (Fin 2) ℚ), (∀ x, oneUp (f x) = Polynomial.X) →
      ∀ p, oneUp (aeval f p) = oneUp (pairUp p) := fun f hf p => by
    have : oneUp.comp (aeval f) = oneUp.comp pairUp := MvPolynomial.algHom_ext fun x => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, aeval_X, hf, pairUp, aeval_X]
      fin_cases x <;> simp [oneUp]
    exact DFunLike.congr_fun this p
  have b13 : oneUp (pairUp (q ![1, 0, 0, 1])) = oneUp (pairUp (q ![0, 1, 0, 1])) := by
    have := congrArg oneUp a13
    rwa [hone _ (fun x => by fin_cases x <;> simp [oneUp]),
      hone _ (fun x => by fin_cases x <;> simp [oneUp])] at this
  have b23 : oneUp (pairUp (q ![0, 0, 1, 1])) = 0 := by
    have := congrArg oneUp a23
    rwa [hone _ (fun x => by fin_cases x <;> simp [oneUp]), map_zero] at this
  have hzero : pairUp (q ![0, 1, 0, 1]) = 0 := MvPolynomial.ext _ _ fun d => by
    rw [coeff_zero]
    by_cases hd' : ∀ l, d l < n
    · obtain ⟨μ', hμ'⟩ := LinkMarking.exists_loopExponent_eq (X := circles 2) (n := n) d hd'
      have h := forget_twoCircles n v _ (hq ![0, 1, 0, 1]) μ'
      rw [h0, Finsupp.zero_apply, eq_comm, MvPolynomial.C_eq_zero, hμ'] at h
      exact h
    · push Not at hd'
      obtain ⟨l, hl⟩ := hd'
      refine IsHomogeneous.coeff_eq_zero (n := (k : ℕ)) ?_ ?_
      · have hk' : (q ![0, 1, 0, 1]).IsHomogeneous (k : ℕ) := fun d hd'' => by
          have := hdeg _ d (mem_support_iff.2 hd'')
          rw [hsum] at this
          simp at this
          rw [show Finsupp.weight (1 : Fin 4 → ℕ) d = d.degree from
            (DFunLike.congr_fun Finsupp.degree_eq_weight_one d).symm]
          omega
        have := hk'.aeval (g := ![(X 0 : MvPolynomial (Fin 2) ℚ), X 0, X 1, X 1]) (n := 1)
          fun x => by fin_cases x <;> simpa using isHomogeneous_X ℚ _
        rwa [one_mul] at this
      · have := Finsupp.le_degree l d
        omega
  rw [b13, b23, hzero, map_zero, Polynomial.coeff_zero, sub_self, map_zero]

end Merge

end KhovanovRozansky.Test

end
