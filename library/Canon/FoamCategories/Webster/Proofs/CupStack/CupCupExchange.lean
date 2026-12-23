/-
The exchange of two distant cups.
-/
import Canon.FoamCategories.Webster.Proofs.CupStack.PairFrame
import Canon.FoamCategories.Webster.Proofs.CupStack.StackedCups
import Canon.FoamCategories.Webster.Proofs.CapModules
import Canon.Lemmas.FloerLinks.Webster.Moves.ExchangeBimodules
import Canon.Lemmas.FloerLinks.Webster.TorAcyclic

/-!
# Two distant cups exchange

The product of the bimodules of two cups is presented by two boxes at two gaps of the arrangements
above, whichever of the cups is the lower one. If the upper cup is the right one, its box is
shifted by that of the lower one; if it is the left one, it keeps its position and shifts the gap
of the lower one. So the two products of distant cups are isomorphic, and where cups are
projective over the algebra at the top neither has higher `Tor`.

## Main results

* `FloerLinks.Webster.isPairFrame_stack_right`, `FloerLinks.Webster.isPairFrame_stack_left`:
  the two presentations.
* `FloerLinks.Webster.hasCupCupExchange_of`,
  `FloerLinks.Webster.hasCupCupExchange_of_isLongestWord`: distant cups exchange.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup MulOpposite CategoryTheory
open KLR.StendhalTriple
open KLRAlgebra (Seq)
open Canon.Stendhal (redCount redCount_append)

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {D : ℕ} [NeZero D]
  {w : List I} {l : ℕ} {lamP : Fin (l + 4) → I → ℕ} {a : Fin (l + 1)} {b : Fin (l + 3)}
  {ν : Multiset I}

/-- Two shifts by boxes at two positions in order, taken in the other order. -/
theorem boxShiftPos_comm {P R : ℕ} (h : P ≤ R) (M N p : ℕ) :
    boxShiftPos (R + (M + 2)) N (boxShiftPos P M p) = boxShiftPos P M (boxShiftPos R N p) := by
  simp only [boxShiftPos]
  split_ifs <;> omega

section Right

variable {t : StendhalTriple ((midRow lamP b) ∘ gapSkip a) ν} {P R : ℕ}

omit [Fintype I] [DecidableEq I] [NeZero D] in
/-- Two gaps with the lower cup on the left. -/
theorem isStackGap_right (h : IsPairGap b a t P R) :
    IsStackGap C w lamP a b t.word R P
      (R + (Multiset.card (lowerContent C w lamP b) + 2)) where
  le_length := h.2.1
  redCount_take := h.2.2.2
  inner X _ _ := ⟨by rw [length_insertWord]; exact (h.1.trans h.2.1).trans (Nat.le_add_right _ _),
    by rw [redCount_take_insertWord_left h.1 h.2.1, h.2.2.1]⟩
  shift i _ := by
    have := h.1
    rw [boxShiftPos, if_neg (by omega)]
    omega
  ne i _ := by have := h.1; omega

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] [NeZero D] in
/-- The middle arrangements with the lower cup on the left. -/
theorem stackIdem_right (W : List (Option I)) (P R : ℕ) :
    stackIdem (ν := ν) C Q w lamP a b W R P =
      pairIdem (ν := ν + upperContent C w lamP a b + lowerContent C w lamP b) Q lamP
        (content C w (lamP b.castSucc)) (content C w (midRow lamP b a.castSucc)) W P R := by
  classical
  simp only [stackIdem, pairIdem, gapIdem, pairWord, finsum_eq_sum_of_fintype]
  exact Finset.sum_comm

omit [Fintype I] [DecidableEq I] [NeZero D] in
/-- What the boxes kill with the lower cup on the left. -/
theorem stackKilled_right (W : List (Option I)) (P R : ℕ) :
    stackKilled (ν := ν) C Q D w lamP a b W R P
        (R + (Multiset.card (lowerContent C w lamP b) + 2)) =
      pairKilled C Q D w lamP (ν + upperContent C w lamP a b + lowerContent C w lamP b)
        (lamP b.castSucc) (lamP b.succ) (midRow lamP b a.castSucc) (midRow lamP b a.succ)
        W P R := by
  rw [stackKilled, pairKilled, stackIdem_right]
  rfl

omit [Fintype I] [NeZero D] in
/-- **The product of two cups with the lower one on the left is presented by two boxes.** -/
theorem isPairFrame_stack_right
    (hcap₂ : HasCapModules C Q D w (l := l + 2) lamP b (ν + upperContent C w lamP a b))
    (hcap₁ : HasCapModules C Q D w (midRow lamP b) a ν) :
    IsPairFrame w (lamP b.castSucc) (lamP b.succ) (midRow lamP b a.castSucc)
      (midRow lamP b a.succ) b a
      (-(D * boxShift C w (lamP b.castSucc) : ℤ) +
        -(D * boxShift C w (midRow lamP b a.castSucc) : ℤ))
      (prodBimodule (cupBimodule C Q D w (midRow lamP b) a ν)
        (cupBimodule C Q D w (l := l + 2) lamP b (ν + upperContent C w lamP a b)))
      (fun t P R => stackClass C Q D w lamP a b ν t R P) where
  idem_smul t P R := idem_smul_stackClass
  pairIdem_smul t P R h := by
    rw [← stackIdem_right]
    exact stackIdem_smul_stackClass (isStackGap_right h)
  dot_smul t P R p h := dotPos_smul_stackClass (isStackGap_right h) p
  cross_smul t P R p h hP hR := by
    refine crossPos_smul_stackClass (isStackGap_right h) hR ?_
    rw [boxShiftPos]
    have := h.1
    split_ifs <;> omega
  move_left t P R h h' := stackClass_move_inner (isStackGap_right h) (isStackGap_right h')
  move_right t P R h h' := stackClass_move_outer (isStackGap_right h) (isStackGap_right h')
    (fun i _ => by have := h.1; omega)
  smul_eq_zero_iff t P R h Z := by
    rw [← stackKilled_right]
    exact op_smul_stackClass_eq_zero_iff (isStackGap_right h) hcap₂ hcap₁ Z
  exists_smul t P R h x := exists_idem_smul_eq_stackClass (isStackGap_right h) hcap₂ hcap₁ x
  mem_deg t P R h := by
    rw [add_comm (-(D * boxShift C w (lamP b.castSucc) : ℤ))]
    exact stackClass_mem_deg (isStackGap_right h)

end Right

section Left

variable {t : StendhalTriple ((midRow lamP b) ∘ gapSkip a) ν} {P R j' : ℕ}

omit [Fintype I] [DecidableEq I] [NeZero D] in
/-- Two gaps with the upper cup on the left. -/
theorem isStackGap_left (hb : j' + 2 = b) (h : IsPairGap a j' t P R) :
    IsStackGap C w lamP a b t.word P
      (R + (Multiset.card (upperContent C w lamP a b) + 2)) P where
  le_length := h.1.trans h.2.1
  redCount_take := h.2.2.1
  inner X hX hX' := ⟨by rw [length_insertWord, hX]; have := h.2.1; omega,
    by rw [← hX, redCount_take_insertWord_right h.1 (h.1.trans h.2.1), h.2.2.2, hX', hb]⟩
  shift i hi := by
    have := h.1
    rw [boxShiftPos, if_pos (by omega)]
  ne i hi := by have := h.1; omega

omit [Fintype I] [DecidableEq I] in
/-- A word with both boxes, the upper one on the left. -/
theorem pairWord_left {W : List (Option I)} (hPR : P ≤ R) (hR : R ≤ W.length) {M : ℕ}
    {X : List (Option I)} (Y : List (Option I)) (hX : X.length = M + 2) :
    pairWord W P R X Y = insertWord (insertWord W P X) (R + (M + 2)) Y := by
  rw [pairWord_eq hPR hR, hX]

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] [NeZero D] in
/-- The middle arrangements with the upper cup on the left. -/
theorem stackIdem_left {W : List (Option I)} (hPR : P ≤ R) (hR : R ≤ W.length) :
    stackIdem (ν := ν) C Q w lamP a b W P (R + (Multiset.card (upperContent C w lamP a b) + 2)) =
      pairIdem (ν := ν + upperContent C w lamP a b + lowerContent C w lamP b) Q lamP
        (content C w (midRow lamP b a.castSucc)) (content C w (lamP b.castSucc)) W P R := by
  simp only [stackIdem, pairIdem, gapIdem]
  refine finsum_congr fun L => finsum_congr fun L' => ?_
  rw [pairWord_left hPR hR _ (M := Multiset.card (upperContent C w lamP a b)) (by simp; rfl)]

omit [Fintype I] [DecidableEq I] [NeZero D] in
/-- What the boxes kill with the upper cup on the left. -/
theorem stackKilled_left {W : List (Option I)} (hPR : P ≤ R) (hR : R ≤ W.length) :
    stackKilled (ν := ν) C Q D w lamP a b W P
        (R + (Multiset.card (upperContent C w lamP a b) + 2)) P =
      pairKilled C Q D w lamP (ν + upperContent C w lamP a b + lowerContent C w lamP b)
        (midRow lamP b a.castSucc) (midRow lamP b a.succ) (lamP b.castSucc) (lamP b.succ)
        W P R := by
  have hE : (fun s : StendhalTriple (capPair (midRow lamP b) a) (upperContent C w lamP a b) =>
      gapIdem (ν := ν + upperContent C w lamP a b + lowerContent C w lamP b) Q lamP
        (lowerContent C w lamP b) (insertWord W P s.word)
        (R + (Multiset.card (upperContent C w lamP a b) + 2))) =
      fun s => ∑ᶠ L : Seq (lowerContent C w lamP b),
        idemWord Q lamP (pairWord W P R s.word (boxWord (List.ofFn L.1))) :=
    funext fun s => finsum_congr fun L => by
      rw [pairWord_left hPR hR _ (M := Multiset.card (upperContent C w lamP a b)) (by simp)]
  have hE' : lowerBox (ν := ν) C Q w lamP a b W P
      (R + (Multiset.card (upperContent C w lamP a b) + 2)) =
      fun s => ∑ᶠ L : Seq (upperContent C w lamP a b),
        idemWord Q lamP (pairWord W P R (boxWord (List.ofFn L.1)) s.word) :=
    funext fun s => finsum_congr fun L => by
      rw [pairWord_left hPR hR _ (M := Multiset.card (upperContent C w lamP a b)) (by simp)]
  rw [stackKilled, pairKilled, stackIdem_left hPR hR, hE, hE', Set.union_comm]

omit [Fintype I] [NeZero D] in
/-- **The product of two cups with the upper one on the left is presented by two boxes.** -/
theorem isPairFrame_stack_left (hb : j' + 2 = b)
    (hcap₂ : HasCapModules C Q D w (l := l + 2) lamP b (ν + upperContent C w lamP a b))
    (hcap₁ : HasCapModules C Q D w (midRow lamP b) a ν) :
    IsPairFrame w (midRow lamP b a.castSucc) (midRow lamP b a.succ) (lamP b.castSucc)
      (lamP b.succ) a j'
      (-(D * boxShift C w (midRow lamP b a.castSucc) : ℤ) +
        -(D * boxShift C w (lamP b.castSucc) : ℤ))
      (prodBimodule (cupBimodule C Q D w (midRow lamP b) a ν)
        (cupBimodule C Q D w (l := l + 2) lamP b (ν + upperContent C w lamP a b)))
      (fun t P R => stackClass C Q D w lamP a b ν t P
        (R + (Multiset.card (upperContent C w lamP a b) + 2))) where
  idem_smul t P R := idem_smul_stackClass
  pairIdem_smul t P R h := by
    rw [← stackIdem_left h.1 h.2.1]
    exact stackIdem_smul_stackClass (isStackGap_left hb h)
  dot_smul t P R p h := by
    rw [← boxShiftPos_comm h.1]
    exact dotPos_smul_stackClass (isStackGap_left hb h) p
  cross_smul t P R p h hP hR := by
    rw [← boxShiftPos_comm h.1]
    refine crossPos_smul_stackClass (isStackGap_left hb h) hP ?_
    rw [boxShiftPos]
    have := h.1
    split_ifs <;> omega
  move_left t P R h h' := stackClass_move_outer (isStackGap_left hb h) (isStackGap_left hb h')
    (fun i hi => by have := h'.1; omega)
  move_right t P R h h' := by
    have ht' := isStackGap_left (C := C) (w := w) hb h'
    simp only [Nat.add_right_comm R 1] at ht' ⊢
    exact stackClass_move_inner (isStackGap_left hb h) ht'
  smul_eq_zero_iff t P R h Z := by
    rw [← stackKilled_left h.1 h.2.1]
    exact op_smul_stackClass_eq_zero_iff (isStackGap_left hb h) hcap₂ hcap₁ Z
  exists_smul t P R h x := exists_idem_smul_eq_stackClass (isStackGap_left hb h) hcap₂ hcap₁ x
  mem_deg t P R h := stackClass_mem_deg (isStackGap_left hb h)

end Left

section Exchange

variable {lT lM n : ℕ} {lamT lamT' : Fin lT → I → ℕ} {mid : Fin lM → I → ℕ}
  {lam : Fin n → I → ℕ} {M N N' : Multiset I}

omit [Fintype I] [DecidableEq I] [NeZero D] in
/-- A presented bimodule is isomorphic to a presented product, read for equal rows and blocks. -/
theorem nonempty_iso_castBimodule {μ μ' η η' μ₁ μ₁' η₁ η₁' : I → ℕ} {i j i₁ : ℕ} {d d₁ : ℤ}
    {G : RightGradedModuleCat.GradedBimodule (grading C Q D lamT ν) (grading C Q D lam N) ℤ}
    {G₁ : RightGradedModuleCat.GradedBimodule (grading C Q D lamT' ν) (grading C Q D mid M) ℤ}
    {H₁ : RightGradedModuleCat.GradedBimodule (grading C Q D mid M) (grading C Q D lam N') ℤ}
    {δ : StendhalTriple lamT ν → ℕ → ℕ → G.carrier}
    {δ₁ : StendhalTriple lamT' ν → ℕ → ℕ → (prodBimodule G₁ H₁).carrier}
    (h : IsPairFrame w μ μ' η η' i j d G δ)
    (h₁ : IsPairFrame w μ₁ μ₁' η₁ η₁' i₁ j d₁ (prodBimodule G₁ H₁) δ₁)
    (hμ : μ₁ = μ) (hμ' : μ₁' = μ') (hη : η₁ = η) (hη' : η₁' = η') (hi : i₁ = i) (hd : d₁ = d)
    (e : lamT' = lamT) (eν : N' = N) (hij : i ≤ j) (hj : j ≤ lT) :
    Nonempty (G ≅ prodBimodule (castBimodule e rfl rfl rfl G₁)
      (castBimodule rfl rfl rfl eν H₁)) := by
  subst hμ hμ' hη hη' hi hd e eν
  exact nonempty_iso_of_isPairFrame h h₁ hij hj

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] [NeZero D] in
/-- A product with projective right factor has no higher `Tor`, read for equal rows and blocks. -/
theorem isTorAcyclic_castBimodule
    (G₁ : RightGradedModuleCat.GradedBimodule (grading C Q D lamT' ν) (grading C Q D mid M) ℤ)
    (H₁ : RightGradedModuleCat.GradedBimodule (grading C Q D mid M) (grading C Q D lam N') ℤ)
    (e : lamT' = lamT) (eν : N' = N)
    (hH : Module.Projective (TensorProductAlgebra Q mid M) H₁.carrier) :
    IsTorAcyclic (TensorProductAlgebra Q mid M) (castBimodule e rfl rfl rfl G₁).carrier
      (castBimodule rfl rfl rfl eν H₁).carrier := by
  subst e eν
  have : Module.Projective (TensorProductAlgebra Q mid M)
      (castBimodule rfl rfl rfl rfl H₁).carrier := hH
  exact isTorAcyclic_of_projective_right

end Exchange

omit [Fintype I] [NeZero D] in
/-- **Two distant cups exchange** where caps have modules and cups are projective at the top. -/
theorem hasCupCupExchange_of
    (hcap : ∀ {l : ℕ} (lamPlus : Fin (l + 2) → I → ℕ) (j : Fin (l + 1)) (ν : Multiset I),
      lamPlus j.succ = dualWeight C w (lamPlus j.castSucc) → HasCapModules C Q D w lamPlus j ν)
    (hproj : HasCupProjective C Q D w) : HasCupCupExchange C Q D w := by
  intro l lam i j i₀ j₀ ν hi hj hij hi₀ hj₀ e eν
  have hskip : ∀ (x : Fin (l + 2)) (y : Fin (l + 4)), (x : ℕ) + 2 = y → (i : ℕ) ≤ x →
      gapSkip (l := l + 2) i x = y := fun x y hxy hx => Fin.ext <| by
    rw [gapSkip_val, if_neg (by omega), hxy]
  have hskip' : ∀ (x : Fin (l + 2)) (y : Fin (l + 4)), (x : ℕ) = y → (x : ℕ) < j →
      gapSkip (l := l + 2) j x = y := fun x y hxy hx => Fin.ext <| by
    rw [gapSkip_val, if_pos hx, hxy]
  have hη : lam j.castSucc = midRow lam i j₀.castSucc :=
    (congrArg lam (hskip j₀.castSucc j.castSucc (by simpa using hj₀) (by simp; omega))).symm
  have hη' : lam j.succ = midRow lam i j₀.succ :=
    (congrArg lam (hskip j₀.succ j.succ (by simp; omega) (by simp; omega))).symm
  have hμ : midRow lam j i₀.castSucc = lam i.castSucc :=
    congrArg lam (hskip' i₀.castSucc i.castSucc (by simpa using hi₀) (by simp; omega))
  have hμ' : midRow lam j i₀.succ = lam i.succ :=
    congrArg lam (hskip' i₀.succ i.succ (by simpa using hi₀) (by simp; omega))
  have hdA : midRow lam i j₀.succ = dualWeight C w (midRow lam i j₀.castSucc) := by
    rw [← hη, ← hη', hj]
  have hdB : midRow lam j i₀.succ = dualWeight C w (midRow lam j i₀.castSucc) := by
    rw [hμ, hμ', hi]
  have hA := isPairFrame_stack_right (lamP := lam) (a := j₀) (b := i) (ν := ν)
    (hcap (l := l + 2) lam i _ hi) (hcap (midRow lam i) j₀ ν hdA)
  have hB := isPairFrame_stack_left (lamP := lam) (a := i₀) (b := j) (ν := ν) hj₀
    (hcap (l := l + 2) lam j _ hj) (hcap (midRow lam j) i₀ ν hdB)
  refine ⟨?_, ?_, ?_⟩
  · have := hproj (l := l + 2) lam i
      (ν + capContent C w (lam ∘ gapSkip (l := l + 2) i) j₀) hi
    exact isTorAcyclic_of_projective_right
  · exact isTorAcyclic_castBimodule (C := C) (D := D)
      (cupBimodule C Q D w (lam ∘ gapSkip (l := l + 2) j) i₀ ν)
      (cupBimodule C Q D w (l := l + 2) lam j
        (ν + capContent C w (lam ∘ gapSkip (l := l + 2) j) i₀)) e eν
      (hproj (l := l + 2) lam j (ν + capContent C w (lam ∘ gapSkip (l := l + 2) j) i₀) hj)
  · have hd := congrArg₂ (fun x y => -(D * boxShift C w x : ℤ) + -(D * boxShift C w y : ℤ)) hμ hη
    have key := nonempty_iso_castBimodule (G₁ := cupBimodule C Q D w (midRow lam j) i₀ ν)
      (H₁ := cupBimodule C Q D w (l := l + 2) lam j (ν + upperContent C w lam i₀ j))
      hA hB hμ hμ' hη hη' hi₀ hd e eν (by omega) (by omega)
    with_reducible exact key

omit [NeZero D] in
/-- **Two distant cups exchange** along a reduced word of the longest element, where cups are
projective at the top. -/
theorem hasCupCupExchange_of_isLongestWord (hw : C.IsLongestWord w)
    (hproj : HasCupProjective C Q D w) : HasCupCupExchange C Q D w :=
  hasCupCupExchange_of
    (fun lamPlus j ν hdual => hasCapModules_of_isLongestWord C Q D w lamPlus j hw hdual ν) hproj

end FloerLinks.Webster

end
