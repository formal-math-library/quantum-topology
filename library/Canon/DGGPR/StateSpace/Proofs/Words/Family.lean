import Canon.DGGPR.StateSpace.Proofs.Words.Exchange

/-!
# Words beside based strands

For an exchange relation, a family of words from `S ++ M` to `T ++ M`, one for each line `M` with a
based strand and natural in `M`, behaves like one word from `S` to `T`: it passes strands, and it is
turned round in the plane.

## Main definitions

* `DGGPR.IsFamily`: natural families of words.

## Main results

* `DGGPR.IsFamily.interchange`, `DGGPR.IsFamily.slide`, `DGGPR.IsFamily.turn`: natural families obey
  the isotopy moves of coupons.
-/

open Canon Canon.SlicedTangle Lyubashenko.Bichrome

namespace DGGPR

universe w v

variable {κ : Type w} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {red base : κ → Prop} (R : Exchange Coupon red base) {S T U P Q : List (TangleEnd κ)}

/-- Words `f M` from `S` to `T` beside every line `M` with a based strand, natural in `M` and
independent of strands further on the right. -/
structure IsFamily (S T : List (TangleEnd κ)) (f : List (TangleEnd κ) → List (Slice κ Coupon)) :
    Prop where
  plain {M} : IsBased base M → IsPlain red (S ++ M) (T ++ M) (f M)
  natural {M N u} : IsBased base M → IsBased base N → IsPlain red M N u →
    R.Rel (S ++ M) (T ++ N) (f M ++ u.map (Slice.whisker · T []))
      (u.map (Slice.whisker · S []) ++ f N)
  append {M} (K) : IsBased base M →
    R.Rel (S ++ (M ++ K)) (T ++ (M ++ K)) (f (M ++ K)) ((f M).map (Slice.whisker · [] K))

variable {R} {f g : List (TangleEnd κ) → List (Slice κ Coupon)}

/-- A plain word is a natural family. -/
theorem IsFamily.of_plain {u : List (Slice κ Coupon)} (hu : IsPlain red S T u) :
    IsFamily R S T fun M => u.map (Slice.whisker · [] M) where
  plain {M} _ := hu.right M
  natural {M N v} hM hN hv := by
    refine R.isotopic ((hM.append_left S).append_right _) ((hu.right M).append (hv.left T)) ?_
    simpa using wordIsotopic_comm hu.path hv.path []
  append {M} K hM := by
    have h : R.Rel (S ++ (M ++ K)) (T ++ (M ++ K)) (u.map (Slice.whisker · [] (M ++ K)))
        (u.map (Slice.whisker · [] (M ++ K))) := R.refl (hu.right (M ++ K))
    simpa [Function.comp_def, Slice.whisker_whisker] using h

/-- Natural families one above the other. -/
theorem IsFamily.comp (hf : IsFamily R S T f) (hg : IsFamily R T U g) :
    IsFamily R S U fun M => f M ++ g M where
  plain hM := (hf.plain hM).append (hg.plain hM)
  natural {M N u} hM hN hu := by
    have h₁ := Exchange.append_left (hf.plain hM) (hg.natural hM hN hu)
    have h₂ := Exchange.append_right (hf.natural hM hN hu) (hg.plain hN)
    simp only [List.append_assoc] at h₁ h₂ ⊢
    exact R.trans h₁ h₂
  append K hM := by
    simpa using R.append (hf.append K hM) (hg.append K hM)

/-- A natural family beside strands on the left. -/
theorem IsFamily.left (hf : IsFamily R S T f) (l : List (TangleEnd κ)) :
    IsFamily R (l ++ S) (l ++ T) fun M => (f M).map (Slice.whisker · l []) where
  plain hM := by simpa using (hf.plain hM).left l
  natural {M N u} hM hN hu := by
    simpa [Function.comp_def, Slice.whisker_whisker] using Exchange.left l (hf.natural hM hN hu)
  append {M} K hM := by
    simpa [Function.comp_def, Slice.whisker_whisker] using Exchange.left l (hf.append K hM)

/-- A natural family beside strands on the right. -/
theorem IsFamily.right (hf : IsFamily R S T f) (r : List (TangleEnd κ)) :
    IsFamily R (S ++ r) (T ++ r) fun M => f (r ++ M) where
  plain hM := by simpa using hf.plain (hM.append_left r)
  natural {M N u} hM hN hu := by
    simpa [Function.comp_def, Slice.whisker_whisker] using
      hf.natural (hM.append_left r) (hN.append_left r) (hu.left r)
  append {M} K hM := by
    simpa using hf.append K (hM.append_left r)

/-- Distant natural families commute. -/
theorem IsFamily.interchange (hf : IsFamily R S T f) (hg : IsFamily R P Q g)
    (m : List (TangleEnd κ)) {M : List (TangleEnd κ)} (hM : IsBased base M) :
    R.Rel (S ++ (m ++ (P ++ M))) (T ++ (m ++ (Q ++ M)))
      (f (m ++ (P ++ M)) ++ (g M).map (Slice.whisker · (T ++ m) []))
      ((g M).map (Slice.whisker · (S ++ m) []) ++ f (m ++ (Q ++ M))) := by
  simpa [Function.comp_def, Slice.whisker_whisker] using
    hf.natural ((hM.append_left P).append_left m) ((hM.append_left Q).append_left m)
      ((hg.plain hM).left m)

/-- A strand passes a natural family. -/
theorem IsFamily.slide (hf : IsFamily R S T f) (x : TangleEnd κ) (o : Bool)
    {M : List (TangleEnd κ)} (hM : IsBased base M) :
    R.Rel (x :: (S ++ M)) (T ++ x :: M)
      ((f M).map (Slice.whisker · [x] []) ++ (passRight x o T).map (Slice.whisker · [] M))
      ((passRight x o S).map (Slice.whisker · [] M) ++ f (x :: M)) := by
  have hx : IsBased base (x :: M) := hM.append_left [x]
  have hp := isPlain_passRight (Coupon := Coupon) (red := red) x o M
  have pS : IsPlain (Coupon := Coupon) red (x :: (S ++ M)) (S ++ x :: M)
      ((passRight x o S).map (Slice.whisker · [] M)) := by
    simpa using (isPlain_passRight (red := red) x o S).right M
  have pT : IsPlain (Coupon := Coupon) red (x :: (T ++ M)) (T ++ x :: M)
      ((passRight x o T).map (Slice.whisker · [] M)) := by
    simpa using (isPlain_passRight (red := red) x o T).right M
  have h₁ := hf.natural hx (hM.append_right [x]) hp
  have h₂ := Exchange.append_left (hp.left S) (hf.append [x] hM)
  have h₃ := R.isotopic (u := (f M).map (Slice.whisker · [x] []) ++ passRight x o (T ++ M))
    (S := x :: (S ++ M)) (T := T ++ M ++ [x]) ((hM.append_left (x :: S)).append_right _)
    (((hf.plain hM).left [x]).append (isPlain_passRight x o _)) (canPass x o (hf.plain hM).path)
  refine Exchange.cancel_append (U := T ++ (M ++ [x])) (p := (passRight x o M).map
    (Slice.whisker · T [])) (q := (braidWord (!o) M [x]).map (Slice.whisker · T []))
    ((hM.append_left (x :: S)).append_right _) (((hf.plain hM).left [x]).append pT)
    (pS.append (hf.plain hx)) ?_ ?_ ?_
  · simpa using (isPlain_braidWord (Coupon := Coupon) (red := red) (!o) M [x]).left T
  · simpa using (wordIsotopic_passRight_back (Coupon := Coupon) x o M).whisker T []
  · have h₄ := Exchange.append_left pS (R.trans h₁ h₂)
    simp only [passRight_append, List.append_assoc] at h₃ h₄ ⊢
    exact R.trans h₃ (R.symm h₄)

/-- A natural family turned half round to the right, beside further strands. -/
def rightTurned (S T : List (TangleEnd κ)) (f : List (TangleEnd κ) → List (Slice κ Coupon))
    (M : List (TangleEnd κ)) : List (Slice κ Coupon) :=
  (cupsWord S).map (Slice.whisker · (dualEnds T) M) ++
    ((f (dualEnds S ++ M)).map (Slice.whisker · (dualEnds T) []) ++
      (capsWord (dualEnds T)).map (Slice.whisker · [] (dualEnds S ++ M)))

/-- A natural family turned half round to the left, beside further strands. -/
def leftTurned (S T : List (TangleEnd κ)) (f : List (TangleEnd κ) → List (Slice κ Coupon))
    (M : List (TangleEnd κ)) : List (Slice κ Coupon) :=
  (cupsWord (dualEnds S)).map (Slice.whisker · [] (dualEnds T ++ M)) ++
    ((f (dualEnds T ++ M)).map (Slice.whisker · (dualEnds S) []) ++
      (capsWord T).map (Slice.whisker · (dualEnds S) M))

theorem IsFamily.plain_rightTurned (hf : IsFamily R S T f) {M : List (TangleEnd κ)}
    (hM : IsBased base M) :
    IsPlain red (dualEnds T ++ M) (dualEnds S ++ M) (rightTurned S T f M) := by
  refine IsPlain.append (T := dualEnds T ++ (S ++ (dualEnds S ++ M))) ?_
    (IsPlain.append (T := dualEnds T ++ (T ++ (dualEnds S ++ M))) ?_ ?_)
  · simpa using (isPlain_cupsWord (Coupon := Coupon) (red := red) S).whisker (dualEnds T) M
  · exact (hf.plain (hM.append_left _)).left _
  · simpa using (isPlain_capsWord (Coupon := Coupon) (red := red) (dualEnds T)).right
      (dualEnds S ++ M)

theorem IsFamily.plain_leftTurned (hf : IsFamily R S T f) {M : List (TangleEnd κ)}
    (hM : IsBased base M) :
    IsPlain red (dualEnds T ++ M) (dualEnds S ++ M) (leftTurned S T f M) := by
  refine IsPlain.append (T := dualEnds S ++ (S ++ (dualEnds T ++ M))) ?_
    (IsPlain.append (T := dualEnds S ++ (T ++ (dualEnds T ++ M))) ?_ ?_)
  · simpa using (isPlain_cupsWord (Coupon := Coupon) (red := red) (dualEnds S)).right
      (dualEnds T ++ M)
  · exact (hf.plain (hM.append_left _)).left _
  · simpa using (isPlain_capsWord (Coupon := Coupon) (red := red) T).whisker (dualEnds S) M

/-- A zigzag round maxima. -/
theorem wordIsotopic_zigzag_caps (A T L : List (TangleEnd κ)) :
    WordIsotopic (Coupon := Coupon) (dualEnds A ++ (dualEnds T ++ (T ++ L))) (dualEnds A ++ L)
      ((cupsWord A).map (Slice.whisker · (dualEnds A ++ (dualEnds T ++ T)) L) ++
        ((capsWord (dualEnds T)).map (Slice.whisker · (dualEnds A) (A ++ (dualEnds A ++ L))) ++
          (capsWord (dualEnds A)).map (Slice.whisker · [] (dualEnds A ++ L))))
      ((capsWord (dualEnds T)).map (Slice.whisker · (dualEnds A) L)) := by
  have h₁ := ((wordIsotopic_comm (isPath_capsWord_dual (Coupon := Coupon) T)
    (isPath_cupsWord (Coupon := Coupon) A) []).symm.whisker (dualEnds A) L).appendRight
      (v := (capsWord (dualEnds A)).map (Slice.whisker · [] (dualEnds A ++ L)))
      (u := dualEnds A ++ L)
      (by simpa using (isPath_capsWord_dual (Coupon := Coupon) A).whisker [] (dualEnds A ++ L))
  have h₂ := ((wordIsotopic_cups_caps_left (Coupon := Coupon) A).whisker [] L).appendLeft
    (v := (capsWord (dualEnds T)).map (Slice.whisker · (dualEnds A) L))
    (u := dualEnds A ++ (dualEnds T ++ (T ++ L)))
    (by simpa using (isPath_capsWord_dual (Coupon := Coupon) T).whisker (dualEnds A) L)
  simp only [List.map_append, map_whisker_map_whisker, List.append_assoc, List.nil_append,
    List.append_nil, List.map_nil] at h₁ h₂
  exact h₁.trans h₂

/-- A zigzag round minima. -/
theorem wordIsotopic_zigzag_cups (A S L : List (TangleEnd κ)) :
    WordIsotopic (Coupon := Coupon) (dualEnds A ++ L) (dualEnds A ++ (dualEnds S ++ (S ++ L)))
      ((cupsWord (dualEnds A)).map (Slice.whisker · [] (dualEnds A ++ L)) ++
        ((cupsWord (dualEnds S)).map (Slice.whisker · (dualEnds A) (A ++ (dualEnds A ++ L))) ++
          (capsWord A).map (Slice.whisker · (dualEnds A ++ (dualEnds S ++ S)) L)))
      ((cupsWord (dualEnds S)).map (Slice.whisker · (dualEnds A) L)) := by
  have pS : IsPath (Coupon := Coupon) [] (cupsWord (dualEnds S)) (dualEnds S ++ S) := by
    simpa using isPath_cupsWord (Coupon := Coupon) (dualEnds S)
  have h₁ := ((wordIsotopic_comm pS (isPath_capsWord (Coupon := Coupon) A) []).whisker
    (dualEnds A) L).appendLeft
      (v := (cupsWord (dualEnds A)).map (Slice.whisker · [] (dualEnds A ++ L)))
      (u := dualEnds A ++ L) (by
        simpa using (isPath_cupsWord (Coupon := Coupon) (dualEnds A)).whisker [] (dualEnds A ++ L))
  have h₂ := ((wordIsotopic_cups_caps_right (Coupon := Coupon) (dualEnds A)).whisker []
    L).appendRight (v := (cupsWord (dualEnds S)).map (Slice.whisker · (dualEnds A) L))
    (u := dualEnds A ++ (dualEnds S ++ (S ++ L)))
    (by simpa using pS.whisker (dualEnds A) L)
  simp only [List.map_append, map_whisker_map_whisker, List.append_assoc, List.nil_append,
    List.append_nil, List.map_nil, dualEnds_dualEnds] at h₁ h₂
  exact h₁.trans h₂

/-- The words of a natural family turn to the right with the strands beside them. -/
theorem IsFamily.rel_rightTurn (hf : IsFamily R S T f) {A K : List (TangleEnd κ)}
    (hA : IsBased base A) (hK : IsBased base K) :
    R.Rel (dualEnds A ++ (dualEnds T ++ K)) (dualEnds A ++ (dualEnds S ++ K))
      ((rightTurn (S ++ A) (T ++ A) (f A)).map (Slice.whisker · [] K))
      ((rightTurned S T f K).map (Slice.whisker · (dualEnds A) [])) := by
  have pu : IsPlain (Coupon := Coupon) red (dualEnds S ++ K)
      (A ++ (dualEnds A ++ (dualEnds S ++ K)))
      ((cupsWord A).map (Slice.whisker · [] (dualEnds S ++ K))) := by
    simpa using (isPlain_cupsWord (Coupon := Coupon) (red := red) A).right (dualEnds S ++ K)
  have h₁ := R.trans (Exchange.append_left (pu.left S)
      (R.symm (hf.append (dualEnds A ++ (dualEnds S ++ K)) hA)))
    (R.symm (hf.natural (hK.append_left (dualEnds S)) (hA.append_right _) pu))
  have pS : IsPlain (Coupon := Coupon) red (dualEnds A ++ (dualEnds T ++ K))
      (dualEnds A ++ (dualEnds T ++ (S ++ (dualEnds S ++ K))))
      ((cupsWord S).map (Slice.whisker · (dualEnds A ++ dualEnds T) K)) := by
    simpa using (isPlain_cupsWord (Coupon := Coupon) (red := red) S).whisker
      (dualEnds A ++ dualEnds T) K
  have pT : IsPlain (Coupon := Coupon) red
      (dualEnds A ++ (dualEnds T ++ (T ++ (A ++ (dualEnds A ++ (dualEnds S ++ K))))))
      (dualEnds A ++ (A ++ (dualEnds A ++ (dualEnds S ++ K))))
      ((capsWord (dualEnds T)).map (Slice.whisker · (dualEnds A)
        (A ++ (dualEnds A ++ (dualEnds S ++ K))))) := by
    simpa using (isPlain_capsWord (Coupon := Coupon) (red := red) (dualEnds T)).whisker
      (dualEnds A) (A ++ (dualEnds A ++ (dualEnds S ++ K)))
  have pA : IsPlain (Coupon := Coupon) red
      (dualEnds A ++ (A ++ (dualEnds A ++ (dualEnds S ++ K)))) (dualEnds A ++ (dualEnds S ++ K))
      ((capsWord (dualEnds A)).map (Slice.whisker · [] (dualEnds A ++ (dualEnds S ++ K)))) := by
    simpa using (isPlain_capsWord (Coupon := Coupon) (red := red) (dualEnds A)).right
      (dualEnds A ++ (dualEnds S ++ K))
  have h₂ := Exchange.append_left pS (Exchange.append_right
    (Exchange.cast (Exchange.left (dualEnds A ++ dualEnds T) h₁) (by simp) (by simp))
    (pT.append pA))
  have h₃ := (wordIsotopic_zigzag_caps (Coupon := Coupon) A T (dualEnds S ++ K)).appendLeft
    (pS.path.append (((hf.plain (hK.append_left (dualEnds S))).left (dualEnds T)).left
      (dualEnds A)).path)
  simp only [rightTurn, rightTurned, dualEnds_append, dualEnds_dualEnds, cupsWord_append,
    capsWord_append, List.map_append, map_whisker_map_whisker, List.append_assoc,
    List.nil_append, List.append_nil] at h₂ h₃ ⊢
  exact R.trans h₂ (R.isotopic (hA.dual.append_right _ |>.append_right _)
    (Exchange.plain_right h₂) h₃)

/-- The words of a natural family turn to the left with the strands beside them. -/
theorem IsFamily.rel_leftTurn (hf : IsFamily R S T f) {A K : List (TangleEnd κ)}
    (hA : IsBased base A) (hK : IsBased base K) :
    R.Rel (dualEnds A ++ (dualEnds T ++ K)) (dualEnds A ++ (dualEnds S ++ K))
      ((leftTurn (S ++ A) (T ++ A) (f A)).map (Slice.whisker · [] K))
      ((leftTurned S T f K).map (Slice.whisker · (dualEnds A) [])) := by
  have pu : IsPlain (Coupon := Coupon) red (A ++ (dualEnds A ++ (dualEnds T ++ K)))
      (dualEnds T ++ K) ((capsWord A).map (Slice.whisker · [] (dualEnds T ++ K))) := by
    simpa using (isPlain_capsWord (Coupon := Coupon) (red := red) A).right (dualEnds T ++ K)
  have h₁ := R.trans (Exchange.append_right
      (R.symm (hf.append (dualEnds A ++ (dualEnds T ++ K)) hA)) (pu.left T))
    (hf.natural (hA.append_right _) (hK.append_left (dualEnds T)) pu)
  have pA : IsPlain (Coupon := Coupon) red (dualEnds A ++ (dualEnds T ++ K))
      (dualEnds A ++ (A ++ (dualEnds A ++ (dualEnds T ++ K))))
      ((cupsWord (dualEnds A)).map (Slice.whisker · [] (dualEnds A ++ (dualEnds T ++ K)))) := by
    simpa using (isPlain_cupsWord (Coupon := Coupon) (red := red) (dualEnds A)).right
      (dualEnds A ++ (dualEnds T ++ K))
  have pS : IsPlain (Coupon := Coupon) red
      (dualEnds A ++ (A ++ (dualEnds A ++ (dualEnds T ++ K))))
      (dualEnds A ++ (dualEnds S ++ (S ++ (A ++ (dualEnds A ++ (dualEnds T ++ K))))))
      ((cupsWord (dualEnds S)).map (Slice.whisker · (dualEnds A)
        (A ++ (dualEnds A ++ (dualEnds T ++ K))))) := by
    simpa using (isPlain_cupsWord (Coupon := Coupon) (red := red) (dualEnds S)).whisker
      (dualEnds A) (A ++ (dualEnds A ++ (dualEnds T ++ K)))
  have pT : IsPlain (Coupon := Coupon) red
      (dualEnds A ++ (dualEnds S ++ (T ++ (dualEnds T ++ K))))
      (dualEnds A ++ (dualEnds S ++ K))
      ((capsWord T).map (Slice.whisker · (dualEnds A ++ dualEnds S) K)) := by
    simpa using (isPlain_capsWord (Coupon := Coupon) (red := red) T).whisker
      (dualEnds A ++ dualEnds S) K
  have h₂ := Exchange.append_left (pA.append pS) (Exchange.append_right
    (Exchange.cast (Exchange.left (dualEnds A ++ dualEnds S) h₁) (by simp) (by simp)) pT)
  have h₃ := (wordIsotopic_zigzag_cups (Coupon := Coupon) A S (dualEnds T ++ K)).appendRight
    ((((hf.plain (hK.append_left (dualEnds T))).left (dualEnds S)).left (dualEnds A)).path.append
      (by simpa using pT.path))
  simp only [leftTurn, leftTurned, dualEnds_append, dualEnds_dualEnds, cupsWord_append,
    capsWord_append, List.map_append, map_whisker_map_whisker, List.append_assoc,
    List.nil_append, List.append_nil] at h₂ h₃ ⊢
  exact R.trans h₂ (R.isotopic (hA.dual.append_right _ |>.append_right _)
    (Exchange.plain_right h₂) h₃)

/-- **A natural family turns round in the plane.** -/
theorem IsFamily.turn (hf : IsFamily R S T f) {M : List (TangleEnd κ)} (hM : IsBased base M) :
    R.Rel (dualEnds T ++ M) (dualEnds S ++ M) (rightTurned S T f M) (leftTurned S T f M) := by
  have key : ∀ {A : List (TangleEnd κ)}, IsBased base A →
      R.Rel (dualEnds A ++ (dualEnds T ++ M)) (dualEnds A ++ (dualEnds S ++ M))
        ((rightTurned S T f M).map (Slice.whisker · (dualEnds A) []))
        ((leftTurned S T f M).map (Slice.whisker · (dualEnds A) [])) := fun {A} hA => by
    have h : WordIsotopic _ _ _ _ := turnable (hf.plain hA).path
    have h' := h.whisker [] M
    simp only [dualEnds_append, List.append_assoc, List.nil_append] at h'
    have h₁ := hf.rel_rightTurn hA hM
    exact R.trans (R.symm h₁) (R.trans (R.isotopic (hA.dual.append_right _ |>.append_right _)
      (R.plain_left h₁) h') (hf.rel_leftTurn hA hM))
  exact Exchange.cancel_left ((hM.append_left _).append_right _) (hf.plain_rightTurned hM)
    (hf.plain_leftTurned hM) (key (hM.append_left _))

end DGGPR
