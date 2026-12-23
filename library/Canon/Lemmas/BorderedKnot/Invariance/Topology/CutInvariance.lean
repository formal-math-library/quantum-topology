/-
The value of cutting open a word of slabs of a knot, and the pieces that it determines.
-/
import Canon.Lemmas.BorderedKnot.Invariance.Topology.CutPoints
import Canon.Lemmas.BorderedKnot.Invariance.Topology.LinkedWords
import Canon.Lemmas.Tangle.MorseWord

/-!
# The value of a linked word

All points of a linked word of slabs have the same cut value, a step between two words keeps the
value at one point of each, and at the first cup the value is the rest of the word.  Equivalent
values have words whose pieces are joined by moves of marked diagrams.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.hasCutValue_iff_of_isLinked`: a linked word has one value.
* `BorderedKnot.exists_points_of_wordStep`: a step keeps the value somewhere.
* `BorderedKnot.markedEquiv_of_endsEquiv`: equivalent values give equivalent pieces.
* `BorderedKnot.markedEquiv_of_ofWord_eq`: words with one morphism up to curls at the first cup
  give equivalent pieces above it.
-/

open CategoryTheory MonoidalCategory Autonomous.WordCat TangleB TangleB.RibbonCat

namespace BorderedKnot

/-- **All points of a linked word have the same values.** -/
theorem hasCutValue_iff_of_isLinked {W : List (Slab RibbonCat.sig)} (hW : IsPath [] W [])
    (hl : IsLinked W) (G : CutEnds) {k i k' i' : ℕ} (h : IsPoint W k i) (h' : IsPoint W k' i') :
    HasCutValue W G k i ↔ HasCutValue W G k' i' :=
  hl _ (respectsSlab_hasCutValue hW G) k i k' i' h h'

/-- The two sides of a relation written out as slabs have one morphism. -/
theorem ofWord_eq_of_slabRel {u u' : List (Slab RibbonCat.sig)} (hu : SlabRel u u')
    {l l' : List Bool} (h : IsPath l u l') (h' : IsPath l u' l') :
    ofWord u h = ofWord u' h' := by
  obtain ⟨X, Y, f, g, A, B, hfg, rfl, rfl, hA, hB⟩ : ∃ (X Y : Diag) (f g : X ⟶ Y)
      (A B : Word X Y), RibbonCat.Rel f g ∧ f = homMk A ∧ g = homMk B ∧ A.slabs = u ∧
        B.slabs = u' := by
    cases hu with
    | inv p s t => exact ⟨_, _, _, _, _, _, .inv p s t, rfl, rfl, rfl, rfl⟩
    | yangBaxter s t u => exact ⟨_, _, _, _, _, _, .yangBaxter s t u, rfl, rfl, rfl, rfl⟩
    | cupRight s t => exact ⟨_, _, _, _, _, _, .cupRight s t, rfl, rfl, rfl, rfl⟩
    | cupLeft s t => exact ⟨_, _, _, _, _, _, .cupLeft s t, rfl, rfl, rfl, rfl⟩
    | capRight s t => exact ⟨_, _, _, _, _, _, .capRight s t, rfl, rfl, rfl, rfl⟩
    | capLeft s t => exact ⟨_, _, _, _, _, _, .capLeft s t, rfl, rfl, rfl, rfl⟩
    | curl p s =>
      cases p
      · exact ⟨_, _, _, _, _, _, .curlL_neg s, rfl, rfl, rfl, rfl⟩
      · exact ⟨_, _, _, _, _, _, .curlL_pos s, rfl, rfl, rfl, rfl⟩
    | curls p s =>
      cases p
      · exact ⟨_, _, _, _, _, _, .curlR_neg_pos s, rfl, rfl, rfl, rfl⟩
      · exact ⟨_, _, _, _, _, _, .curlR_pos_neg s, rfl, rfl, rfl, rfl⟩
  obtain ⟨x, u₁, rfl⟩ : ∃ x u₁, u = x :: u₁ := by cases hu <;> exact ⟨_, _, rfl⟩
  have hA' := A.isPath
  rw [hA] at hA'
  obtain rfl : l = X.as := h.1.trans hA'.1.symm
  obtain rfl : l' = Y.as := isPath_tgt_unique h hA'
  have eA : ofWord _ h = proj.map (homMk A) := congrArg proj.map (homMk_congr hA.symm)
  have eB : ofWord _ h' = proj.map (homMk B) := congrArg proj.map (homMk_congr hB.symm)
  exact eA.trans ((MonoidalQuotient.functor_map_eq hfg).trans eB.symm)

/-- The two sides of a step have one morphism on the part where they differ. -/
theorem ofWord_eq_of_window {u u' : List (Slab RibbonCat.sig)}
    (hu : Basic u u' ∨ SlabRel u u') {l l' : List Bool} (h : IsPath l u l')
    (h' : IsPath l u' l') : ofWord u h = ofWord u' h' := by
  rcases hu with hu | hu
  · exact congrArg proj.map (homMk_sound (by simpa using Step.mk [] [] hu))
  · exact ofWord_eq_of_slabRel hu h h'

/-- One of the two lines of the part of a step is not empty. -/
theorem window_ne_nil {u u' : List (Slab RibbonCat.sig)} (hu : Basic u u' ∨ SlabRel u u')
    {l l' : List Bool} (h : IsPath l u l') : l ≠ [] ∨ l' ≠ [] := by
  rcases hu with hu | hu
  · cases hu with
    | interchange L m R g g' =>
      obtain ⟨rfl, -, rfl⟩ := h
      rcases g with ⟨p, s, t⟩ | s | s <;> simp [Slab.src, Slab.tgt, Gen.dom, Gen.cod]
    | zig L R x => obtain ⟨rfl, -⟩ := h; simp [Slab.src, Gen.dom]
    | zag L R x => obtain ⟨rfl, -⟩ := h; simp [Slab.src, Gen.dom]
  · cases hu <;> · obtain ⟨rfl, -⟩ := h; simp [Slab.src, Gen.dom]

/-- Words cut at the first point of a line into parts with equal morphisms have the same values
there. -/
theorem hasCutValue_iff_of_ofWord_eq {p q p' q' : List (Slab RibbonCat.sig)} {c : Bool}
    {y : List Bool} (h₁ : IsPath [] p (c :: y)) (h₂ : IsPath (c :: y) q [])
    (h₁' : IsPath [] p' (c :: y)) (h₂' : IsPath (c :: y) q' [])
    (ep : ofWord p h₁ = ofWord p' h₁') (eq : ofWord q h₂ = ofWord q' h₂') (G : CutEnds) :
    HasCutValue (p ++ q) G p.length 0 ↔ HasCutValue (p' ++ q') G p'.length 0 := by
  have e := hasCutValue_iff (x := []) h₁ h₂ G
  have e' := hasCutValue_iff (x := []) h₁' h₂' G
  rw [ep, eq] at e
  exact e.trans e'.symm

/-- The first point of a line is a point. -/
theorem isPoint_append {p q : List (Slab RibbonCat.sig)} {c : Bool} {y : List Bool}
    (h : IsPath [] p (c :: y)) : IsPoint (p ++ q) p.length 0 :=
  ⟨c :: y, by simp, by simpa using h, by simp⟩

/-- **A step keeps the value at a point of each word.** -/
theorem exists_points_of_wordStep {W W' : List (Slab RibbonCat.sig)}
    (h : WordStep [] [] W W') :
    ∃ k i k' i', IsPoint W k i ∧ IsPoint W' k' i' ∧
      ∀ G, HasCutValue W G k i ↔ HasCutValue W' G k' i' := by
  obtain ⟨hW, hW', p, u, u', q, L, R, hu, rfl, rfl⟩ := h
  obtain ⟨a, hp, hmq⟩ := isPath_append_iff.1 hW
  obtain ⟨b, hm, hq⟩ := isPath_append_iff.1 hmq
  obtain ⟨a', hp', hmq'⟩ := isPath_append_iff.1 hW'
  obtain ⟨b', hm', hq'⟩ := isPath_append_iff.1 hmq'
  obtain rfl := isPath_tgt_unique hp hp'
  obtain rfl := isPath_src_unique hq hq'
  obtain ⟨x, u₁, hx⟩ : ∃ x u₁, u = x :: u₁ := by
    rcases hu with hu | hu <;> cases hu <;> exact ⟨_, _, rfl⟩
  have ha : a = L ++ (x.src ++ R) := by subst hx; simpa using hm.1
  subst ha
  obtain ⟨l', rfl, hl⟩ := exists_isPath_of_map hm
  obtain ⟨l'', e, hl'⟩ := exists_isPath_of_map hm'
  obtain rfl : l' = l'' := List.append_cancel_right (List.append_cancel_left e)
  have em : ofWord _ hm = ofWord _ hm' := by
    rw [ofWord_map L R hl hm, ofWord_map L R hl' hm', ofWord_eq_of_window hu hl hl']
  rcases window_ne_nil hu hl with hne | hne
  · obtain ⟨c, y, hc⟩ : ∃ c y, L ++ (x.src ++ R) = c :: y :=
      List.exists_cons_of_ne_nil (by simp [hne])
    refine ⟨p.length, 0, p.length, 0, ?_, ?_, ?_⟩
    · exact isPoint_append (c := c) (y := y) (hc ▸ hp)
    · exact isPoint_append (c := c) (y := y) (hc ▸ hp)
    · intro G
      have eq : ofWord _ (hm.append hq) = ofWord _ (hm'.append hq) :=
        congrArg (fun f => f ≫ ofWord q hq) em
      revert eq
      generalize hm.append hq = k₂
      generalize hm'.append hq = k₂'
      revert hp k₂ k₂'
      rw [hc]
      intro hp k₂ k₂' eq
      exact hasCutValue_iff_of_ofWord_eq hp k₂ hp k₂' rfl eq G
  · obtain ⟨c, y, hc⟩ : ∃ c y, L ++ (l' ++ R) = c :: y := List.exists_cons_of_ne_nil (by simp [hne])
    have ep : ofWord _ (hp.append hm) = ofWord _ (hp.append hm') :=
      congrArg (fun f => ofWord p hp ≫ f) em
    revert ep
    generalize hp.append hm = k₁
    generalize hp.append hm' = k₁'
    revert hq k₁ k₁'
    rw [hc]
    intro hq k₁ k₁' ep
    refine ⟨(p ++ u.map (Slab.addLeft L ∘ Slab.addRight R)).length, 0,
      (p ++ u'.map (Slab.addLeft L ∘ Slab.addRight R)).length, 0, ?_, ?_, fun G => ?_⟩
    · simpa using isPoint_append (q := q) k₁
    · simpa using isPoint_append (q := q) k₁'
    · simpa using hasCutValue_iff_of_ofWord_eq k₁ hq k₁' hq ep rfl G

/-- The value next to the first cup is the rest of the word. -/
theorem hasCutValue_cup_cons {a : Bool} {W : List (Slab RibbonCat.sig)}
    (h : IsPath [a, !a] W []) (G : CutEnds) :
    HasCutValue (⟨[], .cup a, []⟩ :: W) G 1 0 ↔
      EndsEquiv ⟨a, !a, (ofWord W h : ofList [a, !a] ⟶ ofList [])⟩ G := by
  have hc : IsPath [] [(⟨[], .cup a, []⟩ : Slab RibbonCat.sig)] ([] ++ a :: [!a]) := ⟨rfl, rfl⟩
  refine (hasCutValue_iff (x := []) hc (by simpa using h) G).trans ?_
  have e : cutEndsAt [] a [!a] (ofWord _ hc) (ofWord W (by simpa using h)) =
      ⟨a, !a, (ofWord W h : ofList [a, !a] ⟶ ofList [])⟩ := by
    refine congrArg (CutEnds.mk a (!a)) ?_
    let _ := pairing a
    have hz : 𝟙 (pt (!a)) ⊗≫ pt (!a) ◁ cup a ⊗≫ cap a ▷ pt (!a) ⊗≫ 𝟙 (pt (!a)) =
        𝟙 (pt (!a)) := by
      have z := ExactPairing.coevaluation_evaluation (pt a) (pt (!a))
      calc _ = (ρ_ _).inv ≫ (pt (!a) ◁ cup a ≫ (α_ _ _ _).inv ≫ cap a ▷ pt (!a)) ≫
            (λ_ _).hom := by monoidal
        _ = (ρ_ _).inv ≫ ((ρ_ _).hom ≫ (λ_ _).inv) ≫ (λ_ _).hom := by rw [← z]; rfl
        _ = _ := by simp
    let H : 𝟙_ RibbonCat ⊗ (pt a ⊗ pt (!a) ⊗ 𝟙_ RibbonCat) ⟶ 𝟙_ RibbonCat := ofWord W h
    have hl := cutOpen_cup (cap a) (cup a) hz (x := 𝟙_ RibbonCat) (y := 𝟙_ RibbonCat)
      (λ_ (𝟙_ RibbonCat)).inv H
    have e₁ : (show 𝟙_ RibbonCat ⟶ 𝟙_ RibbonCat ⊗ (pt a ⊗ (pt (!a) ⊗ 𝟙_ RibbonCat)) from
        ofWord _ hc) = (λ_ (𝟙_ RibbonCat)).inv ⊗≫ 𝟙_ RibbonCat ◁ cup a ▷ 𝟙_ RibbonCat ⊗≫
          𝟙 (𝟙_ RibbonCat ⊗ (pt a ⊗ pt (!a) ⊗ 𝟙_ RibbonCat)) := by
      simp only [monoidalComp]
      exact congrArg proj.map (homMk_congr (by
        simp [Word.comp, Word.ofEq, Word.whiskerLeft, Word.whiskerRight, Word.gen, Slab.addLeft,
          Slab.addRight, pt, ofList, MonoidalQuotient.as, Obj.as, Obj.mk]
        exact ⟨rfl, rfl⟩))
    refine (congrArg (fun f => cutOpen (cap a) f H) e₁).trans (hl.trans ?_)
    rw [braiding_tensorUnit_right]
    have e₂ : (show pt a ⊗ pt (!a) ⟶ 𝟙_ RibbonCat from ofWord W h) = 𝟙 _ ⊗≫ H := by
      simp only [monoidalComp, H]
      exact congrArg proj.map (homMk_congr (by simp [Word.comp, Word.ofEq]; rfl))
    exact (by monoidal : _ = 𝟙 _ ⊗≫ H).trans e₂.symm
  rw [e]

/-- The curl of a strand next to a second one. -/
theorem ofWord_curlSlabs_cons (p a b : Bool) {W : List (Slab RibbonCat.sig)}
    (h : IsPath [a, b] W []) (h' : IsPath [a, b] (curlSlabs p a [] [b] ++ W) []) :
    (ofWord _ h' : ofList [a, b] ⟶ ofList []) =
      (curlR p a ▷ pt b : pt a ⊗ pt b ⟶ pt a ⊗ pt b) ≫
        (ofWord W h : ofList [a, b] ⟶ ofList []) := by
  have hc : IsPath [a, b] (curlSlabs p a [] [b]) [a, b] := isPath_curlSlabs p a [] [b]
  have e : ofWord _ hc = curlR p a ▷ pt b :=
    congrArg proj.map (homMk_congr (by cases p <;> simp [curlSlabs, Diag.pt, Word.comp,
      Word.ofEq, Word.whiskerLeft, Word.whiskerRight, Word.gen, Slab.addLeft, Slab.addRight]
      <;> rfl))
  calc _ = ofWord _ (hc.append h) := ofWord_congr rfl _ _
    _ = ofWord _ hc ≫ ofWord W h := rfl
    _ = _ := by rw [e]; rfl

/-- Curls at the bottom of the left end keep the class. -/
theorem endsEquiv_twistSlabs (n : ℤ) (a b : Bool) {W : List (Slab RibbonCat.sig)}
    (h : IsPath [a, b] W []) (h' : IsPath [a, b] (twistSlabs n a [] [b] ++ W) []) :
    EndsEquiv ⟨a, b, (ofWord _ h' : ofList [a, b] ⟶ ofList [])⟩
      ⟨a, b, (ofWord W h : ofList [a, b] ⟶ ofList [])⟩ := by
  suffices ∀ (m : ℕ) (p : Bool) (h' : IsPath [a, b]
      ((List.replicate m (curlSlabs p a [] [b])).flatten ++ W) []),
      EndsEquiv ⟨a, b, (ofWord _ h' : ofList [a, b] ⟶ ofList [])⟩
        ⟨a, b, (ofWord W h : ofList [a, b] ⟶ ofList [])⟩ from this _ _ h'
  intro m p
  induction m with
  | zero => exact fun h' => endsEquiv_of_eq (congrArg (CutEnds.mk a b) (ofWord_congr rfl h' h))
  | succ m ih =>
    intro h'
    have h₀ : IsPath [a, b] ((List.replicate m (curlSlabs p a [] [b])).flatten ++ W) [] :=
      (isPath_replicate_curlSlabs p a [] [b] m).append h
    have h₁ := (isPath_curlSlabs p a [] [b]).append h₀
    refine (endsEquiv_of_eq (congrArg (CutEnds.mk a b)
      ((ofWord_congr (by simp [List.replicate_succ]) h' h₁).trans
        (ofWord_curlSlabs_cons p a b h₀ h₁)))).trans (EndsEquiv.trans ?_ (ih h₀))
    cases p
    · exact endsEquiv_curl_inv a b _
    · exact (Relation.EqvGen.rel _ _ (EndsStep.curl a b _)).symm

/-- A word of slabs from the two ends with the given morphism. -/
def IsWordOf (E : CutEnds) (W : List (Slab RibbonCat.sig)) : Prop :=
  ∃ h : IsPath [E.left, E.right] W [],
    (show pt E.left ⊗ pt E.right ⟶ 𝟙_ RibbonCat from
      ofWord (v := [E.left, E.right]) (w := []) W h) = E.hom

/-- There is a word with the given morphism. -/
theorem exists_isWordOf (E : CutEnds) : ∃ W, IsWordOf E W := by
  obtain ⟨a, b, G⟩ := E
  induction G using MonoidalQuotient.hom_induction with | _ g =>
  induction g using Autonomous.WordCat.hom_induction with | _ W =>
  exact ⟨W.slabs, W.isPath, rfl⟩

/-- Words of one morphism from two opposite ends have pieces joined by moves. -/
theorem markedEquiv_of_isWordOf {E : CutEnds} (hE : E.right = !E.left)
    {W V : List (Slab RibbonCat.sig)} (hW : IsWordOf E W) (hV : IsWordOf E V) :
    MarkedEquiv (piecesOf W) (piecesOf V) := by
  obtain ⟨a, b, G⟩ := E
  dsimp only at hE
  subst hE
  obtain ⟨h, e⟩ := hW
  obtain ⟨h', e'⟩ := hV
  exact (windowEquiv_of_ofWord_eq h h' (e.trans e'.symm)).markedEquiv (a := !a)

/-- A word of two opposite ends is the word of a marked diagram. -/
theorem isMarkedWord_piecesOf {a : Bool} {W : List (Slab RibbonCat.sig)}
    (h : IsPath [a, !a] W []) : IsMarkedWord (piecesOf W) :=
  ⟨!a, lineAfter_piecesOf h⟩

/-- **Equivalent values have pieces joined by moves of marked diagrams.** -/
theorem markedEquiv_of_endsEquiv {E F : CutEnds} (hEF : EndsEquiv E F) :
    (E.right = !E.left ↔ F.right = !F.left) ∧ (E.right = !E.left →
      ∀ {W V : List (Slab RibbonCat.sig)}, IsWordOf E W → IsWordOf F V →
        MarkedEquiv (piecesOf W) (piecesOf V)) := by
  induction hEF with
  | rel E F hs =>
    cases hs with
    | curl a b G =>
      refine ⟨Iff.rfl, fun hab W V hW hV => ?_⟩
      dsimp only at hab
      subst hab
      obtain ⟨h, e⟩ := hW
      have h₁ := (isPath_curlSlabs true a [] [!a]).append h
      refine Relation.EqvGen.trans _ (piecesOf (curlSlabs true a [] [!a] ++ W)) _ ?_
        (markedEquiv_of_isWordOf (E := ⟨a, !a, (twistPt a).hom ▷ pt (!a) ≫ G⟩) rfl ⟨h₁, ?_⟩ hV)
      · refine Relation.EqvGen.symm _ _ ?_
        have hb : lineAfter (piecesOf W) [] = some [!a, a] := by
          simpa [lineOf] using lineAfter_piecesOf h
        have hw : WindowEquiv [] [!a, !(!a)] (piecesOf (curlSlabs true a [] [!a] ++ W))
            (piecesOf W) := by
          simpa [piecesOf, curlSlabs, slabPiece, Piece.shift, Piece.crossing] using
            ((windowEquiv_curlR true (!a)).shift [] [a]).inside (l₀ := []) (after := [])
              hb (lineAfter_nil _)
        exact hw.markedEquiv
      · exact (ofWord_curlSlabs_cons true a (!a) h h₁).trans
          (congrArg ((twistPt a).hom ▷ pt (!a) ≫ ·) e)
    | turn a b G =>
      refine ⟨by cases a <;> cases b <;> simp, fun hab W V hW hV => ?_⟩
      obtain rfl : a = !b := hab
      obtain ⟨h, e⟩ := hW
      have h₁ : IsPath [!b, b] (⟨[], .box (true, !b, b), []⟩ :: W) [] := ⟨rfl, h⟩
      refine Relation.EqvGen.trans _ (piecesOf (⟨[], .box (true, !b, b), []⟩ :: W)) _ ?_
        (markedEquiv_of_isWordOf (E := ⟨!b, b, (β_ (pt (!b)) (pt b)).hom ≫ G⟩) (by simp)
          ⟨h₁, ?_⟩ hV)
      · refine .rel _ _ ?_
        have hm := isMarkedWord_piecesOf h
        rw [piecesOf_cons]
        exact ⟨hm, isMarkedWord_append_crossing hm true, .closing true _⟩
      · refine Eq.trans ?_ (congrArg ((β_ (pt (!b)) (pt b)).hom ≫ ·) e)
        show _ = (β_ (pt (!b)) (pt b)).hom ≫ _
        rw [braiding_pt_pt]
        exact congrArg proj.map (homMk_congr (by simp [Word.comp, Word.gen]))
  | refl E => exact ⟨Iff.rfl, fun hE _ _ hW hV => markedEquiv_of_isWordOf hE hW hV⟩
  | symm E F _ ih =>
    exact ⟨ih.1.symm, fun hF _ _ hW hV => .symm _ _ (ih.2 (ih.1.2 hF) hV hW)⟩
  | trans E F K _ _ ih ih' =>
    refine ⟨ih.1.trans ih'.1, fun hE W V hW hV => ?_⟩
    obtain ⟨U, hU⟩ := exists_isWordOf F
    exact .trans _ _ _ (ih.2 hE hW hU) (ih'.2 (ih.1.1 hE) hU hV)

/-- Chains of steps from a linked word keep the values. -/
theorem hasCutValue_iff_of_wordSteps {W W' : List (Slab RibbonCat.sig)}
    (h : WordSteps [] [] W W') :
    ((IsPath [] W [] ↔ IsPath [] W' []) ∧ ((∃ k i, IsPoint W k i) ↔ ∃ k i, IsPoint W' k i)) ∧
      (IsPath [] W [] → IsLinked W → ∀ G k i k' i', IsPoint W k i → IsPoint W' k' i' →
        (HasCutValue W G k i ↔ HasCutValue W' G k' i')) := by
  induction h with
  | rel A B hs =>
    obtain ⟨k₀, i₀, k₁, i₁, h₀, h₁, e⟩ := exists_points_of_wordStep hs
    refine ⟨⟨iff_of_true hs.1 hs.2.1, iff_of_true ⟨k₀, i₀, h₀⟩ ⟨k₁, i₁, h₁⟩⟩,
      fun hA hl G k i k' i' hp hp' => ?_⟩
    have hl' : IsLinked B := hl.of_wordSteps (.rel _ _ hs) hA hs.2.1
    exact (hasCutValue_iff_of_isLinked hA hl G hp h₀).trans ((e G).trans
      (hasCutValue_iff_of_isLinked hs.2.1 hl' G h₁ hp'))
  | refl A =>
    exact ⟨⟨Iff.rfl, Iff.rfl⟩,
      fun hA hl G _ _ _ _ hp hp' => hasCutValue_iff_of_isLinked hA hl G hp hp'⟩
  | symm A B hAB ih =>
    refine ⟨⟨ih.1.1.symm, ih.1.2.symm⟩, fun hB hl G k i k' i' hp hp' => ?_⟩
    have hA := ih.1.1.2 hB
    exact (ih.2 hA (hl.of_wordSteps (.symm _ _ hAB) hB hA) G k' i' k i hp' hp).symm
  | trans A B C hAB _ ih ih' =>
    refine ⟨⟨ih.1.1.trans ih'.1.1, ih.1.2.trans ih'.1.2⟩,
      fun hA hl G k i k' i' hp hp' => ?_⟩
    have hB := ih.1.1.1 hA
    obtain ⟨j, n, hq⟩ := ih.1.2.1 ⟨k, i, hp⟩
    exact (ih.2 hA hl G k i j n hp hq).trans
      (ih'.2 hB (hl.of_wordSteps hAB hA hB) G j n k' i' hq hp')

/-- **Words above a first cup whose morphisms agree up to curls there have pieces joined by moves
of marked diagrams.** -/
theorem markedEquiv_of_ofWord_eq {a b : Bool} {k : ℤ} {W V : List (Slab RibbonCat.sig)}
    (hW : IsPath [a, !a] W []) (hV : IsPath [] (⟨[], .cup b, []⟩ :: V) [])
    (hp : IsPath [] (⟨[], .cup a, []⟩ :: (twistSlabs k a [] [!a] ++ W)) [])
    (hl : IsLinked (⟨[], .cup b, []⟩ :: V)) (e : ofWord _ hV = ofWord _ hp) :
    MarkedEquiv (piecesOf W) (piecesOf V) := by
  have hV' : IsPath [b, !b] V [] := hV.2
  have hW' : IsPath [a, !a] (twistSlabs k a [] [!a] ++ W) [] :=
    (isPath_twistSlabs k a [] [!a]).append hW
  have pt₀ : ∀ (c : Bool) (U : List (Slab RibbonCat.sig)), IsPath [c, !c] U [] →
      IsPoint (⟨[], .cup c, []⟩ :: U) 1 0 := fun c _ _ =>
    ⟨[c, !c], by simp, ⟨rfl, rfl⟩, by simp⟩
  have hends := ((hasCutValue_iff_of_wordSteps (wordSteps_of_ofWord_eq hV hp e)).2 hV hl
    ⟨b, !b, (ofWord V hV' : ofList [b, !b] ⟶ ofList [])⟩ 1 0 1 0 (pt₀ b V hV')
    (pt₀ a _ hW')).1 ((hasCutValue_cup_cons hV' _).2 (EndsEquiv.refl _))
  have h := ((endsEquiv_twistSlabs k a (!a) hW hW').symm.trans
    ((hasCutValue_cup_cons hW' _).1 hends))
  exact (markedEquiv_of_endsEquiv h).2 rfl ⟨hW, rfl⟩ ⟨hV', rfl⟩

end BorderedKnot
