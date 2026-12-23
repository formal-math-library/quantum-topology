/-
Equal morphisms of the presented ribbon category come from steps on words of slabs.
-/
import Canon.Lemmas.Tangle.Ribbon.Word

/-!
# Steps between words of slabs with one morphism

Two words of slabs between the same sign words with the same morphism of the presented ribbon
category are joined by steps that each replace a part of the word, between passive strands, by
the other side of a basic relation of the free autonomous category or of a relation of the ribbon
category, written out as slabs.

## Main results

* `BorderedKnot.wordSteps_of_ofWord_eq`: equal morphisms, joined words.
-/

open CategoryTheory MonoidalCategory Autonomous.WordCat TangleB TangleB.RibbonCat

namespace BorderedKnot

/-- The slabs of a positive or negative curl to the right of a strand. -/
def curlRightSlabs (p s : Bool) : List (Slab RibbonCat.sig) :=
  [⟨[s], .cup s, []⟩, ⟨[], .box (p, s, s), [!s]⟩, ⟨[s], .cap (!s), []⟩]

/-- The slabs of a curl to the left of a strand. -/
def curlLeftSlabs (p s : Bool) : List (Slab RibbonCat.sig) :=
  [⟨[], .cup (!s), [s]⟩, ⟨[!s], .box (p, s, s), []⟩, ⟨[], .cap s, [s]⟩]

/-- The relations of the presented ribbon category written out as slabs, read from the bottom. -/
inductive SlabRel : List (Slab RibbonCat.sig) → List (Slab RibbonCat.sig) → Prop
  /-- a crossing and the opposite one cancel -/
  | inv (p s t : Bool) : SlabRel [⟨[], .box (p, s, t), []⟩, ⟨[], .box (!p, t, s), []⟩] []
  /-- the braid relation -/
  | yangBaxter (s t u : Bool) :
      SlabRel
        [⟨[], .box (true, s, t), [u]⟩, ⟨[t], .box (true, s, u), []⟩, ⟨[], .box (true, t, u), [s]⟩]
        [⟨[s], .box (true, t, u), []⟩, ⟨[], .box (true, s, u), [t]⟩, ⟨[u], .box (true, s, t), []⟩]
  /-- a strand on the left of a cup passes to its right -/
  | cupRight (s t : Bool) :
      SlabRel [⟨[t], .cup s, []⟩, ⟨[], .box (true, t, s), [!s]⟩, ⟨[s], .box (true, t, !s), []⟩]
        [⟨[], .cup s, [t]⟩]
  /-- a strand on the right of a cup passes to its left -/
  | cupLeft (s t : Bool) :
      SlabRel [⟨[], .cup s, [t]⟩, ⟨[s], .box (true, !s, t), []⟩, ⟨[], .box (true, s, t), [!s]⟩]
        [⟨[t], .cup s, []⟩]
  /-- a strand on the left of a cap passes to its right -/
  | capRight (s t : Bool) :
      SlabRel [⟨[], .box (true, t, !s), [s]⟩, ⟨[!s], .box (true, t, s), []⟩, ⟨[], .cap s, [t]⟩]
        [⟨[t], .cap s, []⟩]
  /-- a strand on the right of a cap passes to its left -/
  | capLeft (s t : Bool) :
      SlabRel [⟨[!s], .box (true, s, t), []⟩, ⟨[], .box (true, !s, t), [s]⟩, ⟨[t], .cap s, []⟩]
        [⟨[], .cap s, [t]⟩]
  /-- the curls on the two sides agree -/
  | curl (p s : Bool) : SlabRel (curlLeftSlabs p s) (curlRightSlabs p s)
  /-- opposite curls cancel -/
  | curls (p s : Bool) : SlabRel (curlRightSlabs p s ++ curlRightSlabs (!p) s) []

/-- One step between words from `v` to `w`: a part, between passive strands, is replaced by the
other side of a relation. -/
def WordStep (v w : List Bool) (W W' : List (Slab RibbonCat.sig)) : Prop :=
  IsPath v W w ∧ IsPath v W' w ∧
    ∃ (p u u' q : List (Slab RibbonCat.sig)) (L R : List Bool), (Basic u u' ∨ SlabRel u u') ∧
      W = p ++ (u.map (Slab.addLeft L ∘ Slab.addRight R) ++ q) ∧
      W' = p ++ (u'.map (Slab.addLeft L ∘ Slab.addRight R) ++ q)

/-- A chain of steps. -/
def WordSteps (v w : List Bool) : List (Slab RibbonCat.sig) → List (Slab RibbonCat.sig) → Prop :=
  Relation.EqvGen (WordStep v w)

/-- A map of words that keeps paths and carries each step to a step carries chains to chains. -/
theorem WordSteps.map {v w v' w' : List Bool}
    (φ : List (Slab RibbonCat.sig) → List (Slab RibbonCat.sig))
    (hφ : ∀ W W', WordStep v w W W' → WordStep v' w' (φ W) (φ W'))
    {W W' : List (Slab RibbonCat.sig)} (h : WordSteps v w W W') :
    WordSteps v' w' (φ W) (φ W') := by
  induction h with
  | rel a b h => exact .rel _ _ (hφ a b h)
  | refl a => exact .refl _
  | symm a b _ ih => exact .symm _ _ ih
  | trans a b c _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- Steps may be read in a larger word. -/
theorem WordSteps.inside {u v w z : List Bool} {P Q : List (Slab RibbonCat.sig)}
    (hP : IsPath u P v) (hQ : IsPath w Q z) {W W' : List (Slab RibbonCat.sig)}
    (h : WordSteps v w W W') : WordSteps u z (P ++ (W ++ Q)) (P ++ (W' ++ Q)) := by
  refine h.map (fun W => P ++ (W ++ Q)) fun A B hAB => ?_
  obtain ⟨hA, hB, p, a, b, q, L, R, hab, rfl, rfl⟩ := hAB
  exact ⟨hP.append (hA.append hQ), hP.append (hB.append hQ), P ++ p, a, b, q ++ Q, L, R, hab,
    by simp, by simp⟩

/-- Steps may be read between passive strands on the left. -/
theorem WordSteps.addLeft (Z : List Bool) {v w : List Bool} {W W' : List (Slab RibbonCat.sig)}
    (h : WordSteps v w W W') :
    WordSteps (Z ++ v) (Z ++ w) (W.map (Slab.addLeft Z)) (W'.map (Slab.addLeft Z)) := by
  refine h.map (List.map (Slab.addLeft Z)) fun A B hAB => ?_
  obtain ⟨hA, hB, p, a, b, q, L, R, hab, rfl, rfl⟩ := hAB
  refine ⟨hA.addLeft Z, hB.addLeft Z, p.map (Slab.addLeft Z), a, b, q.map (Slab.addLeft Z),
    Z ++ L, R, hab, ?_, ?_⟩ <;>
  simp [List.map_map, Function.comp_def, Slab.addLeft, Slab.addRight]

/-- Steps may be read between passive strands on the right. -/
theorem WordSteps.addRight (Z : List Bool) {v w : List Bool} {W W' : List (Slab RibbonCat.sig)}
    (h : WordSteps v w W W') :
    WordSteps (v ++ Z) (w ++ Z) (W.map (Slab.addRight Z)) (W'.map (Slab.addRight Z)) := by
  refine h.map (List.map (Slab.addRight Z)) fun A B hAB => ?_
  obtain ⟨hA, hB, p, a, b, q, L, R, hab, rfl, rfl⟩ := hAB
  refine ⟨hA.addRight Z, hB.addRight Z, p.map (Slab.addRight Z), a, b, q.map (Slab.addRight Z),
    L, R ++ Z, hab, ?_, ?_⟩ <;>
  simp [List.map_map, Function.comp_def, Slab.addLeft, Slab.addRight]

/-- Words with one morphism of the free autonomous category are joined. -/
theorem wordSteps_of_homMk_eq {X Y : Obj RibbonCat.sig} {A B : Word X Y}
    (h : homMk A = homMk B) : WordSteps X.as Y.as A.slabs B.slabs := by
  have h' : Relation.EqvGen (Word.Rel (X := X) (Y := Y)) A B := Quot.eqvGen_exact h
  clear h
  induction h' with
  | rel a b hab =>
    refine .rel _ _ ⟨a.isPath, b.isPath, ?_⟩
    obtain ⟨p, q, hpq⟩ : ∃ p q, ∃ u u', Basic u u' ∧ a.slabs = p ++ (u ++ q) ∧
        b.slabs = p ++ (u' ++ q) := by
      unfold Word.Rel at hab
      generalize a.slabs = A, b.slabs = B at hab
      cases hab with
      | mk p q hu => exact ⟨p, q, _, _, hu, rfl, rfl⟩
    obtain ⟨u, u', hu, ha, hb⟩ := hpq
    exact ⟨p, u, u', q, [], [], .inl hu,
      by simpa [Function.comp_def, Slab.addLeft, Slab.addRight] using ha,
      by simpa [Function.comp_def, Slab.addLeft, Slab.addRight] using hb⟩
  | refl a => exact .refl _
  | symm a b _ ih => exact .symm _ _ ih
  | trans a b c _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- The two sides of a relation of the ribbon category have representatives joined by a step. -/
theorem exists_slabs_of_rel {X Y : Diag} {f g : X ⟶ Y} (h : RibbonCat.Rel f g) :
    ∃ A B : Word X Y, f = homMk A ∧ g = homMk B ∧ WordSteps X.as Y.as A.slabs B.slabs := by
  have step : ∀ (A B : Word X Y) {u u' : List (Slab RibbonCat.sig)}, SlabRel u u' →
      A.slabs = u → B.slabs = u' → WordSteps X.as Y.as A.slabs B.slabs :=
    fun A B u u' hu ha hb => .rel _ _ ⟨A.isPath, B.isPath, [], u, u', [], [], [], .inr hu,
      by simp [ha, Function.comp_def, Slab.addLeft, Slab.addRight],
      by simp [hb, Function.comp_def, Slab.addLeft, Slab.addRight]⟩
  cases h with
  | inv p s t => exact ⟨_, _, rfl, rfl, step _ _ (.inv p s t) rfl rfl⟩
  | yangBaxter s t u => exact ⟨_, _, rfl, rfl, step _ _ (.yangBaxter s t u) rfl rfl⟩
  | cupRight s t => exact ⟨_, _, rfl, rfl, step _ _ (.cupRight s t) rfl rfl⟩
  | cupLeft s t => exact ⟨_, _, rfl, rfl, step _ _ (.cupLeft s t) rfl rfl⟩
  | capRight s t => exact ⟨_, _, rfl, rfl, step _ _ (.capRight s t) rfl rfl⟩
  | capLeft s t => exact ⟨_, _, rfl, rfl, step _ _ (.capLeft s t) rfl rfl⟩
  | curlL_pos s => exact ⟨_, _, rfl, rfl, step _ _ (.curl true s) rfl rfl⟩
  | curlL_neg s => exact ⟨_, _, rfl, rfl, step _ _ (.curl false s) rfl rfl⟩
  | curlR_pos_neg s => exact ⟨_, _, rfl, rfl, step _ _ (.curls true s) rfl rfl⟩
  | curlR_neg_pos s => exact ⟨_, _, rfl, rfl, step _ _ (.curls false s) rfl rfl⟩

/-- Morphisms related by the relations have joined representatives. -/
theorem exists_slabs_of_closure {X Y : Diag} {f g : X ⟶ Y}
    (h : MonoidalQuotient.Closure RibbonCat.Rel f g) :
    ∃ A B : Word X Y, f = homMk A ∧ g = homMk B ∧ WordSteps X.as Y.as A.slabs B.slabs := by
  induction h with
  | of h => exact exists_slabs_of_rel h
  | whiskerLeft Z _ ih =>
    obtain ⟨A, B, rfl, rfl, hAB⟩ := ih
    exact ⟨A.whiskerLeft Z, B.whiskerLeft Z, rfl, rfl, hAB.addLeft Z.as⟩
  | whiskerRight Z _ ih =>
    obtain ⟨A, B, rfl, rfl, hAB⟩ := ih
    exact ⟨A.whiskerRight Z, B.whiskerRight Z, rfl, rfl, hAB.addRight Z.as⟩
  | comp_left f _ ih =>
    obtain ⟨A, B, rfl, rfl, hAB⟩ := ih
    induction f using Autonomous.WordCat.hom_induction with | _ F =>
    refine ⟨F.comp A, F.comp B, rfl, rfl, ?_⟩
    simpa [Word.comp] using hAB.inside (Q := []) F.isPath (show IsPath _ [] _ from rfl)
  | comp_right g _ ih =>
    obtain ⟨A, B, rfl, rfl, hAB⟩ := ih
    induction g using Autonomous.WordCat.hom_induction with | _ G =>
    refine ⟨A.comp G, B.comp G, rfl, rfl, ?_⟩
    simpa [Word.comp] using hAB.inside (P := []) (show IsPath _ [] _ from rfl) G.isPath

/-- **Words with one morphism of the presented ribbon category are joined by steps.** -/
theorem wordSteps_of_ofWord_eq {v w : List Bool} {W W' : List (Slab RibbonCat.sig)}
    (hW : IsPath v W w) (hW' : IsPath v W' w) (h : ofWord W hW = ofWord W' hW') :
    WordSteps v w W W' := by
  suffices key : ∀ {X Y : Diag} (f g : X ⟶ Y),
      Relation.EqvGen (fun a b : X ⟶ Y => MonoidalQuotient.Closure RibbonCat.Rel a b) f g →
      ∀ A B : Word X Y, f = homMk A → g = homMk B → WordSteps X.as Y.as A.slabs B.slabs from
    key _ _ (Quot.eqvGen_exact h) ⟨W, hW⟩ ⟨W', hW'⟩ rfl rfl
  intro X Y f g hfg
  induction hfg with
  | rel f g hfg =>
    intro A B hA hB
    obtain ⟨A', B', hA', hB', h'⟩ := exists_slabs_of_closure hfg
    exact .trans _ _ _ (wordSteps_of_homMk_eq (hA.symm.trans hA'))
      (.trans _ _ _ h' (wordSteps_of_homMk_eq (hB'.symm.trans hB)))
  | refl f =>
    intro A B hA hB
    exact wordSteps_of_homMk_eq (hA.symm.trans hB)
  | symm f g _ ih => exact fun A B hA hB => .symm _ _ (ih B A hB hA)
  | trans f g k _ _ ih ih' =>
    intro A B hA hB
    induction g using Autonomous.WordCat.hom_induction with | _ G =>
    exact .trans _ _ _ (ih A G hA rfl) (ih' G B rfl hB)

end BorderedKnot
