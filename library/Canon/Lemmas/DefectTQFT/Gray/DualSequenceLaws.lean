import Canon.DefectTQFT.Gray.DualDiagram
import Canon.Lemmas.DefectTQFT.Gray.SequenceLaws

/-!
# Laws of sequences with folds

The half turn commutes with whiskering and with the Gray product by an empty sequence. The fold
of a composite is the fold of the second word with the fold
of the first inside it, and Zorro's Z is a composite of folds and
empty sequences.

## Main results

* `DefectTQFT.FoldedSequence.dagger_box_nil`, `dagger_nil_box`: the half turn and whiskering.
* `DefectTQFT.FoldedSequence.coev_comp`: folds of composites.
* `DefectTQFT.FoldedSequence.zorro_eq`: the Z.
-/

universe u

namespace DefectTQFT

variable {D : DefectData₃.{u}} {a b c : D.D3}

namespace StepSequence

variable {G : ∀ {c d : D.D3}, SurfaceWord D c d → SurfaceWord D c d → Type u}
  {f g h f' g' h' : SurfaceWord D a b}

theorem copy_heq (X : StepSequence G f g) (hf : f = f') (hg : g = g') : HEq (X.copy hf hg) X := by
  subst hf hg; rfl

/-- An empty sequence between equal words in front only renames the source. -/
theorem nil_copy_comp (e : f = g) (X : StepSequence G g h) :
    ((nil (G := G) (f := f)).copy rfl e).comp X = X.copy e.symm rfl := by
  subst e; exact nil_comp X

/-- A sequence inside the whiskering of `C` extends along one inside the whiskering of `T`. -/
theorem comp_inside {a b c d : D.D3} {p q r : SurfaceWord D a d} {u : SurfaceWord D a d}
    {e : SurfaceWord D a b} {g : SurfaceWord D c d} {k l m : SurfaceWord D b c}
    {A : StepSequence G p q} {S : StepSequence G q r} {B : StepSequence G u (e.comp (k.comp g))}
    {C : StepSequence G k l} {T : StepSequence G l m} (hp : p = u)
    (hq : q = e.comp (l.comp g)) (hr : r = e.comp (m.comp g))
    (hA : HEq A (B.comp (whiskerLeft e (whiskerRight C g))))
    (hS : HEq S (whiskerLeft e (whiskerRight T g))) :
    HEq (A.comp S) (B.comp (whiskerLeft e (whiskerRight (C.comp T) g))) := by
  rw [whiskerRight_comp, whiskerLeft_comp, ← comp_assoc]
  exact comp_heq hp hq hr hA hS

theorem whiskerLeft_whiskerRight_heq {a b c d : D.D3} {k m k' m' : SurfaceWord D b c}
    (hk : k = k') (hm : m = m') {T : StepSequence G k m} {T' : StepSequence G k' m'}
    (hT : HEq T T') (e : SurfaceWord D a b) (g : SurfaceWord D c d) :
    HEq (whiskerLeft e (whiskerRight T g)) (whiskerLeft e (whiskerRight T' g)) := by
  subst hk hm; cases hT; rfl

end StepSequence

namespace Step

variable {f g : SurfaceWord D a b}

theorem dagger_whiskerLeft {c : D.D3} (e : SurfaceWord D c a) (s : Step FoldedLabel f g) :
    (s.whiskerLeft e).dagger = s.dagger.whiskerLeft e := rfl

theorem dagger_whiskerRight (s : Step FoldedLabel f g) (e : SurfaceWord D b c) :
    (s.whiskerRight e).dagger = s.dagger.whiskerRight e := rfl

end Step

namespace FoldedSequence

open StepSequence

theorem dagger_whiskerLeft {f : SurfaceWord D b c} (e : SurfaceWord D a b) :
    ∀ {g : SurfaceWord D b c} (X : FoldedSequence f g),
      dagger (whiskerLeft e X) = whiskerLeft e (dagger X)
  | _, .nil => rfl
  | _, .cons X s => by
      simp only [dagger, whiskerLeft, whiskerLeft_comp, dagger_whiskerLeft e X,
        Step.dagger_whiskerLeft, single]

theorem dagger_whiskerRight {f : SurfaceWord D a b} :
    ∀ {g : SurfaceWord D a b} (X : FoldedSequence f g) (e : SurfaceWord D b c),
      dagger (whiskerRight X e) = whiskerRight (dagger X) e
  | _, .nil, _ => rfl
  | _, .cons X s, e => by
      simp only [dagger, whiskerRight, whiskerRight_comp, dagger_whiskerRight X e,
        Step.dagger_whiskerRight, single]

theorem dagger_box_nil {f f' : SurfaceWord D a b} (X : FoldedSequence f f')
    (g : SurfaceWord D b c) : dagger (X.box (nil (f := g))) = (dagger X).box (nil (f := g)) :=
  dagger_whiskerRight X g

theorem dagger_nil_box (f : SurfaceWord D a b) {g g' : SurfaceWord D b c}
    (Y : FoldedSequence g g') :
    dagger ((nil (f := f) : FoldedSequence f f).box Y) =
      (nil (f := f) : FoldedSequence f f).box (dagger Y) := by
  rw [nil_box, nil_box, dagger_whiskerLeft]

theorem coevList_append : ∀ {a b : D.D3} (l : List (D.D2 × ℤˣ)) (hl : IsChainFrom D a l b)
    {c : D.D3} (g : SurfaceWord D b c) (h : IsChainFrom D a (l ++ g.letters) c),
    HEq (coevList (l ++ g.letters) h)
      (StepSequence.comp (coev g)
        (StepSequence.whiskerLeft g.reverse
          (StepSequence.whiskerRight (coevList l hl) g)))
  | _, _, [], hl, _, g, h => by
      cases hl
      exact heq_of_eq (StepSequence.comp_nil (coev g)).symm
  | _, _, x :: l, hl, _, g, h => by
      obtain ⟨h₁, h₂⟩ := hl
      subst h₁
      refine comp_inside (G := FoldedLabel) (e := g.reverse) (g := g) (C := coevList l h₂) rfl ?_ ?_
        (coevList_append l h₂ g h.2) ?_
      rotate_left 2
      refine (copy_heq _ _ _).trans (HEq.trans ?_
        (HEq.symm (whiskerLeft_whiskerRight_heq rfl ?_ (copy_heq _ _ _) _ _)))
      rotate_right 2
      · exact SurfaceWord.ext' (by simp [SurfaceWord.comp, SurfaceWord.reverse])
      · exact SurfaceWord.ext' (by simp [SurfaceWord.comp, SurfaceWord.reverse])
      · exact cons_heq
          (SurfaceWord.ext' (by simp [SurfaceWord.comp, SurfaceWord.reverse]))
          (SurfaceWord.ext' (by simp [SurfaceWord.comp, SurfaceWord.reverse]))
          (SurfaceWord.ext' (by simp [SurfaceWord.comp, SurfaceWord.reverse, SurfaceWord.single]))
          (nil_heq (SurfaceWord.ext' (by simp [SurfaceWord.comp, SurfaceWord.reverse])))
          (Step.heq_of_eq_parts
            (SurfaceWord.ext' (by simp [SurfaceWord.comp, SurfaceWord.reverse]))
            (SurfaceWord.ext' (by simp [SurfaceWord.comp, SurfaceWord.reverse, SurfaceWord.single]))
            (SurfaceWord.ext' (by
              simp [SurfaceWord.comp, birth, Step.whiskerRight, SurfaceWord.reverse]))
            (SurfaceWord.ext' (by simp [SurfaceWord.comp, birth, Step.whiskerRight])) _ _ _ _ _)
      · rfl

/-- The fold of a composite: the fold of the second word, and the fold of the first inside it. -/
theorem coev_comp (f : SurfaceWord D a b) (g : SurfaceWord D b c)
    (e : g.reverse.comp g = g.reverse.comp ((SurfaceWord.id b).comp g)) :
    HEq (coev (f.comp g))
      (StepSequence.comp (coev g) (StepSequence.comp
        ((nil (f := g.reverse.comp g) : FoldedSequence _ _).copy rfl e)
        ((nil (f := g.reverse) : FoldedSequence _ _).box
          (StepSequence.box (coev f) (nil (f := g)))))) := by
  refine (coevList_append f.letters f.isChain g _).trans (heq_of_eq ?_)
  rw [nil_box, box_nil]
  exact congrArg _ (StepSequence.nil_comp _).symm

/-- Zorro's Z is the fold beside the word, then the opposite fold. -/
theorem zorro_eq (f : SurfaceWord D a b)
    (e : f.comp (f.reverse.comp f) = (f.comp f.reverse).comp f)
    (e' : f.comp f.reverse = f.reverse.reverse.comp f.reverse) :
    zorro f = StepSequence.comp ((nil (f := f) : FoldedSequence f f).box (coev f))
      (StepSequence.comp ((nil (f := f.comp (f.reverse.comp f)) : FoldedSequence _ _).copy rfl e)
        (StepSequence.box (StepSequence.comp
          ((nil (f := f.comp f.reverse) : FoldedSequence _ _).copy rfl e')
            (dagger (coev f.reverse)))
          (nil (f := f)))) := by
  rw [zorro, nil_box, box_nil, nil_copy_comp, nil_copy_comp]
  rfl

/-- An identification of the ends of a sequence is a rewriting of its words. -/
theorem cast_eq_copy {f g f' g' : SurfaceWord D a b} (X : FoldedSequence f g) (hf : f = f')
    (hg : g = g') : cast (congrArg₂ (StepSequence FoldedLabel) hf hg) X = X.copy hf hg := by
  subst hf hg; rfl

/-- Zorro's Z is the fold beside the word with the far word rewritten, then the opposite fold. -/
theorem zorro_eq_cast (f : SurfaceWord D a b) :
    ∃ (h₁ : f.reverse.reverse = f)
      (h₂ : f.comp (f.reverse.comp f) = (f.comp f.reverse).comp f),
      zorro f = StepSequence.comp
        (cast (congrArg (StepSequence FoldedLabel _) h₂)
          ((nil (f := f) : FoldedSequence f f).box (coev f)))
        (StepSequence.box (cast
          (congrArg (fun g => StepSequence FoldedLabel (g.comp f.reverse) (SurfaceWord.id a)) h₁)
          (dagger (coev f.reverse))) (nil (f := f))) := by
  refine ⟨f.reverse_reverse, (f.comp_assoc f.reverse f).symm, ?_⟩
  have h : ∀ {p q q' r : SurfaceWord D a b} (X : FoldedSequence p q) (Y : FoldedSequence q' r)
      (e : q = q'), StepSequence.comp X (Y.copy e.symm rfl) =
        StepSequence.comp (cast (congrArg (StepSequence FoldedLabel p) e) X) Y := by
    intros p q q' r X Y e; subst e; rfl
  rw [zorro, nil_box, box_nil]
  refine (h _ _ (f.comp_assoc f.reverse f).symm).trans ?_
  congr 2
  exact (cast_eq_copy _ _ rfl).symm

/-- The straight 2-morphism is the empty sequence with its words rewritten. -/
theorem straight_eq_cast (f : SurfaceWord D a b) :
    ∃ (h₁ : f = f.comp (SurfaceWord.id b)) (h₂ : f = (SurfaceWord.id a).comp f),
      straight f = cast (congrArg₂ (StepSequence FoldedLabel) h₁ h₂)
        (nil (f := f) : FoldedSequence f f) := by
  refine ⟨f.comp_id.symm, (SurfaceWord.id_comp f).symm, ?_⟩
  have h : ∀ {g k : SurfaceWord D a b} (h₁ : f = g) (h₂ : f = k) (e : g = k),
      (nil (f := g) : FoldedSequence g g).copy rfl e =
        cast (congrArg₂ (StepSequence FoldedLabel) h₁ h₂) (nil (f := f) : FoldedSequence f f) := by
    intros g k h₁ h₂ e; subst h₁ h₂; rfl
  exact h f.comp_id.symm (SurfaceWord.id_comp f).symm f.comp_id

end FoldedSequence

end DefectTQFT
