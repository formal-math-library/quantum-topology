import Canon.DefectTQFT.Gray.Diagram

/-!
# Laws of sequences of steps

Whiskering sequences of steps by words is strictly functorial, associative and unital, so the
Gray product of sequences is strictly associative and unital and is the composite of its two
whiskerings. Sequences over words which are equal only after reassociation are compared with
`HEq`.

## Main results

* `DefectTQFT.StepSequence.box_assoc`, `id_box`, `box_id`: the Gray product is associative and
  unital.
* `DefectTQFT.StepSequence.box_eq`, `box_comp_nil`, `box_nil_comp`: it is compatible with
  horizontal composition.
-/

universe u

namespace DefectTQFT

variable {D : DefectData₃.{u}} {a b c d : D.D3}
  {G : ∀ {c d : D.D3}, SurfaceWord D c d → SurfaceWord D c d → Type u}

namespace Step

/-- Steps with the same blocks and generator in equal stacks are equal. -/
theorem heq_of_eq_parts {f g f' g' : SurfaceWord D a b} (hf : f = f') (hg : g = g')
    {start finish : D.D3} {left left' : SurfaceWord D a start}
    {src tgt : SurfaceWord D start finish} {right right' : SurfaceWord D finish b}
    (hl : left = left') (hr : right = right') (gen : G src tgt)
    (hs : f = left.comp (src.comp right)) (ht : g = left.comp (tgt.comp right))
    (hs' : f' = left'.comp (src.comp right')) (ht' : g' = left'.comp (tgt.comp right')) :
    HEq (⟨start, finish, left, src, tgt, right, gen, hs, ht⟩ : Step G f g)
      (⟨start, finish, left', src, tgt, right', gen, hs', ht'⟩ : Step G f' g') := by
  subst hf hg hl hr
  rfl

/-- Two whiskerings on the right are one, by the composite word. -/
theorem whiskerRight_whiskerRight {f g : SurfaceWord D a b} (s : Step G f g)
    (e : SurfaceWord D b c) (e' : SurfaceWord D c d) :
    HEq ((s.whiskerRight e).whiskerRight e') (s.whiskerRight (e.comp e')) :=
  heq_of_eq_parts (f.comp_assoc e e') (g.comp_assoc e e') rfl (s.right.comp_assoc e e') _ _ _ _ _

/-- Two whiskerings on the left are one, by the composite word. -/
theorem whiskerLeft_whiskerLeft {f g : SurfaceWord D c d} (e : SurfaceWord D a b)
    (e' : SurfaceWord D b c) (s : Step G f g) :
    HEq (s.whiskerLeft (e.comp e')) ((s.whiskerLeft e').whiskerLeft e) :=
  heq_of_eq_parts (e.comp_assoc e' f) (e.comp_assoc e' g) (e.comp_assoc e' s.left) rfl _ _ _ _ _

/-- Whiskerings on the two sides commute. -/
theorem whiskerLeft_whiskerRight {f g : SurfaceWord D b c} (e : SurfaceWord D a b)
    (s : Step G f g) (e' : SurfaceWord D c d) :
    HEq ((s.whiskerLeft e).whiskerRight e') ((s.whiskerRight e').whiskerLeft e) :=
  heq_of_eq_parts (e.comp_assoc f e') (e.comp_assoc g e') rfl rfl _ _ _ _ _

/-- Whiskering on the left by the empty word changes nothing. -/
theorem id_whiskerLeft {f g : SurfaceWord D a b} (s : Step G f g) :
    HEq (s.whiskerLeft (SurfaceWord.id a)) s :=
  heq_of_eq_parts rfl rfl rfl rfl _ _ _ _ _

/-- Whiskering on the right by the empty word changes nothing. -/
theorem whiskerRight_id {f g : SurfaceWord D a b} (s : Step G f g) :
    HEq (s.whiskerRight (SurfaceWord.id b)) s :=
  heq_of_eq_parts f.comp_id g.comp_id rfl s.right.comp_id _ _ _ _ _

end Step

namespace StepSequence

/-- Sequences extended by equal steps from equal sequences are equal. -/
theorem cons_heq {f f' g g' h h' : SurfaceWord D a b} (hf : f = f') (hg : g = g') (hh : h = h')
    {p : StepSequence G f g} {p' : StepSequence G f' g'} (hp : HEq p p') {s : Step G g h}
    {s' : Step G g' h'} (hs : HEq s s') : HEq (cons p s) (cons p' s') := by
  subst hf hg hh
  cases hp; cases hs
  rfl

/-- Composites of equal sequences are equal. -/
theorem comp_heq {f f' g g' h h' : SurfaceWord D a b} (hf : f = f') (hg : g = g') (hh : h = h')
    {X : StepSequence G f g} {X' : StepSequence G f' g'} (hX : HEq X X') {Y : StepSequence G g h}
    {Y' : StepSequence G g' h'} (hY : HEq Y Y') : HEq (X.comp Y) (X'.comp Y') := by
  subst hf hg hh
  cases hX; cases hY
  rfl

/-- The empty sequences on equal words are equal. -/
theorem nil_heq {f f' : SurfaceWord D a b} (hf : f = f') :
    HEq (nil (G := G) (f := f)) (nil (G := G) (f := f')) := by
  subst hf; rfl

/-- Two whiskerings on the right are one, by the composite word. -/
theorem whiskerRight_whiskerRight {f g : SurfaceWord D a b} (X : StepSequence G f g)
    (e : SurfaceWord D b c) (e' : SurfaceWord D c d) :
    HEq (whiskerRight (whiskerRight X e) e') (whiskerRight X (e.comp e')) := by
  induction X with
  | nil => exact nil_heq (SurfaceWord.comp_assoc ..)
  | cons p s ih =>
    exact cons_heq (SurfaceWord.comp_assoc ..) (SurfaceWord.comp_assoc ..)
      (SurfaceWord.comp_assoc ..) ih (s.whiskerRight_whiskerRight e e')

/-- Two whiskerings on the left are one, by the composite word. -/
theorem whiskerLeft_whiskerLeft (e : SurfaceWord D a b) (e' : SurfaceWord D b c)
    {f g : SurfaceWord D c d} (X : StepSequence G f g) :
    HEq (whiskerLeft (e.comp e') X) (whiskerLeft e (whiskerLeft e' X)) := by
  induction X with
  | nil => exact nil_heq (SurfaceWord.comp_assoc ..)
  | cons p s ih =>
    exact cons_heq (SurfaceWord.comp_assoc ..) (SurfaceWord.comp_assoc ..)
      (SurfaceWord.comp_assoc ..) ih (s.whiskerLeft_whiskerLeft e e')

/-- Whiskerings on the two sides commute. -/
theorem whiskerLeft_whiskerRight (e : SurfaceWord D a b) {f g : SurfaceWord D b c}
    (X : StepSequence G f g) (e' : SurfaceWord D c d) :
    HEq (whiskerRight (whiskerLeft e X) e') (whiskerLeft e (whiskerRight X e')) := by
  induction X with
  | nil => exact nil_heq (SurfaceWord.comp_assoc ..)
  | cons p s ih =>
    exact cons_heq (SurfaceWord.comp_assoc ..) (SurfaceWord.comp_assoc ..)
      (SurfaceWord.comp_assoc ..) ih (s.whiskerLeft_whiskerRight e e')

/-- Whiskering on the left by the empty word changes nothing. -/
theorem id_whiskerLeft {f g : SurfaceWord D a b} (X : StepSequence G f g) :
    HEq (whiskerLeft (SurfaceWord.id a) X) X := by
  induction X with
  | nil => exact nil_heq f.id_comp
  | cons p s ih => exact cons_heq rfl rfl rfl ih s.id_whiskerLeft

/-- Whiskering on the right by the empty word changes nothing. -/
theorem whiskerRight_id {f g : SurfaceWord D a b} (X : StepSequence G f g) :
    HEq (whiskerRight X (SurfaceWord.id b)) X := by
  induction X with
  | nil => exact nil_heq f.comp_id
  | cons p s ih =>
    exact cons_heq (SurfaceWord.comp_id _) (SurfaceWord.comp_id _) (SurfaceWord.comp_id _) ih
      s.whiskerRight_id

/-- Whiskering on the right respects composition. -/
theorem whiskerRight_comp {f g h : SurfaceWord D a b} (X : StepSequence G f g)
    (Y : StepSequence G g h) (e : SurfaceWord D b c) :
    whiskerRight (X.comp Y) e = (whiskerRight X e).comp (whiskerRight Y e) := by
  induction Y with
  | nil => rfl
  | cons p s ih => simp only [comp, whiskerRight, ih]

/-- Whiskering on the left respects composition. -/
theorem whiskerLeft_comp (e : SurfaceWord D a b) {f g h : SurfaceWord D b c}
    (X : StepSequence G f g) (Y : StepSequence G g h) :
    whiskerLeft e (X.comp Y) = (whiskerLeft e X).comp (whiskerLeft e Y) := by
  induction Y with
  | nil => rfl
  | cons p s ih => simp only [comp, whiskerLeft, ih]

variable {f f' f'' : SurfaceWord D a b} {g g' g'' : SurfaceWord D b c}
  {h h' : SurfaceWord D c d}

/-- The Gray product with an empty sequence behind is a whiskering. -/
theorem box_nil (X : StepSequence G f f') (g : SurfaceWord D b c) :
    X.box (nil (f := g)) = whiskerRight X g := rfl

/-- The Gray product with an empty sequence in front is a whiskering. -/
theorem nil_box (f : SurfaceWord D a b) (Y : StepSequence G g g') :
    (nil (G := G) (f := f)).box Y = whiskerLeft f Y := nil_comp _

/-- The Gray product is the composite of its two whiskerings. -/
theorem box_eq (X : StepSequence G f f') (Y : StepSequence G g g') :
    X.box Y = (X.box (nil (f := g))).comp ((nil (f := f')).box Y) := by
  rw [box_nil, nil_box]; rfl

/-- The Gray product with an empty sequence respects composition on the left. -/
theorem box_comp_nil (X : StepSequence G f f') (X' : StepSequence G f' f'')
    (g : SurfaceWord D b c) :
    (X.comp X').box (nil (f := g)) = (X.box (nil (f := g))).comp (X'.box (nil (f := g))) :=
  whiskerRight_comp X X' g

/-- The Gray product with an empty sequence respects composition on the right. -/
theorem box_nil_comp (f : SurfaceWord D a b) (Y : StepSequence G g g')
    (Y' : StepSequence G g' g'') :
    (nil (G := G) (f := f)).box (Y.comp Y') =
      ((nil (f := f)).box Y).comp ((nil (f := f)).box Y') := by
  rw [nil_box, nil_box, nil_box, whiskerLeft_comp]

/-- The Gray product of empty sequences is empty. -/
theorem nil_box_nil (f : SurfaceWord D a b) (g : SurfaceWord D b c) :
    (nil (G := G) (f := f)).box (nil (f := g)) = nil := rfl

/-- The Gray product is associative. -/
theorem box_assoc (X : StepSequence G f f') (Y : StepSequence G g g')
    (Z : StepSequence G h h') : HEq ((X.box Y).box Z) (X.box (Y.box Z)) := by
  rw [box, box, box, box, whiskerRight_comp, whiskerLeft_comp, comp_assoc]
  exact comp_heq (SurfaceWord.comp_assoc ..) (SurfaceWord.comp_assoc ..)
    (SurfaceWord.comp_assoc ..) (whiskerRight_whiskerRight X g h)
    (comp_heq (SurfaceWord.comp_assoc ..) (SurfaceWord.comp_assoc ..)
      (SurfaceWord.comp_assoc ..) (whiskerLeft_whiskerRight f' Y h)
      (whiskerLeft_whiskerLeft f' g' Z))

/-- The empty word in front is a unit for the Gray product. -/
theorem id_box (X : StepSequence G f f') :
    HEq ((nil (G := G) (f := SurfaceWord.id a)).box X) X := by
  rw [nil_box]
  exact id_whiskerLeft X

/-- The empty word behind is a unit for the Gray product. -/
theorem box_id (X : StepSequence G f f') :
    HEq (X.box (nil (G := G) (f := SurfaceWord.id b))) X :=
  whiskerRight_id X

end StepSequence

end DefectTQFT
