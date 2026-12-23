/-
Sequences of steps form the free pre-2-category on their generators.
-/
import Canon.DefectTQFT.Gray.Diagram

/-!
# The universal property of the sequences of steps

In a pre-2-category the 2-morphisms can be composed along 1-morphisms and 1-morphisms can be put on
either side of them, but the interchange law is not asked for. The sequences of steps of a family
`G` are the free pre-2-category over the words of surfaces on the generators in `G`.

## Main results

* `Checks.FreePreTwoCategory.sequences`: the sequences of steps are a pre-2-category.
* `Checks.FreePreTwoCategory.existsUnique_extension`: a choice of 2-morphisms for the generators
  extends in exactly one way to the sequences of steps.
* `Checks.FreePreTwoCategory.interchange_ne`: a line that meets a surface and a line beside it never
  pass each other.
-/

universe u v

open DefectTQFT

namespace Checks.FreePreTwoCategory

/-- A pre-2-category over the words of surfaces: the bulk labels are its objects, the words its
1-morphisms. Its 2-morphisms are composed associatively and with units, and words can be put before
and after them, compatibly with composition and with the concatenation of words. -/
structure PreTwoCategory (D : DefectData₃.{u}) where
  /-- The 2-morphisms between two words. -/
  Hom {a b : D.D3} : SurfaceWord D a b → SurfaceWord D a b → Type v
  /-- The identity of a word. -/
  id {a b : D.D3} (f : SurfaceWord D a b) : Hom f f
  /-- The composition along a word. -/
  comp {a b : D.D3} {f g h : SurfaceWord D a b} : Hom f g → Hom g h → Hom f h
  /-- A word put before a 2-morphism. -/
  left {a b c : D.D3} (e : SurfaceWord D a b) {f g : SurfaceWord D b c} :
    Hom f g → Hom (e.comp f) (e.comp g)
  /-- A word put after a 2-morphism. -/
  right {a b c : D.D3} {f g : SurfaceWord D a b} :
    Hom f g → ∀ e : SurfaceWord D b c, Hom (f.comp e) (g.comp e)
  id_comp {a b : D.D3} {f g : SurfaceWord D a b} (x : Hom f g) : comp (id f) x = x
  comp_id {a b : D.D3} {f g : SurfaceWord D a b} (x : Hom f g) : comp x (id g) = x
  assoc {a b : D.D3} {f g h i : SurfaceWord D a b} (x : Hom f g) (y : Hom g h) (z : Hom h i) :
    comp (comp x y) z = comp x (comp y z)
  left_id {a b c : D.D3} (e : SurfaceWord D a b) (f : SurfaceWord D b c) :
    left e (id f) = id (e.comp f)
  left_comp {a b c : D.D3} (e : SurfaceWord D a b) {f g h : SurfaceWord D b c} (x : Hom f g)
    (y : Hom g h) : left e (comp x y) = comp (left e x) (left e y)
  right_id {a b c : D.D3} (f : SurfaceWord D a b) (e : SurfaceWord D b c) :
    right (id f) e = id (f.comp e)
  right_comp {a b c : D.D3} {f g h : SurfaceWord D a b} (x : Hom f g) (y : Hom g h)
    (e : SurfaceWord D b c) : right (comp x y) e = comp (right x e) (right y e)
  left_empty {a b : D.D3} {f g : SurfaceWord D a b} (x : Hom f g) : left (.id a) x = x
  right_empty {a b : D.D3} {f g : SurfaceWord D a b} (x : Hom f g) : HEq (right x (.id b)) x
  left_left {a b c d : D.D3} (e : SurfaceWord D a b) (e' : SurfaceWord D b c)
    {f g : SurfaceWord D c d} (x : Hom f g) : HEq (left (e.comp e') x) (left e (left e' x))
  right_right {a b c d : D.D3} {f g : SurfaceWord D a b} (x : Hom f g) (e : SurfaceWord D b c)
    (e' : SurfaceWord D c d) : HEq (right x (e.comp e')) (right (right x e) e')
  left_right {a b c d : D.D3} (e : SurfaceWord D a b) {f g : SurfaceWord D b c} (x : Hom f g)
    (e' : SurfaceWord D c d) : HEq (left e (right x e')) (right (left e x) e')

variable {D : DefectData₃.{u}} {a b c d : D.D3}
  {G : ∀ {c d : D.D3}, SurfaceWord D c d → SurfaceWord D c d → Type u}

/-- Two steps with the same generator and the same surfaces beside it are the same. -/
theorem step_heq {f f' g g' : SurfaceWord D a b} {l l' : SurfaceWord D a c}
    {A A' : SurfaceWord D c d} {r r' : SurfaceWord D d b} (x : G A A') (hf : f = f') (hg : g = g')
    (hl : l = l') (hr : r = r') (h₁ h₂ h₁' h₂') :
    HEq (⟨c, d, l, A, A', r, x, h₁, h₂⟩ : Step G f g) (⟨c, d, l', A, A', r', x, h₁', h₂'⟩ :
      Step G f' g') := by
  subst hf hg hl hr
  rfl

/-- Sequences with the same steps are the same. -/
theorem cons_heq {f f' g g' h h' : SurfaceWord D a b} {p : StepSequence G f g}
    {p' : StepSequence G f' g'} {s : Step G g h} {s' : Step G g' h'} (hf : f = f') (hg : g = g')
    (hh : h = h') (hp : HEq p p') (hs : HEq s s') :
    HEq (StepSequence.cons p s) (StepSequence.cons p' s') := by
  subst hf hg hh
  rw [eq_of_heq hp, eq_of_heq hs]

/-- The empty sequences of equal words are the same. -/
theorem nil_heq {f f' : SurfaceWord D a b} (hf : f = f') :
    HEq (StepSequence.nil : StepSequence G f f) (StepSequence.nil : StepSequence G f' f') := by
  subst hf
  rfl

variable (G) in
/-- The sequences of steps are a pre-2-category over the words of surfaces. -/
def sequences : PreTwoCategory.{u, u} D where
  Hom := StepSequence G
  id _ := .nil
  comp X Y := X.comp Y
  left e _ _ X := X.whiskerLeft e
  right X e := X.whiskerRight e
  id_comp := StepSequence.nil_comp
  comp_id := StepSequence.comp_nil
  assoc := StepSequence.comp_assoc
  left_id _ _ := rfl
  left_comp e _ _ _ X Y := by
    induction Y with
    | nil => rfl
    | cons p s ih => exact congrArg (StepSequence.cons · (s.whiskerLeft e)) ih
  right_id _ _ := rfl
  right_comp X Y e := by
    induction Y with
    | nil => rfl
    | cons p s ih => exact congrArg (StepSequence.cons · (s.whiskerRight e)) ih
  left_empty X := by
    induction X with
    | nil => rfl
    | cons p s ih => exact congrArg (StepSequence.cons · s) ih
  right_empty X := by
    induction X with
    | nil => exact nil_heq (SurfaceWord.comp_id _)
    | cons p s ih =>
      exact cons_heq (SurfaceWord.comp_id _) (SurfaceWord.comp_id _) (SurfaceWord.comp_id _) ih
        (step_heq _ (SurfaceWord.comp_id _) (SurfaceWord.comp_id _) rfl (SurfaceWord.comp_id _)
          _ _ _ _)
  left_left e e' _ _ X := by
    induction X with
    | nil => exact nil_heq (SurfaceWord.comp_assoc ..)
    | cons p s ih =>
      exact cons_heq (SurfaceWord.comp_assoc ..) (SurfaceWord.comp_assoc ..)
        (SurfaceWord.comp_assoc ..) ih (step_heq _ (SurfaceWord.comp_assoc ..)
          (SurfaceWord.comp_assoc ..) (SurfaceWord.comp_assoc ..) rfl _ _ _ _)
  right_right X e e' := by
    induction X with
    | nil => exact nil_heq (SurfaceWord.comp_assoc ..).symm
    | cons p s ih =>
      exact cons_heq (SurfaceWord.comp_assoc ..).symm (SurfaceWord.comp_assoc ..).symm
        (SurfaceWord.comp_assoc ..).symm ih (step_heq _ (SurfaceWord.comp_assoc ..).symm
          (SurfaceWord.comp_assoc ..).symm rfl (SurfaceWord.comp_assoc ..).symm _ _ _ _)
  left_right e _ _ X e' := by
    induction X with
    | nil => exact nil_heq (SurfaceWord.comp_assoc ..).symm
    | cons p s ih =>
      exact cons_heq (SurfaceWord.comp_assoc ..).symm (SurfaceWord.comp_assoc ..).symm
        (SurfaceWord.comp_assoc ..).symm ih (step_heq _ (SurfaceWord.comp_assoc ..).symm
          (SurfaceWord.comp_assoc ..).symm rfl rfl _ _ _ _)

/-- The sequence of one generator, with no surfaces beside it. -/
def ofGenerator {A A' : SurfaceWord D c d} (x : G A A') : StepSequence G A A' :=
  .single ⟨c, d, .id c, A, A', .id d, x, (SurfaceWord.comp_id A).symm,
    (SurfaceWord.comp_id A').symm⟩

section Extension

variable (C : PreTwoCategory.{u, v} D)
  (φ : ∀ ⦃c d : D.D3⦄ ⦃A A' : SurfaceWord D c d⦄, G A A' → C.Hom A A')

/-- The 2-morphism of a step: that of the generator between the surfaces beside it. -/
def stepValue {f g : SurfaceWord D a b} (s : Step G f g) : C.Hom f g :=
  cast (by rw [← s.src_eq, ← s.tgt_eq]) (C.left s.left (C.right (φ s.gen) s.right))

/-- The composite of the 2-morphisms of the steps. -/
def value {f : SurfaceWord D a b} : ∀ {g : SurfaceWord D a b}, StepSequence G f g → C.Hom f g
  | _, .nil => C.id f
  | _, .cons p s => C.comp (value p) (stepValue C φ s)

/-- The 2-morphism of two sequences that follow each other is the composite of their 2-morphisms. -/
theorem value_comp {f g h : SurfaceWord D a b} (X : StepSequence G f g) (Y : StepSequence G g h) :
    value C φ (X.comp Y) = C.comp (value C φ X) (value C φ Y) := by
  induction Y with
  | nil => exact (C.comp_id _).symm
  | cons p s ih => exact (congrArg (C.comp · _) ih).trans (C.assoc _ _ _)

/-- Words put before equal 2-morphisms. -/
theorem left_heq {f f' g g' : SurfaceWord D b c} (e : SurfaceWord D a b) {x : C.Hom f g}
    {x' : C.Hom f' g'} (hf : f = f') (hg : g = g') (h : HEq x x') :
    HEq (C.left e x) (C.left e x') := by
  subst hf hg
  rw [eq_of_heq h]

/-- The 2-morphism of a step with surfaces put before it is that of the step, with the same surfaces
put before it. -/
theorem stepValue_whiskerLeft (e : SurfaceWord D a b) {f g : SurfaceWord D b c} (s : Step G f g) :
    stepValue C φ (s.whiskerLeft e) = C.left e (stepValue C φ s) := by
  obtain ⟨_, _, l, _, _, r, x, rfl, rfl⟩ := s
  exact eq_of_heq ((cast_heq _ _).trans (C.left_left e l _))

/-- The 2-morphism of a step with surfaces put after it is that of the step, with the same surfaces
put after it. -/
theorem stepValue_whiskerRight {f g : SurfaceWord D a b} (s : Step G f g) (e : SurfaceWord D b c) :
    stepValue C φ (s.whiskerRight e) = C.right (stepValue C φ s) e := by
  obtain ⟨_, _, l, _, _, r, x, rfl, rfl⟩ := s
  exact eq_of_heq ((cast_heq _ _).trans ((left_heq C l (SurfaceWord.comp_assoc ..).symm
    (SurfaceWord.comp_assoc ..).symm (C.right_right _ r e)).trans (C.left_right l _ e)))

/-- The 2-morphism of a sequence with surfaces put before it is that of the sequence, with the same
surfaces put before it. -/
theorem value_whiskerLeft (e : SurfaceWord D a b) {f g : SurfaceWord D b c}
    (X : StepSequence G f g) : value C φ (X.whiskerLeft e) = C.left e (value C φ X) := by
  induction X with
  | nil => exact (C.left_id e _).symm
  | cons p s ih =>
    exact (congrArg₂ C.comp ih (stepValue_whiskerLeft C φ e s)).trans (C.left_comp e _ _).symm

/-- The 2-morphism of a sequence with surfaces put after it is that of the sequence, with the same
surfaces put after it. -/
theorem value_whiskerRight {f g : SurfaceWord D a b} (X : StepSequence G f g)
    (e : SurfaceWord D b c) : value C φ (X.whiskerRight e) = C.right (value C φ X) e := by
  induction X with
  | nil => exact (C.right_id _ e).symm
  | cons p s ih =>
    exact (congrArg₂ C.comp ih (stepValue_whiskerRight C φ s e)).trans (C.right_comp _ _ e).symm

/-- The 2-morphism of the sequence of one generator is the one chosen for this generator. -/
theorem value_ofGenerator {A A' : SurfaceWord D c d} (x : G A A') :
    value C φ (ofGenerator x) = φ x :=
  (C.id_comp _).trans (eq_of_heq ((cast_heq _ _).trans
    ((heq_of_eq (C.left_empty _)).trans (C.right_empty _))))

/-- A step is its generator with the surfaces put beside it. -/
theorem single_eq {l : SurfaceWord D a c} {A A' : SurfaceWord D c d} {r : SurfaceWord D d b}
    (x : G A A') : StepSequence.single (⟨c, d, l, A, A', r, x, rfl, rfl⟩ : Step G _ _) =
      ((ofGenerator x).whiskerRight r).whiskerLeft l :=
  congrArg StepSequence.single (eq_of_heq (step_heq x rfl rfl (SurfaceWord.comp_id l).symm rfl
    _ _ _ _))

/-- The sequences of steps are the free pre-2-category on the generators: a choice of a 2-morphism
for each of them extends in exactly one way to all sequences, compatibly with identities,
compositions and the surfaces put on either side. -/
theorem existsUnique_extension :
    ∃! Φ : ∀ (a b : D.D3) (f g : SurfaceWord D a b), StepSequence G f g → C.Hom f g,
      (∀ a b f, Φ a b f f .nil = C.id f) ∧
      (∀ a b f g h X Y, Φ a b f h (X.comp Y) = C.comp (Φ a b f g X) (Φ a b g h Y)) ∧
      (∀ a b c e f g X, Φ a c _ _ (X.whiskerLeft e) = C.left e (Φ b c f g X)) ∧
      (∀ a b c f g X e, Φ a c _ _ (X.whiskerRight e) = C.right (Φ a b f g X) e) ∧
      ∀ c d A A' (x : G A A'), Φ c d A A' (ofGenerator x) = φ x := by
  refine ⟨fun _ _ _ _ X => value C φ X, ⟨fun _ _ _ => rfl, fun _ _ _ _ _ => value_comp C φ,
    fun _ _ _ e _ _ => value_whiskerLeft C φ e, fun _ _ _ _ _ => value_whiskerRight C φ,
    fun _ _ _ _ => value_ofGenerator C φ⟩, ?_⟩
  rintro Φ ⟨hid, hcomp, hleft, hright, hgen⟩
  funext a b f g X
  induction X with
  | nil => exact hid a b f
  | @cons g h p s ih =>
    have hs : Φ a b g h (.single s) = stepValue C φ s := by
      obtain ⟨_, _, l, _, _, r, x, rfl, rfl⟩ := s
      rw [single_eq, hleft, hright, hgen]
      rfl
    exact (hcomp a b f g h p (.single s)).trans (congrArg₂ C.comp ih hs)

end Extension

/-- The surfaces before the generators of a sequence, in order. -/
def places {f : SurfaceWord D a b} :
    ∀ {g : SurfaceWord D a b}, StepSequence G f g → List (List (D.D2 × ℤˣ))
  | _, .nil => []
  | _, .cons p s => places p ++ [s.left.letters]

/-- A line that meets a surface and a line beside it never pass each other, whatever surfaces they
join: the interchange law fails for all of them. -/
theorem interchange_ne {f f' : SurfaceWord D a b} {g g' : SurfaceWord D b c} (x : LineLabel f f')
    (y : LineLabel g g') (hx : f.letters ≠ [] ∨ f'.letters ≠ []) :
    (ofGenerator (G := LineLabel) x).box (ofGenerator y) ≠
      ((ofGenerator (G := LineLabel) y).whiskerLeft f).comp
        ((ofGenerator (G := LineLabel) x).whiskerRight g') := by
  intro h
  have h' : [[], f'.letters ++ []] = [f.letters ++ [], []] := congrArg places h
  simp only [List.append_nil, List.cons.injEq, and_true] at h'
  exact hx.elim (· h'.1.symm) (· h'.2)

end Checks.FreePreTwoCategory
