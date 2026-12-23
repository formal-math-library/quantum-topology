/-
Sweeps that realise a ribbon graph on the left of a row.
-/
import Canon.Lemmas.CGP.Sweep.Rebracket
import Canon.Lemmas.CGP.Sweep.Events

/-!
# Sweeps realising a graph next to a row of parallel strands

A sweep `S` realises a morphism `f : A ⟶ B` of the category of ribbon graphs next to a row `L`
when its diagram is, up to rebracketings of its source and target rows, the graph `f` with the
strands of `L` on its right (`RibbonDiagramB.Sweep.Realizes`).  The sweeps that realise graphs are
closed under composition, under the addition of strands on the left, and under rebracketing.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace RibbonDiagramB

open LinkPicture

section Generic

variable {D : Type*} [Category D] [MonoidalCategory D]

/-- If `m = a ≫ f ▷ L ≫ b` and `m' = a' ≫ g ▷ L ≫ b'`, and `b ≫ a'` is the identity, then
`m ≫ m' = a ≫ (f ≫ g) ▷ L ≫ b'`. -/
theorem realizes_comp_aux {X Y Z A B B' L : D} {m : X ⟶ Y} {m' : Y ⟶ Z} {a : X ⟶ A ⊗ L}
    {f : A ⟶ B} {b : B ⊗ L ⟶ Y} {a' : Y ⟶ B ⊗ L} {g : B ⟶ B'} {b' : B' ⊗ L ⟶ Z}
    (h : m = a ≫ f ▷ L ≫ b) (h' : m' = a' ≫ g ▷ L ≫ b') (hba : b ≫ a' = 𝟙 _) :
    m ≫ m' = a ≫ (f ≫ g) ▷ L ≫ b' := by
  subst h h'
  simp only [Category.assoc, comp_whiskerRight]
  rw [reassoc_of% hba]

/-- If `m = a ≫ f ▷ L ≫ b`, then `m` has the same form with `u ≫ f ≫ v` in the place of `f`, when
`u` has a left inverse and `v` a right inverse. -/
theorem realizes_conj_aux {X Y A B A' B' L : D} {m : X ⟶ Y} {a : X ⟶ A ⊗ L} {f : A ⟶ B}
    {b : B ⊗ L ⟶ Y} (h : m = a ≫ f ▷ L ≫ b) {u : A' ⟶ A} {v : B ⟶ B'} {ui : A ⟶ A'}
    {vi : B' ⟶ B} (hu : ui ≫ u = 𝟙 _) (hv : v ≫ vi = 𝟙 _) :
    m = (a ≫ ui ▷ L) ≫ (u ≫ f ≫ v) ▷ L ≫ (vi ▷ L ≫ b) := by
  subst h
  have hu' : ui ▷ L ≫ u ▷ L = 𝟙 _ := by rw [← comp_whiskerRight, hu, id_whiskerRight]
  have hv' : v ▷ L ≫ vi ▷ L = 𝟙 _ := by rw [← comp_whiskerRight, hv, id_whiskerRight]
  simp only [Category.assoc, comp_whiskerRight]
  rw [reassoc_of% hu', reassoc_of% hv']

/-- If `m = a ≫ f ▷ L ≫ b`, then `x ◁ m` has the same form with `x ◁ f` in the place of `f`. -/
theorem realizes_shift_aux {X Y A B L : D} {m : X ⟶ Y} {a : X ⟶ A ⊗ L} {f : A ⟶ B}
    {b : B ⊗ L ⟶ Y} (h : m = a ≫ f ▷ L ≫ b) (x : D) :
    x ◁ m = (x ◁ a ≫ (α_ x A L).inv) ≫ (x ◁ f) ▷ L ≫ ((α_ x B L).hom ≫ x ◁ b) := by
  subst h
  simp

/-- If `m = a ≫ f ▷ L' ≫ b` and `c : L' ⟶ K ⊗ L` has a right inverse, then `m` has the same form
with `f ▷ K` in the place of `f` and `L` in the place of `L'`. -/
theorem realizes_changeRow_aux {X Y A B L' K L : D} {m : X ⟶ Y} {a : X ⟶ A ⊗ L'} {f : A ⟶ B}
    {b : B ⊗ L' ⟶ Y} (h : m = a ≫ f ▷ L' ≫ b) {c : L' ⟶ K ⊗ L} {ci : K ⊗ L ⟶ L'}
    (hc : c ≫ ci = 𝟙 _) :
    m = (a ≫ A ◁ c ≫ (α_ A K L).inv) ≫ (f ▷ K) ▷ L ≫ ((α_ B K L).hom ≫ B ◁ ci ≫ b) := by
  subst h
  have h1 : A ◁ c ≫ f ▷ (K ⊗ L) ≫ B ◁ ci = f ▷ L' := by
    rw [whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp, hc,
      MonoidalCategory.whiskerLeft_id, Category.comp_id]
  have h2 : (α_ A K L).inv ≫ f ▷ K ▷ L ≫ (α_ B K L).hom = f ▷ (K ⊗ L) :=
    (whiskerRight_tensor f K L).symm
  simp only [Category.assoc]
  rw [reassoc_of% h2, reassoc_of% h1]

/-- Between two morphisms, the tensor product of a morphism with an identity is the morphism with
the object added on its right. -/
theorem realizes_single_aux {X Y A B L : D} {a : X ⟶ A ⊗ L} {f : A ⟶ B} {b : B ⊗ L ⟶ Y} :
    (a ≫ (f ⊗ₘ 𝟙 L) ≫ b) ≫ 𝟙 Y = a ≫ f ▷ L ≫ b := by
  simp

/-- The tensor product of a morphism with an identity is the morphism with the object added on
its right, between identities. -/
theorem realizes_single_aux' {A B L : D} {f : A ⟶ B} :
    (f ⊗ₘ 𝟙 L) ≫ 𝟙 (B ⊗ L) = 𝟙 (A ⊗ L) ≫ f ▷ L ≫ 𝟙 (B ⊗ L) := by
  simp

end Generic

section Letters

variable {C : Type u}

/-- The signed colours of a row, from left to right, followed by a list. -/
def lettersOnto : FreeMonoidalCategory (C × Bool) → List (C × Bool) → List (C × Bool)
  | FreeMonoidalCategory.of x, l => x :: l
  | FreeMonoidalCategory.unit, l => l
  | FreeMonoidalCategory.tensor X Y, l => lettersOnto X (lettersOnto Y l)

/-- The signed colours of a row followed by a list are the signed colours of the row, then the
list. -/
theorem lettersOnto_eq : ∀ (X : FreeMonoidalCategory (C × Bool)) (l : List (C × Bool)),
    lettersOnto X l = letters X ++ l
  | FreeMonoidalCategory.of _, _ => rfl
  | FreeMonoidalCategory.unit, _ => rfl
  | FreeMonoidalCategory.tensor X Y, l => by
    rw [lettersOnto, lettersOnto_eq Y l, lettersOnto_eq X, letters, List.append_assoc]

namespace Sweep

/-- A sweep between equal rows. -/
def cast {r r₁ r' r₁' : List (C × Bool)} (h : r = r₁) (h' : r' = r₁') (S : Sweep C r r') :
    Sweep C r₁ r₁' :=
  h ▸ h' ▸ S

/-- A sweep with one more strand on the left of its rows. -/
def shift (x : C × Bool) : {r r' : List (C × Bool)} → Sweep C r r' → Sweep C (x :: r) (x :: r')
  | _, _, nil r => nil (x :: r)
  | _, _, cons s S => cons (SweepStep.shift x s) (shift x S)

/-- A sweep with the strands of a row on the left of its rows. -/
def shiftObj : (Y : FreeMonoidalCategory (C × Bool)) → {r r' : List (C × Bool)} →
    Sweep C r r' → Sweep C (lettersOnto Y r) (lettersOnto Y r')
  | FreeMonoidalCategory.of x, _, _, S => S.shift x
  | FreeMonoidalCategory.unit, _, _, S => S
  | FreeMonoidalCategory.tensor X Y, _, _, S => shiftObj X (shiftObj Y S)

/-- The events of the picture drawn by a sweep when `p` strands lie on the left of its rows. -/
def eventsAt : {r r' : List (C × Bool)} → Sweep C r r' → ℕ → List (SweepEvent C)
  | _, _, nil _, _ => []
  | _, _, cons s S, p => s.event p :: eventsAt S p

/-- With no strand on the left of its rows, the events of a sweep are its events. -/
theorem eventsAt_zero : ∀ {r r' : List (C × Bool)} (S : Sweep C r r'), S.eventsAt 0 = S.events
  | _, _, nil _ => rfl
  | _, _, cons s S => congrArg (s.event 0 :: ·) (eventsAt_zero S)

/-- The events of a composite sweep are the events of the first sweep, then those of the second. -/
theorem eventsAt_append : ∀ {r r' r'' : List (C × Bool)} (S : Sweep C r r')
    (S' : Sweep C r' r'') (p : ℕ), (S.append S').eventsAt p = S.eventsAt p ++ S'.eventsAt p
  | _, _, _, nil _, _, _ => rfl
  | _, _, _, cons s S, S', p => congrArg (s.event p :: ·) (eventsAt_append S S' p)

/-- One more strand on the left of a sweep moves its events one place to the right. -/
theorem eventsAt_shift (x : C × Bool) : ∀ {r r' : List (C × Bool)} (S : Sweep C r r') (p : ℕ),
    (S.shift x).eventsAt p = S.eventsAt (p + 1)
  | _, _, nil _, _ => rfl
  | _, _, cons s S, p => congrArg (s.event (p + 1) :: ·) (eventsAt_shift x S p)

/-- The strands of a row on the left of a sweep move its events to the right by the width of the
row. -/
theorem eventsAt_shiftObj : ∀ (Y : FreeMonoidalCategory (C × Bool)) {r r' : List (C × Bool)}
    (S : Sweep C r r') (p : ℕ), (S.shiftObj Y).eventsAt p = S.eventsAt (p + width Y)
  | FreeMonoidalCategory.of x, _, _, S, p => eventsAt_shift x S p
  | FreeMonoidalCategory.unit, _, _, _, _ => rfl
  | FreeMonoidalCategory.tensor X Y, _, _, S, p =>
    (eventsAt_shiftObj X (shiftObj Y S) p).trans ((eventsAt_shiftObj Y S (p + width X)).trans
      (congrArg S.eventsAt (Nat.add_assoc p (width X) (width Y))))

/-- A sweep between equal rows has the events of the sweep that it is made of. -/
theorem eventsAt_cast {r r₁ r' r₁' : List (C × Bool)} (h : r = r₁) (h' : r' = r₁')
    (S : Sweep C r r') (p : ℕ) : (S.cast h h').eventsAt p = S.eventsAt p := by
  subst h h'
  rfl

end Sweep

end Letters

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Sweep

/-- The graph of a composite sweep is the composite of the graphs of the two sweeps. -/
theorem mk_diagram_append {r r' r'' : List (C × Bool)} (S : Sweep C r r')
    (S' : Sweep C r' r'') :
    Row.mk (S.append S').diagram =
      @CategoryStruct.comp (Row C) _ (Row.flat r) (Row.flat r') (Row.flat r'')
        (Row.mk S.diagram) (Row.mk S'.diagram) :=
  Row.sound (isotopic_diagram_append S S')

/-- The graph of a sweep with one more strand on the left is the graph of the sweep with the
strand added on its left. -/
theorem mk_diagram_shift (x : C × Bool) : ∀ {r r' : List (C × Bool)} (S : Sweep C r r'),
    Row.mk (S.shift x).diagram =
      @MonoidalCategoryStruct.whiskerLeft (Row C) _ _ (Row.of x) (Row.flat r) (Row.flat r')
        (Row.mk S.diagram)
  | _, _, nil r => (MonoidalCategory.whiskerLeft_id (Row.of x) (Row.flat r)).symm
  | _, _, cons s S =>
    (congrArg (fun m => @CategoryStruct.comp (Row C) _ _ _ _
      (Row.of x ◁ Row.mk s.diagram) m) (mk_diagram_shift x S)).trans
      (MonoidalCategory.whiskerLeft_comp (Row.of x) (Row.mk s.diagram) (Row.mk S.diagram)).symm

/-- The sweep `S` realises the graph `f` next to the row `L`: its diagram is `f` with the
strands of `L` on its right, up to rebracketings of its source and target rows. -/
def Realizes {r r' : List (C × Bool)} (S : Sweep C r r') {A B : Row C} (f : A ⟶ B)
    (L : Row C) : Prop :=
  ∃ (a : Row.flat r ⟶ A ⊗ L) (b : B ⊗ L ⟶ Row.flat r'),
    Row.IsStruct a ∧ Row.IsStruct b ∧ Row.mk S.diagram = a ≫ f ▷ L ≫ b

namespace Realizes

variable {r r' r'' : List (C × Bool)} {S : Sweep C r r'} {A B B' : Row C} {f : A ⟶ B}
  {L : Row C}

/-- A sweep that realises a graph realises every graph equal to it. -/
theorem congr {f' : A ⟶ B} (h : S.Realizes f L) (e : f = f') : S.Realizes f' L := e ▸ h

/-- The composite of two sweeps that realise graphs next to the same row realises the composite
of the graphs. -/
theorem comp {S' : Sweep C r' r''} {g : B ⟶ B'} (h : S.Realizes f L) (h' : S'.Realizes g L) :
    (S.append S').Realizes (f ≫ g) L := by
  obtain ⟨a, b, ha, hb, e⟩ := h
  obtain ⟨a', b', ha', hb', e'⟩ := h'
  exact ⟨a, b', ha, hb', (mk_diagram_append S S').trans
    (realizes_comp_aux e e' (Row.IsStruct.eq
      (by repeat' first | assumption | constructor)
      (by repeat' first | assumption | constructor)))⟩

/-- A sweep that realises a graph realises the graph between two rebracketings. -/
theorem conj {A' B' : Row C} (h : S.Realizes f L) {u : A' ⟶ A} {v : B ⟶ B'}
    (hu : Row.IsStruct u) (hv : Row.IsStruct v) : S.Realizes (u ≫ f ≫ v) L := by
  obtain ⟨a, b, ha, hb, e⟩ := h
  obtain ⟨ui, hui, -, hu2⟩ := hu.exists_inv
  obtain ⟨vi, hvi, hv1, -⟩ := hv.exists_inv
  refine ⟨a ≫ ui ▷ L, vi ▷ L ≫ b, ?_, ?_, realizes_conj_aux e hu2 hv1⟩ <;>
    repeat' first | assumption | constructor

/-- A sweep between equal rows realises the graph that the sweep it is made of realises. -/
theorem cast {r₁ r₁' : List (C × Bool)} (h : S.Realizes f L) (e : r = r₁) (e' : r' = r₁') :
    (S.cast e e').Realizes f L := by
  obtain ⟨a, b, ha, hb, hm⟩ := h
  subst e e'
  exact ⟨a, b, ha, hb, hm⟩

/-- With one more strand on its left, a sweep that realises a graph realises the graph with the
strand added on its left. -/
theorem shift (h : S.Realizes f L) (x : C × Bool) :
    (S.shift x).Realizes (Row.of x ◁ f) L := by
  obtain ⟨a, b, ha, hb, e⟩ := h
  refine ⟨Row.of x ◁ a ≫ (α_ (Row.of x) A L).inv, (α_ (Row.of x) B L).hom ≫ Row.of x ◁ b,
    ?_, ?_, (mk_diagram_shift x S).trans (realizes_shift_aux e (Row.of x))⟩ <;>
    repeat' first | assumption | constructor

/-- A sweep that realises a graph `f` next to a row that is `K ⊗ L` up to rebracketing realises
`f ▷ K` next to `L`. -/
theorem changeRow {L' K : Row C} (h : S.Realizes f L') {c : L' ⟶ K ⊗ L} (hc : Row.IsStruct c) :
    S.Realizes (f ▷ K) L := by
  obtain ⟨a, b, ha, hb, e⟩ := h
  obtain ⟨ci, hci, hc1, -⟩ := hc.exists_inv
  refine ⟨a ≫ A ◁ c ≫ (α_ A K L).inv, (α_ B K L).hom ≫ B ◁ ci ≫ b, ?_, ?_,
    realizes_changeRow_aux e hc1⟩ <;>
    repeat' first | assumption | constructor

/-- Strands of a row on the left of a sweep. -/
theorem shiftObj : ∀ (Y : FreeMonoidalCategory (C × Bool)) {r r' : List (C × Bool)}
    {S : Sweep C r r'} {A B : Row C} {f : A ⟶ B} {L : Row C}, S.Realizes f L →
    (S.shiftObj Y).Realizes (@MonoidalCategoryStruct.whiskerLeft (Row C) _ _ Y A B f) L
  | FreeMonoidalCategory.of x, _, _, _, _, _, _, _, h => h.shift x
  | FreeMonoidalCategory.unit, _, _, _, _, _, f, _, h =>
    (h.conj (Row.IsStruct.leftUnitor_hom _) (Row.IsStruct.leftUnitor_inv _)).congr
      (MonoidalCategory.id_whiskerLeft f).symm
  | FreeMonoidalCategory.tensor X Y, _, _, _, _, _, f, _, h =>
    (((shiftObj Y h).shiftObj X).conj (Row.IsStruct.associator_hom _ _ _)
      (Row.IsStruct.associator_inv _ _ _)).congr
      (MonoidalCategory.tensor_whiskerLeft (C := Row C) X Y f).symm

end Realizes

/-- The empty sweep between equal rows. -/
def ofEq {r r' : List (C × Bool)} (h : r = r') : Sweep C r r' := (nil r).cast rfl h

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The empty sweep between equal rows has no event. -/
theorem eventsAt_ofEq {r r' : List (C × Bool)} (h : r = r') (p : ℕ) :
    (ofEq (C := C) h).eventsAt p = [] := by
  subst h
  rfl

/-- The empty sweep realises every rebracketing. -/
theorem realizes_ofEq {r r' : List (C × Bool)} (h : r = r') {A B : Row C} {s : A ⟶ B}
    (hs : Row.IsStruct s) {L : Row C} {a : Row.flat r ⟶ A ⊗ L} (ha : Row.IsStruct a) :
    (ofEq (C := C) h).Realizes s L := by
  subst h
  obtain ⟨b, hb, h1, -⟩ := (Row.IsStruct.comp ha (hs.whiskerRight L)).exists_inv
  exact ⟨a, b, ha, hb, h1.symm.trans (Category.assoc _ _ _)⟩

/-- The other side of the braiding of the category of ribbon graphs: the positive crossing of
the first row over the second, or the negative crossing. -/
def _root_.RibbonDiagramB.Row.swap (o : Bool) (X Y : Row C) : X ⊗ Y ⟶ Y ⊗ X :=
  match o with
  | false => (β_ X Y).hom
  | true => (β_ Y X).inv

/-- The full twist of a row or its inverse. -/
def _root_.RibbonDiagramB.Row.tw (o : Bool) (X : Row C) : X ⟶ X :=
  match o with
  | false => Row.twist.hom.app X
  | true => Row.twist.inv.app X

/-- The sweep of a single cup realises the coevaluation, next to the strands on its right. -/
theorem realizes_cup (V : C) (l : List (C × Bool)) :
    (single (SweepStep.cup V l)).Realizes (η_ (Row.pos V) (Row.neg V)) (Row.flat l) := by
  have e : Row.mk (single (SweepStep.cup V l)).diagram =
      ((λ_ (Row.flat l)).inv ≫ (η_ (Row.pos V) (Row.neg V) ⊗ₘ 𝟙 (Row.flat l)) ≫
        (α_ (Row.pos V) (Row.neg V) (Row.flat l)).hom) ≫ 𝟙 _ := rfl
  refine ⟨(λ_ (Row.flat l)).inv, (α_ (Row.pos V) (Row.neg V) (Row.flat l)).hom, ?_, ?_,
    e.trans realizes_single_aux⟩ <;>
    repeat' first | assumption | constructor

/-- The sweep of a single cap realises the evaluation, next to the strands on its right. -/
theorem realizes_cap (V : C) (l : List (C × Bool)) :
    (single (SweepStep.cap V l)).Realizes (ε_ (Row.pos V) (Row.neg V)) (Row.flat l) := by
  have e : Row.mk (single (SweepStep.cap V l)).diagram =
      ((α_ (Row.neg V) (Row.pos V) (Row.flat l)).inv ≫
        (ε_ (Row.pos V) (Row.neg V) ⊗ₘ 𝟙 (Row.flat l)) ≫ (λ_ (Row.flat l)).hom) ≫ 𝟙 _ := rfl
  refine ⟨(α_ (Row.neg V) (Row.pos V) (Row.flat l)).inv, (λ_ (Row.flat l)).hom, ?_, ?_,
    e.trans realizes_single_aux⟩ <;>
    repeat' first | assumption | constructor

/-- The sweep of a single crossing realises the positive or the negative crossing of the two
strands, next to the strands on its right. -/
theorem realizes_cross (o : Bool) (a b : C × Bool) (l : List (C × Bool)) :
    (single (SweepStep.cross o a b l)).Realizes (Row.swap o (Row.of a) (Row.of b))
      (Row.flat l) := by
  have e : Row.mk (single (SweepStep.cross o a b l)).diagram =
      ((α_ (Row.of a) (Row.of b) (Row.flat l)).inv ≫
        (Row.swap o (Row.of a) (Row.of b) ⊗ₘ 𝟙 (Row.flat l)) ≫
          (α_ (Row.of b) (Row.of a) (Row.flat l)).hom) ≫ 𝟙 _ := by
    cases o <;> rfl
  refine ⟨(α_ (Row.of a) (Row.of b) (Row.flat l)).inv,
    (α_ (Row.of b) (Row.of a) (Row.flat l)).hom, ?_, ?_, e.trans realizes_single_aux⟩ <;>
    repeat' first | assumption | constructor

/-- The sweep of a single curl realises the full twist of the strand or its inverse, next to the
strands on its right. -/
theorem realizes_curl (o : Bool) (a : C × Bool) (l : List (C × Bool)) :
    (single (SweepStep.curl o a l)).Realizes (Row.tw o (Row.of a)) (Row.flat l) := by
  have e : Row.mk (single (SweepStep.curl o a l)).diagram =
      (Row.tw o (Row.of a) ⊗ₘ 𝟙 (Row.flat l)) ≫ 𝟙 _ := by
    cases o <;> rfl
  refine ⟨𝟙 _, 𝟙 _, ?_, ?_, e.trans realizes_single_aux'⟩ <;>
    repeat' first | assumption | constructor

end Sweep

end RibbonDiagramB
