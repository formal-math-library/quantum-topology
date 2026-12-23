/-
Sweeps: closed ribbon diagrams as sequences of elementary events on flat rows.
-/
import Canon.RibbonDiagram.LinkCode

/-!
# Sweeps of ribbon diagrams

A ribbon diagram without coupons is isotopic to a *sweep*: a sequence of elementary events, each
of which acts on one or two neighbouring strands of a row written as a plain list of signed
colours, bracketed to the right.  The events are a cup, a cap, a crossing of two neighbouring
strands and a curl on one strand; the position of an event in the row is the number of strands
on its left, recorded by the constructor `SweepStep.shift`.

## Main definitions

* `RibbonDiagramB.flatRow`: the right bracketed row of a list of signed colours.
* `RibbonDiagramB.SweepStep`, `RibbonDiagramB.Sweep`: the elementary events and their sequences.
* `RibbonDiagramB.SweepStep.diagram`, `RibbonDiagramB.Sweep.diagram`: the diagram of a sweep.
* `RibbonDiagramB.Sweep.cups`: the colours of the cups of a sweep.
* `RibbonDiagramB.refSweep`: the sweep of the closure of one strand, without its last cap.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace RibbonDiagramB

/-- The row of a list of signed colours, bracketed to the right and ending with the unit. -/
def flatRow {C : Type u} : List (C × Bool) → FreeMonoidalCategory (C × Bool)
  | [] => FreeMonoidalCategory.unit
  | x :: r => (FreeMonoidalCategory.of x).tensor (flatRow r)

/-- An elementary event of a sweep, from a row to the next one.  The events `cup`, `cap`,
`cross` and `curl` act on the first strands of the row; `shift x` moves an event one place to the
right, past a strand `x`.

* `cup V r`: a new arc coloured `V` on the left of the row `r`, directed upwards on its left end;
* `cap V r`: the first two strands, coloured `V`, the first directed downwards, are joined;
* `cross o a b r`: the first two strands cross, the first passing over the second when `o` is
  false and under it when `o` is true;
* `curl o a r`: a curl on the first strand, positive when `o` is false. -/
inductive SweepStep (C : Type u) : List (C × Bool) → List (C × Bool) → Type u
  | cup (V : C) (r : List (C × Bool)) : SweepStep C r ((V, true) :: (V, false) :: r)
  | cap (V : C) (r : List (C × Bool)) : SweepStep C ((V, false) :: (V, true) :: r) r
  | cross (o : Bool) (a b : C × Bool) (r : List (C × Bool)) :
      SweepStep C (a :: b :: r) (b :: a :: r)
  | curl (o : Bool) (a : C × Bool) (r : List (C × Bool)) : SweepStep C (a :: r) (a :: r)
  | shift (x : C × Bool) {r r' : List (C × Bool)} : SweepStep C r r' →
      SweepStep C (x :: r) (x :: r')

/-- A sweep: a sequence of elementary events, each starting from the row where the previous one
ends. -/
inductive Sweep (C : Type u) : List (C × Bool) → List (C × Bool) → Type u
  | nil (r : List (C × Bool)) : Sweep C r r
  | cons {r r' r'' : List (C × Bool)} : SweepStep C r r' → Sweep C r' r'' → Sweep C r r''

namespace Sweep

variable {C : Type u}

/-- A sweep followed by another one. -/
def append : {r r' r'' : List (C × Bool)} → Sweep C r r' → Sweep C r' r'' → Sweep C r r''
  | _, _, _, nil _, S' => S'
  | _, _, _, cons s S, S' => cons s (S.append S')

/-- The sweep with one event. -/
def single {r r' : List (C × Bool)} (s : SweepStep C r r') : Sweep C r r' := cons s (nil r')

end Sweep

section Cups

variable {C : Type u}

/-- The colour of the cup of an event, if the event is a cup. -/
def SweepStep.cups : {r r' : List (C × Bool)} → SweepStep C r r' → List C
  | _, _, SweepStep.cup V _ => [V]
  | _, _, SweepStep.shift _ s => s.cups
  | _, _, _ => []

/-- The colours of the cups of a sweep, in the order of the events. -/
def Sweep.cups : {r r' : List (C × Bool)} → Sweep C r r' → List C
  | _, _, Sweep.nil _ => []
  | _, _, Sweep.cons s S => s.cups ++ S.cups

/-- The reference sweep of a colour `V`, from the empty row to the row `(V, -), (V, +)`: a cup,
a positive curl on its first strand, and the crossing of the first strand over the second.
Followed by the cap, it is the closure of one strand coloured `V`. -/
def refSweep (V : C) : Sweep C [] [(V, false), (V, true)] :=
  Sweep.cons (SweepStep.cup V [])
    (Sweep.cons (SweepStep.curl false (V, true) [(V, false)])
      (Sweep.cons (SweepStep.cross false (V, true) (V, false) []) (Sweep.nil _)))

/-- The cups of a composite sweep are the cups of the first sweep, then those of the second. -/
theorem Sweep.cups_append : ∀ {r r' r'' : List (C × Bool)} (S : Sweep C r r')
    (S' : Sweep C r' r''), (S.append S').cups = S.cups ++ S'.cups
  | _, _, _, Sweep.nil _, _ => rfl
  | _, _, _, Sweep.cons s S, S' => by
    rw [Sweep.append, Sweep.cups, Sweep.cups, Sweep.cups_append S S', List.append_assoc]

/-- The colours of the target row of an event are colours of its source row or of its cup. -/
theorem SweepStep.mem_cups_of_mem : ∀ {r r' : List (C × Bool)} (s : SweepStep C r r')
    {x : C × Bool}, x ∈ r' → x.1 ∈ s.cups ∨ ∃ y ∈ r, y.1 = x.1
  | _, _, SweepStep.cup V r, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Or.inl (List.mem_singleton.2 rfl)
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Or.inl (List.mem_singleton.2 rfl)
    · exact Or.inr ⟨x, hx, rfl⟩
  | _, _, SweepStep.cap V r, x, hx =>
    Or.inr ⟨x, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx), rfl⟩
  | _, _, SweepStep.cross o a b r, x, hx => by
    refine Or.inr ⟨x, ?_, rfl⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    rcases List.mem_cons.1 hx with rfl | hx
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
  | _, _, SweepStep.curl o a r, x, hx => Or.inr ⟨x, hx, rfl⟩
  | _, _, SweepStep.shift y s, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Or.inr ⟨x, List.mem_cons_self, rfl⟩
    rcases SweepStep.mem_cups_of_mem s hx with h | ⟨z, hz, hzx⟩
    · exact Or.inl h
    · exact Or.inr ⟨z, List.mem_cons_of_mem _ hz, hzx⟩

/-- The colours of the target row of a sweep are colours of its source row or of its cups. -/
theorem Sweep.mem_cups_or_of_mem : ∀ {r r' : List (C × Bool)} (S : Sweep C r r')
    {x : C × Bool}, x ∈ r' → x.1 ∈ S.cups ∨ ∃ y ∈ r, y.1 = x.1
  | _, _, Sweep.nil _, x, hx => Or.inr ⟨x, hx, rfl⟩
  | _, _, Sweep.cons s S, x, hx => by
    rcases Sweep.mem_cups_or_of_mem S hx with h | ⟨y, hy, hyx⟩
    · exact Or.inl (List.mem_append_right _ h)
    rcases SweepStep.mem_cups_of_mem s hy with h | ⟨z, hz, hzy⟩
    · exact Or.inl (List.mem_append_left _ (hyx ▸ h))
    · exact Or.inr ⟨z, hz, hzy.trans hyx⟩

/-- The colours of the target row of a sweep from the empty row are colours of its cups. -/
theorem Sweep.mem_cups_of_mem {r : List (C × Bool)} (S : Sweep C [] r) {x : C × Bool}
    (hx : x ∈ r) : x.1 ∈ S.cups := by
  rcases Sweep.mem_cups_or_of_mem S hx with h | ⟨y, hy, _⟩
  · exact h
  · exact absurd hy List.not_mem_nil

/-- A sweep to the empty row with at least one event is a sweep to a row of two strands followed
by a cap. -/
theorem Sweep.exists_cons_eq_append_cap : ∀ {r r' : List (C × Bool)} (s : SweepStep C r r')
    (S : Sweep C r' []), ∃ (V : C) (S' : Sweep C r [(V, false), (V, true)]),
      Sweep.cons s S = S'.append (Sweep.single (SweepStep.cap V []))
  | _, _, SweepStep.cap V _, Sweep.nil _ => ⟨V, Sweep.nil _, rfl⟩
  | _, _, s, Sweep.cons s' S => by
    obtain ⟨V, S', h⟩ := Sweep.exists_cons_eq_append_cap s' S
    exact ⟨V, Sweep.cons s S', by rw [h]; rfl⟩

/-- A closed sweep with a cup is a sweep to a row of two strands followed by a cap. -/
theorem Sweep.exists_eq_append_cap (S : Sweep C [] []) (h : S.cups ≠ []) :
    ∃ (V : C) (S' : Sweep C [] [(V, false), (V, true)]),
      S = S'.append (Sweep.single (SweepStep.cap V [])) :=
  match S, h with
  | Sweep.nil _, h => absurd rfl h
  | Sweep.cons s S, _ => Sweep.exists_cons_eq_append_cap s S

end Cups

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace SweepStep

/-- The diagram of an elementary event: the elementary graph on the first strands of the row,
with parallel strands on its right, and rebracketings. -/
def diagram : {r r' : List (C × Bool)} → SweepStep C r r' →
    RibbonDiagramB C (flatRow r) (flatRow r')
  | _, _, cup V r =>
    (RibbonDiagramB.struct (λ_ (flatRow r)).inv).comp
      (((RibbonDiagramB.cup V).tensor (RibbonDiagramB.id (flatRow r))).comp
        (RibbonDiagramB.struct (α_ (FreeMonoidalCategory.of (V, true))
          (FreeMonoidalCategory.of (V, false)) (flatRow r)).hom))
  | _, _, cap V r =>
    (RibbonDiagramB.struct (α_ (FreeMonoidalCategory.of (V, false))
        (FreeMonoidalCategory.of (V, true)) (flatRow r)).inv).comp
      (((RibbonDiagramB.cap V).tensor (RibbonDiagramB.id (flatRow r))).comp
        (RibbonDiagramB.struct (λ_ (flatRow r)).hom))
  | _, _, cross false a b r =>
    (RibbonDiagramB.struct (α_ (FreeMonoidalCategory.of a) (FreeMonoidalCategory.of b)
        (flatRow r)).inv).comp
      (((RibbonDiagramB.crossing (FreeMonoidalCategory.of a) (FreeMonoidalCategory.of b)).tensor
          (RibbonDiagramB.id (flatRow r))).comp
        (RibbonDiagramB.struct (α_ (FreeMonoidalCategory.of b) (FreeMonoidalCategory.of a)
          (flatRow r)).hom))
  | _, _, cross true a b r =>
    (RibbonDiagramB.struct (α_ (FreeMonoidalCategory.of a) (FreeMonoidalCategory.of b)
        (flatRow r)).inv).comp
      (((RibbonDiagramB.crossingInv (FreeMonoidalCategory.of b)
            (FreeMonoidalCategory.of a)).tensor
          (RibbonDiagramB.id (flatRow r))).comp
        (RibbonDiagramB.struct (α_ (FreeMonoidalCategory.of b) (FreeMonoidalCategory.of a)
          (flatRow r)).hom))
  | _, _, curl false a r =>
    (RibbonDiagramB.twist (FreeMonoidalCategory.of a)).tensor (RibbonDiagramB.id (flatRow r))
  | _, _, curl true a r =>
    (RibbonDiagramB.twistInv (FreeMonoidalCategory.of a)).tensor (RibbonDiagramB.id (flatRow r))
  | _, _, shift x t => (RibbonDiagramB.id (FreeMonoidalCategory.of x)).tensor t.diagram

end SweepStep

namespace Sweep

/-- The diagram of a sweep: its events one after the other. -/
def diagram : {r r' : List (C × Bool)} → Sweep C r r' →
    RibbonDiagramB C (flatRow r) (flatRow r')
  | _, _, nil r => RibbonDiagramB.id (flatRow r)
  | _, _, cons t S => t.diagram.comp S.diagram

end Sweep

end RibbonDiagramB
