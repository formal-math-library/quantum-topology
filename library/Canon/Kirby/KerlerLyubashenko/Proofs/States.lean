/-
States of the contraction of Kirby diagrams and the operations of their elementary pieces.
-/
import Canon.Lyubashenko.Proofs.Contraction.Minima

/-!
# States and operations

A diagram of a Kirby tangle is read from the top down.  A state is a line of ends, the pairing of
the ends by the arcs above them, and a family of functionals on the coloured lines on which every
arc has one colour.  A crossing and a maximum pull the family back along their slices, a dotted
unknot along the coupon of a natural endomorphism of the identity, and a minimum either continues
an arc in its colour or closes it with an element of the coend.

## Main definitions

* `Kirby.KL.Op`: the elementary pieces at places of a line.
* `Kirby.KL.St`: a state; `Kirby.KL.step`, `Kirby.KL.run`: the operations.
* `Kirby.KL.Turns`: morphisms on the two ends of an arc that pass maxima and minima into each other.
* `Kirby.KL.Good`: the pairing is an involution without fixed places and the family is dinatural.
-/

open CategoryTheory MonoidalCategory Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory
open Lyubashenko.Contraction

noncomputable section

namespace Kirby.KL

universe v u

/-- An elementary piece at a place of a line: a crossing of the strands at `i` and `i + 1`, the
left one over when the flag holds, a maximum or a minimum with ends at `i` and `i + 1`, or a dotted
unknot around the `n` strands from `i` on. -/
inductive Op where
  /-- A crossing. -/
  | cross (i : ℕ) (o : Bool)
  /-- A maximum. -/
  | cap (i : ℕ)
  /-- A minimum. -/
  | cup (i : ℕ)
  /-- A dotted unknot. -/
  | ring (i n : ℕ)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The colours of a line fit the pairing of its first `n` ends: partners carry one colour and
opposite directions. -/
def Fit {κ : Type u} (n : ℕ) (m : ℕ → ℕ) (L : List (TangleEnd κ)) : Prop :=
  n ≤ L.length ∧ ∀ x < n, L[m x]? = L[x]?.map TangleEnd.flip

/-- The colours fit away from the arc of one end. -/
def FitExcept {κ : Type u} (n : ℕ) (m : ℕ → ℕ) (x : ℕ) (L : List (TangleEnd κ)) : Prop :=
  n ≤ L.length ∧ ∀ y < n, y ≠ x → y ≠ m x → L[m y]? = L[y]?.map TangleEnd.flip

/-- A state: a number of ends, their pairing, and a family on lines. -/
structure St (C : Type u) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] where
  /-- The number of ends. -/
  n : ℕ
  /-- The partner of an end. -/
  m : ℕ → ℕ
  /-- The family. -/
  val : Val C

/-- The pairing below a crossing at `i`. -/
def crossM (i : ℕ) (m : ℕ → ℕ) (x : ℕ) : ℕ := Equiv.swap i (i + 1) (m (Equiv.swap i (i + 1) x))

/-- The pairing below a maximum at `i`. -/
def capM (i : ℕ) (m : ℕ → ℕ) (x : ℕ) : ℕ :=
  if x = i then i + 1 else if x = i + 1 then i else ins2 i (m (del2 i x))

/-- The pairing below a minimum at `i`. -/
def cupM (i : ℕ) (m : ℕ → ℕ) (x : ℕ) : ℕ :=
  del2 i (if m (ins2 i x) = i then m (i + 1)
    else if m (ins2 i x) = i + 1 then m i else m (ins2 i x))

/-- The colour and direction of the left end of a minimum that continues an arc. -/
def joinEnd (i : ℕ) (m : ℕ → ℕ) (L : List (TangleEnd C)) : TangleEnd C :=
  (endAt L (del2 i (m i))).flip

/-- The slice of a dotted unknot: the coupon of the natural endomorphism. -/
def ringS (h : 𝟭 C ⟶ 𝟭 C) (L : List (TangleEnd C)) (i k : ℕ) : Sl C :=
  ⟨L.take i, .coupon (show Box C ((L.drop i).take k) ((L.drop i).take k) from h.app _),
    L.drop (i + k)⟩

/-- A piece fits on a line of the given number of ends above it. -/
def Op.Ok : Op → ℕ → Prop
  | .cross i _, n => i + 1 < n
  | .cap i, n => i ≤ n
  | .cup i, n => i + 1 < n
  | .ring i k, n => i + k ≤ n

/-- The number of ends below a piece. -/
def Op.width : Op → ℕ → ℕ
  | .cap _, n => n + 2
  | .cup _, n => n - 2
  | .cross _ _, n => n
  | .ring _ _, n => n

variable [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C]
  {F : C} (j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F) (α : 𝟙_ C ⟶ F) (h : 𝟭 C ⟶ 𝟭 C)

/-- The state below a piece. -/
def step : Op → St C → St C
  | .cross i o, s => ⟨s.n, crossM i s.m, fun L => pre (crossS L i o) s.val L⟩
  | .cap i, s => ⟨s.n + 2, capM i s.m, fun L => pre (capS L i) s.val L⟩
  | .cup i, s => ⟨s.n - 2, cupM i s.m,
      if s.m i = i + 1 then closeV j α i true s.val
      else fun L => pre (cupS L i (joinEnd i s.m L)) s.val L⟩
  | .ring i k, s => ⟨s.n, s.m, fun L => pre (ringS h L i k) s.val L⟩

/-- The state below a word of pieces, the lowest first. -/
def run : List Op → St C → St C
  | [], s => s
  | x :: w, s => step j α h x (run w s)

/-- The number of ends below a word of pieces. -/
def widthW : List Op → ℕ → ℕ
  | [], n => n
  | x :: w, n => x.width (widthW w n)

/-- A word of pieces fits on a line of the given number of ends above it. -/
def OkW : List Op → ℕ → Prop
  | [], _ => True
  | x :: w, n => x.Ok (widthW w n) ∧ OkW w n

omit [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C] in
theorem widthW_append : ∀ (a b : List Op) (n : ℕ), widthW (a ++ b) n = widthW a (widthW b n)
  | [], _, _ => rfl
  | x :: a, b, n => congrArg x.width (widthW_append a b n)

omit [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C] in
theorem okW_append : ∀ (a b : List Op) (n : ℕ), OkW (a ++ b) n ↔ OkW a (widthW b n) ∧ OkW b n
  | [], _, _ => by simp [OkW]
  | x :: a, b, n => by simp [OkW, widthW_append, okW_append a b n, and_assoc]

theorem append_run : ∀ (a b : List Op) (s : St C),
    run j α h (a ++ b) s = run j α h a (run j α h b s)
  | [], _, _ => rfl
  | x :: a, b, s => congrArg (step j α h x) (append_run a b s)

theorem n_step (x : Op) (s : St C) : (step j α h x s).n = x.width s.n := by cases x <;> rfl

theorem n_run : ∀ (w : List Op) (s : St C), (run j α h w s).n = widthW w s.n
  | [], _ => rfl
  | x :: w, s => (n_step j α h x _).trans (congrArg x.width (n_run w s))

omit [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C] in
/-- A pairing of the first `n` places. -/
structure Pairing (n : ℕ) (m : ℕ → ℕ) : Prop where
  /-- The partner is a place. -/
  lt : ∀ x < n, m x < n
  /-- Partners are mutual. -/
  inv : ∀ x < n, m (m x) = x
  /-- No place is its own partner. -/
  ne : ∀ x < n, m x ≠ x

/-- Two states agree: the pairings, and the families on the lines that fit. -/
structure Eqv (s s' : St C) : Prop where
  /-- The numbers of ends agree. -/
  width : s.n = s'.n
  /-- The pairings agree. -/
  mate : ∀ x < s.n, s.m x = s'.m x
  /-- The families agree. -/
  val_eq : ∀ L, Fit s.n s.m L → s.val L = s'.val L

/-- Morphisms on the two ends of an arc that pass each into the other at a maximum and at a
minimum, on either side. -/
structure Turns {a b : TangleEnd C} (f : endObject id a ⟶ endObject id b)
    (f' : endObject id b.flip ⟶ endObject id a.flip) : Prop where
  /-- At a maximum with the strand of `f` on the left. -/
  capL : Same [arrowS [] [b.flip] f, ⟨[], .cap b, []⟩] [arrowS [a] [] f', ⟨[], .cap a, []⟩]
  /-- At a maximum with the strand of `f` on the right. -/
  capR : Same [arrowS [b.flip] [] f, ⟨[], .cap b.flip, []⟩]
    [arrowS [] [a] f', ⟨[], .cap a.flip, []⟩]
  /-- At a minimum with the strand of `f` on the left. -/
  cupL : Same [⟨[], .cup a, []⟩, arrowS [] [a.flip] f] [⟨[], .cup b, []⟩, arrowS [b] [] f']
  /-- At a minimum with the strand of `f` on the right. -/
  cupR : Same [⟨[], .cup a.flip, []⟩, arrowS [a.flip] [] f]
    [⟨[], .cup b.flip, []⟩, arrowS [] [b] f']

/-- The family is dinatural along every arc. -/
def Dinat (s : St C) : Prop :=
  ∀ ⦃a b : TangleEnd C⦄ (f : endObject id a ⟶ endObject id b)
    (f' : endObject id b.flip ⟶ endObject id a.flip), Turns f f' →
    ∀ x < s.n, ∀ M : List (TangleEnd C), FitExcept s.n s.m x M → M[x]? = some a →
      M[s.m x]? = some b.flip → arrV x f s.val M = arrV (s.m x) f' s.val M

/-- A state whose pairing is an involution and whose family is dinatural. -/
structure Good (s : St C) : Prop where
  /-- The pairing. -/
  pairing : Pairing s.n s.m
  /-- The family. -/
  dinat : Dinat s

namespace Eqv

omit [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C]

theorem refl (s : St C) : Eqv s s := ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem fit {s s' : St C} (e : Eqv s s') {L : List (TangleEnd C)} (hL : Fit s.n s.m L) :
    Fit s'.n s'.m L :=
  ⟨e.width ▸ hL.1, fun x hx => e.mate x (e.width ▸ hx) ▸ hL.2 x (e.width ▸ hx)⟩

theorem symm {s s' : St C} (e : Eqv s s') : Eqv s' s := by
  have hm : ∀ x < s'.n, s'.m x = s.m x := fun x hx => (e.mate x (e.width ▸ hx)).symm
  exact ⟨e.width.symm, hm, fun L hL =>
    (e.val_eq L ⟨e.width ▸ hL.1, fun x hx => e.mate x hx ▸ hL.2 x (e.width ▸ hx)⟩).symm⟩

theorem trans {s s' s'' : St C} (e : Eqv s s') (e' : Eqv s' s'') : Eqv s s'' :=
  ⟨e.width.trans e'.width, fun x hx => (e.mate x hx).trans (e'.mate x (e.width ▸ hx)),
    fun L hL => (e.val_eq L hL).trans (e'.val_eq L (e.fit hL))⟩

end Eqv

end Kirby.KL
