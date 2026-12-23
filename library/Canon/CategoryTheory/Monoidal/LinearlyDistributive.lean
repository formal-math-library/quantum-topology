import Canon.CategoryTheory.Monoidal.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic

universe v u w

namespace CategoryTheory

open MonoidalCategory

/-- A *par* on a category: a second monoidal structure on `C`. It is a field, not an instance, so
that `⊗` keeps denoting the tensor product of the `MonoidalCategory C` instance. This holds only
where `HasPar C` is an instance parameter: a structure that extends `HasPar C` makes the field
`parMonoidal` a local instance in its own fields, where `⊗` then denotes the par. Take `HasPar C`
as an instance parameter (`[HasPar C]`), never as a parent.
See more: Selinger, A survey of graphical languages for monoidal categories, §9, p.58.
Catalogue: qt-not-tensor-and-par-notation. -/
class HasPar (C : Type u) [Category.{v} C] where
  /-- The par monoidal structure. -/
  parMonoidal : MonoidalCategory C

variable {C : Type u} [Category.{v} C] [HasPar C]

/-- The par `X ⅋ Y` of two objects (Selinger's `X # Y`).
See more: Selinger, A survey of graphical languages for monoidal categories, §9, p.58.
Catalogue: qt-not-tensor-and-par-notation. -/
def par (X Y : C) : C := (HasPar.parMonoidal (C := C)).tensorObj X Y

@[inherit_doc] scoped infixr:70 " ⅋ " => par

variable (C) in
/-- The unit `⊥` of the par.
See more: Selinger, A survey of graphical languages for monoidal categories, §9, p.58.
Catalogue: qt-not-tensor-and-par-notation. -/
def parUnit : C := (HasPar.parMonoidal (C := C)).tensorUnit

/-- The par `f ⅋ₘ g` of two morphisms.
See more: Selinger, A survey of graphical languages for monoidal categories, §9, p.58.
Catalogue: qt-not-tensor-and-par-notation. -/
def parHom {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    X₁ ⅋ X₂ ⟶ Y₁ ⅋ Y₂ :=
  (HasPar.parMonoidal (C := C)).tensorHom f g

@[inherit_doc] scoped infixr:70 " ⅋ₘ " => parHom

/-- The associator `(X ⅋ Y) ⅋ Z ≅ X ⅋ (Y ⅋ Z)` of the par.
See more: Selinger, A survey of graphical languages for monoidal categories, §9, p.58.
Catalogue: qt-not-tensor-and-par-notation. -/
def parAssociator (X Y Z : C) : (X ⅋ Y) ⅋ Z ≅ X ⅋ (Y ⅋ Z) :=
  (HasPar.parMonoidal (C := C)).associator X Y Z

/-- The left unitor `⊥ ⅋ X ≅ X` of the par.
See more: Selinger, A survey of graphical languages for monoidal categories, §9, p.58.
Catalogue: qt-not-tensor-and-par-notation. -/
def parLeftUnitor (X : C) : parUnit C ⅋ X ≅ X := (HasPar.parMonoidal (C := C)).leftUnitor X

/-- The right unitor `X ⅋ ⊥ ≅ X` of the par.
See more: Selinger, A survey of graphical languages for monoidal categories, §9, p.58.
Catalogue: qt-not-tensor-and-par-notation. -/
def parRightUnitor (X : C) : X ⅋ parUnit C ≅ X := (HasPar.parMonoidal (C := C)).rightUnitor X

/-- A *linearly distributive category* (Cockett–Seely's planar weakly distributive
category): a monoidal category (the tensor `⊗`, unit `𝟙_ C`) with a second monoidal structure
(the par `⅋`, unit `⊥`, an instance parameter `[HasPar C]`) and natural linear distributions
`δL : X ⊗ (Y ⅋ Z) ⟶ (X ⊗ Y) ⅋ Z` and
`δR : (X ⅋ Y) ⊗ Z ⟶ X ⅋ (Y ⊗ Z)`, subject to the four unit, four associativity and
two mixed coherence laws. They are not required to be invertible:
`(X ⊗ Y) ⅋ Z ⟶ X ⊗ (Y ⅋ Z)` need not exist. The par is a parameter and not a parent,
so that `⊗` in the fields is the tensor of the `MonoidalCategory C` instance.
See more: Selinger, A survey of graphical languages for monoidal categories, §9, p.58,
prose (axioms from Cockett–Seely, Weakly distributive categories, JPAA 114 (1997), §2).
Catalogue: qt-def-linearly-distributive-category. -/
class LinearlyDistributiveCategory (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [HasPar C] where
  /-- The left linear distribution `δL`. -/
  distL (X Y Z : C) : X ⊗ (Y ⅋ Z) ⟶ (X ⊗ Y) ⅋ Z
  /-- The right linear distribution `δR`. -/
  distR (X Y Z : C) : (X ⅋ Y) ⊗ Z ⟶ X ⅋ (Y ⊗ Z)
  distL_natural {X X' Y Y' Z Z' : C} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (f ⊗ₘ (g ⅋ₘ h)) ≫ distL X' Y' Z' = distL X Y Z ≫ ((f ⊗ₘ g) ⅋ₘ h)
  distR_natural {X X' Y Y' Z Z' : C} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    ((f ⅋ₘ g) ⊗ₘ h) ≫ distR X' Y' Z' = distR X Y Z ≫ (f ⅋ₘ (g ⊗ₘ h))
  distL_leftUnitor (Y Z : C) :
    distL (𝟙_ C) Y Z ≫ ((λ_ Y).hom ⅋ₘ 𝟙 Z) = (λ_ (Y ⅋ Z)).hom
  distL_parRightUnitor (X Y : C) :
    distL X Y (parUnit C) ≫ (parRightUnitor (X ⊗ Y)).hom = X ◁ (parRightUnitor Y).hom
  distR_rightUnitor (X Y : C) :
    distR X Y (𝟙_ C) ≫ (𝟙 X ⅋ₘ (ρ_ Y).hom) = (ρ_ (X ⅋ Y)).hom
  distR_parLeftUnitor (Y Z : C) :
    distR (parUnit C) Y Z ≫ (parLeftUnitor (Y ⊗ Z)).hom = (parLeftUnitor Y).hom ▷ Z
  distL_associator (W X Y Z : C) : distL (W ⊗ X) Y Z ≫ ((α_ W X Y).hom ⅋ₘ 𝟙 Z) =
    (α_ W X (Y ⅋ Z)).hom ≫ (W ◁ distL X Y Z) ≫ distL W (X ⊗ Y) Z
  distL_parAssociator (W X Y Z : C) : (W ◁ (parAssociator X Y Z).hom) ≫ distL W X (Y ⅋ Z) =
    distL W (X ⅋ Y) Z ≫ (distL W X Y ⅋ₘ 𝟙 Z) ≫ (parAssociator (W ⊗ X) Y Z).hom
  distR_associator (W X Y Z : C) : (distR W X Y ▷ Z) ≫ distR W (X ⊗ Y) Z ≫
    (𝟙 W ⅋ₘ (α_ X Y Z).hom) = (α_ (W ⅋ X) Y Z).hom ≫ distR W X (Y ⊗ Z)
  distR_parAssociator (W X Y Z : C) : ((parAssociator W X Y).inv ▷ Z) ≫ distR (W ⅋ X) Y Z =
    distR W (X ⅋ Y) Z ≫ (𝟙 W ⅋ₘ distR X Y Z) ≫ (parAssociator W X (Y ⊗ Z)).inv
  distL_distR (W X Y Z : C) :
    (α_ W (X ⅋ Y) Z).hom ≫ (W ◁ distR X Y Z) ≫ distL W X (Y ⊗ Z) =
      (distL W X Y ▷ Z) ≫ distR (W ⊗ X) Y Z
  distR_distL (W X Y Z : C) : distL (W ⅋ X) Y Z ≫ (distR W X Y ⅋ₘ 𝟙 Z) ≫
    (parAssociator W (X ⊗ Y) Z).hom = distR W X (Y ⅋ Z) ≫ (𝟙 W ⅋ₘ distL X Y Z)

end CategoryTheory

/-- Object terms of the two-tensor graphical language: formulas of multiplicative linear logic
over atoms `α`, with tensor, par and their units.
See more: Selinger, A survey of graphical languages for monoidal categories, §9, pp.58-59.
Catalogue: qt-con-graphical-tensor-and-par-nodes-and-diagram-equivalence-for-t. -/
inductive TwoTensorFormula (α : Type u) : Type u
  | atom (a : α)
  | one
  | bot
  | tensor (A B : TwoTensorFormula α)
  | par (A B : TwoTensorFormula α)
  deriving DecidableEq

/-- The links (nodes) of the two-tensor graphical language: tensor and par introduction (two
wires in, one out) and elimination (one in, two out), unit links (`1` introduced from nothing and
absorbed into a wire `A`, `⊥` split off a wire `A` and eliminated into nothing), and boxes for
generators `f : β`.
See more: Selinger, A survey of graphical languages for monoidal categories, §9, pp.58-59.
Catalogue: qt-con-graphical-tensor-and-par-nodes-and-diagram-equivalence-for-t. -/
inductive TwoTensorLink (α : Type u) (β : Type w) : Type (max u w)
  | tensorIntro (A B : TwoTensorFormula α)
  | tensorElim (A B : TwoTensorFormula α)
  | parIntro (A B : TwoTensorFormula α)
  | parElim (A B : TwoTensorFormula α)
  | oneIntro
  | oneElim (A : TwoTensorFormula α)
  | botIntro (A : TwoTensorFormula α)
  | botElim
  | box (f : β)
  deriving DecidableEq

namespace TwoTensorLink

variable {α : Type u} {β : Type w}
  (σ : β → List (TwoTensorFormula α) × List (TwoTensorFormula α))

open TwoTensorFormula in
/-- The input and output labels of a link, in port order; a box `f` has the types `σ f`.
See more: Selinger, A survey of graphical languages for monoidal categories, §9, pp.58-59.
Catalogue: qt-con-graphical-tensor-and-par-nodes-and-diagram-equivalence-for-t. -/
def ports : TwoTensorLink α β → List (TwoTensorFormula α) × List (TwoTensorFormula α)
  | tensorIntro A B => ([A, B], [tensor A B])
  | tensorElim A B => ([tensor A B], [A, B])
  | parIntro A B => ([A, B], [par A B])
  | parElim A B => ([par A B], [A, B])
  | oneIntro => ([], [one])
  | oneElim A => ([A, one], [A])
  | botIntro A => ([A], [A, bot])
  | botElim => ([bot], [])
  | box f => σ f

/-- The switch links of the correctness criterion with their outputs switched: tensor
eliminations (a tensor on the left is a par on the right).
See more: Selinger, A survey of graphical languages for monoidal categories, §9, p.59.
Catalogue: qt-def-proof-net. -/
def switchesOutputs : TwoTensorLink α β → Bool
  | tensorElim _ _ => true
  | _ => false

/-- The switch links with their inputs switched: par introductions.
See more: Selinger, A survey of graphical languages for monoidal categories, §9, p.59.
Catalogue: qt-def-proof-net. -/
def switchesInputs : TwoTensorLink α β → Bool
  | parIntro _ _ => true
  | _ => false

end TwoTensorLink

/-- A (two-sided) circuit of the two-tensor graphical language: finitely many links and wires,
each wire labelled by a formula and leaving at most one output port and entering at most one input
port (a wire with no source is an input of the circuit, one with no target an output), every port
of every link occupied by exactly one wire of the right label. The boundary is unordered and no
planarity is imposed.
See more: Selinger, A survey of graphical languages for monoidal categories, §9, pp.58-59.
Catalogue: qt-con-graphical-tensor-and-par-nodes-and-diagram-equivalence-for-t. -/
structure TwoTensorCircuit {α : Type u} {β : Type w}
    (σ : β → List (TwoTensorFormula α) × List (TwoTensorFormula α)) where
  Node : Type
  Wire : Type
  [finiteNode : Finite Node]
  [finiteWire : Finite Wire]
  kind : Node → TwoTensorLink α β
  label : Wire → TwoTensorFormula α
  /-- The link and output port a wire leaves, if any (none: an input of the circuit). -/
  src : Wire → Option (Node × ℕ)
  /-- The link and input port a wire enters, if any. -/
  tgt : Wire → Option (Node × ℕ)
  src_injective : ∀ v w, ∀ p ∈ src v, src w = some p → v = w
  tgt_injective : ∀ v w, ∀ p ∈ tgt v, tgt w = some p → v = w
  src_label : ∀ w, ∀ p ∈ src w, ((kind p.1).ports σ).2[p.2]? = some (label w)
  tgt_label : ∀ w, ∀ p ∈ tgt w, ((kind p.1).ports σ).1[p.2]? = some (label w)
  src_full : ∀ n, ∀ i < ((kind n).ports σ).2.length, ∃ w, src w = some (n, i)
  tgt_full : ∀ n, ∀ i < ((kind n).ports σ).1.length, ∃ w, tgt w = some (n, i)

namespace TwoTensorCircuit

variable {α : Type u} {β : Type w}
  {σ : β → List (TwoTensorFormula α) × List (TwoTensorFormula α)}

/-- An isomorphism of circuits: bijections of links and wires preserving kinds, labels, ports.
See more: Selinger, A survey of graphical languages for monoidal categories, §9, pp.58-59.
Catalogue: qt-con-graphical-tensor-and-par-nodes-and-diagram-equivalence-for-t. -/
def Iso (D D' : TwoTensorCircuit σ) : Prop :=
  ∃ (ν : D.Node ≃ D'.Node) (ω : D.Wire ≃ D'.Wire), (∀ x, D'.kind (ν x) = D.kind x) ∧
    (∀ v, D'.label (ω v) = D.label v) ∧
    (∀ v, D'.src (ω v) = (D.src v).map (Prod.map ν id)) ∧
    ∀ v, D'.tgt (ω v) = (D.tgt v).map (Prod.map ν id)

/-- One *cut-elimination* step `D ⟶ D'`: a tensor (resp. par) introduction `n` whose output wire
`w` is the input of a tensor (resp. par) elimination `m` on the same formulas is removed together
with `m` and `w`, and the wire entering port `i` of `n` is joined to the wire leaving port `i` of
`m` (it keeps its source and takes over the target of the latter); `D'` is the result up to
renaming of links and wires.
See more: Selinger, A survey of graphical languages for monoidal categories, §9, pp.58-59.
Catalogue: qt-con-graphical-tensor-and-par-nodes-and-diagram-equivalence-for-t. -/
def CutStep (D D' : TwoTensorCircuit σ) : Prop :=
  ∃ (n m : D.Node) (w : D.Wire) (A B : TwoTensorFormula α),
    ((D.kind n = .tensorIntro A B ∧ D.kind m = .tensorElim A B) ∨
      (D.kind n = .parIntro A B ∧ D.kind m = .parElim A B)) ∧
    D.src w = some (n, 0) ∧ D.tgt w = some (m, 0) ∧
    ∃ (ν : D'.Node ≃ {x // x ≠ n ∧ x ≠ m})
      (ω : D'.Wire ≃ {v // v ≠ w ∧ (D.src v).map Prod.fst ≠ some m}),
      (∀ x, D'.kind x = D.kind (ν x)) ∧ (∀ v, D'.label v = D.label (ω v)) ∧
      (∀ v, (D'.src v).map (fun p => ((ν p.1).1, p.2)) = D.src (ω v)) ∧
      (∀ v, (∀ i : Fin 2, D.tgt (ω v) ≠ some (n, (i : ℕ))) →
        (D'.tgt v).map (fun p => ((ν p.1).1, p.2)) = D.tgt (ω v)) ∧
      ∀ (i : Fin 2) v y, D.tgt (ω v) = some (n, (i : ℕ)) → D.src y = some (m, (i : ℕ)) →
        (D'.tgt v).map (fun p => ((ν p.1).1, p.2)) = D.tgt y

/-- The link the tail of wire `v` is attached to in the switching `s`: the link it leaves, unless
that is a tensor elimination and `v` leaves its port `s n` (detached); none for an input wire.
See more: Selinger, A survey of graphical languages for monoidal categories, §9, p.59.
Catalogue: qt-def-proof-net. -/
def tailLink (D : TwoTensorCircuit σ) (s : D.Node → Fin 2) (v : D.Wire) : Option D.Node :=
  (D.src v).bind fun p => if (D.kind p.1).switchesOutputs ∧ p.2 = s p.1 then none else some p.1

/-- The link the head of wire `v` is attached to in the switching `s`: the link it enters, unless
that is a par introduction and `v` enters its port `s n` (detached); none for an output wire.
See more: Selinger, A survey of graphical languages for monoidal categories, §9, p.59.
Catalogue: qt-def-proof-net. -/
def headLink (D : TwoTensorCircuit σ) (s : D.Node → Fin 2) (v : D.Wire) : Option D.Node :=
  (D.tgt v).bind fun p => if (D.kind p.1).switchesInputs ∧ p.2 = s p.1 then none else some p.1

/-- The *switching graph* of a circuit for a switching `s` (a choice of port `0` or `1` at every
switch link): vertices are the links and the two halves (`false` the tail, `true` the head) of
every wire; the two halves of a wire are adjacent, and each half is adjacent to the link it is
attached to (`tailLink`, `headLink`).
See more: Selinger, A survey of graphical languages for monoidal categories, §9, p.59,
prose (Girard's criterion in the Danos–Regnier form).
Catalogue: qt-def-proof-net. -/
def switchingGraph (D : TwoTensorCircuit σ) (s : D.Node → Fin 2) :
    SimpleGraph (D.Node ⊕ Bool × D.Wire) :=
  SimpleGraph.fromRel fun x y => ∃ v, (x = .inr (false, v) ∧ y = .inr (true, v)) ∨
    (x = .inr (false, v) ∧ (D.tailLink s v).map .inl = some y) ∨
    (x = .inr (true, v) ∧ (D.headLink s v).map .inl = some y)

/-- A *proof net*: a unit-free, box-free circuit (only tensor and par links) satisfying the
correctness criterion: every switching graph is a tree (connected and acyclic).
See more: Selinger, A survey of graphical languages for monoidal categories, §9, p.59,
prose (Girard's criterion for unit-free multiplicative linear logic, Danos–Regnier form).
Catalogue: qt-def-proof-net. -/
def IsProofNet (D : TwoTensorCircuit σ) : Prop :=
  (∀ n, ∃ A B,
      D.kind n ∈ [.tensorIntro A B, .tensorElim A B, .parIntro A B, .parElim A B]) ∧
    ∀ s, (D.switchingGraph s).IsTree

end TwoTensorCircuit
