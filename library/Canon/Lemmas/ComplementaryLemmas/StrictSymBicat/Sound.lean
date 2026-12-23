/-
Operations that satisfy every equation that holds in all symmetric monoidal bicategories give a
symmetric monoidal bicategory.
-/
import Canon.Lemmas.ComplementaryLemmas.StrictSymBicat.FreeAxioms

/-!
# Sound operations

* `ComplementaryLemmas.SymCell.letters`: a structure 2-cell at generating cells.
* `ComplementaryLemmas.SymOps.IsSound`: the operations satisfy every equation that holds in all symmetric
  monoidal bicategories.
* `ComplementaryLemmas.SymOps.IsSound.isLawful`: then they satisfy the laws of a symmetric monoidal
  bicategory. Each law is the value of the law of the free symmetric monoidal bicategory.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace ComplementaryLemmas

/-- A structure 2-cell with its arguments replaced by generating cells. -/
noncomputable def SymCell.letters {O : SymOps₁} {Z : CellTypes} (E₀ : O.Obj → Z.Obj)
    (E₁ : ∀ {a b : O.Obj}, O.Hom a b → Z.Hom (E₀ a) (E₀ b)) {a b : O.Obj} {f g : O.Hom a b}
    (x : SymCell O f g) : Σ (a b : Z.Word) (p q : Z.Path₁ a b), SymCell Z.ops₁ p q :=
  let o (a : O.Obj) : Z.Word := .of (E₀ a)
  let m {a b : O.Obj} (f : O.Hom a b) : Z.Path₁ (o a) (o b) := .of (E₁ f)
  SymCell.rec (O := O)
    (motive := @fun _ _ _ _ _ => Σ (a b : Z.Word) (p q : Z.Path₁ a b), SymCell Z.ops₁ p q)
    (fun f g h => ⟨_, _, _, _, .assoc (m f) (m g) (m h)⟩)
    (fun f => ⟨_, _, _, _, .leftUnit (m f)⟩) (fun f => ⟨_, _, _, _, .rightUnit (m f)⟩)
    (fun a b => ⟨_, _, _, _, .tensorId (o a) (o b)⟩)
    (fun f f' g g' => ⟨_, _, _, _, .tensorComp (m f) (m f') (m g) (m g')⟩)
    (fun f g h => ⟨_, _, _, _, .assocNat (m f) (m g) (m h)⟩)
    (fun f g h => ⟨_, _, _, _, .assocInvNat (m f) (m g) (m h)⟩)
    (fun a b c => ⟨_, _, _, _, .assocUnit (o a) (o b) (o c)⟩)
    (fun a b c => ⟨_, _, _, _, .assocCounit (o a) (o b) (o c)⟩)
    (fun f => ⟨_, _, _, _, .leftNat (m f)⟩) (fun f => ⟨_, _, _, _, .leftInvNat (m f)⟩)
    (fun a => ⟨_, _, _, _, .leftUnit₂ (o a)⟩) (fun a => ⟨_, _, _, _, .leftCounit (o a)⟩)
    (fun f => ⟨_, _, _, _, .rightNat (m f)⟩) (fun f => ⟨_, _, _, _, .rightInvNat (m f)⟩)
    (fun a => ⟨_, _, _, _, .rightUnit₂ (o a)⟩) (fun a => ⟨_, _, _, _, .rightCounit (o a)⟩)
    (fun f g => ⟨_, _, _, _, .braidNat (m f) (m g)⟩)
    (fun f g => ⟨_, _, _, _, .braidInvNat (m f) (m g)⟩)
    (fun a b => ⟨_, _, _, _, .braidUnit (o a) (o b)⟩)
    (fun a b => ⟨_, _, _, _, .braidCounit (o a) (o b)⟩)
    (fun a b c d => ⟨_, _, _, _, .pentagonator (o a) (o b) (o c) (o d)⟩)
    (fun a b => ⟨_, _, _, _, .lambda (o a) (o b)⟩) (fun a b => ⟨_, _, _, _, .mu (o a) (o b)⟩)
    (fun a b => ⟨_, _, _, _, .rho (o a) (o b)⟩)
    (fun a b c => ⟨_, _, _, _, .hexR (o a) (o b) (o c)⟩)
    (fun a b c => ⟨_, _, _, _, .hexS (o a) (o b) (o c)⟩)
    (fun a b => ⟨_, _, _, _, .syllepsis (o a) (o b)⟩) x

namespace SymOps

open CellTypes

variable (D : SymOps)

/-- The cells of the operations. -/
abbrev cellTypes : CellTypes := ⟨D.Obj, D.Hom, D.Hom₂⟩

/-- Each cell as its own value. -/
def self : D.cellTypes.Map D := ⟨fun a => a, fun f => f, fun η => η⟩

/-- The operations satisfy every equation that holds in all symmetric monoidal bicategories. -/
def IsSound : Prop :=
  ∀ ⦃a b : D.cellTypes.Word⦄ ⦃f g : D.cellTypes.Path₁ a b⦄ (p q : D.cellTypes.Path₂ f g),
    Rel p q → D.self.eval₂ p = D.self.eval₂ q

variable {D} (h : D.IsSound)

namespace IsSound

/-- The value of a class of formal composites of 2-cells. -/
noncomputable def value {a b : D.cellTypes.Word} {f g : D.cellTypes.Path₁ a b}
    (x : D.cellTypes.freeOps.Hom₂ f g) : D.Hom₂ (D.self.eval₁ f) (D.self.eval₁ g) :=
  Quot.lift D.self.eval₂ (@h a b f g) x

/-- A 2-cell as a generating cell. -/
def letter {a b : D.Obj} {f g : D.Hom a b} (η : D.Hom₂ f g) :
    D.cellTypes.freeOps.Hom₂ (.of f) (.of g) :=
  Quot.mk _ (.of η)

include h

/-- Sound operations satisfy the first layer of laws. -/
theorem laws₁ : D.Laws₁ := by
  obtain ⟨k, l⟩ := D.cellTypes.freeOps_laws₁
  have l' {a b : D.Obj} {f g : D.Hom a b} (x : SymCell D.toSymOps₁ f g) :
      D.vcomp (D.cell x) (D.cellInv x) = D.id₂ f ∧ D.vcomp (D.cellInv x) (D.cell x) = D.id₂ g := by
    have e := l (x.letters (Z := D.cellTypes) (fun a => a) fun f => f).2.2.2.2
    replace e := And.intro (congrArg h.value e.1) (congrArg h.value e.2)
    cases x <;> exact e
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, @l'⟩
  · intro _ _ _ _ η
    exact ⟨congrArg h.value (k.1 (letter η)).1, congrArg h.value (k.1 (letter η)).2⟩
  · intro _ _ _ _ _ _ η θ κ
    exact congrArg h.value (k.2.1 (letter η) (letter θ) (letter κ))
  · exact fun _ _ _ _ f g k => l' (.assoc f g k)
  · exact fun _ _ f => ⟨l' (.leftUnit f), l' (.rightUnit f)⟩
  · intro _ _ _ f g
    exact ⟨congrArg h.value (k.2.2.2.2.1 (.of f) (.of g)).1,
      congrArg h.value (k.2.2.2.2.1 (.of f) (.of g)).2⟩
  · intro _ _ _ f _ _ _ η θ
    exact congrArg h.value (k.2.2.2.2.2.1 (.of f) (letter η) (letter θ))
  · intro _ _ _ _ _ _ η θ i
    exact congrArg h.value (k.2.2.2.2.2.2.1 (letter η) (letter θ) (.of i))
  · intro _ _ _ _ η
    exact ⟨congrArg h.value (k.2.2.2.2.2.2.2.1 (letter η)).1,
      congrArg h.value (k.2.2.2.2.2.2.2.1 (letter η)).2⟩
  · intro _ _ _ _ f g _ _ η
    exact congrArg h.value (k.2.2.2.2.2.2.2.2.1 (.of f) (.of g) (letter η))
  · intro _ _ _ _ _ _ η g i
    exact congrArg h.value (k.2.2.2.2.2.2.2.2.2.1 (letter η) (.of g) (.of i))
  · intro _ _ _ _ f _ _ η i
    exact congrArg h.value (k.2.2.2.2.2.2.2.2.2.2.1 (.of f) (letter η) (.of i))
  · intro _ _ _ _ _ _ _ η θ
    exact congrArg h.value (k.2.2.2.2.2.2.2.2.2.2.2.1 (letter η) (letter θ))
  · intro _ _ _ _ _ f g i j
    exact congrArg h.value (k.2.2.2.2.2.2.2.2.2.2.2.2.1 (.of f) (.of g) (.of i) (.of j))
  · intro _ _ _ f g
    exact congrArg h.value (k.2.2.2.2.2.2.2.2.2.2.2.2.2 (.of f) (.of g))

end IsSound

end SymOps

end ComplementaryLemmas
