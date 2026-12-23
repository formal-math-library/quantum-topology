/-
The cells of a 2-globular set by their boundaries, and its maps to the cells of a bicategory.
-/
import Canon.Lemmas.ComplementaryLemmas.StrictSymBicat.Evaluation

/-!
# Cells of 2-globular sets

* `ComplementaryLemmas.CellTypes.ofGlobular`: the cells of a 2-globular set, sorted by their boundaries.
-/

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace ComplementaryLemmas

/-- The globe of dimension 0. -/
abbrev globe₀ : (GlobeCategory 2)ᵒᵖ := op ⟨0, Nat.zero_le 2⟩

/-- The globe of dimension 1. -/
abbrev globe₁ : (GlobeCategory 2)ᵒᵖ := op ⟨1, Nat.le_succ 1⟩

/-- The globe of dimension 2. -/
abbrev globe₂ : (GlobeCategory 2)ᵒᵖ := op ⟨2, le_rfl⟩

/-- The face maps between globes. -/
abbrev face₁₀ (s : Bool) : globe₁ ⟶ globe₀ := Quiver.Hom.op (.face (Nat.lt_succ_self 0) s)

/-- The face maps between globes. -/
abbrev face₂₁ (s : Bool) : globe₂ ⟶ globe₁ := Quiver.Hom.op (.face (Nat.lt_succ_self 1) s)

/-- The cells of a 2-globular set, sorted by their boundaries. -/
def CellTypes.ofGlobular (Q : GlobularSet 2) : CellTypes where
  Obj := Q.obj globe₀
  Hom a b := {x : Q.obj globe₁ // Q.map (face₁₀ false) x = a ∧ Q.map (face₁₀ true) x = b}
  Hom₂ f g := {y : Q.obj globe₂ // Q.map (face₂₁ false) y = f.1 ∧ Q.map (face₂₁ true) y = g.1}

section Cast

variable {B : Type} [Bicategory.{0, 0} B]

/-- The 1-cell of a bicategory given by a cell with known boundary. -/
def homOfCell {a b : B} (c : Σ a b : B, a ⟶ b) (ha : c.1 = a) (hb : c.2.1 = b) : a ⟶ b :=
  cast (congrArg₂ (fun a b => a ⟶ b) ha hb) c.2.2

theorem cell₁_homOfCell {a b : B} (c : Σ a b : B, a ⟶ b) (ha : c.1 = a) (hb : c.2.1 = b) :
    cell₁ (homOfCell c ha hb) = c := by
  obtain ⟨_, _, f⟩ := c
  subst ha hb
  rfl

/-- The 2-cell of a bicategory given by a cell with known boundary. -/
def hom₂OfCell {a b : B} {f g : a ⟶ b} (c : Σ (a b : B) (f g : a ⟶ b), f ⟶ g)
    (hf : (⟨c.1, c.2.1, c.2.2.1⟩ : Σ a b : B, a ⟶ b) = cell₁ f)
    (hg : (⟨c.1, c.2.1, c.2.2.2.1⟩ : Σ a b : B, a ⟶ b) = cell₁ g) : f ⟶ g :=
  cast (by
    obtain ⟨a', b', f', g', η⟩ := c
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 hf
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h)
    obtain rfl := eq_of_heq h
    obtain ⟨-, h⟩ := Sigma.mk.inj_iff.1 hg
    obtain ⟨-, h⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h)
    obtain rfl := eq_of_heq h
    rfl) c.2.2.2.2

theorem cell₂_hom₂OfCell {a b : B} {f g : a ⟶ b} (c : Σ (a b : B) (f g : a ⟶ b), f ⟶ g)
    (hf : (⟨c.1, c.2.1, c.2.2.1⟩ : Σ a b : B, a ⟶ b) = cell₁ f)
    (hg : (⟨c.1, c.2.1, c.2.2.2.1⟩ : Σ a b : B, a ⟶ b) = cell₁ g) :
    cell₂ (hom₂OfCell c hf hg) = c := by
  obtain ⟨a', b', f', g', η⟩ := c
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 hf
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h)
  obtain rfl := eq_of_heq h
  obtain ⟨-, h⟩ := Sigma.mk.inj_iff.1 hg
  obtain ⟨-, h⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h)
  obtain rfl := eq_of_heq h
  rfl

end Cast

namespace CellTypes

variable {Q : GlobularSet 2} {N : SymmetricMonoidalBicat.{0, 0, 0}}

section Boundary

variable (m : Q ⟶ toGlobularSet N.carrier)

/-- The value of an object. -/
def app₀ (a : Q.obj globe₀) : N.carrier := m.app globe₀ a

/-- The value of a 1-cell, with its boundary. -/
def app₁ (x : Q.obj globe₁) : Σ a b : N.carrier, a ⟶ b := m.app globe₁ x

/-- The value of a 2-cell, with its boundary. -/
def app₂ (y : Q.obj globe₂) : Σ (a b : N.carrier) (f g : a ⟶ b), f ⟶ g := m.app globe₂ y

theorem source_app₁ (x : Q.obj globe₁) : (app₁ m x).1 = app₀ m (Q.map (face₁₀ false) x) := by
  have h := NatTrans.naturality_apply m (face₁₀ false) x
  exact h.symm

theorem target_app₁ (x : Q.obj globe₁) : (app₁ m x).2.1 = app₀ m (Q.map (face₁₀ true) x) := by
  have h := NatTrans.naturality_apply m (face₁₀ true) x
  exact h.symm

theorem source_app₂ (y : Q.obj globe₂) :
    cell₁ (app₂ m y).2.2.1 = app₁ m (Q.map (face₂₁ false) y) := by
  have h := NatTrans.naturality_apply m (face₂₁ false) y
  exact h.symm

theorem target_app₂ (y : Q.obj globe₂) :
    cell₁ (app₂ m y).2.2.2.1 = app₁ m (Q.map (face₂₁ true) y) := by
  have h := NatTrans.naturality_apply m (face₂₁ true) y
  exact h.symm

end Boundary

/-- A map from a 2-globular set to the cells of a symmetric monoidal bicategory, as values for
its cells sorted by their boundaries. -/
def Map.ofGlobularMap (m : Q ⟶ toGlobularSet N.carrier) : (ofGlobular Q).Map (.ofBicat N) where
  obj a := app₀ m a
  map x := homOfCell (app₁ m x.1) ((source_app₁ m x.1).trans (congrArg (app₀ m) x.2.1))
    ((target_app₁ m x.1).trans (congrArg (app₀ m) x.2.2))
  map₂ y := hom₂OfCell (app₂ m y.1)
    ((source_app₂ m y.1).trans ((congrArg (app₁ m) y.2.1).trans (cell₁_homOfCell _ _ _).symm))
    ((target_app₂ m y.1).trans ((congrArg (app₁ m) y.2.2).trans (cell₁_homOfCell _ _ _).symm))

end CellTypes

end ComplementaryLemmas
