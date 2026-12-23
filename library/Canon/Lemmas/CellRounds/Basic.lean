import Mathlib.AlgebraicTopology.RelativeCellComplex.Basic
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.MorphismProperty.Composition

/-!
# Cell complexes with countably many rounds of cells

For a family `g` of maps, a relative cell complex of shape `ℕ` attaches cells of the form `g a` in
rounds numbered by the natural numbers.

* `CellRounds.cons`: a round of cells may be put in front of a complex.
* `CellRounds.nonempty_of_multiplicativeClosure`: finitely many rounds of cells give a complex.
-/

universe w v u t

open CategoryTheory Limits HomotopicalAlgebra

noncomputable section

namespace CellRounds

variable {C : Type u} [Category.{v} C] {α : Type t} {A B : α → C} {g : ∀ a, A a ⟶ B a}

/-- An isomorphism attaches no cells. -/
def attachNone (g : ∀ a, A a ⟶ B a) {I : C} (hI : IsInitial I) {X Y : C} (f : X ⟶ Y)
    (hf : IsIso f) : AttachCells.{w} g f where
  ι := PEmpty
  π := PEmpty.elim
  cofan₁ := Cofan.mk I fun i => i.elim
  cofan₂ := Cofan.mk I fun i => i.elim
  isColimit₁ := Cofan.IsColimit.mk _ (fun s => hI.to s.pt) (fun _ i => i.elim)
    fun _ _ _ => hI.hom_ext _ _
  isColimit₂ := Cofan.IsColimit.mk _ (fun s => hI.to s.pt) (fun _ i => i.elim)
    fun _ _ _ => hI.hom_ext _ _
  m := 𝟙 I
  hm i := i.elim
  g₁ := hI.to X
  g₂ := hI.to Y
  isPushout := by
    change IsPushout (hI.to X) (𝟙 I) f (hI.to Y)
    exact IsPushout.of_vert_isIso ⟨hI.hom_ext _ _⟩

/-- A single cell is attached along a pushout square. -/
def attachOne (a : α) {X Y : C} {h : A a ⟶ X} {f : X ⟶ Y} {c : B a ⟶ Y}
    (sq : IsPushout h (g a) f c) : AttachCells.{w} g f where
  ι := PUnit
  π _ := a
  cofan₁ := Cofan.mk _ fun _ => 𝟙 _
  cofan₂ := Cofan.mk _ fun _ => 𝟙 _
  isColimit₁ := Cofan.IsColimit.mk _ (fun s => s.inj PUnit.unit) (fun _ _ => Category.id_comp _)
    fun _ m hm => (Category.id_comp m).symm.trans (hm PUnit.unit)
  isColimit₂ := Cofan.IsColimit.mk _ (fun s => s.inj PUnit.unit) (fun _ _ => Category.id_comp _)
    fun _ m hm => (Category.id_comp m).symm.trans (hm PUnit.unit)
  m := g a
  hm _ := (Category.id_comp _).trans (Category.comp_id _).symm
  g₁ := h
  g₂ := c
  isPushout := sq

/-- A complex from a sequence of rounds of cells. -/
def ofSequence {X : ℕ → C} (f : ∀ n, X n ⟶ X (n + 1)) (h : ∀ n, AttachCells.{w} g (f n)) {Y : C}
    (s : Functor.ofSequence f ⟶ (Functor.const ℕ).obj Y) (hs : IsColimit (Cocone.mk Y s)) :
    RelativeCellComplex.{w} (fun _ : ℕ => g) (s.app 0) where
  F := Functor.ofSequence f
  isoBot := Iso.refl _
  isWellOrderContinuous := inferInstance
  incl := s
  isColimit := hs
  fac := Category.id_comp _
  attachCells n _ := (h n).ofArrowIso
    (eqToIso (congrArg Arrow.mk (Functor.ofSequence_map_homOfLE_succ f n).symm))

section Cons

variable {X X' Y : C} (f₀ : X ⟶ X') {f : X' ⟶ Y} (c : RelativeCellComplex.{w} (fun _ : ℕ => g) f)

variable (X) in
/-- The stages of a complex with a further round in front. -/
def consObj : ℕ → C
  | 0 => X
  | n + 1 => c.F.obj n

/-- The steps of a complex with a further round in front. -/
def consStep : ∀ n, consObj X c n ⟶ consObj X c (n + 1)
  | 0 => f₀ ≫ c.isoBot.inv
  | n + 1 => c.F.map (homOfLE (Nat.le_succ n))

/-- The stages of a complex with a further round in front map to the complex. -/
def consIncl : ∀ n, consObj X c n ⟶ Y
  | 0 => f₀ ≫ f
  | n + 1 => c.incl.app n

theorem consStep_consIncl : ∀ n, consStep f₀ c n ≫ consIncl f₀ c (n + 1) = consIncl f₀ c n
  | 0 => (Category.assoc _ _ _).trans (congrArg (f₀ ≫ ·) c.fac)
  | n + 1 => (c.incl.naturality (homOfLE (Nat.le_succ n))).trans (Category.comp_id _)

/-- The cocone of a complex with a further round in front. -/
def consCocone : Functor.ofSequence (consStep f₀ c) ⟶ (Functor.const ℕ).obj Y :=
  NatTrans.ofSequence (consIncl f₀ c) fun n =>
    (congrArg (· ≫ consIncl f₀ c (n + 1))
      (Functor.ofSequence_map_homOfLE_succ (consStep f₀ c) n)).trans
        ((consStep_consIncl f₀ c n).trans (Category.comp_id _).symm)

/-- A cocone under the stages with a further round in front restricts to the stages. -/
def consTail (s : Cocone (Functor.ofSequence (consStep f₀ c))) : Cocone c.F :=
  Cocone.mk s.pt (NatTrans.ofSequence (fun n => s.ι.app (n + 1)) fun n => by
    have h := s.w (homOfLE (Nat.le_add_right (n + 1) 1))
    rw [Functor.ofSequence_map_homOfLE_succ] at h
    exact h.trans (Category.comp_id _).symm)

/-- The complex with a further round in front is the colimit of its stages. -/
def isColimitConsCocone : IsColimit (Cocone.mk Y (consCocone f₀ c)) where
  desc s := c.isColimit.desc (consTail f₀ c s)
  fac s n := by
    have h (n : ℕ) : c.incl.app n ≫ c.isColimit.desc (consTail f₀ c s) = s.ι.app (n + 1) :=
      c.isColimit.fac (consTail f₀ c s) n
    rcases n with _ | n
    · have h0 : consStep f₀ c 0 ≫ s.ι.app 1 = s.ι.app 0 := by
        have h := s.w (homOfLE (Nat.le_add_right 0 1))
        rwa [Functor.ofSequence_map_homOfLE_succ] at h
      refine Eq.trans ?_ h0
      rw [← h 0]
      exact (congrArg (· ≫ _) (consStep_consIncl f₀ c 0)).symm.trans (Category.assoc _ _ _)
    · exact h n
  uniq s m hm := c.isColimit.hom_ext fun n =>
    (hm (n + 1)).trans (c.isColimit.fac (consTail f₀ c s) n).symm

variable {f₀} in
/-- A round of cells may be put in front of a complex. -/
def cons (a : AttachCells.{w} g f₀) : RelativeCellComplex.{w} (fun _ : ℕ => g) (f₀ ≫ f) :=
  ofSequence (consStep f₀ c)
    (fun
      | 0 => a.ofArrowIso (Arrow.isoMk (Iso.refl _) c.isoBot.symm (Category.id_comp _))
      | n + 1 => c.attachCells n (not_isMax n))
    (consCocone f₀ c) (isColimitConsCocone f₀ c)

end Cons

/-- The complex without cells. -/
def refl (g : ∀ a, A a ⟶ B a) {I : C} (hI : IsInitial I) (X : C) :
    RelativeCellComplex.{w} (fun _ : ℕ => g) (𝟙 X) where
  F := (Functor.const ℕ).obj X
  isoBot := Iso.refl _
  isWellOrderContinuous := inferInstance
  incl := 𝟙 _
  isColimit :=
    { desc := fun s => s.ι.app 0
      fac := fun s n => by
        have h := s.ι.naturality (homOfLE (Nat.zero_le n))
        dsimp at h ⊢
        simpa using h.symm
      uniq := fun s m hm => by simpa using hm 0 }
  fac := Category.id_comp _
  attachCells n _ := attachNone g hI _ (inferInstanceAs (IsIso (𝟙 X)))

/-- The maps that attach a round of cells. -/
def rounds (g : ∀ a, A a ⟶ B a) : MorphismProperty C := fun _ _ f =>
  Nonempty (AttachCells.{w} g f)

/-- **Finitely many rounds of cells give a complex.** -/
theorem nonempty_of_multiplicativeClosure {I : C} (hI : IsInitial I) {X Y : C} {f : X ⟶ Y}
    (hf : (rounds.{w} g).multiplicativeClosure f) :
    Nonempty (RelativeCellComplex.{w} (fun _ : ℕ => g) f) := by
  suffices ∀ {Z : C} (f' : Y ⟶ Z), Nonempty (RelativeCellComplex.{w} (fun _ : ℕ => g) f') →
      Nonempty (RelativeCellComplex.{w} (fun _ : ℕ => g) (f ≫ f')) by
    simpa using this (𝟙 Y) ⟨refl g hI Y⟩
  induction hf with
  | of f h => exact fun f' ⟨c⟩ => ⟨cons c h.some⟩
  | id X => exact fun f' ⟨c⟩ => ⟨by rwa [Category.id_comp]⟩
  | comp_of f k _ h ih =>
    intro Z f' ⟨c⟩
    rw [Category.assoc]
    exact ih _ ⟨cons c h.some⟩

end CellRounds
