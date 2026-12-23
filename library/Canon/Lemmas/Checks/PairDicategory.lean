/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.CochainDicategory

/-!
# Labelled dicategory data with many 0-cells

The elements of a type `X` are the 0-cells.  There is one 1-cell from each 0-cell to each, and its
identity is the only 2-cell at it.  The automorphisms of a 2-cell are the integers.  A structure
isomorphism is then an integer that depends on the 0-cells, and a coherence axiom is an equation
between such integers.
-/

noncomputable section

namespace FieldTheoryResults.PairDicategory

open CategoryTheory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory FieldTheoryResults.Dicategory
open FurtherNotions.CochainDicategory
open FieldTheoryResults.BraidedDicategory (category)

/-- Morphisms to a category of elements without automorphisms are equal when they are so on
objects. -/
theorem hom_ext_of_obj {W : ConcreteTwoCategory.cat.{0, 0}.Obj} {Y : Type}
    {f g : W ⟶ category (Labelled Y Unit)} (h : ∀ x, Hom.obj f x = Hom.obj g x) : f = g :=
  hom_eq_of_sigma (Sigma.ext (CategoryTheory.Functor.ext h fun _ _ _ => hom_ext rfl) HEq.rfl)

variable (X : Type)

/-- The 0-cells, the 1-cells and the 2-cells, which are the identities of the 1-cells. -/
abbrev cells : Cells ConcreteTwoCategory.cat.{0, 0} where
  C₀ := category (Labelled X Unit)
  C₁ := category (Labelled (X × X) Unit)
  C₂ := category (Labelled (X × X) ℤ)
  s₀ := ⟨{ obj := fun D => ⟨D.val.1⟩, map := fun f => arrow () (by rw [eq_of_hom f]) }, ⟨⟩⟩
  t₀ := ⟨{ obj := fun D => ⟨D.val.2⟩, map := fun f => arrow () (by rw [eq_of_hom f]) }, ⟨⟩⟩
  s₁ := ⟨{ obj := fun h => ⟨h.val⟩, map := fun f => arrow () (by rw [eq_of_hom f]) }, ⟨⟩⟩
  t₁ := ⟨{ obj := fun h => ⟨h.val⟩, map := fun f => arrow () (by rw [eq_of_hom f]) }, ⟨⟩⟩
  target_source := rfl
  target_target := rfl
  isIso₀ f := (label (lab f) (eq_of_hom f)).isIso_hom
  isIso₁ f := (label (lab f) (eq_of_hom f)).isIso_hom
  fibration₁ D _ _ φ ψ := ⟨D, Iso.refl D, eq_of_hom φ.hom, eq_of_hom ψ.hom, hom_ext rfl,
    hom_ext rfl⟩
  fibration₂ h _ _ φ ψ _ _ := ⟨h, Iso.refl h, eq_of_hom φ.hom, eq_of_hom ψ.hom, hom_ext rfl,
    hom_ext rfl⟩

/-- Composition takes the outer ends, and all other operations do so, too, or change nothing. -/
abbrev operations : Operations ConcreteTwoCategory.cat.{0, 0} where
  toCells := cells X
  id₁ := ⟨{ obj := fun a => ⟨(a.val, a.val)⟩, map := fun f => arrow () (by rw [eq_of_hom f]) }, ⟨⟩⟩
  id₁_source := rfl
  id₁_target := rfl
  hcomp := ⟨{ obj := fun x => ⟨(x.fst.val.1, x.snd.val.2)⟩
              map := fun f => arrow () (by rw [eq_of_hom f.fst, eq_of_hom f.snd]) }, ⟨⟩⟩
  hcomp_source := rfl
  hcomp_target := rfl
  id₂ := ⟨{ obj := fun D => ⟨D.val⟩, map := fun f => arrow 0 (by rw [eq_of_hom f]) }, ⟨⟩⟩
  id₂_source := rfl
  id₂_target := rfl
  vcomp := ⟨{ obj := fun x => ⟨x.fst.val⟩
              map := fun f => arrow (lab f.fst + lab f.snd) (by rw [eq_of_hom f.fst])
              map_comp := fun _ _ => hom_ext (add_add_add_comm _ _ _ _) }, ⟨⟩⟩
  vcomp_source := rfl
  vcomp_target := hom_ext_of_obj fun x => x.eq
  whiskerR := ⟨{ obj := fun x => ⟨(x.fst.val.1, x.snd.val.2)⟩
                 map := fun f => arrow (lab f.fst) (by rw [eq_of_hom f.fst, eq_of_hom f.snd]) }, ⟨⟩⟩
  whiskerR_source := rfl
  whiskerR_target := rfl
  whiskerL := ⟨{ obj := fun x => ⟨(x.fst.val.1, x.snd.val.2)⟩
                 map := fun f => arrow (lab f.snd) (by rw [eq_of_hom f.fst, eq_of_hom f.snd]) }, ⟨⟩⟩
  whiskerL_source := rfl
  whiskerL_target := rfl
  leftId := ⟨{ obj := fun D => ⟨D.val⟩, map := fun f => arrow 0 (by rw [eq_of_hom f]) }, ⟨⟩⟩
  leftId_source := rfl
  leftId_target := rfl
  rightId := ⟨{ obj := fun D => ⟨D.val⟩, map := fun f => arrow 0 (by rw [eq_of_hom f]) }, ⟨⟩⟩
  rightId_source := rfl
  rightId_target := rfl

/-- Integers for the structure isomorphisms, as functions of the 0-cells from left to right. -/
structure Labels where
  (topId bottomId vassoc passL passR : X → X → ℤ := 0)
  (expandR expandL dewhiskerR dewhiskerL switch idExpandL idExpandR flip : X → X → X → ℤ := 0)
  (whiskerAssocR whiskerAssocL whiskerAssocM : X → X → X → X → ℤ := 0)
  (swap : X → ℤ := 0)

variable {X}

/-- The dicategory data with the given labels. -/
abbrev data (s : Labels X) : Transformations ConcreteTwoCategory.cat.{0, 0} where
  toOperations := operations X
  topId h := label (s.topId h.val.1 h.val.2) rfl
  bottomId h := label (s.bottomId h.val.1 h.val.2) rfl
  vassoc h _ _ _ _ := label (s.vassoc h.val.1 h.val.2) rfl
  expandR D E _ := label (s.expandR D.val.1 D.val.2 E.val.2) rfl
  expandL D E _ := label (s.expandL D.val.1 D.val.2 E.val.2) rfl
  dewhiskerR h _ E _ _ := label (s.dewhiskerR h.val.1 h.val.2 E.val.2) rfl
  dewhiskerL D h _ _ _ := label (s.dewhiskerL D.val.1 D.val.2 h.val.2) rfl
  switch h k _ := label (s.switch h.val.1 h.val.2 k.val.2) rfl
  whiskerAssocR h E F _ _ := label (s.whiskerAssocR h.val.1 h.val.2 E.val.2 F.val.2) rfl
  whiskerAssocL D E k _ _ := label (s.whiskerAssocL D.val.1 D.val.2 E.val.2 k.val.2) rfl
  whiskerAssocM D h F _ _ := label (s.whiskerAssocM D.val.1 D.val.2 h.val.2 F.val.2) rfl
  hassoc _ _ _ _ _ := label () rfl
  passL h := label (s.passL h.val.1 h.val.2) rfl
  passR h := label (s.passR h.val.1 h.val.2) rfl
  swap a := label (s.swap a.val) rfl
  idExpandL D E _ := label (s.idExpandL D.val.1 D.val.2 E.val.2) rfl
  idExpandR D E _ := label (s.idExpandR D.val.1 D.val.2 E.val.2) rfl
  flip D E _ := label (s.flip D.val.1 D.val.2 E.val.2) rfl
  topId_source _ := isEqToHom rfl
  topId_target _ := isEqToHom rfl
  bottomId_source _ := isEqToHom rfl
  bottomId_target _ := isEqToHom rfl
  vassoc_source _ _ _ _ _ := isEqToHom rfl
  vassoc_target _ _ _ _ _ := isEqToHom rfl
  expandR_source _ _ _ := isEqToHom rfl
  expandR_target _ _ _ := isEqToHom rfl
  expandL_source _ _ _ := isEqToHom rfl
  expandL_target _ _ _ := isEqToHom rfl
  dewhiskerR_source _ _ _ _ _ := isEqToHom rfl
  dewhiskerR_target _ _ _ _ _ := isEqToHom rfl
  dewhiskerL_source _ _ _ _ _ := isEqToHom rfl
  dewhiskerL_target _ _ _ _ _ := isEqToHom rfl
  switch_source _ _ _ := isEqToHom rfl
  switch_target _ _ _ := isEqToHom rfl
  passL_source _ := isEqToHom rfl
  passL_target _ := isEqToHom rfl
  passR_source _ := isEqToHom rfl
  passR_target _ := isEqToHom rfl
  swap_source _ := isEqToHom rfl
  swap_target _ := isEqToHom rfl
  hassoc_source _ _ _ _ _ := isEqToHom rfl
  hassoc_target _ _ _ _ _ := isEqToHom rfl
  whiskerAssocR_source _ _ _ _ _ := isEqUpTo rfl rfl
  whiskerAssocL_source _ _ _ _ _ := isEqUpTo rfl rfl
  whiskerAssocM_source _ _ _ _ _ := isEqUpTo rfl rfl
  whiskerAssocR_target _ _ _ _ _ := isEqUpTo rfl rfl
  whiskerAssocL_target _ _ _ _ _ := isEqUpTo rfl rfl
  whiskerAssocM_target _ _ _ _ _ := isEqUpTo rfl rfl
  idExpandL_source _ _ _ := isEqUpTo rfl rfl
  idExpandL_target _ _ _ := isEqToHom rfl
  idExpandR_source _ _ _ := isEqUpTo rfl rfl
  idExpandR_target _ _ _ := isEqToHom rfl
  flip_source _ _ _ := isEqUpTo rfl rfl
  flip_target _ _ _ := isEqToHom rfl
  topId_isTwoIso := isTwoIso eq_of_hom fun _ => zero_add _
  bottomId_isTwoIso := isTwoIso eq_of_hom fun _ => add_zero _
  vassoc_isTwoIso := isTwoIso (eq_of_pair (eq_of_pair eq_of_hom eq_of_hom) eq_of_hom)
    fun _ => add_assoc _ _ _
  expandR_isTwoIso := isTwoIso (eq_of_pair eq_of_hom eq_of_hom) fun _ => rfl
  expandL_isTwoIso := isTwoIso (eq_of_pair eq_of_hom eq_of_hom) fun _ => rfl
  dewhiskerR_isTwoIso := isTwoIso (eq_of_pair (eq_of_pair eq_of_hom eq_of_hom) eq_of_hom)
    fun _ => rfl
  dewhiskerL_isTwoIso := isTwoIso (eq_of_pair (eq_of_pair eq_of_hom eq_of_hom) eq_of_hom)
    fun _ => rfl
  switch_isTwoIso := isTwoIso (eq_of_pair eq_of_hom eq_of_hom) fun _ => add_comm _ _
  whiskerAssocR_isTwoIso := isTwoIso (eq_of_pair (eq_of_pair eq_of_hom eq_of_hom) eq_of_hom)
    fun _ => rfl
  whiskerAssocL_isTwoIso := isTwoIso (eq_of_pair (eq_of_pair eq_of_hom eq_of_hom) eq_of_hom)
    fun _ => rfl
  whiskerAssocM_isTwoIso := isTwoIso (eq_of_pair (eq_of_pair eq_of_hom eq_of_hom) eq_of_hom)
    fun _ => rfl
  hassoc_isTwoIso := isTwoIso (eq_of_pair (eq_of_pair eq_of_hom eq_of_hom) eq_of_hom) fun _ => rfl
  passL_isTwoIso := isTwoIso eq_of_hom fun _ => add_comm _ _
  passR_isTwoIso := isTwoIso eq_of_hom fun _ => add_comm _ _
  swap_isTwoIso := isTwoIso eq_of_hom fun _ => rfl
  idExpandL_isTwoIso := isTwoIso (eq_of_pair eq_of_hom eq_of_hom) fun _ => rfl
  idExpandR_isTwoIso := isTwoIso (eq_of_pair eq_of_hom eq_of_hom) fun _ => rfl
  flip_isTwoIso := isTwoIso (eq_of_pair eq_of_hom eq_of_hom) fun _ => rfl

/-! ### Ends of cells and quantifiers over paths -/

@[simp] theorem src₁_mk (D : X × X) :
    ((operations X).src₁ ⟨D⟩ : Labelled (X × X) Unit) = ⟨D⟩ := rfl

@[simp] theorem tgt₁_mk (D : X × X) :
    ((operations X).tgt₁ ⟨D⟩ : Labelled (X × X) Unit) = ⟨D⟩ := rfl

@[simp] theorem src₀_mk (D : X × X) : ((operations X).src₀ ⟨D⟩ : Labelled X Unit) = ⟨D.1⟩ := rfl

@[simp] theorem tgt₀_mk (D : X × X) : ((operations X).tgt₀ ⟨D⟩ : Labelled X Unit) = ⟨D.2⟩ := rfl

/-- Composable 1-cells have a 0-cell in common. -/
@[simp] theorem forall_path {p : X → X → Prop} (b : X) :
    (∀ c d, b = c → p c d) ↔ ∀ d, p b d :=
  ⟨fun h d => h b d rfl, fun h _ d e => e ▸ h d⟩

/-- The same for two pairs in a row. -/
@[simp] theorem forall_path₂ {p : X → X → X → X → Prop} (b : X) :
    (∀ c d e f, b = c → d = e → p c d e f) ↔ ∀ d f, p b d d f :=
  ⟨fun h d f => h b d d f rfl rfl, fun h _ d _ f e e' => e ▸ e' ▸ h d f⟩

/-- The same for three pairs in a row. -/
@[simp] theorem forall_path₃ {p : X → X → X → X → X → X → Prop} (b : X) :
    (∀ c d e f g h, b = c → d = e → f = g → p c d e f g h) ↔ ∀ d f h, p b d d f f h :=
  ⟨fun h d f k => h b d d f f k rfl rfl rfl, fun h _ d _ f _ k e e' e'' => e ▸ e' ▸ e'' ▸ h d f k⟩

end FieldTheoryResults.PairDicategory
