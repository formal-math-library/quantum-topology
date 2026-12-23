/-
Presented classes by which Borromean windows are inserted in words.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.ClassAlgebra
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.LabelledWrithe
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.LinkedRings.Insertion

/-!
# Borromean windows and composites with the pair of their class

Let morphisms of the ribbon category present classes of cobordisms, compositions being stacks
through rows of clasps.  If `E` is presented by three arcs and `B` by three arcs with the
Borromean window on their left legs, the composite with `E - B` of a class whose word hooks a
slot is the difference of the word and the word with the window inserted in the slot; the
composite with two juxtaposed differences is the second difference for two nested slots.

## Main definitions

* `FiniteTypeFoundations.claspLine`: the row of clasps of arcs.
* `FiniteTypeFoundations.WordPresentation`: the laws of presentations by words.

## Main results

* `FiniteTypeFoundations.WordPresentation.compL_hooked`: one window.
* `FiniteTypeFoundations.WordPresentation.compL_hooked_two`: two windows.
-/

open CategoryTheory MonoidalCategory TangleB TangleB.RibbonCat
open Autonomous.WordCat (Slab IsPath)
open FiniteTypeFoundations.LinkedRings

noncomputable section

namespace FiniteTypeFoundations

/-- The row of clasps of `n` arcs with `n` arcs. -/
def claspLine : ∀ n, ofList (pairSigns n) ⟶ ofList (pairSigns n)
  | 0 => 𝟙 _
  | n + 1 => claspArcs (cup true) (cap' true) ⊗ₘ claspLine n

/-- The three arcs which present the first class of the pair. -/
abbrev capsWord : ofList (pairSigns 0) ⟶ ofList (pairSigns 3) :=
  cupArcs (cup true)

/-- The three arcs with the Borromean window on their left legs. -/
abbrev windowWord : ofList (pairSigns 0) ⟶ ofList (pairSigns 3) :=
  windowArcs (cup true) true true

/-- The three hooks on bands in their natural order. -/
abbrev hooks (a b c : RibbonCat) : ofList (pairSigns 3) ⊗ (a ⊗ (b ⊗ c)) ⟶ a ⊗ (b ⊗ c) :=
  hookSlot (cap' true) a b c

/-- A word whose slot is hooked by three arcs from below. -/
abbrev hookedWord {n : ℕ} {L R a b c : RibbonCat}
    (f : 𝟙_ RibbonCat ⟶ (L ⊗ (a ⊗ (b ⊗ c))) ⊗ R)
    (g : (L ⊗ (a ⊗ (b ⊗ c))) ⊗ R ⟶ ofList (pairSigns n)) :
    ofList (pairSigns 3) ⟶ ofList (pairSigns n) :=
  (ρ_ (ofList (pairSigns 3))).inv ≫ hookedSlot (hooks a b c) f g

/-- A word with three arcs from below, whose slot is hooked by three more. -/
abbrev hookedWordTwo {n : ℕ} {L R a b c : RibbonCat}
    (f : ofList (pairSigns 3) ⟶ (L ⊗ (a ⊗ (b ⊗ c))) ⊗ R)
    (g : (L ⊗ (a ⊗ (b ⊗ c))) ⊗ R ⟶ ofList (pairSigns n)) :
    ofList (pairSigns (3 + 3)) ⟶ ofList (pairSigns n) :=
  hookedSlot (hooks a b c) f g

/-- A relation between words and classes with the laws of presentations: without bottom genus the
class is unique, composites are stacked through clasps, juxtapositions juxtapose, two linked
unframed rings may be replaced by a clasp, and a word without circles presents a class with the
linking matrix that its labelled crossings give. -/
structure WordPresentation
    (Pres : ∀ {n m : ℕ}, (ofList (pairSigns m) ⟶ ofList (pairSigns n)) → LagrangianClass n m →
      Prop) : Prop where
  unique : ∀ {n : ℕ} {φ : ofList (pairSigns 0) ⟶ ofList (pairSigns n)}
    {c c' : LagrangianClass n 0}, Pres φ c → Pres φ c' → c = c'
  comp : ∀ {n m : ℕ} {ψ : ofList (pairSigns 0) ⟶ ofList (pairSigns m)}
    {φ : ofList (pairSigns m) ⟶ ofList (pairSigns n)}
    {c : LagrangianClass n m} {d : LagrangianClass m 0}, Pres φ c → Pres ψ d →
    Pres (ψ ≫ claspLine m ≫ φ) (LagrangianClass.comp c d)
  tensor : ∀ {ψ ψ' : ofList (pairSigns 0) ⟶ ofList (pairSigns 3)}
    {d d' : LagrangianClass 3 0}, Pres ψ d → Pres ψ' d' →
    Pres (n := 3 + 3) (m := 0) (ψ ⊗ₘ ψ') (LagrangianClass.tensor d d')
  idTensor : ∀ {ψ : ofList (pairSigns 0) ⟶ ofList (pairSigns 3)} {d : LagrangianClass 3 0},
    Pres ψ d → Pres (n := 3) (m := 0) ψ (LagrangianClass.tensor (idClass 0) d)
  linkedPair : ∀ (n : ℕ) (σ : Bool) (B E : RibbonCat),
    SlotEq (fun φ : ofList (pairSigns 0) ⟶ ofList (pairSigns n) => {c | Pres φ c})
      (LinkedRings.linkedPair (cup true) (cap' true) σ B E) (clasp σ B E)
  linking : ∀ {n m : ℕ} (W : List (Slab RibbonCat.sig))
    (h : IsPath (pairSigns m) W (pairSigns n)) {new : List (ArcIndex n m)}
    {acc : List (ℤ × ArcIndex n m × ArcIndex n m)} {A : Matrix (Fin n) (Fin m) ℤ}
    {B : Matrix (Fin m) (Fin m) ℤ},
    readWord W ((List.finRange m).flatMap fun i => [Sum.inr i, Sum.inr i]) new =
      some ((List.finRange n).flatMap fun i => [Sum.inl i, Sum.inl i], [], acc) →
    new.Perm ((List.finRange n).map Sum.inl) →
    (∀ u v, labelWeight u v acc =
      (if u = v then 1 else 2) * Matrix.fromBlocks 0 A A.transpose B u v) →
    ∃ c, Pres (ofWord W h) c ∧ c.HasLinking (Matrix.fromBlocks 0 A A.transpose B)

variable {Pres : ∀ {n m : ℕ}, (ofList (pairSigns m) ⟶ ofList (pairSigns n)) →
  LagrangianClass n m → Prop}

variable (Pres) in
open Classical in
/-- The class presented by a word without bottom genus as a combination, or `0`. -/
def presVec {n : ℕ} (φ : ofList (pairSigns 0) ⟶ ofList (pairSigns n)) : ClassSpan n 0 :=
  if h : ∃ c, Pres φ c then classVec h.choose else 0

variable (hW : WordPresentation Pres) {n : ℕ}

include hW

/-- The presented class is the combination. -/
theorem WordPresentation.presVec_eq {φ : ofList (pairSigns 0) ⟶ ofList (pairSigns n)}
    {c : LagrangianClass n 0} (h : Pres φ c) : presVec Pres φ = classVec c := by
  have h' : ∃ c, Pres φ c := ⟨c, h⟩
  rw [presVec, dif_pos h', hW.unique h'.choose_spec h]

/-- The window in a slot. -/
theorem WordPresentation.slotEq_window {v : ℕ} (a b c : RibbonCat) :
    SlotEq (fun φ : ofList (pairSigns 0) ⟶ ofList (pairSigns v) => {x | Pres φ x})
      ((λ_ _).inv ≫ (windowWord ≫ claspLine 3) ▷ (a ⊗ (b ⊗ c)) ≫ hooks a b c)
      (borromean true true a b c) :=
  windowArcs_hookSlot (cup true) (cap' true) (hW.linkedPair v) true true a b c

/-- Nothing in a slot. -/
theorem WordPresentation.slotEq_caps {v : ℕ} (a b c : RibbonCat) :
    SlotEq (fun φ : ofList (pairSigns 0) ⟶ ofList (pairSigns v) => {x | Pres φ x})
      ((λ_ _).inv ≫ (capsWord ≫ claspLine 3) ▷ (a ⊗ (b ⊗ c)) ≫ hooks a b c)
      (𝟙 (a ⊗ (b ⊗ c))) :=
  cupArcs_hookSlot (cup true) (cap' true) (hW.linkedPair v) a b c

/-- What a class put into a slot presents. -/
theorem WordPresentation.pres_hooked {L R a b c : RibbonCat}
    {f : 𝟙_ RibbonCat ⟶ (L ⊗ (a ⊗ (b ⊗ c))) ⊗ R}
    {g : (L ⊗ (a ⊗ (b ⊗ c))) ⊗ R ⟶ ofList (pairSigns n)} {x : LagrangianClass n 3}
    (hx : Pres (hookedWord f g) x) {ψ : ofList (pairSigns 0) ⟶ ofList (pairSigns 3)}
    {d : LagrangianClass 3 0} (hd : Pres ψ d) {y : a ⊗ (b ⊗ c) ⟶ a ⊗ (b ⊗ c)}
    (hy : SlotEq (fun φ : ofList (pairSigns 0) ⟶ ofList (pairSigns n) => {e | Pres φ e})
      ((λ_ _).inv ≫ (ψ ≫ claspLine 3) ▷ (a ⊗ (b ⊗ c)) ≫ hooks a b c) y) :
    Pres (f ≫ (L ◁ y) ▷ R ≫ g) (LagrangianClass.comp x d) := by
  have h : {e | Pres (ψ ≫ claspLine 3 ≫ hookedWord f g) e} =
      {e | Pres (f ≫ (L ◁ y) ▷ R ≫ g) e} :=
    (congrArg (fun φ => {e | Pres φ e}) (Category.assoc ψ (claspLine 3) _)).symm.trans
      (slotEq_comp_hookedSlot hy f g)
  exact h.subset (hW.comp hx hd)

variable {E B : LagrangianClass 3 0} (hE : Pres capsWord E) (hB : Pres windowWord B)

include hE hB

/-- **A composite with the difference of the pair inserts the window.** -/
theorem WordPresentation.compL_hooked {L R a b c : RibbonCat}
    {f : 𝟙_ RibbonCat ⟶ (L ⊗ (a ⊗ (b ⊗ c))) ⊗ R}
    {g : (L ⊗ (a ⊗ (b ⊗ c))) ⊗ R ⟶ ofList (pairSigns n)} {x : LagrangianClass n 3}
    (hx : Pres (hookedWord f g) x) :
    compL (classVec x) (pairVec E B) =
      presVec Pres (f ≫ g) - presVec Pres (f ≫ (L ◁ borromean true true a b c) ▷ R ≫ g) := by
  have h0 := hW.pres_hooked hx hE (hW.slotEq_caps a b c)
  rw [MonoidalCategory.whiskerLeft_id, id_whiskerRight, Category.id_comp] at h0
  rw [hW.presVec_eq h0, hW.presVec_eq (hW.pres_hooked hx hB (hW.slotEq_window a b c))]
  simp only [pairVec, map_sub, compL_single]

/-- **A composite with two differences inserts a window in each of two nested slots.** -/
theorem WordPresentation.compL_hooked_two {L R a b c : RibbonCat}
    {f : ofList (pairSigns 3) ⟶ (L ⊗ (a ⊗ (b ⊗ c))) ⊗ R}
    {g : (L ⊗ (a ⊗ (b ⊗ c))) ⊗ R ⟶ ofList (pairSigns n)} {x : LagrangianClass n (3 + 3)}
    (hx : Pres (hookedWordTwo f g) x) {y₀ y₁ : LagrangianClass n 3}
    (h₀ : Pres (f ≫ g) y₀)
    (h₁ : Pres (f ≫ (L ◁ borromean true true a b c) ▷ R ≫ g) y₁) :
    compL (classVec x) (tensorL (pairVec E B) (pairVec E B)) =
      compL (classVec y₀ - classVec y₁) (pairVec E B) := by
  have hpair : ∀ {ψ ψ' : ofList (pairSigns 0) ⟶ ofList (pairSigns 3)}
      {d d' : LagrangianClass 3 0} {y : a ⊗ (b ⊗ c) ⟶ a ⊗ (b ⊗ c)} {e : LagrangianClass n 3},
      Pres ψ d → Pres ψ' d' →
      SlotEq (fun φ : ofList (pairSigns 0) ⟶ ofList (pairSigns n) => {x | Pres φ x})
        ((λ_ _).inv ≫ (ψ ≫ claspLine 3) ▷ (a ⊗ (b ⊗ c)) ≫ hooks a b c) y →
      Pres (f ≫ (L ◁ y) ▷ R ≫ g) e →
      LagrangianClass.comp x (LagrangianClass.tensor d d') = LagrangianClass.comp e d' := by
    intro ψ ψ' d d' y e hd hd' hy he
    refine hW.unique ?_ (hW.comp he hd')
    have h : {z | Pres ((ψ ⊗ₘ ψ') ≫ claspLine (3 + 3) ≫ hookedWordTwo f g) z} =
        {z | Pres (ψ' ≫ claspLine 3 ≫ f ≫ (L ◁ y) ▷ R ≫ g) z} := by
      refine Eq.trans ?_ ((slotEq_comp_hookedSlot_two (χ' := ψ' ≫ claspLine 3) hy f g).trans
        (congrArg (fun φ => {z | Pres φ z}) (Category.assoc ψ' (claspLine 3) _)))
      refine congrArg (fun φ => {z | Pres φ z}) ?_
      exact (tensorHom_comp_tensorHom_assoc ψ ψ' (claspLine 3) (claspLine 3) _).trans
        (Category.id_comp _).symm
    exact h.subset (hW.comp hx (hW.tensor hd hd'))
  have h₀' : Pres (f ≫ (L ◁ 𝟙 (a ⊗ (b ⊗ c))) ▷ R ≫ g) y₀ := by simpa using h₀
  simp only [pairVec, map_sub, LinearMap.sub_apply, tensorL_single, compL_single]
  rw [hpair hE hE (hW.slotEq_caps a b c) h₀', hpair hE hB (hW.slotEq_caps a b c) h₀',
    hpair hB hE (hW.slotEq_window a b c) h₁, hpair hB hB (hW.slotEq_window a b c) h₁]

/-- The first power of the pair of the two classes is the pair. -/
theorem WordPresentation.pairPower_one : pairPower E B 0 1 = pairVec E B := by
  show tensorL (classVec (idClass 0)) (pairVec E B) = pairVec E B
  simp only [pairVec, map_sub, tensorL_single]
  rw [hW.unique (hW.idTensor hE) hE, hW.unique (hW.idTensor hB) hB]

end FiniteTypeFoundations

end
