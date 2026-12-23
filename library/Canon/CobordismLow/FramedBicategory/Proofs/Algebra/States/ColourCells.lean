import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.ChainCharts
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.Lift
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.StateTwists

/-!
# Coloured chains and pastings in the free fully dual pair

A coloured sentence is determined by the sentence under it and its colours, whose kinds are those of
the adjoints of the evaluation in that sentence. So when each list of colours has a sentence over
the loop of its word, the sentences over a chain are products of these. In the universal data such
products have the chains under them as values and coloured pastings the cells under them.

## Main definitions

* `CobordismLow.FreeFramed.sentenceKinds`: the kinds of the adjoints in a sentence.
* `CobordismLow.FreeFramed.coloursProduct`: products of coloured sentences of lists of colours.

## Main results

* `CobordismLow.FreeFramed.exists_eq_coloursProduct`: colourings of chains.
* `CobordismLow.FreeFramed.exists_coloured_pasting`: pastings of chains are values of coloured
  pastings.
-/

noncomputable section

namespace CobordismLow.FreeFramed

open CategoryTheory Bicategory Canon Canon.SymmetricMonoidalBicategoryData
  Canon.SymmetricMonoidalComputad Canon.SymmetricMonoidalPresentation
  Canon.SymmetricMonoidalPresentation.Free
open Canon.Bord2.Oriented (Point plusWord minusWord)

/-- The kind of an elbow, if it is an adjoint of the evaluation. -/
def elbowKinds : ∀ {a b : Word Point}, Elbow a b → List Bool
  | _, _, .ev => []
  | _, _, .coev => []
  | _, _, .evRight => [true]
  | _, _, .evLeft => [false]

/-- The kinds of the adjoints of the evaluation in a sentence, in the order of writing. -/
@[simp]
def sentenceKinds : ∀ {a b : Word Point}, Sentence Elbow a b → List Bool
  | _, _, .of f => elbowKinds f
  | _, _, .comp f g => sentenceKinds f ++ sentenceKinds g
  | _, _, .tensor f g => sentenceKinds f ++ sentenceKinds g
  | _, _, _ => []

/-- The kinds of the adjoints in a word of twists are the word. -/
theorem sentenceKinds_word : ∀ w : List Bool,
    sentenceKinds (a := plusWord) (b := plusWord) (IntPowers.word rightTwist leftTwist w) = w
  | [] => rfl
  | x :: w => by
    change sentenceKinds (a := plusWord) (b := plusWord)
        (IntPowers.letter rightTwist leftTwist x) ++
      sentenceKinds (a := plusWord) (b := plusWord) (IntPowers.word rightTwist leftTwist w) = _
    rw [sentenceKinds_word w]
    cases x <;> rfl

/-- The kinds of the adjoints in a chain are the concatenation of its words. -/
theorem sentenceKinds_chainHom : ∀ ws : List (List Bool),
    sentenceKinds (a := .unit) (b := .unit) (chainHom ws) = ws.flatten
  | [] => rfl
  | w :: ws => by
    change ([] ++ ((sentenceKinds (a := plusWord) (b := plusWord)
        (IntPowers.word rightTwist leftTwist w) ++ []) ++ [])) ++
      sentenceKinds (a := .unit) (b := .unit) (chainHom ws) = _
    rw [sentenceKinds_word, sentenceKinds_chainHom ws]
    simp

/-- The loop of a word has no formal inverse. -/
theorem normalise_wordLoop (w : List Bool) :
    normalise (P := presentation) (a := .unit) (b := .unit) (wordLoop w) = wordLoop w := by
  have hword : normalise (P := presentation) (a := plusWord) (b := plusWord)
      (IntPowers.word rightTwist leftTwist w) = IntPowers.word rightTwist leftTwist w := by
    induction w with
    | nil => rfl
    | cons x w ih =>
      refine congrArg₂ Sentence.comp ?_ ih
      cases x <;> rfl
  exact congrArg (fun f => Sentence.comp (.of Elbow.coev)
    (.comp (.tensor f (.id minusWord)) (.of Elbow.ev))) hword

/-- A chain has no formal inverse. -/
theorem normalise_chainHom : ∀ ws : List (List Bool),
    normalise (P := presentation) (a := .unit) (b := .unit) (chainHom ws) = chainHom ws
  | [] => rfl
  | w :: ws => congrArg₂ Sentence.comp (normalise_wordLoop w) (normalise_chainHom ws)

variable {ι : Type} (kind : ι → Bool)

/-- The colours of a sentence have the kinds of the adjoints under them. -/
theorem map_sentenceColours : ∀ {a b : Word Point} (f : Sentence (ColouredElbow ι) a b),
    (sentenceColours f).map kind = sentenceKinds (forgetColours kind f) := by
  intro a b f
  induction f with
  | of e =>
    cases e with
    | ins i => cases hi : kind i <;>
        simp [ColouredElbow.forget, ColouredElbow.colours, elbowKinds, hi]
    | _ => rfl
  | comp f g hf hg => simp [forgetColours] at hf hg ⊢; simp [hf, hg]
  | tensor f g hf hg => simp [forgetColours] at hf hg ⊢; simp [hf, hg]
  | _ => rfl

/-- A coloured sentence is determined by the sentence under it and by its colours. -/
theorem eq_of_forgetColours_eq : ∀ {a b : Word Point} {f g : Sentence (ColouredElbow ι) a b},
    forgetColours kind f = forgetColours kind g → sentenceColours f = sentenceColours g →
      f = g := by
  intro a b f
  induction f with
  | of e =>
    intro g h hc
    cases g <;> simp [forgetColours, Sentence.substitute, forgetElbow] at h
    rename_i e'
    cases e <;> cases e' <;>
      simp [ColouredElbow.forget, ColouredElbow.colours] at h hc ⊢
    all_goals exact hc
  | comp f₁ f₂ ih₁ ih₂ =>
    intro g h hc
    cases g <;> simp [forgetColours, Sentence.substitute, forgetElbow] at h
    obtain ⟨rfl, h₁, h₂⟩ := h
    have hl := congrArg List.length (((map_sentenceColours kind f₁).trans
      (congrArg sentenceKinds (eq_of_heq h₁))).trans (map_sentenceColours kind _).symm)
    simp only [List.length_map] at hl
    obtain ⟨c₁, c₂⟩ := List.append_inj hc hl
    rw [ih₁ (eq_of_heq h₁) c₁, ih₂ (eq_of_heq h₂) c₂]
  | tensor f₁ f₂ ih₁ ih₂ =>
    intro g h hc
    cases g <;> simp [forgetColours, Sentence.substitute, forgetElbow] at h
    have hl := congrArg List.length (((map_sentenceColours kind f₁).trans
      (congrArg sentenceKinds h.1)).trans (map_sentenceColours kind _).symm)
    simp only [List.length_map] at hl
    obtain ⟨c₁, c₂⟩ := List.append_inj hc hl
    rw [ih₁ h.1 c₁, ih₂ h.2 c₂]
  | _ =>
    intro g h _
    cases g <;> simp [forgetColours, Sentence.substitute, forgetElbow] at h ⊢

/-- A list over the letters of some words splits along them. -/
theorem exists_split_of_map_eq_flatten {β : Type} (f : ι → β) :
    ∀ (ws : List (List β)) (v : List ι), v.map f = ws.flatten →
      ∃ ls : List (List ι), ls.map (List.map f) = ws ∧ ls.flatten = v
  | [], v, h => ⟨[], rfl, by simp at h; simp [h]⟩
  | w :: ws, v, h => by
    rw [List.flatten_cons, List.map_eq_append_iff] at h
    obtain ⟨v₁, v₂, rfl, h₁, h₂⟩ := h
    obtain ⟨ls, hls, rfl⟩ := exists_split_of_map_eq_flatten f ws v₂ h₂
    exact ⟨v₁ :: ls, by simp [h₁, hls], rfl⟩

/-- Words have a colouring by distinct colours, besides two colours of the left adjoint. -/
theorem exists_colouring (ws : List (List Bool)) :
    ∃ (n : ℕ) (k : Fin n → Bool) (ls : List (List (Fin n ⊕ Bool))),
      ls.map (List.map (Sum.elim k fun _ => false)) = ws ∧ ls.flatten.Nodup := by
  refine ⟨ws.flatten.length, fun i => ws.flatten[i], ?_⟩
  obtain ⟨ls, hls, hflat⟩ := exists_split_of_map_eq_flatten
    (Sum.elim (fun i => ws.flatten[i]) fun _ => false) ws
    ((List.finRange ws.flatten.length).map Sum.inl)
    (List.ext_getElem (by simp) fun i h₁ h₂ => by simp)
  exact ⟨ls, hls, hflat ▸ (List.nodup_finRange _).map Sum.inl_injective⟩

section Products

variable (loops : List ι → Sentence (ColouredElbow ι) .unit .unit)

/-- The product of the coloured sentences of lists of colours. -/
def coloursProduct : List (List ι) → Sentence (ColouredElbow ι) .unit .unit
  | [] => .id .unit
  | l :: ls => .comp (loops l) (coloursProduct ls)

variable {kind loops} (hloop : ∀ l, forgetColours kind (loops l) = wordLoop (l.map kind))
  (hcol : ∀ l, sentenceColours (loops l) = l)

include hloop in
/-- A product of coloured loops of words lies over a chain. -/
theorem forgetColours_coloursProduct : ∀ ls : List (List ι),
    forgetColours kind (coloursProduct loops ls) = chainHom (ls.map (List.map kind))
  | [] => rfl
  | l :: ls => congrArg₂ Sentence.comp (hloop l) (forgetColours_coloursProduct ls)

include hloop in
/-- The sentence under a product of coloured loops has no formal inverse. -/
theorem normalise_coloursProduct (ls : List (List ι)) :
    normalise (P := presentation) (forgetColours kind (coloursProduct loops ls)) =
      forgetColours kind (coloursProduct loops ls) := by
  rw [forgetColours_coloursProduct hloop]
  exact normalise_chainHom _

include hcol in
/-- The colours of a product of coloured loops are those of its lists. -/
theorem sentenceColours_coloursProduct : ∀ ls : List (List ι),
    sentenceColours (coloursProduct loops ls) = ls.flatten
  | [] => rfl
  | l :: ls => by simp [coloursProduct, hcol, sentenceColours_coloursProduct ls]

include hloop hcol in
/-- A colouring of a chain is a product of coloured loops. -/
theorem exists_eq_coloursProduct {ws : List (List Bool)}
    {g : Sentence (ColouredElbow ι) .unit .unit} (h : forgetColours kind g = chainHom ws) :
    ∃ ls : List (List ι), g = coloursProduct loops ls ∧ ls.map (List.map kind) = ws := by
  obtain ⟨ls, hls, hflat⟩ := exists_split_of_map_eq_flatten kind ws _
    ((map_sentenceColours kind g).trans ((congrArg sentenceKinds h).trans
      (sentenceKinds_chainHom ws)))
  refine ⟨ls, eq_of_forgetColours_eq kind ?_ ?_, hls⟩
  · rw [h, forgetColours_coloursProduct hloop, hls]
  · rw [sentenceColours_coloursProduct hcol, hflat]

end Products

variable {kind}

/-- In the universal data a coloured sentence without formal inverses has the sentence under it as
its value. -/
theorem evalHom_colourData {f : Sentence (ColouredElbow ι) .unit .unit}
    (hf : normalise (P := presentation) (forgetColours kind f) = forgetColours kind f) :
    (colourData kind universalData).evalHom f =
      (forgetColours kind f : (unit : presentation.Free) ⟶ unit) := by
  rw [evalHom_colourValues, toModel_universalData]
  exact (eq_of_heq (ClassWords.eval_sentence (P := presentation) (a := .unit) (b := .unit) _)).trans
    hf

/-- In the universal data a coloured pasting between such sentences has the cell under it as its
value. -/
theorem eval₂_colourData_heq {f g : Sentence (ColouredElbow ι) .unit .unit}
    (hf : normalise (P := presentation) (forgetColours kind f) = forgetColours kind f)
    (hg : normalise (P := presentation) (forgetColours kind g) = forgetColours kind g)
    (π : (colouredCusps ι).Paragraph f g) :
    HEq ((colourData kind universalData).eval₂ π)
      (Free.cellMk (P := presentation) (includeParagraph (forgetParagraph kind π))) := by
  rw [eval₂_colourValues]
  refine ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).trans ?_
  refine (heq_of_eq (Free.eval₂_includeParagraph _ _).symm).trans ?_
  exact evalCell_universalData (a := unit) (b := unit)
    (Free.cellMk (P := presentation) (includeParagraph (forgetParagraph kind π))) hf hg

/-- A pasting of cusps between chains is the value of a coloured pasting between products of
coloured loops. -/
theorem exists_coloured_pasting {loops : List ι → Sentence (ColouredElbow ι) .unit .unit}
    (hloop : ∀ l, forgetColours kind (loops l) = wordLoop (l.map kind))
    (hcol : ∀ l, sentenceColours (loops l) = l) (ls : List (List ι)) {ws' : List (List Bool)}
    {η : chainHom (ls.map (List.map kind)) ⟶ chainHom ws'} (hη : IsPastingOf cusps η) :
    ∃ (ls' : List (List ι))
      (π : (colouredCusps ι).Paragraph (coloursProduct loops ls) (coloursProduct loops ls')),
      ls'.map (List.map kind) = ws' ∧ ls'.flatten.Perm ls.flatten ∧
        HEq ((colourData kind universalData).eval₂ π) η := by
  obtain ⟨θ, rfl⟩ := hη.exists_paragraph
  obtain ⟨g', π, hg, hperm, hπ⟩ :=
    exists_coloured_lift kind θ (coloursProduct loops ls) (forgetColours_coloursProduct hloop ls)
  obtain ⟨ls', rfl, rfl⟩ := exists_eq_coloursProduct hloop hcol hg
  refine ⟨ls', π, rfl, ((List.Perm.of_eq (sentenceColours_coloursProduct hcol ls').symm).trans
    hperm).trans (List.Perm.of_eq (sentenceColours_coloursProduct hcol ls)),
    (eval₂_colourData_heq (normalise_coloursProduct hloop ls)
      (normalise_coloursProduct hloop ls') π).trans ?_⟩
  have key : ∀ {f f' g g' : Sentence Elbow .unit .unit}
      {x : (restrictComputad cusps).Paragraph f g} {y : (restrictComputad cusps).Paragraph f' g'},
      f = f' → g = g' → HEq x y → HEq (Free.cellMk (P := presentation) (includeParagraph x))
        (Free.cellMk (P := presentation) (includeParagraph y)) := by
    intro f f' g g' x y hf hg h
    subst hf hg
    cases h
    rfl
  exact key (forgetColours_coloursProduct hloop ls) hg hπ

end CobordismLow.FreeFramed
