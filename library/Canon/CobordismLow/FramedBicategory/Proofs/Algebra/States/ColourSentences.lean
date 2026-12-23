import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.Colours
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.CycleValues
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.SentenceValue
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.CircleSentences

/-!
# Chains of colours and their invariance

A chain of colours is a state in which the insertion of each colour is followed by the next on
the positive point, and a product of chains has its circles, then plain circles. Pastings of
coloured cusps keep the colours of a sentence up to order and, as matrices separate products of
loops of colours, keep such products up to the order of the chains and a rotation of each.

## Main definitions

* `CobordismLow.FreeFramed.chain`, `CobordismLow.FreeFramed.chainsProduct`.

## Main results

* `CobordismLow.FreeFramed.sentenceColours_perm`: pastings keep the colours.
* `CobordismLow.FreeFramed.eq_and_rotations_of_paragraph`: pastings between products of chains
  keep the number of plain circles and the cyclic words.
-/

noncomputable section

namespace CobordismLow.FreeFramed

open CategoryTheory MonoidalCategory Canon Canon.SymmetricMonoidalComputad
open Canon.Models.MatVec CycleValues
open Canon.Bord2.Oriented (Point plusWord minusWord)

attribute [local instance] CycleValues.symmetric

variable {ι : Type}

/-- A state followed by the zigzag of a further state on the positive point. -/
abbrev joinStates (s t : Sentence (ColouredElbow ι) .unit (.tensor plusWord minusWord)) :
    Sentence (ColouredElbow ι) .unit (.tensor plusWord minusWord) :=
  .comp s (.tensor (.comp (.rightUnitor plusWord) (.comp
    (.tensor (.id plusWord) (.comp t (.braiding plusWord minusWord)))
    (.comp (.assocInv plusWord minusWord plusWord)
      (.comp (.tensor (.of .ev) (.id plusWord)) (.leftUnitor plusWord))))) (.id minusWord))

/-- The chain of a list of colours; that of no colour is the coevaluation. -/
def chain : List ι → Sentence (ColouredElbow ι) .unit (.tensor plusWord minusWord)
  | [] => .of .coev
  | [i] => .of (.ins i)
  | i :: j :: l => joinStates (.of (.ins i)) (chain (j :: l))

/-- The plain circle. -/
abbrev plainCircle : Sentence (ColouredElbow ι) .unit .unit := .comp (.of .coev) (.of .ev)

/-- The circles of chains, in order. -/
def chainCircles : List (List ι) → Sentence (ColouredElbow ι) .unit .unit
  | [] => .id .unit
  | l :: ls => .comp (.comp (chain l) (.of .ev)) (chainCircles ls)

/-- The circles of chains followed by plain circles. -/
abbrev chainsProduct (ls : List (List ι)) (k : ℕ) : Sentence (ColouredElbow ι) .unit .unit :=
  .comp (chainCircles ls) (powSentence plainCircle k)

/-- A chain without coevaluations. -/
theorem isCoevFree_chain : ∀ {l : List ι}, l ≠ [] → IsCoevFree (chain l)
  | [], h => absurd rfl h
  | [_], _ => trivial
  | _ :: j :: l, _ =>
    ⟨trivial, ⟨trivial, ⟨trivial, isCoevFree_chain (l := j :: l) (List.cons_ne_nil _ _), trivial⟩,
      trivial, ⟨trivial, trivial⟩, trivial⟩, trivial⟩

/-- The colours of a chain are its list. -/
theorem sentenceColours_chain : ∀ l : List ι, sentenceColours (chain l) = l
  | [] => rfl
  | [_] => rfl
  | i :: j :: l => by
    have h := sentenceColours_chain (j :: l)
    simp [chain, ColouredElbow.colours, h]

/-- The colours of a product of chains are those of its lists. -/
theorem sentenceColours_chainsProduct (ls : List (List ι)) (k : ℕ) :
    sentenceColours (chainsProduct ls k) = ls.flatten := by
  have h₁ : ∀ ls : List (List ι), sentenceColours (chainCircles ls) = ls.flatten := by
    intro ls
    induction ls with
    | nil => rfl
    | cons l ls ih => simp [chainCircles, ColouredElbow.colours, sentenceColours_chain, ih]
  have h₂ : ∀ k, sentenceColours (powSentence (plainCircle (ι := ι)) k) = [] := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp [ColouredElbow.colours, ih]
  simp [h₁, h₂]

/-- Coherence cells keep the colours up to order. -/
theorem sentenceColours_perm_of_coherence : ∀ {a b : Word Point}
    {f g : Sentence (ColouredElbow ι) a b}, (colouredCusps ι).Coherence f g →
      (sentenceColours f).Perm (sentenceColours g)
  | _, _, _, _, .identity _ => .refl _
  | _, _, _, _, .tensorComp f g f' g' => by
    simp only [sentenceColours, List.append_assoc]
    refine List.Perm.append_left _ ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right _
  | _, _, _, _, .compAssoc _ _ _ | _, _, _, _, .idComp _ | _, _, _, _, .compId _
  | _, _, _, _, .tensorId _ _ | _, _, _, _, .idUnit _ | _, _, _, _, .idCounit _
  | _, _, _, _, .assocUnit _ _ _ | _, _, _, _, .assocCounit _ _ _
  | _, _, _, _, .leftUnitorUnit _ | _, _, _, _, .leftUnitorCounit _
  | _, _, _, _, .rightUnitorUnit _ | _, _, _, _, .rightUnitorCounit _
  | _, _, _, _, .braidingUnit _ _ | _, _, _, _, .braidingCounit _ _
  | _, _, _, _, .assocNat _ _ _ | _, _, _, _, .leftUnitorNat _ | _, _, _, _, .rightUnitorNat _
  | _, _, _, _, .pentagonator _ _ _ _ | _, _, _, _, .middleUnit _ _ | _, _, _, _, .leftUnit _ _
  | _, _, _, _, .rightUnit _ _ | _, _, _, _, .hexagonatorForward _ _ _
  | _, _, _, _, .hexagonatorReverse _ _ _ | _, _, _, _, .syllepsis _ _ => by
    simp [sentenceColours]
  | _, _, _, _, .braidingNat _ _ => by simpa [sentenceColours] using List.perm_append_comm

/-- Pastings keep the colours up to order. -/
theorem sentenceColours_perm : ∀ {a b : Word Point} {f g : Sentence (ColouredElbow ι) a b},
    (colouredCusps ι).Paragraph f g → (sentenceColours f).Perm (sentenceColours g)
  | _, _, _, _, .of η => by cases η <;> rfl
  | _, _, _, _, .id _ => .refl _
  | _, _, _, _, .coh c => sentenceColours_perm_of_coherence c
  | _, _, _, _, .cohInv c => (sentenceColours_perm_of_coherence c).symm
  | _, _, _, _, .comp η θ => (sentenceColours_perm η).trans (sentenceColours_perm θ)
  | _, _, _, _, .whiskerLeft _ η => (sentenceColours_perm η).append_left _
  | _, _, _, _, .whiskerRight η _ => (sentenceColours_perm η).append_right _
  | _, _, _, _, .tensor η θ => (sentenceColours_perm η).append (sentenceColours_perm θ)

section Join

open Canon.MonoidalElbows

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] {A B : C}
  {e : A ⊗ B ⟶ 𝟙_ C} {c : 𝟙_ C ⟶ A ⊗ B}

/-- The zigzag of a twisted coevaluation is the twist. -/
theorem zigzag_twist (hz : IsZigzag e c) (g : A ⟶ A) :
    (ρ_ A).inv ≫ A ◁ ((c ≫ g ▷ B) ≫ (β_ A B).hom) ≫ (α_ A B A).inv ≫ e ▷ A ≫ (λ_ A).hom =
      g := by
  rw [Category.assoc c, BraidedCategory.braiding_naturality_left, ← Category.assoc c,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, associator_inv_naturality_right_assoc,
    whisker_exchange_assoc, leftUnitor_naturality]
  have := congrArg (· ≫ g) hz.fst
  simpa using this

/-- A twisted state joined to a second one is twisted by both. -/
theorem join_twist (hz : IsZigzag e c) (f g : A ⟶ A) :
    (c ≫ f ▷ B) ≫ (((ρ_ A).inv ≫ (𝟙 A ⊗ₘ ((c ≫ g ▷ B) ≫ (β_ A B).hom)) ≫ (α_ A B A).inv ≫
        (e ⊗ₘ 𝟙 A) ≫ (λ_ A).hom) ⊗ₘ 𝟙 B) = c ≫ (f ≫ g) ▷ B := by
  rw [id_tensorHom, tensorHom_id, tensorHom_id, zigzag_twist hz, Category.assoc,
    comp_whiskerRight]

end Join

section Values

variable [Fintype ι] [DecidableEq ι] (τ : ι → ι)

/-- The values of the coloured elbows in matrices. -/
def matrixHom : ∀ {a b : Word Point}, ColouredElbow ι a b →
    (wordValue (fun _ : Point ↦ colourPoint ι) a ⟶ wordValue (fun _ : Point ↦ colourPoint ι) b)
  | _, _, .ev => pairEv ι
  | _, _, .coev => pairCoev ι
  | _, _, .ins i => insertColour τ i

/-- Pastings of coloured cusps keep the values in matrices. -/
theorem sentenceValue_eq_of_pasting {a b : Word Point} {f g : Sentence (ColouredElbow ι) a b}
    (π : (colouredCusps ι).Paragraph f g) :
    sentenceValue (obj := fun _ : Point ↦ colourPoint ι) (matrixHom τ) f =
      sentenceValue (obj := fun _ : Point ↦ colourPoint ι) (matrixHom τ) g := by
  refine sentenceValue_eq_of_paragraph (G := colouredCusps ι)
    (obj := fun _ ↦ colourPoint ι) (matrixHom τ) (fun η ↦ ?_) π
  have h := isZigzag_pair ι
  have h₁ := h.fst
  have h₂ := h.snd
  cases η
  case plusDeath => simpa [sentenceValue, matrixHom, MonoidalCategory.tensorHom_def] using h₁
  case plusBirth => simpa [sentenceValue, matrixHom, MonoidalCategory.tensorHom_def] using h₁.symm
  case minusDeath => simpa [sentenceValue, matrixHom, MonoidalCategory.tensorHom_def] using h₂
  case minusBirth => simpa [sentenceValue, matrixHom, MonoidalCategory.tensorHom_def] using h₂.symm

/-- The value of a chain is the state twisted by its word. -/
theorem sentenceValue_chain : ∀ l : List ι,
    sentenceValue (obj := fun _ : Point ↦ colourPoint ι) (matrixHom τ) (chain l) =
      pairCoev ι ≫ colourWord τ l ▷ colourPoint ι
  | [] => by
    change pairCoev ι = _
    simp [colourWord]
  | [i] => by
    change insertColour τ i = _
    simp [insertColour, colourWord]
  | i :: j :: l => by
    change insertColour τ i ≫ ((_ ≫ (_ ⊗ₘ (sentenceValue (matrixHom τ) (chain (j :: l)) ≫ _)) ≫
      _) ⊗ₘ _) = _
    rw [sentenceValue_chain (j :: l)]
    exact join_twist (isZigzag_pair ι) (colourTwist τ i) (colourWord τ (j :: l))

/-- The value of a product of chains is the product of the loops of their words. -/
theorem sentenceValue_chainsProduct (ls : List (List ι)) (k : ℕ) :
    sentenceValue (obj := fun _ : Point ↦ colourPoint ι) (matrixHom τ) (chainsProduct ls k) =
      TwistedComposites.loops (a := ()) (b := ()) (fun _ ↦ colourPoint ι) (pairEv ι) (pairCoev ι)
        ((ls ++ List.replicate k []).map (colourWord τ)) := by
  induction ls with
  | nil =>
    change 𝟙 _ ≫ _ = _
    rw [Category.id_comp]
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.nil_append, List.replicate_succ', List.map_append, List.map_cons, List.map_nil,
        TwistedComposites.loops_append_singleton]
      change _ ≫ pairCoev ι ≫ pairEv ι = _
      rw [ih, List.nil_append]
      simp [TwistedComposites.loop, colourWord]
  | cons l ls ih =>
    change ((sentenceValue (matrixHom τ) (chain l) ≫ pairEv ι) ≫
      sentenceValue (matrixHom τ) (chainCircles ls)) ≫ _ = _
    rw [Category.assoc (sentenceValue (matrixHom τ) (chain l) ≫ pairEv ι), sentenceValue_chain,
      Category.assoc (pairCoev ι)]
    exact congrArg (TwistedComposites.loop (a := ()) (b := ()) (fun _ ↦ colourPoint ι) (pairEv ι)
      (pairCoev ι) (colourWord τ l) ≫ ·) ih

end Values

/-- Lists of words with the same cyclic words are, after reordering, rotations of each other. -/
theorem exists_perm_rotations : ∀ {W W' : List (List ι)},
    (W.map Cycle.ofList).Perm (W'.map Cycle.ofList) →
      ∃ W'', W''.Perm W' ∧ List.Forall₂ List.IsRotated W W''
  | [], W', h => by
    simp only [List.map_nil, List.nil_perm, List.map_eq_nil_iff] at h
    exact ⟨[], h ▸ .refl _, .nil⟩
  | w :: W, W', h => by
    obtain ⟨v, hv, hvw⟩ := List.mem_map.1 (h.subset (List.mem_cons_self ..))
    obtain ⟨U, U', rfl⟩ := List.append_of_mem hv
    obtain ⟨W'', hp, hr⟩ := exists_perm_rotations (W := W) (W' := U ++ U') (by
      have h' := h.trans (List.Perm.map Cycle.ofList List.perm_middle)
      rw [List.map_cons, List.map_cons, hvw] at h'
      exact h'.cons_inv)
    exact ⟨v :: W'', (hp.cons v).trans List.perm_middle.symm,
      .cons (Cycle.coe_eq_coe.1 hvw.symm) hr⟩

/-- A pasting between products of chains of distinct colours keeps the number of plain circles,
and the chains up to their order and a rotation of each. -/
theorem eq_and_rotations_of_paragraph [Fintype ι] {ls ls' : List (List ι)} {k k' : ℕ}
    (hls : ls.flatten.Nodup) (hne : ∀ l ∈ ls, l ≠ []) (hne' : ∀ l ∈ ls', l ≠ [])
    (π : (colouredCusps ι).Paragraph (chainsProduct ls k) (chainsProduct ls' k')) :
    k = k' ∧ ∃ ls'', ls''.Perm ls' ∧ List.Forall₂ List.IsRotated ls ls'' := by
  classical
  have hperm := sentenceColours_perm π
  rw [sentenceColours_chainsProduct, sentenceColours_chainsProduct] at hperm
  have hflat : ∀ (U : List (List ι)) n, (U ++ List.replicate n []).flatten = U.flatten := by
    intro U n
    simp
  have hcyc := cycles_eq_of_loops_eq (W := ls ++ List.replicate k [])
    (W' := ls' ++ List.replicate k' []) (by rw [hflat]; exact hls)
    (by rw [hflat, hflat]; exact hperm.symm) fun τ ↦ by
      rw [← sentenceValue_chainsProduct, ← sentenceValue_chainsProduct,
        sentenceValue_eq_of_pasting τ π]
  have hcount : ∀ {U : List (List ι)}, (∀ l ∈ U, l ≠ []) → ∀ n,
      ((U ++ List.replicate n []).map Cycle.ofList).count Cycle.nil = n := by
    intro U hU n
    rw [List.map_append, List.count_append, List.count_eq_zero.2 ?_, List.map_replicate,
      ← Cycle.coe_nil, List.count_replicate_self, zero_add]
    intro h
    obtain ⟨l, hl, hl'⟩ := List.mem_map.1 h
    exact hU l hl (List.isRotated_nil_iff.1 (Cycle.coe_eq_coe.1 hl'))
  have hk : k = k' := by
    rw [← hcount hne k, ← hcount hne' k']
    exact List.perm_iff_count.1 hcyc _
  subst hk
  rw [List.map_append, List.map_append] at hcyc
  exact ⟨rfl, exists_perm_rotations ((List.perm_append_right_iff _).1 hcyc)⟩

end CobordismLow.FreeFramed
