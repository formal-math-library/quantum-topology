/-
Evident pastings between products of coloured chains.
-/
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.ColourCharts
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.CircleSentences
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EndUnit.Evaluation

/-!
# Evident pastings between products of chains

The circles of coloured chains may be reordered by braidings of endomorphisms of the unit, and each
may be rotated. If the pastings from a sentence without coevaluations and plain circles to itself
act on the plain circles alone, every pasting between products of chains of distinct colours is
such an evident composite after an action on the plain circles.

## Main definitions

* `CobordismLow.FreeFramed.colourModel`: fully dual data read on coloured sentences.
* `CobordismLow.FreeFramed.IsEvident`: composites of braidings and rotations of circles of chains.

## Main results

* `CobordismLow.FreeFramed.exists_eq_comp_evident`: pastings of chains are evident composites.
-/

noncomputable section

namespace CobordismLow.FreeFramed

open CategoryTheory Canon Canon.ClassCategory Canon.SymmetricMonoidalBicategoryData
  Canon.SymmetricMonoidalBicategory Canon.SymmetricMonoidalComputad
  Canon.SymmetricMonoidalPresentation Canon.SymmetricMonoidalPresentation.Free
open Canon.Bord2.Oriented (Point plusWord minusWord)

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {ι : Type}

/-- Fully dual data read on the coloured elbows, whose cusps are then inverse to each other. -/
@[reducible]
def colourModel (kind : ι → Bool) (D : FullyDualData M) : (colouredPresentation ι).Model M where
  toInterpretation := colourData kind D
  rel h := by
    cases h
    · exact D.toModel.rel Relation.cuspPlus
    · exact D.toModel.rel Relation.cuspPlus'
    · exact D.toModel.rel Relation.cuspMinus
    · exact D.toModel.rel Relation.cuspMinus'

section Rotation

open MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C] {O : Type*}
  {obj : O → C} {a b : O} {e : obj a ⊗ obj b ⟶ 𝟙_ C} {c : 𝟙_ C ⟶ obj a ⊗ obj b}

/-- The loop of a composite is that of the composite in the other order. -/
theorem loop_comp_comm (hz : MonoidalElbows.IsZigzag e c) (f g : obj a ⟶ obj a) :
    TwistedComposites.loop obj e c (f ≫ g) = TwistedComposites.loop obj e c (g ≫ f) := by
  obtain ⟨g', hg⟩ := TwistedComposites.exists_eq_coev hz (c ≫ g ▷ obj b)
  obtain ⟨h, hh⟩ := TwistedComposites.exists_eq_ev hz (obj a ◁ g' ≫ e)
  have key : h = g := by
    have h₁ : (ρ_ (obj a)).inv ≫ obj a ◁ (c ≫ (β_ _ _).hom) ≫ (α_ _ _ _).inv ≫
        (h ▷ obj b ≫ e) ▷ obj a ≫ (λ_ _).hom = h := by
      rw [comp_whiskerRight, Category.assoc, ← associator_inv_naturality_left_assoc,
        whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc, hz.fst, Category.comp_id]
    rw [← h₁, ← hh, comp_whiskerRight, Category.assoc, ← associator_inv_naturality_middle_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc,
      ← BraidedCategory.braiding_naturality_right, ← Category.assoc c, ← hg]
    exact zigzag_twist hz g
  subst key
  simp only [TwistedComposites.loop, comp_whiskerRight, Category.assoc]
  rw [← hh, ← whisker_exchange_assoc, ← Category.assoc c (obj a ◁ g'), ← hg, Category.assoc]

end Rotation

open Bicategory

/-- The circle of a chain among coloured sentences up to cusps. -/
abbrev chainCircle (l : List ι) : (unit : ColouredFree ι) ⟶ unit :=
  Sentence.comp (chain l) (.of .ev)

/-- The circles of chains among coloured sentences up to cusps. -/
abbrev circlesHom (ls : List (List ι)) : (unit : ColouredFree ι) ⟶ unit :=
  chainCircles ls

/-- Composites of braidings and rotations of circles of chains, the rotation of a chain into
another being `R`. -/
inductive IsEvident (R : ∀ a b : List ι, chainCircle (a ++ b) ≅ chainCircle (b ++ a)) :
    ∀ {ls ls' : List (List ι)}, (circlesHom ls ≅ circlesHom ls') → Prop
  /-- Nothing moves. -/
  | refl (ls : List (List ι)) : IsEvident R (Iso.refl (circlesHom ls))
  /-- One composite after another. -/
  | trans {ls ls' ls'' : List (List ι)} {e : circlesHom ls ≅ circlesHom ls'}
      {e' : circlesHom ls' ≅ circlesHom ls''} (h : IsEvident R e) (h' : IsEvident R e') :
      IsEvident R (e ≪≫ e')
  /-- A composite behind a further circle. -/
  | cons (l : List ι) {ls ls' : List (List ι)} {e : circlesHom ls ≅ circlesHom ls'}
      (h : IsEvident R e) :
      IsEvident R (ls := l :: ls) (ls' := l :: ls') (whiskerLeftIso (chainCircle l) e)
  /-- The first two circles change places. -/
  | swap (l m : List ι) (ls : List (List ι)) :
      IsEvident R (ls := l :: m :: ls) (ls' := m :: l :: ls)
        ((α_ (chainCircle l) (chainCircle m) (circlesHom ls)).symm ≪≫
          whiskerRightIso (endUnitBraiding (chainCircle l) (chainCircle m)) (circlesHom ls) ≪≫
            α_ (chainCircle m) (chainCircle l) (circlesHom ls))
  /-- The first circle is rotated. -/
  | rotate (a b : List ι) (ls : List (List ι)) :
      IsEvident R (ls := (a ++ b) :: ls) (ls' := (b ++ a) :: ls)
        (whiskerRightIso (R a b) (circlesHom ls))

variable {R : ∀ a b : List ι, chainCircle (a ++ b) ≅ chainCircle (b ++ a)}

/-- Rotations of the chains are evident. -/
theorem exists_isEvident_of_rotations : ∀ {ls ls' : List (List ι)},
    List.Forall₂ List.IsRotated ls ls' →
      ∃ e : circlesHom ls ≅ circlesHom ls', IsEvident R e
  | _, _, .nil => ⟨_, .refl _⟩
  | _, _, .cons (a := l) ⟨n, hn⟩ h => by
    obtain ⟨e, he⟩ := exists_isEvident_of_rotations h
    rw [List.rotate_eq_drop_append_take_mod] at hn
    subst hn
    generalize n % l.length = m
    obtain ⟨a, b, rfl, ha, hb⟩ : ∃ a b, l = a ++ b ∧ a = l.take m ∧ b = l.drop m :=
      ⟨_, _, (List.take_append_drop m l).symm, rfl, rfl⟩
    rw [← ha, ← hb]
    exact ⟨_, (IsEvident.cons _ he).trans (.rotate a b _)⟩

/-- Permutations of the chains are evident. -/
theorem exists_isEvident_of_perm {ls ls' : List (List ι)} (h : ls.Perm ls') :
    ∃ e : circlesHom ls ≅ circlesHom ls', IsEvident R e := by
  induction h with
  | nil => exact ⟨_, .refl _⟩
  | cons l _ ih =>
    obtain ⟨e, he⟩ := ih
    exact ⟨_, .cons l he⟩
  | swap l m ls => exact ⟨_, .swap m l ls⟩
  | trans _ _ ih ih' =>
    obtain ⟨e, he⟩ := ih
    obtain ⟨e', he'⟩ := ih'
    exact ⟨_, he.trans he'⟩

/-- The circles of chains of nonempty lists have no coevaluation. -/
theorem isCoevFree_chainCircles : ∀ {ls : List (List ι)}, (∀ l ∈ ls, l ≠ []) →
    IsCoevFree (chainCircles ls)
  | [], _ => trivial
  | _ :: _, h => ⟨⟨isCoevFree_chain (h _ List.mem_cons_self), trivial⟩,
      isCoevFree_chainCircles fun l hl ↦ h l (List.mem_cons_of_mem _ hl)⟩

/-- If pastings from a sentence without coevaluations, with its colours distinct, and `k` plain
circles to itself act by cells `S` on the plain circles alone, a pasting between products of
chains of distinct colours is an evident composite after such a cell. -/
theorem exists_eq_comp_evident [Fintype ι] (J : (colouredPresentation ι).Model M) {k : ℕ}
    (S : (J.evalHom (powSentence (plainCircle (ι := ι)) k) ⟶
      J.evalHom (powSentence (plainCircle (ι := ι)) k)) → Prop)
    (hC : ∀ g : Sentence (ColouredElbow ι) .unit .unit, IsCoevFree g →
      (sentenceColours g).Nodup → ∀ θ : (colouredCusps ι).Paragraph
        (.comp g (powSentence plainCircle k)) (.comp g (powSentence plainCircle k)),
        ∃ σ, S σ ∧ J.eval₂ θ = J.evalHom g ◁ σ)
    {ls ls' : List (List ι)} (hls : ls.flatten.Nodup) (hne : ∀ l ∈ ls, l ≠ [])
    (hne' : ∀ l ∈ ls', l ≠ [])
    (π : (colouredCusps ι).Paragraph (chainsProduct ls k) (chainsProduct ls' k)) :
    ∃ (σ : J.evalHom (powSentence (plainCircle (ι := ι)) k) ⟶
        J.evalHom (powSentence (plainCircle (ι := ι)) k))
      (e : circlesHom ls ≅ circlesHom ls'), S σ ∧ IsEvident R e ∧
        J.eval₂ π = J.evalHom (chainCircles ls) ◁ σ ≫
          evalCell J e.hom ▷ J.evalHom (powSentence plainCircle k) := by
  obtain ⟨-, ls'', hperm, hrot⟩ := eq_and_rotations_of_paragraph hls hne hne' π
  obtain ⟨e₁, h₁⟩ := exists_isEvident_of_rotations (R := R) hrot
  obtain ⟨e₂, h₂⟩ := exists_isEvident_of_perm (R := R) hperm
  let e := e₁ ≪≫ e₂
  let ε := whiskerRightIso e (powSentence plainCircle k : (unit : ColouredFree ι) ⟶ unit)
  obtain ⟨ρ, hρ⟩ := Quotient.exists_rep ε.inv
  obtain ⟨σ, hσ, hval⟩ := hC _ (isCoevFree_chainCircles hne)
    (by
      have h := sentenceColours_chainsProduct ls 0
      simp only [sentenceColours, List.append_nil] at h
      exact h ▸ hls) (.comp π ρ)
  refine ⟨σ, e, hσ, h₁.trans h₂, ?_⟩
  rw [← hval, ← evalCell_whiskerRight]
  change J.eval₂ π = (J.eval₂ π ≫ J.eval₂ ρ) ≫ evalCell J ε.hom
  rw [show J.eval₂ ρ = evalCell J ε.inv from congrArg (evalCell J) hρ, Category.assoc,
    ← evalCell_comp, ε.inv_hom_id, evalCell_id]
  exact (Category.comp_id _).symm

/-- The same, the action on the plain circles being a shuffle of the powers of their value. -/
theorem exists_shuffle_comp_evident [Fintype ι] (J : (colouredPresentation ι).Model M) {k : ℕ}
    (hC : ∀ g : Sentence (ColouredElbow ι) .unit .unit, IsCoevFree g →
      (sentenceColours g).Nodup → ∀ θ : (colouredCusps ι).Paragraph
        (.comp g (powSentence plainCircle k)) (.comp g (powSentence plainCircle k)),
        ∃ σ : endoPow (J.evalHom (plainCircle (ι := ι))) k ≅
            endoPow (J.evalHom (plainCircle (ι := ι))) k,
          IsShuffle _ σ ∧ HEq (J.eval₂ θ) (J.evalHom g ◁ σ.hom))
    {ls ls' : List (List ι)} (hls : ls.flatten.Nodup) (hne : ∀ l ∈ ls, l ≠ [])
    (hne' : ∀ l ∈ ls', l ≠ [])
    (π : (colouredCusps ι).Paragraph (chainsProduct ls k) (chainsProduct ls' k)) :
    ∃ (σ : endoPow (J.evalHom (plainCircle (ι := ι))) k ≅
        endoPow (J.evalHom (plainCircle (ι := ι))) k) (e : circlesHom ls ≅ circlesHom ls'),
      IsShuffle _ σ ∧ IsEvident R e ∧
        HEq (J.eval₂ π) (J.evalHom (chainCircles ls) ◁ σ.hom ≫
          evalCell J e.hom ▷ endoPow (J.evalHom (plainCircle (ι := ι))) k) := by
  have h : J.evalHom (powSentence (plainCircle (ι := ι)) k) =
      endoPow (J.evalHom (plainCircle (ι := ι))) k := eval_powSentence _ _ k
  obtain ⟨σ, e, ⟨τ, hτ, hστ⟩, he, hπ⟩ := exists_eq_comp_evident (R := R) J
    (fun σ ↦ ∃ τ, IsShuffle _ τ ∧ σ = eqToHom h ≫ Iso.hom τ ≫ eqToHom h.symm)
    (fun g hg hn θ ↦ by
      obtain ⟨τ, hτ, hθ⟩ := hC g hg hn θ
      exact ⟨_, ⟨τ, hτ, rfl⟩, eq_of_heq (hθ.trans (whiskerLeft_heq rfl rfl rfl .rfl (heq_of_eq
        h.symm) (heq_of_eq h.symm) ((eqToHom_comp_heq _ h).trans
          (comp_eqToHom_heq _ h.symm)).symm))⟩)
    hls hne hne' π
  refine ⟨τ, e, hτ, he, (heq_of_eq hπ).trans ?_⟩
  have key : ∀ {P Q : (unit : M) ⟶ unit} {f f' : (unit : M) ⟶ unit} (h : P = Q) (τ : Q ⟶ Q)
      (x : f ⟶ f'), HEq (f ◁ (eqToHom h ≫ τ ≫ eqToHom h.symm) ≫ x ▷ P) (f ◁ τ ≫ x ▷ Q) := by
    intro P Q f f' h τ x
    subst h
    simp
  rw [hστ]
  exact key h τ.hom (evalCell J e.hom)

end CobordismLow.FreeFramed
