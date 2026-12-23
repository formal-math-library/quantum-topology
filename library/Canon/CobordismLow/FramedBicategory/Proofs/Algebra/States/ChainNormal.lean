/-
Closed sentences and states of the free fully dual pair as chains.
-/
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.StateTwists
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.ChainCharts

/-!
# Chains up to pastings of cusps

Among pastings of cusps the adjoints of the evaluation are the coevaluation turned by the two
twists, and a word of twists moves from one leg of the coevaluation to the other. So every closed
1-morphism is a chain, every state a chain before a turned coevaluation, and every 1-morphism
from the pair to the unit a turned evaluation before a chain.

## Main results

* `CobordismLow.TwistedComposites.IsMatching.exists_eq_twisted_ev`,
  `CobordismLow.TwistedComposites.IsComposite.exists_eq_twisted_coev`: composites on one pair.
* `CobordismLow.FreeFramed.exists_iso_chainHom`, `exists_iso_chain_coev`, `exists_iso_ev_chain`:
  the three normal forms.
-/

namespace CobordismLow

open CategoryTheory Canon Canon.MonoidalElbows

namespace TwistedComposites

open MonoidalCategory

universe v u o

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

section Moves

variable {A B : C} {e : A ⊗ B ⟶ 𝟙_ C} {c : 𝟙_ C ⟶ A ⊗ B}

/-- A twist which moves along the coevaluation moves along the evaluation. -/
theorem twist_evFirst (hz : IsZigzag e c) {f : A ⟶ A} {g : B ⟶ B}
    (h : c ≫ f ▷ B = c ≫ A ◁ g) (X : C) :
    f ▷ (B ⊗ X) ≫ evFirst e X = A ◁ g ▷ X ≫ evFirst e X := by
  rw [← coev_swap_swap_ev_twist hz f (B ⊗ X), h, Category.assoc, Category.assoc,
    ← evFirst_naturality e (evFirst e X), ← MonoidalCategory.whiskerLeft_comp_assoc A (swap A B _),
    ← MonoidalCategory.whiskerLeft_comp_assoc]
  congr 2
  rw [whiskerLeft_evFirst e B X, swap_swap_assoc, coev_swap_ev_twist hz g X]

omit [SymmetricCategory C] in
/-- An inserted pair at the unit is the coevaluation. -/
theorem coevFirst_unit (ψ : 𝟙_ C ⟶ A ⊗ B) :
    coevFirst ψ (𝟙_ C) ≫ A ◁ (ρ_ B).hom = ψ := by
  simp only [coevFirst]
  monoidal

omit [SymmetricCategory C] in
/-- An evaluation at the unit followed by a scalar. -/
theorem evFirst_unit_comp (φ : A ⊗ B ⟶ 𝟙_ C) (k : 𝟙_ C ⟶ 𝟙_ C) :
    evFirst φ (𝟙_ C) ≫ k = A ◁ (ρ_ B).hom ≫ φ ≫ k := by
  have h : evFirst φ (𝟙_ C) = A ◁ (ρ_ B).hom ≫ φ := by
    simp only [evFirst]
    monoidal
  rw [h, Category.assoc]

/-- Morphisms of the second factor which agree before the evaluation up to a scalar differ by
the scalar after the coevaluation. -/
theorem coev_eq_scalar_of_evFirst (hz : IsZigzag e c) {g g' : B ⟶ B} {k : 𝟙_ C ⟶ 𝟙_ C}
    (h : A ◁ g ▷ 𝟙_ C ≫ evFirst e (𝟙_ C) = A ◁ g' ▷ 𝟙_ C ≫ evFirst e (𝟙_ C) ≫ k) :
    c ≫ A ◁ g = k ≫ c ≫ A ◁ g' := by
  have hR : ∀ x : B ⟶ B, coevFirst c (B ⊗ 𝟙_ C) ≫ swap A B (B ⊗ 𝟙_ C) ≫
      B ◁ (A ◁ x ▷ 𝟙_ C ≫ evFirst e (𝟙_ C)) = x ▷ 𝟙_ C := fun x ↦ by
    rw [MonoidalCategory.whiskerLeft_comp, ← swap_naturality_assoc, coevFirst_naturality_assoc,
      whiskerLeft_evFirst, swap_swap_assoc, hz.coev_swap_ev, Category.comp_id]
  have hg : g ▷ 𝟙_ C = g' ▷ 𝟙_ C ≫ B ◁ k := by
    rw [← hR g, h, ← Category.assoc (A ◁ g' ▷ 𝟙_ C),
      MonoidalCategory.whiskerLeft_comp B (_ ≫ evFirst e _) k, reassoc_of% hR g']
  rw [← coevFirst_unit (c ≫ A ◁ g), ← coevFirst_comp_whiskerLeft, hg,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc, ← Category.assoc,
    coevFirst_comp_whiskerLeft, coevFirst_naturality_assoc, coevFirst_unit]

/-- A twisted coevaluation bent into a morphism to the unit moves its twist to the evaluation. -/
theorem bend_coevFirst (hz : IsZigzag e c) (g : B ⟶ B) (X : C) :
    A ◁ B ◁ coevFirst (c ≫ A ◁ g) X ≫ A ◁ swap B A (B ⊗ X) ≫ A ◁ evFirst e (B ⊗ X) ≫
        evFirst e X =
      A ◁ g ▷ X ≫ evFirst e X := by
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
  congr 2
  rw [whiskerLeft_coevFirst]
  simp only [Category.assoc, swap_swap_assoc]
  exact coev_swap_ev_twist hz g X

end Moves

variable {O : Type o} {obj : O → C} {a b : O} {S : ∀ x, (obj x ⟶ obj x) → Prop}
  {e : obj a ⊗ obj b ⟶ 𝟙_ C} {c : 𝟙_ C ⟶ obj a ⊗ obj b}

section Pair

variable (hz : IsZigzag e c) (hab : a ≠ b)
  (hmul : ∀ {f g : obj a ⟶ obj a}, S a f → S a g → S a (f ≫ g))
  (hb : ∀ {g : obj b ⟶ obj b}, S b g → ∃ f, S a f ∧ c ≫ obj a ◁ g = c ≫ f ▷ obj b)
  (hone : S a (𝟙 (obj a)))

include hz hab hmul hb hone in
/-- A matching after exchanges of one pair is a twisted evaluation followed by loops. -/
theorem IsMatching.exists_eq_twisted_ev {L : List O} {g : nest obj L ⟶ 𝟙_ C}
    (h : IsMatching obj S e c g) {π : nest obj [a, b] ⟶ nest obj L} (hπ : IsExchange obj π) :
    ∃ (f : obj a ⟶ obj a) (l : List (obj a ⟶ obj a)), S a f ∧ (∀ x ∈ l, S a x) ∧
      π ≫ g = f ▷ nest obj [b] ≫ evFirst e (nest obj []) ≫ loops obj e c l := by
  induction h with
  | nil => simpa using hπ.length_eq
  | @loop L g f hf _ ih =>
    obtain ⟨f', l, hf', hl, he⟩ := ih hπ
    refine ⟨f', l ++ [f], hf', fun x hx ↦ ?_, ?_⟩
    · rcases List.mem_append.1 hx with h' | h'
      exacts [hl x h', (List.mem_singleton.1 h') ▸ hf]
    · rw [reassoc_of% he, loops_append_singleton]
  | exchange hp _ ih =>
    obtain ⟨f', l, hf', hl, he⟩ := ih (hπ.comp hp)
    exact ⟨f', l, hf', hl, by rwa [Category.assoc] at he⟩
  | twist hτ _ ih =>
    obtain ⟨f', l, hf', hl, he⟩ := ih hπ
    obtain ⟨τ', hτ', hc⟩ := exists_twist_of_isExchange hπ hτ
    rw [reassoc_of% hc, he]
    cases hτ' with
    | @front _ h hh _ =>
      exact ⟨h ≫ f', l, hmul hh hf', hl, by rw [comp_whiskerRight_assoc]⟩
    | cons _ hτ' =>
      cases hτ' with
      | @front _ g hg _ =>
        obtain ⟨h, hh, hm⟩ := hb hg
        refine ⟨f' ≫ h, l, hmul hf' hh, hl, ?_⟩
        rw [comp_whiskerRight_assoc, whisker_exchange_assoc,
          reassoc_of% twist_evFirst hz hm.symm (nest obj [])]
      | cons _ hτ' => nomatch hτ'
  | @ev L g hg _ =>
    obtain rfl : L = [] := List.length_eq_zero_iff.1 (by simpa using hπ.length_eq.symm)
    obtain ⟨l, hl, rfl⟩ := hg.exists_eq_loops rfl
    refine ⟨𝟙 _, l, hone, hl, ?_⟩
    obtain ⟨L₀, P, π₁, hπ₁, rfl⟩ := hπ.factor
    obtain ⟨L₁, Q, π₂, hπ₂, rfl⟩ := hπ₁.factor
    cases P with
    | head =>
      cases Q with
      | head =>
        obtain ⟨_, rfl⟩ := hπ₂.eq_eqToHom rfl
        simp [Pull.hom]
      | cons _ Q => cases Q
    | cons _ P =>
      cases P with
      | head => exact absurd rfl hab
      | cons _ P => cases P

variable (ha : ∀ {f : obj a ⟶ obj a}, S a f → ∃ g, S b g ∧ c ≫ f ▷ obj b = c ≫ obj a ◁ g)

include hz hab hmul hb hone ha in
/-- A composite from the pair to nothing is a twisted evaluation followed by loops. -/
theorem IsComposite.exists_eq_twisted_ev {p : nest obj [a, b] ⟶ nest obj []}
    (h : IsComposite obj S e c p) :
    ∃ (f : obj a ⟶ obj a) (l : List (obj a ⟶ obj a)), S a f ∧ (∀ x ∈ l, S a x) ∧
      p = f ▷ nest obj [b] ≫ evFirst e (nest obj []) ≫ loops obj e c l := by
  obtain ⟨f, l, hf, hl, he⟩ :=
    (h.isMatching hz hab hmul ha hb hone .nil).exists_eq_twisted_ev hz hab hmul hb hone (.id _)
  exact ⟨f, l, hf, hl, by simpa using he⟩

include hz hab hmul hb hone ha in
/-- A composite from nothing to the pair is a product of loops followed by a twisted
coevaluation. -/
theorem IsComposite.exists_eq_twisted_coev {ψ : 𝟙_ C ⟶ obj a ⊗ obj b}
    (h : IsComposite obj S e c (L := []) (L' := [a, b]) (coevFirst ψ (nest obj []))) :
    ∃ (f : obj a ⟶ obj a) (l : List (obj a ⟶ obj a)), S a f ∧ (∀ x ∈ l, S a x) ∧
      ψ = loops obj e c l ≫ c ≫ f ▷ obj b := by
  obtain ⟨g, rfl⟩ := exists_eq_coev hz ψ
  have hbent : IsComposite obj S e c (L := [a, b]) (L' := [])
      (obj a ◁ g ▷ nest obj [] ≫ evFirst e (nest obj [])) := by
    rw [← bend_coevFirst hz g (nest obj [])]
    exact ((h.cons b).cons a).comp
      ((IsComposite.exchange ((IsExchange.swap b a [b]).cons a)).comp
        (((IsComposite.ev [b]).cons a).comp (.ev [])))
  obtain ⟨f, l, hf, hl, he⟩ := hbent.exists_eq_twisted_ev hz hab hmul hb hone ha
  obtain ⟨g', -, hg'⟩ := ha hf
  refine ⟨f, l, hf, hl, ?_⟩
  rw [reassoc_of% twist_evFirst hz hg' (nest obj [])] at he
  rw [hg']
  exact coev_eq_scalar_of_evFirst hz he

end Pair

end TwistedComposites

namespace FreeFramed

open Canon.ClassCategory Canon.SymmetricMonoidalBicategoryData Canon.SymmetricMonoidalComputad
  Canon.SymmetricMonoidalPresentation Canon.SymmetricMonoidalPresentation.Free
open Canon.Bord2.Oriented (Point plusWord minusWord)
open MonoidalCategory

/-- The class of a word in the twists. -/
abbrev twistWordClass (w : List Bool) : cuspLetter .plus ⟶ cuspLetter .plus :=
  classOf cusps (IntPowers.word rightTwist leftTwist w)

/-- Concatenation composes the classes of words. -/
theorem twistWordClass_append (u v : List Bool) :
    twistWordClass (u ++ v) = twistWordClass u ≫ twistWordClass v := by
  induction u with
  | nil => exact (Category.id_comp _).symm
  | cons x u ih =>
    change (classOf cusps (IntPowers.letter rightTwist leftTwist x) : cuspLetter .plus ⟶ _) ≫
      twistWordClass (u ++ v) = _
    rw [ih]
    exact (Category.assoc _ _ _).symm

/-- The adjoints of the evaluation are, up to cusps, the coevaluation turned by their twists. -/
theorem classOf_adjoints_eq :
    (classOf cusps evRightHom : 𝟙_ (ClassCategory CuspFree) ⟶
        cuspLetter .plus ⊗ cuspLetter .minus) =
      coevClass ≫ twistWordClass [true] ▷ cuspLetter .minus ∧
    (classOf cusps evLeftHom : 𝟙_ (ClassCategory CuspFree) ⟶
        cuspLetter .plus ⊗ cuspLetter .minus) =
      coevClass ≫ twistWordClass [false] ▷ cuspLetter .minus := by
  constructor
  · refine (coev_whiskerRight_zigzag (A := cuspLetter .plus) (B := cuspLetter .minus)
      isZigzag_cusps (classOf cusps evRightHom)).2.trans ?_
    rw [← tensorHom_id]
    exact congrArg (fun f ↦ coevClass ≫ (f ⊗ₘ 𝟙 (cuspLetter .minus))) (Category.comp_id _).symm
  · refine (coev_whiskerRight_zigzag (A := cuspLetter .plus) (B := cuspLetter .minus)
      isZigzag_cusps (classOf cusps evLeftHom)).1.trans ?_
    rw [← tensorHom_id]
    exact congrArg (fun f ↦ coevClass ≫ (f ⊗ₘ 𝟙 (cuspLetter .minus))) (Category.comp_id _).symm

/-- The twists of the letters: words of the two twists on the positive one, and on the negative
one what moves to a word along the coevaluation. -/
def wordTwist : ∀ x : Point, (cuspLetter x ⟶ cuspLetter x) → Prop
  | .plus => fun h ↦ ∃ w, h = twistWordClass w
  | .minus => fun h ↦ ∃ w, coevClass ≫ cuspLetter .plus ◁ h =
      coevClass ≫ twistWordClass w ▷ cuspLetter .minus

open TwistedComposites in
/-- A turned coevaluation by a word is a composite. -/
theorem isRead_twisted_coev (w : List Bool)
    {ψ : 𝟙_ (ClassCategory CuspFree) ⟶ cuspLetter .plus ⊗ cuspLetter .minus}
    (hψ : ψ = coevClass ≫ twistWordClass w ▷ cuspLetter .minus) :
    IsRead cuspValues.obj wordTwist evClass coevClass (v := .unit)
      (w := .tensor plusWord minusWord) ψ := by
  subst hψ
  intro L
  refine isComposite_of_eq ?_ ((TwistedComposites.IsComposite.coev L).comp (.twist (.front
    (S := wordTwist) (x := Point.plus) (h := twistWordClass w) ⟨w, rfl⟩ (Point.minus :: L))))
  change (λ_ _).inv ≫ (coevClass ≫ twistWordClass w ▷ cuspLetter .minus) ▷ _ ≫
    ((α_ (cuspLetter .plus) (cuspLetter .minus) _) ≪≫ whiskerLeftIso _ (Iso.refl _) ≪≫
      Iso.refl _).hom = MonoidalElbows.coevFirst coevClass _ ≫ twistWordClass w ▷ _
  simp [MonoidalElbows.coevFirst]

open TwistedComposites in
/-- Every sentence is a composite of elbows, exchanges and words of twists. -/
theorem isRead_words {v w : Word Point} (f : Sentence Elbow v w) :
    IsRead cuspValues.obj wordTwist evClass coevClass (v := v) (w := w)
      (cls (cuspValues.evalHom f)) := by
  refine isRead_evalHom (I := cuspValues) (fun g ↦ ?_) f
  match g with
  | .ev =>
    intro L
    refine isComposite_of_eq ?_ (.ev L)
    change ((α_ (cuspLetter .plus) (cuspLetter .minus) _) ≪≫ whiskerLeftIso _ (Iso.refl _) ≪≫
        Iso.refl _).inv ≫ evClass ▷ _ ≫ (λ_ _).hom = MonoidalElbows.evFirst evClass _
    simp [MonoidalElbows.evFirst]
  | .coev =>
    refine isRead_twisted_coev [] ?_
    change coevClass = coevClass ≫ (𝟙 (cuspLetter .plus)) ▷ cuspLetter .minus
    simp
  | .evRight => exact isRead_twisted_coev [true] classOf_adjoints_eq.1
  | .evLeft => exact isRead_twisted_coev [false] classOf_adjoints_eq.2

/-- The hypotheses on the twists by words. -/
theorem wordTwist_spec :
    (∀ {f g : cuspLetter .plus ⟶ cuspLetter .plus}, wordTwist .plus f → wordTwist .plus g →
      wordTwist .plus (f ≫ g)) ∧
    (∀ {f : cuspLetter .plus ⟶ cuspLetter .plus}, wordTwist .plus f → ∃ g,
      wordTwist .minus g ∧ coevClass ≫ f ▷ cuspLetter .minus =
        coevClass ≫ cuspLetter .plus ◁ g) ∧
    (∀ {g : cuspLetter .minus ⟶ cuspLetter .minus}, wordTwist .minus g → ∃ f,
      wordTwist .plus f ∧ coevClass ≫ cuspLetter .plus ◁ g =
        coevClass ≫ f ▷ cuspLetter .minus) ∧
    wordTwist .plus (𝟙 (cuspLetter .plus)) := by
  refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ⟨u ++ v, by rw [hu, hv, twistWordClass_append]⟩,
    fun {f} ⟨w, hw⟩ ↦ ?_, fun {g} ⟨w, hw⟩ ↦ ⟨twistWordClass w, ⟨w, rfl⟩, hw⟩, [], rfl⟩
  obtain ⟨g, hg⟩ := TwistedComposites.exists_eq_coev isZigzag_cusps
    (coevClass ≫ f ▷ cuspLetter .minus)
  exact ⟨g, ⟨w, hg.symm.trans (by rw [hw])⟩, hg⟩

open TwistedComposites in
/-- A product of loops of words is the class of a chain. -/
theorem exists_loops_eq_chainHom (l : List (cuspLetter .plus ⟶ cuspLetter .plus))
    (hl : ∀ f ∈ l, wordTwist .plus f) :
    ∃ ws, loops cuspLetter evClass coevClass l =
      (classOf cusps (chainHom ws) : 𝟙_ (ClassCategory CuspFree) ⟶ 𝟙_ (ClassCategory CuspFree)) :=
          by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons f l ih =>
    obtain ⟨w, rfl⟩ := hl f List.mem_cons_self
    obtain ⟨ws, hws⟩ := ih fun g hg ↦ hl g (List.mem_cons_of_mem _ hg)
    refine ⟨w :: ws, ?_⟩
    change loop cuspLetter evClass coevClass (twistWordClass w) ≫
        loops cuspLetter evClass coevClass l =
      (coevClass ≫ (twistWordClass w ⊗ₘ 𝟙 (cuspLetter .minus)) ≫ evClass) ≫
        (classOf cusps (chainHom ws) : 𝟙_ (ClassCategory CuspFree) ⟶ _)
    rw [hws, tensorHom_id]
    rfl

open TwistedComposites in
/-- Every closed 1-morphism is, up to cusps, a chain. -/
theorem exists_iso_chainHom (f : (unit : presentation.Free) ⟶ unit) :
    ∃ (ws : List (List Bool)) (π : f ≅ chainHom ws), IsPastingIso cusps π := by
  obtain ⟨hmul, ha, hb, hone⟩ := wordTwist_spec
  obtain ⟨l, hl, he⟩ := ((isRead_words (v := .unit) (w := .unit) f) []).exists_eq_loops
    isZigzag_cusps (nofun : Point.plus ≠ Point.minus) hmul ha hb hone
  obtain ⟨ws, hws⟩ := exists_loops_eq_chainHom l hl
  refine ⟨ws, exists_isPastingIso_of_cls ?_⟩
  exact ((eq_of_heq (classOf_heq_evalHom (v := .unit) (w := .unit) f)).symm.trans
    ((unit_conj _).symm.trans he)).trans hws

open TwistedComposites in
/-- Every state is, up to cusps, a chain before the coevaluation turned by a word. -/
theorem exists_iso_chain_coev (X : (unit : presentation.Free) ⟶ pairPt) :
    ∃ (ws : List (List Bool)) (w : List Bool)
      (π : X ≅ chainHom ws ≫ coevHom ≫
        tensorHom (IntPowers.word rightTwist leftTwist w) (𝟙 negPt)), IsPastingIso cusps π := by
  obtain ⟨hmul, ha, hb, hone⟩ := wordTwist_spec
  let ψ : 𝟙_ (ClassCategory CuspFree) ⟶ cuspLetter .plus ⊗ cuspLetter .minus :=
    cls (cuspValues.evalHom (a := .unit) (b := .tensor plusWord minusWord) X)
  have hc : IsComposite cuspLetter wordTwist evClass coevClass (L := [])
      (L' := [Point.plus, Point.minus]) (MonoidalElbows.coevFirst ψ (nest cuspLetter [])) := by
    refine isComposite_of_eq ?_ ((isRead_words (v := .unit) (w := .tensor plusWord minusWord) X) [])
    change _ = (λ_ (𝟙_ _)).inv ≫ ψ ▷ 𝟙_ _ ≫ ((α_ (cuspLetter .plus) (cuspLetter .minus) _) ≪≫
      whiskerLeftIso _ (Iso.refl _) ≪≫ Iso.refl _).hom
    simp [MonoidalElbows.coevFirst]
  obtain ⟨f, l, ⟨w, hw⟩, hl, he⟩ := hc.exists_eq_twisted_coev isZigzag_cusps
    (nofun : Point.plus ≠ Point.minus) hmul hb hone ha
  obtain ⟨ws, hws⟩ := exists_loops_eq_chainHom l hl
  refine ⟨ws, w, exists_isPastingIso_of_cls ?_⟩
  refine ((eq_of_heq (classOf_heq_evalHom (v := .unit) (w := .tensor plusWord minusWord)
      X)).symm.trans
    he).trans ?_
  change _ = (classOf cusps (chainHom ws) : 𝟙_ (ClassCategory CuspFree) ⟶ _) ≫
    (coevClass ≫ (twistWordClass w ⊗ₘ 𝟙 (cuspLetter .minus)))
  rw [hws, hw, tensorHom_id]
  rfl

open TwistedComposites in
/-- Every 1-morphism from the pair to the unit is, up to cusps, the evaluation turned by a word
before a chain. -/
theorem exists_iso_ev_chain (Y : pairPt ⟶ (unit : presentation.Free)) :
    ∃ (w : List Bool) (ws : List (List Bool))
      (π : Y ≅ (tensorHom (IntPowers.word rightTwist leftTwist w) (𝟙 negPt) ≫ evHom) ≫
        chainHom ws), IsPastingIso cusps π := by
  obtain ⟨hmul, ha, hb, hone⟩ := wordTwist_spec
  let A := cuspLetter .plus
  let B := cuspLetter .minus
  let φ : A ⊗ B ⟶ 𝟙_ (ClassCategory CuspFree) :=
    cls (cuspValues.evalHom (a := .tensor plusWord minusWord) (b := .unit) Y)
  have hc : IsComposite cuspLetter wordTwist evClass coevClass (L := [Point.plus, Point.minus])
      (L' := []) (MonoidalElbows.evFirst φ (𝟙_ _)) := by
    refine isComposite_of_eq ?_ ((isRead_words (v := .tensor plusWord minusWord) (w := .unit) Y) [])
    change _ = ((α_ A B _) ≪≫ whiskerLeftIso _ (Iso.refl _) ≪≫ Iso.refl _).inv ≫ φ ▷ 𝟙_ _ ≫
      (λ_ (𝟙_ _)).hom
    simp [MonoidalElbows.evFirst]
  obtain ⟨f, l, ⟨w, hw⟩, hl, he⟩ := hc.exists_eq_twisted_ev isZigzag_cusps
    (nofun : Point.plus ≠ Point.minus) hmul hb hone ha
  obtain ⟨ws, hws⟩ := exists_loops_eq_chainHom l hl
  refine ⟨w, ws, exists_isPastingIso_of_cls ?_⟩
  have hinj : φ = (f ▷ B ≫ evClass) ≫ loops cuspLetter evClass coevClass l := by
    have h : MonoidalElbows.evFirst φ (𝟙_ _) ≫ 𝟙 _ =
        MonoidalElbows.evFirst (f ▷ B ≫ evClass) (𝟙_ _) ≫
          loops cuspLetter evClass coevClass l := by
      rw [Category.comp_id, he, ← Category.assoc, whiskerRight_comp_evFirst]
    rw [evFirst_unit_comp, evFirst_unit_comp, cancel_epi, Category.comp_id] at h
    exact h
  refine ((eq_of_heq (classOf_heq_evalHom (v := .tensor plusWord minusWord) (w := .unit)
      Y)).symm.trans
    hinj).trans ?_
  change _ = ((twistWordClass w ⊗ₘ 𝟙 B) ≫ evClass) ≫
    (classOf cusps (chainHom ws) : 𝟙_ (ClassCategory CuspFree) ⟶ _)
  rw [hws, hw, tensorHom_id]
  rfl

end FreeFramed

end CobordismLow
