/-
The standard handles between standard closed sentences as whiskered generating cells.
-/
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.Marked
import Canon.Lemmas.BordismPresentation.Generation.NormalForm.ClosedStandard

/-!
# The standard handles as whiskered cells

The generating cells `ν`, `μ` and `ε†` are placed in standard closed sentences by whiskering
alone: `ν` next to the standard sentence, `μ` between the last handle of one component and the
first of the next, `ε†` after the cup of a component.  The sentences so obtained differ from
standard ones by associators and unitors only, which are mapping cylinders: the value of the
placed cell is, up to realised isomorphisms at its two ends, a cell between standard sentences
with one component more, two components joined, or one handle more.

## Main results

* `BordismPresentation.Generation.exists_isRealised_newComponent`: the ends of `ν`.
* `BordismPresentation.Generation.isMarkedIso_joinedComponents`,
  `BordismPresentation.Generation.exists_isRealised_joinedComponents`: the ends of `μ`; the
  first keeps track of the two components.
* `BordismPresentation.Generation.exists_isRealised_raisedGenus`: the ends of `ε†`.
-/

open CategoryTheory Bicategory BordismB
open CategoryTheory.Bicategory.RibbonGen₁ (A one)
open BordismB.BordismBicat (monoidalCells)

noncomputable section

namespace BordismPresentation.Generation

open TwoBordism (Class)

section Symbols

universe u

variable {G₀ : Type u} {o : G₀ → (BordismBicat 1).carrier}
  {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  {m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b →
    ((BordismBicat 1).evalWord o a ⟶ (BordismBicat 1).evalWord o b)}
  {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b →
    BinarySentence G₁ a b → Type u}
  {t : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    ((BordismBicat 1).evalSentence o m f ⟶ (BordismBicat 1).evalSentence o m g)}
  {a b c d : FreeMonoidalCategory G₀}

/-- The associator is realised. -/
theorem exists_isRealised_assoc (f : BinarySentence G₁ a b) (g : BinarySentence G₁ b c)
    (h : BinarySentence G₁ c d) :
    ∃ p, IsRealised o m t (h.comp (g.comp f)) ((h.comp g).comp f) p := by
  obtain ⟨_, hΘ, -⟩ := (monoidalCells 1).associator ((BordismBicat 1).evalSentence o m f)
    ((BordismBicat 1).evalSentence o m g) ((BordismBicat 1).evalSentence o m h)
  exact (exists_isRealised_of_symbol_inv (t := t) (.assocComp h g f) hΘ).imp fun _ hp => hp.1

/-- An identity applied first is removed by a realised isomorphism. -/
theorem exists_isRealised_comp_id (f : BinarySentence G₁ a b) :
    ∃ p, IsRealised o m t (f.comp (.id a)) f p := by
  obtain ⟨_, hΘ, -⟩ := (monoidalCells 1).leftUnitor ((BordismBicat 1).evalSentence o m f)
  exact (exists_isRealised_of_symbol (t := t) (.rightUnitComp f) hΘ).imp fun _ hp => hp.1

/-- An identity applied afterwards is removed by a realised isomorphism. -/
theorem exists_isRealised_id_comp (f : BinarySentence G₁ a b) :
    ∃ p, IsRealised o m t ((BinarySentence.id b).comp f) f p := by
  obtain ⟨_, hΘ, -⟩ := (monoidalCells 1).rightUnitor ((BordismBicat 1).evalSentence o m f)
  exact (exists_isRealised_of_symbol (t := t) (.leftUnitComp f) hΘ).imp fun _ hp => hp.1

/-- The mark with the one label `i` on all points. -/
def constMark {A : Type*} (f : BinarySentence G₁ a b) (i : A) :
    A → (valueBordism o m f).carrier → Prop :=
  fun x _ => x = i

/-- A composite both of whose parts have one label has that label. -/
theorem markComp_constMark {B : Type*} (f : BinarySentence G₁ a b) (g : BinarySentence G₁ b c)
    (i : B) :
    markComp (constMark (m := m) f i) (constMark (m := m) g i) = constMark (g.comp f) i := by
  funext x z
  refine propext ⟨fun h => ?_, fun h => ?_⟩
  · rcases h with ⟨_, h, -⟩ | ⟨_, h, -⟩ <;> exact h
  · rcases glue_cases _ _ z with ⟨w, hw⟩ | ⟨w, hw⟩
    · exact .inl ⟨w, h, hw⟩
    · exact .inr ⟨w, h, hw⟩

end Symbols

variable {o : PUnit.{1} → (BordismBicat 1).carrier}
  {m : ∀ {a b : FreeMonoidalCategory PUnit.{1}}, RibbonGen₁.{0} a b →
    ((BordismBicat 1).evalWord o a ⟶ (BordismBicat 1).evalWord o b)}
  {G₂ : ∀ {a b : FreeMonoidalCategory PUnit.{1}}, BinarySentence RibbonGen₁.{0} a b →
    BinarySentence RibbonGen₁.{0} a b → Type}
  {t : ∀ {a b : FreeMonoidalCategory PUnit.{1}} {f g : BinarySentence RibbonGen₁.{0} a b},
    G₂ f g → ((BordismBicat 1).evalSentence o m f ⟶ (BordismBicat 1).evalSentence o m g)}

/-- The handles of a composite add. -/
theorem exists_isRealised_handles_comp (b : ℕ) : ∀ a : ℕ,
    ∃ p, IsRealised o m t ((handles b).comp (handles a)) (handles (b + a)) p
  | 0 => exists_isRealised_comp_id _
  | a + 1 =>
    let ⟨_, hp⟩ :=
      exists_isRealised_assoc (RibbonGen₁.m.comp RibbonGen₁.Δ) (handles a) (handles b)
    let ⟨_, hq⟩ := exists_isRealised_handles_comp b a
    ⟨_, hp.trans ((IsRealised.refl (RibbonGen₁.m.comp RibbonGen₁.Δ)).glue hq)⟩

/-- The sentence before the place of `μ` in the component with `a` handles. -/
abbrev beforeJoin (a : ℕ) : BinarySentence RibbonGen₁.{0} .unit A :=
  (handles a).comp RibbonGen₁.u

/-- The sentence after the place of `μ` in the component with `b` handles, also the one after the
place of `ε†`. -/
abbrev afterJoin (b : ℕ) : BinarySentence RibbonGen₁.{0} A .unit :=
  RibbonGen₁.e.comp (handles b)

/-- A component with `b + a` handles ends in `b` of them after `a`. -/
theorem exists_isRealised_afterJoin_beforeJoin (a b : ℕ) :
    ∃ p, IsRealised o m t ((afterJoin b).comp (beforeJoin a))
      (closedComponentSentence (b + a)) p := by
  obtain ⟨_, h₁⟩ := exists_isRealised_assoc (t := t) RibbonGen₁.u (handles a) (afterJoin b)
  obtain ⟨_, h₂⟩ := exists_isRealised_assoc (t := t) (handles a) (handles b) RibbonGen₁.e
  obtain ⟨_, h₃⟩ := exists_isRealised_handles_comp (o := o) (m := m) (t := t) b a
  exact ⟨_, h₁.trans ((IsRealised.refl RibbonGen₁.u).glue
    (h₂.symm.trans (h₃.glue (IsRealised.refl RibbonGen₁.e))))⟩

/-- **The ends of `ν`.**  A standard sentence is one after `I_1`, and `e ∘ u` before it adds a
component without handles. -/
theorem exists_isRealised_newComponent (hs : List ℕ) :
    (∃ p, IsRealised o m t (closedStandard hs)
      ((closedStandard hs).comp (one .unit)) p) ∧
    ∃ q, IsRealised o m t ((closedStandard hs).comp (RibbonGen₁.e.comp RibbonGen₁.u))
      (closedStandard (0 :: hs)) q := by
  obtain ⟨_, h₁⟩ := exists_isRealised_comp_id (t := t) (closedStandard hs)
  obtain ⟨_, h₂⟩ := exists_isRealised_comp_id (t := t) RibbonGen₁.e.{0}
  exact ⟨⟨_, h₁.symm⟩,
    ⟨_, ((IsRealised.refl RibbonGen₁.u).glue h₂.symm).glue
      (IsRealised.refl (closedStandard hs))⟩⟩

/-- **The incoming end of `μ`, with its two components.**  Two components are the place of `μ`
with the handles of the first before it and of the second after it; the first component carries
the label `i` and consists of the part before and of the cap, the second carries `j` and consists
of the cup and of the part after. -/
theorem isMarkedIso_joinedComponents {B : Type*} (a b : ℕ) (i j : B) :
    IsMarkedIso o m t ((closedComponentSentence b).comp (closedComponentSentence a))
      ((afterJoin b).comp ((RibbonGen₁.u.comp RibbonGen₁.e).comp (beforeJoin a)))
      (markComp (constMark _ i) (constMark _ j))
      (markComp (markComp (constMark _ i) (markComp (constMark _ i) (constMark _ j)))
        (constMark _ j)) := by
  have hfirst : IsMarkedIso o m t (closedComponentSentence a)
      (RibbonGen₁.e.comp (beforeJoin a)) (constMark _ i)
      (markComp (constMark _ i) (constMark _ i)) := by
    have h := (IsMarkedIso.assoc (t := t) RibbonGen₁.u (handles a) RibbonGen₁.e
      (constMark (o := o) (m := m) _ i) (constMark _ i) (constMark _ i)).symm
    rwa [markComp_constMark, markComp_constMark, markComp_constMark] at h
  have hsecond : IsMarkedIso o m t (closedComponentSentence b)
      ((afterJoin b).comp RibbonGen₁.u) (constMark _ j)
      (markComp (constMark _ j) (constMark _ j)) := by
    rw [markComp_constMark]
    exact IsMarkedIso.refl _ _
  exact (hfirst.glue hsecond).trans <|
    (IsMarkedIso.assoc _ _ _ _ _ _).symm.trans <|
      ((IsMarkedIso.assoc _ _ _ _ _ _).glue (IsMarkedIso.refl _ _))

/-- **The incoming end of `μ` next to a standard sentence.**  The two components are the first
two. -/
theorem isMarkedIso_joinedComponents_closedStandard {B : Type*} (a b : ℕ) (hs : List ℕ)
    (i j k : B) :
    IsMarkedIso o m t (closedStandard (a :: b :: hs))
      ((closedStandard hs).comp
        ((afterJoin b).comp ((RibbonGen₁.u.comp RibbonGen₁.e).comp (beforeJoin a))))
      (markComp (constMark _ i) (markComp (constMark _ j) (constMark _ k)))
      (markComp
        (markComp (markComp (constMark _ i) (markComp (constMark _ i) (constMark _ j)))
          (constMark _ j))
        (constMark _ k)) :=
  (IsMarkedIso.assoc _ _ _ (constMark _ i) (constMark _ j) (constMark _ k)).symm.trans
    ((isMarkedIso_joinedComponents a b i j).glue (IsMarkedIso.refl _ _))

/-- **The outgoing end of `μ`.**  The place of `μ` after the cell is a component with the handles
of both. -/
theorem exists_isRealised_joinedComponents (a b : ℕ) (hs : List ℕ) :
    ∃ q, IsRealised o m t
      ((closedStandard hs).comp ((afterJoin b).comp ((one A).comp (beforeJoin a))))
      (closedStandard ((a + b) :: hs)) q := by
  obtain ⟨_, h₁⟩ := exists_isRealised_id_comp (t := t) (beforeJoin a)
  obtain ⟨_, h₂⟩ := exists_isRealised_afterJoin_beforeJoin (o := o) (m := m) (t := t) a b
  rw [Nat.add_comm a b]
  exact ⟨_, ((h₁.glue (IsRealised.refl (afterJoin b))).trans h₂).glue
    (IsRealised.refl (closedStandard hs))⟩

/-- **The ends of `ε†`.**  The identity after the cup is the component with `a` handles, and a
handle there is the component with `a + 1` handles. -/
theorem exists_isRealised_raisedGenus (a : ℕ) :
    (∃ p, IsRealised o m t (closedComponentSentence a)
      ((afterJoin a).comp ((one A).comp RibbonGen₁.u)) p) ∧
    ∃ q, IsRealised o m t
      ((afterJoin a).comp ((RibbonGen₁.m.comp RibbonGen₁.Δ).comp RibbonGen₁.u))
      (closedComponentSentence (a + 1)) q := by
  obtain ⟨_, h₁⟩ := exists_isRealised_id_comp (t := t) RibbonGen₁.u.{0}
  obtain ⟨_, h₂⟩ := exists_isRealised_assoc (t := t) RibbonGen₁.u
    (RibbonGen₁.m.comp RibbonGen₁.Δ) (afterJoin a)
  obtain ⟨_, h₃⟩ := exists_isRealised_assoc (t := t) (RibbonGen₁.m.comp RibbonGen₁.Δ)
    (handles a) RibbonGen₁.e
  exact ⟨⟨_, h₁.symm.glue (IsRealised.refl (afterJoin a))⟩,
    ⟨_, h₂.trans ((IsRealised.refl RibbonGen₁.u).glue h₃.symm)⟩⟩

end BordismPresentation.Generation
