/-
Labels of the changes of standard markings inside places of moves.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.FlatLabels
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.LocalSystem
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.PlanarMirror
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.TorusComplex

/-!
# Labels of steps

Let the moves of a surface have flat labels.  Two standard markings which agree outside a place of
moves are joined by walks inside it, and all these walks have one label, whatever the place: the
label of the step from the first to the second marking.

## Main definitions

* `AdditionalLemmas.Lego.walkLabel θ p`: the product of the labels along a walk.
* `AdditionalLemmas.Lego.stepLabel θ M N`: the label of a step.

## Main results

* `AdditionalLemmas.Lego.IsFlat.walkLabel_eq_stepLabel`: the label of a walk inside a place of moves.
-/

open scoped Manifold ContDiff
open Set Surface SimpleGraph BordismPresentation BordismPresentation.Markings
  Published2.Links.TwoComplex

noncomputable section

namespace AdditionalLemmas.Lego

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S} {g n : ℕ} {Γ : Type*} [Group Γ]
  {θ : StandardMarkingClass X → StandardMarkingClass X → Γ} {M N P : StandardMarking X}
  {U V W : Set S}

/-- The product of the labels along a walk of moves. -/
def walkLabel (θ : StandardMarkingClass X → StandardMarkingClass X → Γ)
    {a b : StandardMarkingClass X} (p : (Surface.legoGraph X).Walk a b) : Γ :=
  holonomy (K := ⟨Surface.legoGraph X, relatorCells X⟩) θ p

/-- The labels along two walks in succession. -/
theorem walkLabel_append {a b c : StandardMarkingClass X} (p : (Surface.legoGraph X).Walk a b)
    (q : (Surface.legoGraph X).Walk b c) :
    walkLabel θ (p.append q) = walkLabel θ p * walkLabel θ q :=
  holonomy_append (K := ⟨Surface.legoGraph X, relatorCells X⟩) p q

/-- Renaming the ends of a walk keeps its label. -/
theorem walkLabel_copy {a b a' b' : StandardMarkingClass X} (p : (Surface.legoGraph X).Walk a b)
    (ha : a = a') (hb : b = b') : walkLabel θ (p.copy ha hb) = walkLabel θ p := by
  subst ha hb
  rfl

/-- Homotopic walks have one label. -/
theorem IsFlat.walkLabel_eq (hθ : IsFlat θ) {a b : StandardMarkingClass X}
    {p q : (Surface.legoGraph X).Walk a b} (h : WalkHomotopic (relatorCells X) p q) :
    walkLabel θ p = walkLabel θ q := by
  refine IsCocycle.holonomy_eq (K := ⟨Surface.legoGraph X, relatorCells X⟩)
    ⟨fun a b _ => hθ.mul_symm a b, fun a p hp => ?_⟩ h
  rw [holonomy_eq_prod hθ.self (runsThrough_support p)]
  exact hθ.cell p hp (runsThrough_support p)

/-- Markings which agree outside two pieces are joined by a walk which is inside both. -/
theorem exists_insideWalk_inter (hS : IsOfType S g n 0) (h : Marking.AgreeOutside V M.1 N.1)
    (h' : Marking.AgreeOutside W M.1 N.1) :
    ∃ p : (Surface.legoGraph X).Walk (cls M) (cls N), InsideWalk V M N p ∧ InsideWalk W M N p := by
  obtain ⟨p, hp⟩ := exists_walk_inter hS h h'
  have key : ∀ {a b : Rel V M.1} (p : (relGraph V M.1).Walk a b),
      (∀ d ∈ p.darts, IsStepIn (V ∩ W) d.fst.1 d.snd.1) → ∀ A B : StandardMarking X,
        std a.1 = A → std b.1 = B → ∃ q : (Surface.legoGraph X).Walk (cls A) (cls B),
          InsideWalk (V ∩ W) A B q := by
    intro a b p
    induction p with
    | nil => rintro - _ _ rfl rfl; exact ⟨.nil, .nil _⟩
    | @cons a c b h p ih =>
      rintro hp _ _ rfl rfl
      obtain ⟨q, hq⟩ := ih (fun d hd => hp d (List.mem_cons_of_mem _ hd)) _ _ rfl rfl
      obtain ⟨U, hU, hm, hag⟩ := hp _ List.mem_cons_self
      obtain ⟨r, hr⟩ := exists_insideWalk (M := std a.1) (N := std c.1) hS hm
        (agreeOutside_standardise hag)
      exact ⟨r.append q, .append (hr.mono hU) hq⟩
  obtain ⟨q, hq⟩ := key p hp M N (std_val M) (std_val N)
  exact ⟨q, hq.mono inter_subset_left, hq.mono inter_subset_right⟩

open Classical in
/-- The label of the step from `M` to `N`, two standard markings which agree outside a place of
moves: the label of a walk inside this place. -/
def stepLabel (θ : StandardMarkingClass X → StandardMarkingClass X → Γ)
    (M N : StandardMarking X) : Γ :=
  if h : ∃ (V : Set S) (p : (Surface.legoGraph X).Walk (cls M) (cls N)),
      Marking.IsMovePiece V ∧ Marking.AgreeOutside V M.1 N.1 ∧ InsideWalk V M N p then
    walkLabel θ h.choose_spec.choose
  else 1

/-- The complexes of the places of moves are simply connected, if those of type `(0, 4)` are. -/
theorem InsideWalk.homotopic_of_isMovePiece (h4 : IsSimplyConnectedType 0 4) (hS : IsOfType S g n 0)
    (hV : Marking.IsMovePiece V) (h : Marking.AgreeOutside V M.1 N.1)
    {p q : (Surface.legoGraph X).Walk (cls M) (cls N)} (hp : InsideWalk V M N p)
    (hq : InsideWalk V M N q) : WalkHomotopic (relatorCells X) p q := by
  obtain h3 | h4' | h1 := hV
  exacts [hp.homotopic isSimplyConnectedType_zero_three hS h3 h hq, hp.homotopic h4 hS h4' h hq,
    hp.homotopic isSimplyConnectedType_torus hS h1 h hq]

namespace IsFlat

variable (hθ : IsFlat θ) (h4 : IsSimplyConnectedType 0 4) (hS : IsOfType S g n 0)
include hθ h4 hS

/-- **Labels of steps.**  Every walk inside a place of moves outside which its ends agree has the
label of the step between them. -/
theorem walkLabel_eq_stepLabel (hV : Marking.IsMovePiece V) (h : Marking.AgreeOutside V M.1 N.1)
    {p : (Surface.legoGraph X).Walk (cls M) (cls N)} (hp : InsideWalk V M N p) :
    walkLabel θ p = stepLabel θ M N := by
  have hex : ∃ (V : Set S) (p : (Surface.legoGraph X).Walk (cls M) (cls N)),
      Marking.IsMovePiece V ∧ Marking.AgreeOutside V M.1 N.1 ∧ InsideWalk V M N p :=
    ⟨V, p, hV, h, hp⟩
  obtain ⟨hW, h', hq⟩ := hex.choose_spec.choose_spec
  obtain ⟨r, hr, hr'⟩ := exists_insideWalk_inter hS h h'
  rw [stepLabel, dif_pos hex, hθ.walkLabel_eq (hp.homotopic_of_isMovePiece h4 hS hV h hr),
    hθ.walkLabel_eq (hr'.homotopic_of_isMovePiece h4 hS hW h' hq)]

/-- Constant steps have the label `1`. -/
theorem stepLabel_self (hV : Marking.IsMovePiece V) (h : M.1.IsAdapted V) : stepLabel θ M M = 1 :=
  (hθ.walkLabel_eq_stepLabel h4 hS hV (agreeOutside_refl h) (.nil M)).symm

/-- Steps inside one place of moves compose. -/
theorem stepLabel_mul (hV : Marking.IsMovePiece V) (h : Marking.AgreeOutside V M.1 N.1)
    (h' : Marking.AgreeOutside V N.1 P.1) :
    stepLabel θ M N * stepLabel θ N P = stepLabel θ M P := by
  obtain ⟨p, hp⟩ := exists_insideWalk hS hV h
  obtain ⟨q, hq⟩ := exists_insideWalk hS hV h'
  rw [← hθ.walkLabel_eq_stepLabel h4 hS hV h hp, ← hθ.walkLabel_eq_stepLabel h4 hS hV h' hq,
    ← hθ.walkLabel_eq_stepLabel h4 hS hV (agreeOutside_trans h h') (.append hp hq),
    walkLabel_append]

/-- Steps inside disjoint places of moves commute. -/
theorem stepLabel_square (hU : Marking.IsMovePiece U) (hV : Marking.IsMovePiece V)
    (hd : Disjoint U V) {M M₁ M₂ M₁₂ : StandardMarking X} (h₁ : Marking.AgreeOutside U M.1 M₁.1)
    (h₁' : Marking.AgreeOutside U M₂.1 M₁₂.1) (h₂ : Marking.AgreeOutside V M.1 M₂.1)
    (h₂' : Marking.AgreeOutside V M₁.1 M₁₂.1) :
    stepLabel θ M M₁ * stepLabel θ M₁ M₁₂ = stepLabel θ M M₂ * stepLabel θ M₂ M₁₂ := by
  obtain ⟨p, hp, q, hq, q', hq', p', hp', h⟩ := exists_square hS hU hV hd h₁ h₁' h₂ h₂'
  rw [← hθ.walkLabel_eq_stepLabel h4 hS hU h₁ hp, ← hθ.walkLabel_eq_stepLabel h4 hS hV h₂' hq,
    ← hθ.walkLabel_eq_stepLabel h4 hS hV h₂ hq', ← hθ.walkLabel_eq_stepLabel h4 hS hU h₁' hp',
    ← walkLabel_append, ← walkLabel_append, hθ.walkLabel_eq h]

end IsFlat

end AdditionalLemmas.Lego
