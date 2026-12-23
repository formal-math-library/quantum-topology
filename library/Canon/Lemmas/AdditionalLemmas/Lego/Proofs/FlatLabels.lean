/-
Labels of the moves in groups which cancel along the relations.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.PushWalks
import Canon.Lemmas.Links2.Proofs.FinePattern.Holonomy
import Canon.Surface.LegoTeichmuller.Proofs.Connectivity

/-!
# Flat labels

Label the pairs of classes of standard markings by elements of a group, so that the labels cancel
along the cells of the complex of moves.  If all such labels are the differences of functions, then
the complex is simply connected.

## Main definitions

* `AdditionalLemmas.Lego.IsFlat θ`: the labels cancel along the cells.

## Main results

* `AdditionalLemmas.Lego.IsFlat.relator`, `AdditionalLemmas.Lego.IsFlat.square`: the labels along relators and
  squares.
* `AdditionalLemmas.Lego.isSimplyConnectedWith_of_potentials`: labels decide whether closed walks are
  null.
-/

open scoped Manifold ContDiff
open Surface SimpleGraph BordismPresentation.FlagWalks Published2.Links.TwoComplex

noncomputable section

universe u

namespace AdditionalLemmas.Lego

section Lists

variable {V : Type*} {G : SimpleGraph V} {Γ : Type*} [Group Γ]

/-- There is a walk through the vertices of a list whose neighbours are equal or adjacent. -/
theorem exists_runsThrough : ∀ (L : List V) (a : V), (a :: L).IsChain (Near G) →
    ∃ p : G.Walk a ((a :: L).getLast (List.cons_ne_nil a L)), RunsThrough (a :: L) p
  | [], a, _ => ⟨.nil, .nil a⟩
  | b :: L, a, h => by
    obtain ⟨h1, h2⟩ := List.isChain_cons_cons.1 h
    obtain ⟨p, hp⟩ := exists_runsThrough L b h2
    exact ⟨_, .cons (length_stepWalk_le h1) hp⟩

/-- The labels along a walk through a list. -/
theorem holonomy_eq_prod {K : TwoComplex V} {θ : V → V → Γ} (h1 : ∀ a, θ a a = 1)
    {a b : V} {L : List V} {p : K.Walk a b} (hp : RunsThrough L p) :
    holonomy θ p = (L.zipWith θ L.tail).prod := by
  induction hp with
  | nil a => rfl
  | @cons a b c L p q hp _ ih =>
    rw [holonomy_append, ih]
    refine congrArg (· * _) ?_
    cases p with
    | nil => exact (h1 a).symm
    | cons h p =>
      cases p with
      | nil => exact mul_one _
      | cons _ _ => simp at hp

end Lists

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type u} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S} {g n : ℕ} {Γ : Type*} [Group Γ]

/-- The neighbours in a list of classes through which a word leads are equal or adjacent. -/
theorem Spells.isChain : ∀ {w : List Letter} {L : List (StandardMarkingClass X)}, Spells w L →
    L.IsChain (Near (Surface.legoGraph X))
  | [], [_], _ => List.isChain_singleton _
  | _ :: _, _ :: _ :: _, h => List.isChain_cons_cons.2 ⟨near_of_leads h.1, h.2.isChain⟩

/-- **Flat labels**: labels of the pairs of classes in a group which cancel along the cells. -/
structure IsFlat (θ : StandardMarkingClass X → StandardMarkingClass X → Γ) : Prop where
  /-- Constant steps have the label `1`. -/
  self : ∀ a, θ a a = 1
  /-- Reversed steps have inverse labels. -/
  mul_symm : ∀ a b, θ a b * θ b a = 1
  /-- The labels along a cell cancel. -/
  cell : ∀ {a} {L : List (StandardMarkingClass X)}, ∀ p ∈ relatorCells X a, RunsThrough L p →
    (L.zipWith θ L.tail).prod = 1

/-- The graph of moves is connected. -/
theorem connected_legoGraph (X : ESurface I S) (hS : IsOfType S g n 0) (hgn : 2 < 2 * g + n) :
    (Surface.legoGraph X).Connected := by
  obtain ⟨M, hM⟩ := BordismPresentation.Markings.exists_isStandard X hS hgn
  have : Nonempty (StandardMarkingClass X) := ⟨cls ⟨M, hM⟩⟩
  refine ⟨fun a b => ?_⟩
  obtain ⟨_, A, rfl, hA⟩ := a
  obtain ⟨_, B, rfl, hB⟩ := b
  exact reachable_legoGraph X hS hA hB

/-- **Labels decide whether closed walks are null.**  If all flat labels are the differences of
functions, then the complex of moves is simply connected. -/
theorem isSimplyConnectedWith_of_potentials (hS : IsOfType S g n 0) (hgn : 2 < 2 * g + n)
    (h : ∀ (Γ : Type u) [Group Γ] (θ : StandardMarkingClass X → StandardMarkingClass X → Γ),
      IsFlat θ → ∃ f : StandardMarkingClass X → Γ, ∀ a b, (Surface.legoGraph X).Adj a b →
        θ a b = (f a)⁻¹ * f b) :
    (Surface.legoGraph X).IsSimplyConnectedWith (relatorCells X) := by
  let K : TwoComplex (StandardMarkingClass X) := ⟨Surface.legoGraph X, relatorCells X⟩
  refine ⟨connected_legoGraph X hS hgn, fun r p =>
    walkHomotopic_nil (K := K) (fun r => h _ (loopLabel K r) ?_) r p⟩
  have h0 : ∀ a b, ¬ K.Adj a b → loopLabel K r a b = 1 := fun a b hab => dif_neg fun h => hab h.2
  have h1 : ∀ a, loopLabel K r a a = 1 := fun a => h0 a a K.irrefl
  have hθ := isCocycle_loopLabel (K := K) r
  refine ⟨h1, fun a b => ?_, fun p hp hL => (holonomy_eq_prod h1 hL).symm.trans (hθ.cell _ p hp)⟩
  by_cases hab : K.Adj a b
  · exact hθ.mul_symm a b hab
  · rw [h0 a b hab, h0 b a fun h => hab h.symm, mul_one]

namespace IsFlat

variable {θ : StandardMarkingClass X → StandardMarkingClass X → Γ} (hθ : IsFlat θ)
include hθ

/-- Reversed steps have inverse labels. -/
theorem inv_eq (a b : StandardMarkingClass X) : (θ a b)⁻¹ = θ b a :=
  inv_eq_of_mul_eq_one_right (hθ.mul_symm a b)

/-- **The labels along a relator cancel.** -/
theorem relator {U : Set S} {b : ℕ} {w : List Letter} {M : StandardMarking X}
    {L : List (StandardMarking X)} (hU : IsOfType U g 0 b) (hw : IsRelator g b w)
    (hL : ∀ M' ∈ M :: L, ∀ N ∈ M :: L, Marking.AgreeOutside U M'.1 N.1)
    (hs : Spells w ((M :: L).map cls))
    (he : ((M :: L).map cls).getLast (by simp) = cls M) :
    (((M :: L).map cls).zipWith θ (L.map cls)).prod = 1 := by
  obtain ⟨p, hp⟩ := exists_runsThrough (L.map cls) (cls M) hs.isChain
  have key : ∀ {b} (p : (Surface.legoGraph X).Walk (cls M) b), RunsThrough ((M :: L).map cls) p →
      b = cls M → (((M :: L).map cls).zipWith θ (L.map cls)).prod = 1 := by
    rintro _ p hp rfl
    exact hθ.cell p (.inr ⟨U, g, b, w, M :: L, hU, hw, hL, hs, hp⟩) hp
  exact key p hp he

/-- **The labels along a square agree.** -/
theorem square {M M₁ M₁₂ M₂ : StandardMarking X} {U₁ U₂ : Set S}
    (hd : Disjoint U₁ U₂) (h₁ : Marking.AgreeOutside U₁ M.1 M₁.1)
    (h₁' : Marking.AgreeOutside U₁ M₂.1 M₁₂.1) (h₂ : Marking.AgreeOutside U₂ M.1 M₂.1)
    (h₂' : Marking.AgreeOutside U₂ M₁.1 M₁₂.1)
    (a₁ : Near (Surface.legoGraph X) (cls M) (cls M₁))
    (a₁' : Near (Surface.legoGraph X) (cls M₂) (cls M₁₂))
    (a₂ : Near (Surface.legoGraph X) (cls M) (cls M₂))
    (a₂' : Near (Surface.legoGraph X) (cls M₁) (cls M₁₂)) :
    θ (cls M) (cls M₁) * θ (cls M₁) (cls M₁₂) = θ (cls M) (cls M₂) * θ (cls M₂) (cls M₁₂) := by
  have hsymm : ∀ {x y : StandardMarkingClass X}, Near (Surface.legoGraph X) x y →
      Near (Surface.legoGraph X) y x := fun h => h.imp Eq.symm SimpleGraph.Adj.symm
  obtain ⟨p, hp⟩ := exists_runsThrough (G := Surface.legoGraph X)
    [cls M₁, cls M₁₂, cls M₂, cls M] (cls M) (by simp [a₁, a₂', hsymm a₁', hsymm a₂])
  have h := hθ.cell p (.inl ⟨M, M₁, M₁₂, M₂, U₁, U₂, hd, h₁, h₁', h₂, h₂', hp⟩) hp
  simp only [List.tail_cons, List.zipWith_cons_cons, List.zipWith_nil_right, List.prod_cons,
    List.prod_nil, mul_one] at h
  rw [← mul_assoc, ← hθ.inv_eq (cls M₂) (cls M₁₂), ← hθ.inv_eq (cls M) (cls M₂), ← mul_inv_rev] at h
  exact mul_inv_eq_one.1 h

end IsFlat

end AdditionalLemmas.Lego
