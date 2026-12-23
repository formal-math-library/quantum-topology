/-
A layout with some of its crossings forgotten.
-/
import Canon.Lemmas.Diagram.Layout.OfMarking

/-!
# Forgetting crossings of a layout

A layout of a frame with more crossings is a layout of a frame with fewer, provided that at each
of the other crossings two free arcs of the smaller frame meet and the one of higher rank passes
over.

## Main results

* `Checks.CodeMoves.exists_isLayout_of_forget`: the layout of the smaller frame.
-/

open Set Filter Diagram Diagram.Layout
open scoped ContDiff Topology

noncomputable section

namespace Checks.CodeMoves

variable {k : ℕ} {G F : Frame k} {η : ℝ} {rk : G.Arc → ℕ}
  {p : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)} {z : Fin k → ℝ → ℝ}

/-- **A layout with some crossings forgotten.**  Let all double points of the projection be
crossings of `G`.  If the crossings of `F` are crossings of `G`, and at every other crossing of
`G` two free arcs of `F` meet, the one of higher rank above, then the layout of `G` is one of `F`,
for a small margin. -/
theorem exists_isLayout_of_forget (h : IsLayout { G with tree := Finset.univ } η rk p z)
    {rank : F.Arc → ℕ}
    (hkeep : ∀ c : F.Crossing, ∃ g : G.Crossing, SamePoint (F.over c) (G.over g) ∧
      SamePoint (F.under c) (G.under g) ∧ F.positive c = G.positive g)
    (hother : ∀ g : G.Crossing, (∃ c : F.Crossing, SamePoint (F.over c) (G.over g) ∧
      SamePoint (F.under c) (G.under g)) ∨ ∃ a b, a ∉ F.tree ∧ b ∉ F.tree ∧
        F.InArc a (G.under g) ∧ F.InArc b (G.over g) ∧ rank a < rank b) :
    ∃ η', IsLayout F η' rank p z := by
  have hpro : ∀ x, ({ G with tree := Finset.univ } : Frame k).Prohibited η x := fun x => by
    rcases ({ G with tree := Finset.univ } : Frame k).exists_inArc_or_isNode x with ⟨e, he⟩ | hx
    · exact he.prohibited (Finset.mem_univ e)
    · exact hx.prohibited h.margin.1.le
  -- the double points
  have hdouble : ∀ x y : CirclePoint k, p x.1 x.2 = p y.1 y.2 → ¬ SamePoint x y →
      F.IsPair x y ∨ ∃ g a b, a ∉ F.tree ∧ b ∉ F.tree ∧ F.InArc a (G.under g) ∧
        F.InArc b (G.over g) ∧ rank a < rank b ∧
          (SamePoint x (G.over g) ∧ SamePoint y (G.under g) ∨
            SamePoint x (G.under g) ∧ SamePoint y (G.over g)) := by
    intro x y e hne
    obtain ⟨g, hg⟩ := (h.unique x y (hpro x) e).resolve_left hne
    rcases hother g with ⟨c, ho, hu⟩ | ⟨a, b, ha, hb, hu, ho, hr⟩
    · refine Or.inl ⟨c, hg.imp ?_ ?_⟩
      · exact fun ⟨h1, h2⟩ => ⟨h1.trans ho.symm, h2.trans hu.symm⟩
      · exact fun ⟨h1, h2⟩ => ⟨h1.trans hu.symm, h2.trans ho.symm⟩
    · exact Or.inr ⟨g, a, b, ha, hb, hu, ho, hr, hg⟩
  -- a margin that keeps the forgotten crossings off the prohibited parameters
  have hev : ∀ᶠ η' in 𝓝[>] (0 : ℝ), ∀ g : G.Crossing, ∀ v : Bool,
      (∃ a ∉ F.tree, F.InArc a (if v then G.over g else G.under g)) →
        ¬ F.Prohibited η' (if v then G.over g else G.under g) := by
    refine eventually_all.2 fun g => eventually_all.2 fun v => ?_
    by_cases hv : ∃ a ∉ F.tree, F.InArc a (if v then G.over g else G.under g)
    · obtain ⟨a, ha, hga⟩ := hv
      filter_upwards [hga.eventually_not_prohibited ha] with η' hη' _ using hη'
    · exact Eventually.of_forall fun _ h => absurd h hv
  obtain ⟨η', hη', hoff⟩ := (F.eventually_isMargin.and hev).exists
  have hstretch : ∀ {x y : CirclePoint k}, SamePoint x y → F.Prohibited η' x →
      F.Prohibited η' y := by
    intro x y hxy hx
    have key : ∀ {e : F.Arc} {l r : ℝ}, F.OnStretch e l r x → F.OnStretch e l r y := by
      rintro e l r ⟨hc, n, hn⟩
      obtain ⟨hc', m, hm⟩ := hxy
      refine ⟨hc'.symm.trans hc, n + m, ?_⟩
      push_cast
      rwa [show y.2 + ((n : ℝ) + m) * (2 * Real.pi) = x.2 + n * (2 * Real.pi) by linarith]
    exact hx.imp (fun ⟨e, he⟩ => ⟨e, he.imp key key⟩) fun ⟨e, he, hs⟩ => ⟨e, he, key hs⟩
  have hper := h.periodic
  have hderiv : ∀ i, Function.Periodic (deriv (p i)) (2 * Real.pi) := fun i =>
    periodic_deriv (hper i)
  refine ⟨η', { margin := hη'
                contDiff := h.contDiff
                periodic := hper
                contDiff_height := h.contDiff_height
                periodic_height := h.periodic_height
                immersed_all := h.immersed_all
                immersed := fun x _ => h.immersed_all x.1 x.2
                meet := fun c => ?_, sign := fun c => ?_, over_higher := fun c => ?_
                unique := fun x y hx e => ?_, embedded := fun e x y hx hy hxy => ?_
                stacked := fun e e' x y he he' hx hy hxy hne => ?_ }⟩
  · obtain ⟨g, ho, hu, -⟩ := hkeep c
    rw [ho.apply_eq hper, hu.apply_eq hper]
    exact h.meet g
  · obtain ⟨g, ho, hu, hs⟩ := hkeep c
    rw [ho.apply_eq hderiv, hu.apply_eq hderiv, hs]
    exact h.sign g
  · by_contra hcon
    push Not at hcon
    rcases hdouble x y e hcon.1 with hp | ⟨g, a, b, ha, hb, hu, ho, -, hg⟩
    · exact hcon.2 hp
    · rcases hg with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact hoff g true ⟨b, hb, ho⟩ (hstretch h1 hx)
      · exact hoff g false ⟨a, ha, hu⟩ (hstretch h1 hx)
  · obtain ⟨g, ho, hu, -⟩ := hkeep c
    rw [ho.apply_eq h.periodic_height, hu.apply_eq h.periodic_height]
    exact h.over_higher g
  · by_contra hcon
    rcases hdouble x y hxy hcon with hp | ⟨g, a, b, -, -, hu, ho, hr, hg⟩
    · exact hp.isNode.not_inArc e hx
    · rcases hg with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hr.ne (congrArg rank (((hu.congr h2).unique hy).trans ((ho.congr h1).unique hx).symm))
      · exact hr.ne (congrArg rank (((hu.congr h1).unique hx).trans ((ho.congr h2).unique hy).symm))
  · have hcon : ¬ SamePoint x y := fun hs => hne ((hx.congr hs.symm).unique hy)
    rcases hdouble x y hxy hcon with hp | ⟨g, a, b, -, -, hu, ho, hr, hg⟩
    · exact absurd hx (hp.isNode.not_inArc e)
    · rcases hg with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain rfl := (ho.congr h1).unique hx
        obtain rfl := (hu.congr h2).unique hy
        refine Or.inr ⟨hr, ?_⟩
        rw [h1.apply_eq h.periodic_height, h2.apply_eq h.periodic_height]
        exact h.over_higher g
      · obtain rfl := (hu.congr h1).unique hx
        obtain rfl := (ho.congr h2).unique hy
        refine Or.inl ⟨hr, ?_⟩
        rw [h1.apply_eq h.periodic_height, h2.apply_eq h.periodic_height]
        exact h.over_higher g

end Checks.CodeMoves
