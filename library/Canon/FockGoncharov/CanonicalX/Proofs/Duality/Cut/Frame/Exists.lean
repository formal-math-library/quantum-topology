import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Frame.Apart
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Frame.Moves
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Normal.Exists
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.SpanA.Peel

/-!
# The frame of a normal chart

The bands of a normal chart, one tree for every component with band leaves only and the
components with loops make up a frame, with degree vectors of shear zero that have constant
non-negative weights on the exponents of a homogeneous function of non-negative degree.

## Main results

* `IsBandChart.exists_isFrame`: the frame of a normal chart.
* `exists_isFrame`: some chart of every graph has a frame for a homogeneous function.
-/

namespace ConjectureProofs.FGDuality.Cut

open FockGoncharov FockGoncharov.TrivalentRibbonGraph Stable

variable {E : Type*} {Γ : TrivalentRibbonGraph E}

variable [Fintype E] [DecidableEq E] {B : Finset E}

section Chart

variable {D : Γ.Hole → ℤ} {Nonneg : (E → ℤ) → Prop}
  (hN : ∀ h, shear Γ h = 0 →
    (∃ t : ℤ, 0 ≤ t ∧ ∀ m, monomialDegree Γ m = D → pairing h m = t) → Nonneg h)
  (hD : ∀ p, 0 ≤ D p)

include hN hD

/-- **The frame of a normal chart.** -/
theorem IsBandChart.exists_isFrame (hc : IsBandChart Γ B) (hn : IsNormal Γ B D) :
    ∃ (L : List (E × E)) (T : List (Tree E)), IsFrame Γ L T Nonneg := by
  classical
  obtain ⟨L, hbands, hoff, hL⟩ := hc.exists_bands
  -- what a tree carries
  let Good : Tree E → Prop := fun c => IsTreeEdge Γ B c.root.1 ∧
    (IsOffBands L c.root.1 ∧ c.left.Hangs Γ c.root ∧ c.right.Hangs Γ (otherEnd c.root) ∧
      c.left.OnBands L ∧ c.right.OnBands L ∧ Nonneg c.outer) ∧
    (¬ ∃ C, FixedComponent Γ L Nonneg C ∧ c.root.1 ∈ C) ∧
    ∀ e, e ∈ c.edges ↔ Reach Γ B c.root e
  suffices key : ∀ S : List E, ∃ T : List (Tree E), (∀ c ∈ T, Good c) ∧
      (T.flatMap Tree.edges).Nodup ∧ ∀ e ∈ S, IsTreeEdge Γ B e → (∃ c ∈ T, e ∈ c.edges) ∨
        ∃ C, FixedComponent Γ L Nonneg C ∧ e ∈ C by
    obtain ⟨T, hT, hnodup, hcov⟩ := key (Finset.univ : Finset E).toList
    refine ⟨L, T, hbands, fun c hc' => (hT c hc').2.1, hnodup, fun e he => ?_,
      fun C hC c hc' e he heC => ?_⟩
    · by_cases hl : Γ.IsLoop e
      · obtain ⟨y, rfl, hy⟩ : ∃ y : E × Bool, y.1 = e ∧ Γ.rot y = otherEnd y := by
          rcases hl with h | h
          exacts [⟨(e, false), rfl, h⟩, ⟨(e, true), rfl, h⟩]
        rcases hcov _ (by simp) (hc.isTreeEdge_stem hy) with ⟨c, hcT, hxc⟩ | ⟨C, hC, hxC⟩
        · obtain ⟨hroot, ⟨-, hl', hr', hbl, hbr, -⟩, -, hreach⟩ := hT c hcT
          exact absurd hxc (not_reach_stem hy hc hoff hroot hl' hr' hbl hbr hreach)
        · exact Or.inr ⟨C, hC, hC.loop_mem hy hc hoff hxC⟩
      · exact hcov e (by simp) ⟨hl, (hoff e).1 he⟩
    · obtain ⟨hroot, -, hnf, hreach⟩ := hT c hc'
      obtain ⟨x, rfl, hx | hx⟩ := (hreach e).1 he <;>
        rcases Relation.ReflTransGen.cases_tail hx with e | ⟨q, hq', hq⟩
      · exact hnf ⟨C, hC, by rwa [← e]⟩
      · exact hC.not_turn hc hoff (x := otherEnd x) (z := otherEnd q) heC hq.1
          (Below.free (x := q) hq' hroot) (turn_otherEnd hq.2)
      · exact hnf ⟨C, hC, by rwa [e] at heC⟩
      · exact hC.not_turn hc hoff (x := otherEnd x) (z := otherEnd q) heC hq.1
          (Below.free (x := q) hq' hroot) (turn_otherEnd hq.2)
  intro S
  induction S with
  | nil => exact ⟨[], by simp, by simp, by simp⟩
  | cons e S ih =>
    obtain ⟨T, hT, hnodup, hcov⟩ := ih
    by_cases hdone : IsTreeEdge Γ B e → (∃ c ∈ T, e ∈ c.edges) ∨
        ∃ C, FixedComponent Γ L Nonneg C ∧ e ∈ C
    · exact ⟨T, hT, hnodup, List.forall_mem_cons.2 ⟨hdone, hcov⟩⟩
    push Not at hdone
    obtain ⟨he, hnot, hnfix⟩ := hdone
    rcases hc.component_cases hN hD hn hoff hL (d := (e, false)) he with
      ⟨c, hroot, hl, hr, hbl, hbr, hout, hsl, hsr, hpl, hpr, hml, hmr⟩ | ⟨C, hC, heC⟩
    swap
    · exact absurd heC (hnfix C hC)
    obtain ⟨r, u, u'⟩ := c
    obtain rfl : r = (e, false) := hroot
    have hreach := mem_edges_iff_reach (c := ⟨(e, false), u, u'⟩) hl hr hpl hpr hml hmr
    have hgood : Good ⟨(e, false), u, u'⟩ :=
      ⟨he, ⟨(hoff e).2 he.2, hl, hr, hbl, hbr, hout⟩, fun ⟨C, hC, h⟩ => hnfix C hC h, hreach⟩
    refine ⟨⟨(e, false), u, u'⟩ :: T, List.forall_mem_cons.2 ⟨hgood, hT⟩, ?_,
      List.forall_mem_cons.2 ⟨fun _ => Or.inl ⟨_, List.mem_cons_self, by simp [Tree.edges]⟩,
        fun k hk hkf => (hcov k hk hkf).imp_left fun ⟨c, hc', h⟩ =>
          ⟨c, List.mem_cons_of_mem _ hc', h⟩⟩⟩
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨nodup_edges hc he hl hr hpl hpr hsl hsr, hnodup, fun k hk k' hk' hkk => ?_⟩
    subst hkk
    obtain ⟨c, hc', hkc⟩ := List.mem_flatMap.1 hk'
    obtain ⟨x, rfl, hx | hx⟩ := (hreach k).1 hk <;>
      exact hnot c hc' (((hT c hc').2.2.2 _).2 ((((hT c hc').2.2.2 _).1 hkc).below (a := otherEnd x)
        (Below.reverse hx he)))

end Chart

/-- **Some chart has a frame.** For a homogeneous function of non-negative degree the vectors of
the degrees have constant non-negative weights on its exponents. -/
theorem exists_isFrame {D : Γ.Hole → ℤ} (hD : ∀ p, 0 ≤ D p)
    {f : FractionRing (MvPolynomial E ℤ)} (hf : IsHomogeneous Γ D f) :
    ∃ (w : List E) (L : List (E × E)) (T : List (Tree E)),
      IsFrame (flips Γ w) L T (DegConst Γ f w) := by
  obtain ⟨w, B, hc, hn⟩ := exists_normalChart Γ D
  obtain ⟨L, T, hT⟩ := hc.exists_isFrame (Nonneg := DegConst Γ f w)
    (fun h hs ⟨t, ht, hm⟩ => ⟨hs, t, ht, fun Q hQ m hm' => hm m (funext fun q => by
      obtain ⟨p, rfl⟩ := (flipsHole Γ w).surjective q
      rw [Equiv.symm_apply_apply]
      exact congrFun (SpanA.chartDegree_eq_of_mem_support hf hQ hm') p)⟩)
    (fun q => hD _) hn
  exact ⟨w, L, T, hT⟩

end ConjectureProofs.FGDuality.Cut
