/-
The sublink of a union of components, as a diagram of its own.
-/
import Canon.Lemmas.Diagram.CablePlanarGeneral
import Canon.Lemmas.Diagram.ErasePlanar
import Canon.Lemmas.StateCircles.SublinkSum
import Canon.Lemmas.LinkPoly.KauffmanStacking

/-!
# The diagram of a sublink

For a union `T` of components of a diagram the crossings with all darts in `T` are those of the
sublink.  Erasing the others, that is, pulling the strands straight through them, leaves a
diagram, planar like every diagram, in which every arc is a path of the strands of the first
diagram (`Diagram.PD.exists_erases_sublink`).
-/

namespace Diagram.PD

open StateCircles

open Classical in
/-- **The diagram of a sublink.**  The crossings outside a union `T` of components can be
erased. -/
theorem exists_erases_sublink (D : PD) {T : Finset D.Dart}
    (hT : (circleSetoid D.edge D.opp).IsSaturated (T : Set D.Dart)) :
    ∃ (cs : List D.Crossing) (E : PD) (f : E.Crossing → D.Crossing) (r : E.Crossing → ZMod 4),
      cs.Nodup ∧ D.ErasesVia cs E f r ∧
      (∀ d, d ∈ Set.range (relabelDart f r) ↔ d.1 ∈ liveWithin Prod.fst Finset.univ T) ∧
      (∀ (b : Bool) x, relabelDart f r (E.smooth (fun _ => b) x) =
        D.smooth (fun _ => b) (relabelDart f r x)) ∧
      ∀ x', ∃ n : ℕ, relabelDart f r (E.edge x') =
          D.edge ((fun y => D.opp (D.edge y))^[n] (relabelDart f r x')) ∧
        ∀ i < n, D.edge ((fun y => D.opp (D.edge y))^[i] (relabelDart f r x')) ∉
          Set.range (relabelDart f r) := by
  have hopp : ∀ d, d ∈ T → D.opp d ∈ T := fun d hd =>
    hT d _ (circleSetoid_apply_right D.edge D.opp d) hd
  -- the numbers of copies that keep exactly the crossings inside `T`
  obtain ⟨m, hm⟩ : ∃ m : D.Component → ℕ, ∀ d, 0 < D.strandMult m d ↔ d ∈ T := by
    refine ⟨fun i => if ∃ d ∈ T, D.componentOf d = i then 1 else 0, fun d => ?_⟩
    unfold PD.strandMult
    constructor
    · intro hpos
      obtain ⟨e, he, hed⟩ : ∃ e ∈ T, D.componentOf e = D.componentOf d := by
        by_contra hcon
        simp only [if_neg hcon, lt_irrefl] at hpos
      exact hT e d ((D.componentOf_eq_iff_rel e d).1 hed) he
    · intro hd
      show 0 < if ∃ e ∈ T, D.componentOf e = D.componentOf d then 1 else 0
      rw [if_pos ⟨d, hd, rfl⟩]
      exact Nat.one_pos
  have hkeep : ∀ c, c ∈ liveWithin Prod.fst Finset.univ T ↔ D.InCable m c := by
    intro c
    simp only [liveWithin, Finset.mem_filter, Finset.mem_univ, true_and, PD.InCable, hm]
    refine ⟨fun hc => ⟨hc (c, 0) rfl, hc (c, 1) rfl⟩, ?_⟩
    rintro ⟨h0, h1⟩ ⟨c', i⟩ rfl
    have hfour : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 0 + 2 ∨ i = 1 + 2 := by decide
    rcases hfour i with rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact hopp _ h0
    · exact hopp _ h1
  set cs := (Finset.univ.filter fun c => ¬ D.InCable m c).toList with hcsdef
  have hcs : cs.Nodup := Finset.nodup_toList _
  have hmem : ∀ c, c ∈ cs ↔ ¬ D.InCable m c := fun c => by simp [hcsdef]
  have hnext : ∀ d, D.InCable m d.1 → D.straightened cs d = D.nextInCable m d := by
    intro d hd
    obtain ⟨t, -, hmin, hsurv, e⟩ := D.nextInCable_spec m d hd
    refine D.straightened_eq_of_exits hcs (fun hc => (hmem _).1 hc hd) ?_
    rw [e]
    have key : ∀ s, s ≤ t → D.Exits cs (D.edge (D.strandStep^[t - s] d))
        (D.edge (D.strandStep^[t] d)) := by
      intro s
      induction s with
      | zero => exact fun _ => PD.Exits.done fun hc => (hmem _).1 hc hsurv
      | succ s ih =>
        intro hs
        refine PD.Exits.step ((hmem _).2 (hmin _ (by omega))) ?_
        have e' : t - s = t - (s + 1) + 1 := by omega
        have := ih (by omega)
        rw [e', Function.iterate_succ_apply'] at this
        exact this
    have := key t le_rfl
    rwa [Nat.sub_self] at this
  obtain ⟨E, f, r, he⟩ := D.exists_erases cs (by
    intro w _ hw hsum
    obtain ⟨B, hB⟩ := D.isPlanar.exists_potential_nextInCable m w
      (fun d hd => by rw [← hnext d hd]; exact hw d)
      (fun c hc => hsum c fun hc' => (hmem c).1 hc' hc)
    refine ⟨B, fun d hd => ?_, fun d hd => ?_⟩
    all_goals
      have hin : D.InCable m d.1 := by
        by_contra hno
        exact hd ((hmem _).2 hno)
      obtain ⟨-, h2⟩ := hB d hin
      rw [hnext d hin]
    · rw [(hB _ (D.inCable_nextInCable m d hin)).1, h2, ← hnext d hin, hw]
      push_cast
      ring
    · rw [h2]
      ring)
  set φ : E.Dart → D.Dart := PD.relabelDart f r with hφ
  have hφdef : ∀ x : E.Dart, φ x = (f x.1, x.2 + r x.1) := fun _ => rfl
  have hφinj : Function.Injective φ := PD.relabelDart_injective he.2.1 r
  have hrange : ∀ d, d ∈ Set.range φ ↔ D.InCable m d.1 := by
    intro d
    constructor
    · rintro ⟨x, rfl⟩
      by_contra hno
      exact (he.2.2.1 _).1 ((hmem _).2 hno) x.1 rfl
    · intro hd
      obtain ⟨x, hx⟩ : ∃ x, f x = d.1 := by
        by_contra hcon
        exact (hmem _).1 ((he.2.2.1 _).2 fun x hx => hcon ⟨x, hx⟩) hd
      exact ⟨(x, d.2 - r x), Prod.ext hx (sub_add_cancel _ _)⟩
  have hin : ∀ x, D.InCable m (φ x).1 := fun x => (hrange _).1 ⟨x, rfl⟩
  have hedge : ∀ x, φ (E.edge x) = D.nextInCable m (φ x) := fun x =>
    (he.2.2.2.1 x.1 x.2).symm.trans (hnext _ (hin x))
  have hsmooth : ∀ (b : Bool) x, φ (E.smooth (fun _ => b) x) = D.smooth (fun _ => b) (φ x) := by
    intro b x
    have hov : D.isOver (φ x) = E.isOver x := he.2.2.2.2 x.1 x.2
    rw [hφdef] at hov
    simp only [hφdef, PD.smooth, hov]
    split_ifs
    · exact Prod.ext rfl (add_right_comm _ _ _)
    · exact Prod.ext rfl (by ring)
  have hret : ∀ x', ∃ n : ℕ, φ (E.edge x') = D.edge ((fun y => D.opp (D.edge y))^[n] (φ x')) ∧
      ∀ i < n, D.edge ((fun y => D.opp (D.edge y))^[i] (φ x')) ∉ Set.range φ := by
    intro x'
    obtain ⟨t, -, hmin, -, e⟩ := D.nextInCable_spec m (φ x') (hin x')
    exact ⟨t, (hedge x').trans e, fun i hi hr => hmin i hi ((hrange _).1 hr)⟩
  refine ⟨cs, E, f, r, hcs, he, fun d => ?_, hsmooth, hret⟩
  rw [hkeep]
  exact hrange d

end Diagram.PD
