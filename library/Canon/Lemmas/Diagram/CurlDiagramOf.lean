/-
Diagrams of links with a curl added.
-/
import Canon.Lemmas.Diagram.MoveSigns
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Diagram.SaddleBraid.Curl

/-!
# A curl does not change the link

`Diagram.PD.IsMarking.exists_curl_of_labels` draws a code with a curl more once its darts carry
the numbers of the curves.  Here the numbers are supplied: an old dart keeps the number of its
curve, and the darts of the curl get that of the arc on which it lies, or, for a curl by itself,
that of a curve without crossings, of which the code without the curl has one for each loop.

## Main results

* `Diagram.PD.IsDiagramOf.of_erasesCarrying_curl`,
  `Diagram.PD.IsDiagramOfSphere.of_addsCurl`: the code with the curl is a diagram of the same link.
-/

open scoped Manifold ContDiff

namespace Diagram

namespace PD

variable {k : ℕ}

/-- **A code with a curl more is a diagram of the same link**, in `ℝ³` and for any number of
components. -/
theorem IsDiagramOf.of_erasesCarrying_curl {P Q : PD} {o : P.Orientation}
    {o' : Q.Orientation}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (h : P.IsDiagramOf o L) {d : Q.Dart} (hd : Q.edge d = Q.rot d)
    (he : Q.ErasesCarrying [d.1] P o'.out o.out) : Q.IsDiagramOf o' L := by
  classical
  obtain ⟨f, r, hE, hdir⟩ := he
  obtain ⟨D, ⟨comp, par, hm⟩, hL⟩ := h
  have hsurj : ∀ w : Q.Dart, w.1 ≠ d.1 → ∃ z : P.Dart, w = (f z.1, z.2 + r z.1) := fun w hw => by
    by_contra hne
    refine hw (List.mem_singleton.1 ((hE.2.2.1 w.1).2 fun x hx => hne ?_))
    exact ⟨(x, w.2 - r x), Prod.ext hx.symm (sub_add_cancel _ _).symm⟩
  have hne : ∀ z : P.Dart, (f z.1, z.2 + r z.1).1 ≠ d.1 := fun z =>
    (hE.2.2.1 d.1).1 (List.mem_singleton_self _) z.1
  choose pre hpre using hsurj
  have hinj : ∀ a b : P.Dart, ((f a.1, a.2 + r a.1) : Q.Dart) = (f b.1, b.2 + r b.1) → a = b := by
    intro a b e
    have e1 : a.1 = b.1 := hE.2.1 (congrArg Prod.fst e)
    have e2 := congrArg Prod.snd e
    simp only [e1] at e2
    exact Prod.ext e1 (add_right_cancel e2)
  -- the numbers of the darts, for a given number of the curl
  let lab : Fin k → Q.Dart → Fin k := fun i w =>
    if hw : w.1 = d.1 then i else comp (pre w hw)
  have hold : ∀ i (z : P.Dart), lab i (f z.1, z.2 + r z.1) = comp z := fun i z => by
    show dite _ _ _ = _
    rw [dif_neg (hne z)]
    exact congrArg comp (hinj _ _ (hpre _ (hne z))).symm
  have hat : ∀ i (w : Q.Dart), w.1 = d.1 → lab i w = i := fun i w hw => dif_pos hw
  have hopp : ∀ i w, lab i (Q.opp w) = lab i w := fun i w => by
    by_cases hw : w.1 = d.1
    · rw [hat i w hw, hat i (Q.opp w) hw]
    · obtain ⟨z, rfl⟩ : ∃ z : P.Dart, w = (f z.1, z.2 + r z.1) := ⟨_, hpre w hw⟩
      have e : Q.opp (f z.1, z.2 + r z.1) = (f (P.opp z).1, (P.opp z).2 + r (P.opp z).1) := by
        show ((f z.1, z.2 + r z.1 + 2) : Q.Dart) = (f z.1, z.2 + 2 + r z.1)
        rw [add_right_comm]
      rw [e, hold, hold, (hm.1 z).1]
  have hcurl : ∀ i (w : Q.Dart), w.1 = d.1 → (Q.edge w).1 = d.1 → lab i (Q.edge w) = lab i w :=
    fun i w hw hw' => by rw [hat i _ hw', hat i _ hw]
  have hfour : ∀ w : Q.Dart, w.1 = d.1 →
      w = d ∨ w = Q.rot d ∨ w = Q.opp d ∨ w = Q.opp (Q.rot d) := by
    rintro ⟨c, j⟩ (rfl : c = d.1)
    have key : ∀ i j : ZMod 4, j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 1 + 2 := by decide
    rcases key d.2 j with e | e | e | e
    exacts [.inl (Prod.ext rfl e), .inr (.inl (Prod.ext rfl e)),
      .inr (.inr (.inl (Prod.ext rfl e))), .inr (.inr (.inr (Prod.ext rfl e)))]
  obtain ⟨i, hedge, hfree⟩ : ∃ i, (∀ w, lab i (Q.edge w) = lab i w) ∧
      (Q.edge (Q.opp d) = Q.opp (Q.rot d) → ∀ z, comp z ≠ i) := by
    rcases hE.curl_cases hd with ⟨h23, hl, he⟩ | ⟨y, hy, hy', -, he⟩
    · -- the curl is a component by itself and takes a curve without crossings
      obtain ⟨⟨i, hi⟩⟩ : Nonempty {i : Fin k // ∀ t, D i t ∉ D.crossings} := by
        refine (Nat.card_pos_iff.1 ?_).1
        rw [← hm.2.2.2.2.2.2, hl]
        exact Nat.succ_pos _
      refine ⟨i, fun w => ?_, fun _ z hz => hi (par z) (hz ▸ hm.mem_crossings z)⟩
      by_cases hw : w.1 = d.1
      · refine hcurl i w hw ?_
        rcases hfour w hw with rfl | rfl | rfl | rfl
        · rw [hd]; rfl
        · rw [← hd, Q.edge_edge]
        · rw [h23]; rfl
        · rw [← h23, Q.edge_edge]; rfl
      · obtain ⟨z, rfl⟩ : ∃ z : P.Dart, w = (f z.1, z.2 + r z.1) := ⟨_, hpre w hw⟩
        rw [he z, hold, hold, hm.comp_edge]
    · -- the curl lies on the arc at `y`
      refine ⟨comp y, fun w => ?_, fun h23 => absurd ?_ (hne y)⟩
      · by_cases hw : w.1 = d.1
        · rcases hfour w hw with rfl | rfl | rfl | rfl
          · exact hcurl _ _ hw (by rw [hd]; rfl)
          · exact hcurl _ _ hw (by rw [← hd, Q.edge_edge])
          · rw [hy, hold, hat _ _ hw]
          · rw [hy', hold, hm.comp_edge, hat _ _ hw]
        · obtain ⟨z, rfl⟩ : ∃ z : P.Dart, w = (f z.1, z.2 + r z.1) := ⟨_, hpre w hw⟩
          by_cases hz : z = y
          · subst hz
            rw [← hy, Q.edge_edge, hy, hold]
            exact hat _ _ rfl
          by_cases hz' : z = P.edge y
          · subst hz'
            rw [← hy', Q.edge_edge, hy', hold, hm.comp_edge]
            exact hat _ _ rfl
          rw [he z hz hz', hold, hold, hm.comp_edge]
      · rw [← hy, h23]
        rfl
  obtain ⟨D', comp', par', hL', hm', -⟩ := hm.exists_curl_of_labels hL hd hE
    (fun z => hdir z.1 z.2) hedge (hopp i) (hold i) fun h23 z => by
      rw [hat i d rfl]
      exact hfree h23 z
  exact ⟨D', ⟨comp', par', hm'⟩, hL'⟩

/-- **A curl does not change the link**: if a code presents a link with each of its directions,
then, with each of its directions, so does the code with a curl added. -/
theorem IsDiagramOfSphere.of_addsCurl {P Q : PD} {positive : Bool} (h : AddsCurl positive P Q)
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (hP : ∀ o : P.Orientation, P.IsDiagramOfSphere o K) (o' : Q.Orientation) :
    Q.IsDiagramOfSphere o' K := by
  obtain ⟨d, hd, -, he⟩ := h
  obtain ⟨o, ho⟩ := he.exists_erasesCarrying o'
  obtain ⟨L, hK, hL⟩ := hP o
  exact ⟨L, hK, hL.of_erasesCarrying_curl hd ho⟩

end PD

end Diagram
