/-
The state circles, pieces and alternation of a connected sum of two diagram codes.
-/
import Canon.Diagram.Alternating
import Canon.Lemmas.Diagram.ConnectSumCircles
import Canon.Lemmas.Diagram.ConnectSumSplit
import Canon.Lemmas.Diagram.CircleCount
import Canon.Lemmas.Diagram.SwitchCount
import Canon.Lemmas.Tangle.ResolveSemantics

/-!
# Counts on a connected sum

* `Diagram.PD.numCircles_connectSum_add_one`: a state of a connected sum has one circle less than
  its two restrictions together.
* `Diagram.PD.numCircles_connectSum_const_add`: hence the all-`A` and the all-`B` state of the sum
  have together two circles less than those of the two summands.
* `Diagram.PD.isConnected_connectSum`: a connected sum of connected codes with crossings is
  connected.
* `Diagram.PD.Iso.isAlternating_iff`: alternation is unchanged by relabelling.
-/

namespace Diagram

namespace PD

open Equiv

variable {D₁ D₂ : PD} {a : D₁.Dart} {b : D₂.Dart}

/-- **The circles of a state of a connected sum** are those of the two restrictions, less one. -/
theorem numCircles_connectSum_add_one (s : (D₁.connectSum a D₂ b).State) :
    (D₁.connectSum a D₂ b).numCircles s + 1 =
      D₁.numCircles (fun c => s (Fin.castAdd D₂.numCrossings c)) +
        D₂.numCircles fun c => s (Fin.natAdd D₁.numCrossings c) := by
  classical
  have hS2 := (D₁.connectSum a D₂ b).smoothPerm_smoothPerm s
  have hE0 : ∀ d, sumEdgePerm a b (sumEdgePerm a b d) = d := sumEdgePerm_sumEdgePerm
  have hE0f : ∀ d, sumEdgePerm a b d ≠ d := by
    intro x
    rcases exists_sumInl_or_sumInr x with ⟨d, rfl⟩ | ⟨d, rfl⟩
    · rw [sumEdgePerm_sumInl]; exact sumInl_injective.ne (D₁.edge_ne d)
    · rw [sumEdgePerm_sumInr]; exact sumInr_injective.ne (D₂.edge_ne d)
  have hdisj : ¬ InvolutionPair.CircleRel ((D₁.connectSum a D₂ b).smoothPerm s) (sumEdgePerm a b) (sumInl a b a)
      (sumInr a b b) := fun h => not_circleRel_sumEdgePerm_sumInl_sumInr s a b
    ((InvolutionPair.circleRel_comm hS2 hE0 _ _).1 h)
  have key := (InvolutionPair.card_cycles_repair_mul hS2 ((D₁.connectSum a D₂ b).smooth_ne s) hE0 hE0f
    (sumInl_ne_sumInr (a := a) (b := b) a b)).1 hdisj
  rw [repair_sumEdgePerm, ← numCycles_eq_natCard_sameCycle, ← numCycles_eq_natCard_sameCycle] at key
  have e1 : numCycles ((D₁.connectSum a D₂ b).smoothPerm s * (D₁.connectSum a D₂ b).edgePerm) = numCycles ((D₁.connectSum a D₂ b).edgePerm * (D₁.connectSum a D₂ b).smoothPerm s) :=
    numCycles_eq_of_conj (D₁.connectSum a D₂ b).edgePerm ((D₁.connectSum a D₂ b).smoothPerm s * (D₁.connectSum a D₂ b).edgePerm) ((D₁.connectSum a D₂ b).edgePerm * (D₁.connectSum a D₂ b).smoothPerm s)
      fun _ => rfl
  have e2 : numCycles (sumEdgePerm a b * (D₁.connectSum a D₂ b).smoothPerm s) =
      numCycles (D₁.edgePerm * D₁.smoothPerm (fun c => s (Fin.castAdd D₂.numCrossings c))) + numCycles (D₂.edgePerm * D₂.smoothPerm (fun c => s (Fin.natAdd D₁.numCrossings c))) := by
    rw [← numCycles_sumCongr]
    refine (numCycles_eq_of_conj (sumDart D₁ D₂) _ _ ?_).symm
    rintro (d | d)
    · show sumEdgePerm a b ((D₁.connectSum a D₂ b).smooth s (sumInl a b d)) = sumInl a b (D₁.edge (D₁.smooth (fun c => s (Fin.castAdd D₂.numCrossings c)) d))
      rw [connectSum_smooth_sumInl, sumEdgePerm_sumInl]
    · show sumEdgePerm a b ((D₁.connectSum a D₂ b).smooth s (sumInr a b d)) = sumInr a b (D₂.edge (D₂.smooth (fun c => s (Fin.natAdd D₁.numCrossings c)) d))
      rw [connectSum_smooth_sumInr, sumEdgePerm_sumInr]
  have e3 : ∀ (D : PD) (t : D.State),
      numCycles (D.edgePerm * D.smoothPerm t) + 2 * D.loops = 2 * D.numCircles t := by
    intro D t
    rw [numCycles_eq_of_conj (D.smoothPerm t) (D.edgePerm * D.smoothPerm t)
      (D.smoothPerm t * D.edgePerm) fun _ => rfl]
    exact D.numCycles_smoothPerm_mul t
  have h0 := e3 (D₁.connectSum a D₂ b) s
  have h1 := e3 D₁ (fun c => s (Fin.castAdd D₂.numCrossings c))
  have h2 := e3 D₂ (fun c => s (Fin.natAdd D₁.numCrossings c))
  have hl : (D₁.connectSum a D₂ b).loops = D₁.loops + D₂.loops := rfl
  omega

/-- The all-`A` and the all-`B` state of a connected sum have together two circles less than
those of the two summands. -/
theorem numCircles_connectSum_const_add :
    (D₁.connectSum a D₂ b).numCircles (fun _ => false) +
        (D₁.connectSum a D₂ b).numCircles (fun _ => true) + 2 =
      (D₁.numCircles (fun _ => false) + D₁.numCircles fun _ => true) +
        (D₂.numCircles (fun _ => false) + D₂.numCircles fun _ => true) := by
  have h1 := numCircles_connectSum_add_one (a := a) (b := b) fun _ => false
  have h2 := numCircles_connectSum_add_one (a := a) (b := b) fun _ => true
  omega

/-- A connected sum of two connected codes is connected. -/
theorem isConnected_connectSum (h₁ : D₁.IsConnected) (h₂ : D₂.IsConnected) :
    (D₁.connectSum a D₂ b).IsConnected := by
  classical
  obtain ⟨l₁, r₁⟩ := h₁.loops_eq_zero_and_reflTransGen a.1
  obtain ⟨l₂, r₂⟩ := h₂.loops_eq_zero_and_reflTransGen b.1
  set S := D₁.connectSum a D₂ b with hS
  let L : D₁.Crossing → S.Crossing := fun c => Fin.castAdd D₂.numCrossings c
  let R : D₂.Crossing → S.Crossing := fun c => Fin.natAdd D₁.numCrossings c
  let J := Relation.ReflTransGen S.Adj
  have step : ∀ d : S.Dart, J d.1 (S.edge d).1 := fun d =>
    Relation.ReflTransGen.single ⟨d.2, rfl⟩
  have sy : ∀ {u w}, J u w → J w u := fun h => S.reflTransGen_adj_symm h
  have ja : J (L a.1) (R (D₂.edge b).1) := by
    have := step (sumInl a b a)
    rwa [connectSum_edge_sumInl_self] at this
  have ja' : J (L (D₁.edge a).1) (R b.1) := by
    have := step (sumInl a b (D₁.edge a))
    rwa [connectSum_edge_sumInl_edge] at this
  have hl : ∀ c, J (L a.1) (L c) ∨ J (L (D₁.edge a).1) (L c) := by
    intro c
    induction r₁ c with
    | refl => exact Or.inl Relation.ReflTransGen.refl
    | @tail c c' _ hcc ih =>
      obtain ⟨i, rfl⟩ := hcc
      by_cases h1 : ((c, i) : D₁.Dart) = a
      · rw [h1]; exact Or.inr Relation.ReflTransGen.refl
      by_cases h2 : ((c, i) : D₁.Dart) = D₁.edge a
      · rw [h2, D₁.edge_edge]; exact Or.inl Relation.ReflTransGen.refl
      have := step (sumInl a b (c, i))
      rw [connectSum_edge_sumInl_of_ne h1 h2] at this
      exact ih.imp (fun x => x.trans this) fun x => x.trans this
  have hr : ∀ c, J (R b.1) (R c) ∨ J (R (D₂.edge b).1) (R c) := by
    intro c
    induction r₂ c with
    | refl => exact Or.inl Relation.ReflTransGen.refl
    | @tail c c' _ hcc ih =>
      obtain ⟨i, rfl⟩ := hcc
      by_cases h1 : ((c, i) : D₂.Dart) = b
      · rw [h1]; exact Or.inr Relation.ReflTransGen.refl
      by_cases h2 : ((c, i) : D₂.Dart) = D₂.edge b
      · rw [h2, D₂.edge_edge]; exact Or.inl Relation.ReflTransGen.refl
      have := step (sumInr a b (c, i))
      rw [connectSum_edge_sumInr_of_ne h1 h2] at this
      exact ih.imp (fun x => x.trans this) fun x => x.trans this
  -- the two new arcs are joined inside one of the summands
  have hjoin : J (L a.1) (L (D₁.edge a).1) := by
    by_contra hne
    have hflow : ∀ c, J (L a.1) (R c) ↔ ¬ J (L (D₁.edge a).1) (R c) := by
      intro c
      refine ⟨fun h h' => hne (h.trans (sy h')), fun h => ?_⟩
      rcases hr c with h' | h'
      · exact absurd (ja'.trans h') h
      · exact ja.trans h'
    let P : D₂.Crossing → Prop := fun c => J (L a.1) (R c)
    have hbal : ∀ d : D₂.Dart, d ≠ b → d ≠ D₂.edge b → (P d.1 ↔ P (D₂.edge d).1) := by
      intro d h1 h2
      have := step (sumInr a b d)
      rw [connectSum_edge_sumInr_of_ne h1 h2] at this
      exact ⟨fun h => h.trans this, fun h => h.trans (sy this)⟩
    have hPb : ¬ P b.1 := (hflow _).not.2 (not_not.2 ja')
    have hPe : P (D₂.edge b).1 := ja
    -- count the ends at the crossings with `P`: four at each, paired by the arcs except one
    let T : Finset D₂.Dart := Finset.univ.filter fun d => P d.1
    have hT : Even T.card := by
      have : T = (Finset.univ.filter P) ×ˢ (Finset.univ : Finset (ZMod 4)) := by
        ext d; simp [T]
      rw [this, Finset.card_product, Finset.card_univ, ZMod.card]
      exact Even.mul_left (by decide) _
    have hTe : Even (T.erase (D₂.edge b)).card := by
      have hinv : ∀ d ∈ T.erase (D₂.edge b), D₂.edge d ∈ T.erase (D₂.edge b) := by
        intro d hd
        simp only [T, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
        have hdb : d ≠ b := fun e => hPb (e ▸ hd.2)
        refine ⟨fun e => hdb ?_, (hbal d hdb hd.1).1 hd.2⟩
        rw [← D₂.edge_edge d, e, D₂.edge_edge]
      have := Finset.sum_involution (s := T.erase (D₂.edge b)) (f := fun _ => (1 : ZMod 2))
        (fun d _ => D₂.edge d) (fun _ _ => by decide) (fun d _ _ => D₂.edge_ne d) hinv
        (fun d _ => D₂.edge_edge d)
      rw [Finset.sum_const, nsmul_one] at this
      exact (ZMod.natCast_eq_zero_iff_even).1 this
    have hmem : D₂.edge b ∈ T := by simp [T, hPe]
    have := Finset.card_erase_add_one hmem
    obtain ⟨m, hm⟩ := hT
    obtain ⟨m', hm'⟩ := hTe
    omega
  refine isConnected_of_forall_reflTransGen (show D₁.loops + D₂.loops = 0 by omega) (L a.1) ?_
  intro c
  rcases exists_castAdd_or_natAdd c with ⟨c₁, rfl⟩ | ⟨c₂, rfl⟩
  · exact (hl c₁).elim id fun h => hjoin.trans h
  · exact (hr c₂).elim (fun h => (hjoin.trans ja').trans h) fun h => ja.trans h

/-- A relabelling does not affect alternation. -/
theorem Iso.isAlternating_iff {D D' : PD} (h : D.Iso D') : D.IsAlternating ↔ D'.IsAlternating := by
  obtain ⟨-, e, r, he, ho⟩ := h
  constructor
  · intro ha x
    obtain ⟨c, i, rfl⟩ : ∃ c i, x = (e c, i + r c) :=
      ⟨e.symm x.1, x.2 - r (e.symm x.1), by simp⟩
    rw [he, ho c i, ← ha (c, i)]
    exact ho (D.edge (c, i)).1 (D.edge (c, i)).2
  · intro ha x
    have := ha (e x.1, x.2 + r x.1)
    rw [he, ho x.1 x.2] at this
    rw [← this]
    exact (ho (D.edge x).1 (D.edge x).2).symm

end PD

end Diagram
