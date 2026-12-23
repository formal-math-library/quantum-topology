/-
The codes of the components of a code without crossings between components.
-/
import Canon.Diagram.Cable
import Canon.Lemmas.Diagram.SublinkCode
import Canon.Lemmas.Khovanov.DisjointUnion

/-!
# The component codes of an unmixed code

If every crossing of a code is a crossing of a component with itself, the code is the disjoint
union of the cables that keep one component once.  When the code is read off a plane diagram of a
link, these cables are diagrams of the components of the link.

## Main results

* `Diagram.PD.nonempty_decomposition_components`: the disjoint union.
* `Diagram.PD.exists_isDiagramOf_componentCode`: the cables are diagrams of the components.
-/

open scoped Manifold

namespace Diagram

namespace PD

variable {n : ℕ} {P : PD} (e : P.Component ≃ Fin n)

/-- The code that keeps the component numbered `i` alone. -/
def componentCode (i : Fin n) : PD := P.cable fun a => if e a = i then 1 else 0

/-- The crossing of the code that a crossing of a component code is. -/
def componentCrossing (i : Fin n) (q : (componentCode e i).Crossing) : P.Crossing :=
  (P.cableTriple (fun a => if e a = i then 1 else 0) q).1

/-- Different crossings of a component code are different crossings of the code, and they keep
their order. -/
theorem componentCrossing_strictMono (i : Fin n) : StrictMono (componentCrossing e i) := by
  classical
  set m : P.Component → ℕ := fun a => if e a = i then 1 else 0 with hm
  have hle : ∀ d, P.strandMult m d ≤ 1 := fun d => by
    unfold strandMult
    rw [hm]
    dsimp only
    split_ifs <;> simp
  have hinj : ∀ x y, componentCrossing e i x = componentCrossing e i y → x = y := fun x y h => by
    obtain ⟨a1, a2⟩ := P.cableTriple_valid m x
    obtain ⟨b1, b2⟩ := P.cableTriple_valid m y
    have h1 := hle ((P.cableTriple m x).1, 1)
    have h2 := hle ((P.cableTriple m x).1, 0)
    have h3 := hle ((P.cableTriple m y).1, 1)
    have h4 := hle ((P.cableTriple m y).1, 0)
    exact P.cableTriple_injective m (Prod.ext h (Prod.ext (by omega) (by omega)))
  intro x y hxy
  refine lt_of_le_of_ne (not_lt.1 fun hlt => ?_) fun h => hxy.ne (hinj x y h)
  -- the numbering of the crossings of a cable is lexicographic
  let N : ℕ → ℕ := fun j => if h : j < P.numCrossings then
    P.strandMult m (⟨j, h⟩, 1) * P.strandMult m (⟨j, h⟩, 0) else 0
  have hv : ∀ z : (componentCode e i).Crossing, ∃ u < N (componentCrossing e i z).1,
      (z : ℕ) = ∑ j ∈ Finset.range (componentCrossing e i z).1, N j + u := fun z => by
    let k := (finSigmaFinEquiv (n := fun c : P.Crossing =>
      P.strandMult m (c, 1) * P.strandMult m (c, 0))).symm z
    have hk : (z : ℕ) = ((finSigmaFinEquiv k : Fin _) : ℕ) :=
      congrArg Fin.val ((finSigmaFinEquiv (n := fun c : P.Crossing =>
        P.strandMult m (c, 1) * P.strandMult m (c, 0))).apply_symm_apply z).symm
    rw [finSigmaFinEquiv_apply] at hk
    refine ⟨k.2, ?_, hk.trans ?_⟩
    · show (k.2 : ℕ) < N k.1.1
      simp only [N, dif_pos k.1.2]
      exact k.2.2
    · rw [← Fin.sum_univ_eq_sum_range]
      refine congrArg (· + _) (Finset.sum_congr rfl fun j _ => ?_)
      simp only [N, dif_pos (j.2.trans k.1.2)]
      rfl
  obtain ⟨u, hu, hx⟩ := hv x
  obtain ⟨v, hv', hy⟩ := hv y
  have hsum : ∑ j ∈ Finset.range ((componentCrossing e i y : ℕ) + 1), N j ≤
      ∑ j ∈ Finset.range (componentCrossing e i x : ℕ), N j :=
    Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hlt)
  rw [Finset.sum_range_succ] at hsum
  have := Fin.lt_def.1 hxy
  omega

/-- In an unmixed code the darts at a crossing belong to one component. -/
theorem componentOf_eq_of_unmixed (hu : ∀ c, P.overComponent c = P.underComponent c)
    (c : P.Crossing) (u : ZMod 4) : P.componentOf (c, u) = P.componentOf (c, 0) := by
  have h1 : P.componentOf (c, 1) = P.componentOf (c, 0) := by
    have h := hu c
    unfold overComponent underComponent at h
    cases ho : P.oddOver c <;> rw [ho] at h
    · simpa using h.symm
    · simpa using h
  have h2 : P.componentOf (c, 2) = P.componentOf (c, 0) := P.componentOf_opp (c, 0)
  have h3 : P.componentOf (c, 3) = P.componentOf (c, 1) := P.componentOf_opp (c, 1)
  have hall : ∀ v : ZMod 4, v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by decide
  rcases hall u with rfl | rfl | rfl | rfl
  exacts [rfl, h1, h2, h3.trans h1]

/-- In an unmixed code a crossing is kept in the code of a component exactly when its strands
belong to it. -/
theorem inCable_componentCode_iff (hu : ∀ c, P.overComponent c = P.underComponent c) (i : Fin n)
    (c : P.Crossing) :
    P.InCable (fun a => if e a = i then 1 else 0) c ↔ e (P.componentOf (c, 0)) = i := by
  unfold InCable strandMult
  rw [componentOf_eq_of_unmixed hu c 1]
  by_cases h : e (P.componentOf (c, 0)) = i <;> simp [h]

/-- A component code has the loops of the code that are this component. -/
theorem card_loops_componentCode (hu : ∀ c, P.overComponent c = P.underComponent c) (i : Fin n) :
    Fintype.card {l : Fin P.loops // e (P.loopComponent l) = i} = (componentCode e i).loops := by
  classical
  set m : P.Component → ℕ := fun a => if e a = i then 1 else 0 with hm
  show _ = ∑ a : P.Component, if ∀ d : P.Dart, P.componentOf d = a → ¬ P.InCable m d.1 then m a
    else 0
  have key : ∀ a : P.Component,
      (if ∀ d : P.Dart, P.componentOf d = a → ¬ P.InCable m d.1 then m a else 0) =
        if ∃ l : Fin P.loops, P.loopComponent l = a ∧ e a = i then 1 else 0 := by
    intro a
    rcases a with a | l
    · induction a using Quotient.inductionOn with
      | h d =>
        show (if ∀ d' : P.Dart, P.componentOf d' = P.componentOf d → ¬ P.InCable m d'.1
            then m (P.componentOf d) else 0) =
          if ∃ l, P.loopComponent l = P.componentOf d ∧ e (P.componentOf d) = i then 1 else 0
        rw [if_neg (c := ∃ l, P.loopComponent l = P.componentOf d ∧ _)
          fun ⟨_, h, _⟩ => Sum.inr_ne_inl h]
        by_cases h : e (P.componentOf d) = i
        · refine if_neg fun hall => hall d rfl ((inCable_componentCode_iff e hu i _).2 ?_)
          rw [← componentOf_eq_of_unmixed hu d.1 d.2]
          exact h
        · simp [hm, h]
    · show (if ∀ d' : P.Dart, P.componentOf d' = P.loopComponent l → ¬ P.InCable m d'.1
            then m (P.loopComponent l) else 0) =
          if ∃ l', P.loopComponent l' = P.loopComponent l ∧ e (P.loopComponent l) = i then 1 else 0
      rw [if_pos fun d' (hd : P.componentOf d' = P.loopComponent l) => absurd hd Sum.inl_ne_inr]
      exact if_congr ⟨fun h => ⟨l, rfl, h⟩, fun ⟨_, _, h⟩ => h⟩ rfl rfl
  rw [Finset.sum_congr rfl fun a _ => key a, Finset.sum_boole, Fintype.card_subtype, Nat.cast_id]
  refine Finset.card_bij (fun l _ => P.loopComponent l) (fun l hl => ?_)
    (fun l _ l' _ h => Sum.inr.inj h) fun a ha => ?_
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, l, rfl, (Finset.mem_filter.1 hl).2⟩
  · obtain ⟨l, rfl, hl⟩ := (Finset.mem_filter.1 ha).2
    exact ⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩, rfl⟩

/-- **An unmixed code is the disjoint union of its component codes.** -/
theorem nonempty_decomposition_components (hu : ∀ c, P.overComponent c = P.underComponent c) :
    Nonempty (P.Decomposition (componentCode e)) := by
  classical
  have hkeep : ∀ i (q : (componentCode e i).Crossing),
      e (P.componentOf (componentCrossing e i q, 0)) = i := fun i q =>
    (inCable_componentCode_iff e hu i _).1 (P.cableTriple_valid _ q).inCable
  have hle : ∀ i a, (if e a = i then 1 else 0) ≤ 1 := fun i a => by split_ifs <;> simp
  refine ⟨{
    crossing := componentCrossing e
    loop := (Equiv.sigmaCongrRight fun i =>
      (Fintype.equivFinOfCardEq (card_loops_componentCode e hu i)).symm).trans
        (Equiv.sigmaFiberEquiv fun l : Fin P.loops => e (P.loopComponent l))
    bijective := ⟨?_, fun c => ?_⟩
    strictMono := componentCrossing_strictMono e
    edge_crossing := fun i x => ?_
    isOver_crossing := fun _ _ => rfl }⟩
  · rintro ⟨i, q⟩ ⟨i', q'⟩ h
    obtain rfl : i = i' := by
      have h1 := hkeep i q
      have h2 := hkeep i' q'
      dsimp only at h
      rw [h, h2] at h1
      exact h1.symm
    exact congrArg (Sigma.mk i) ((componentCrossing_strictMono e i).injective h)
  · set i := e (P.componentOf (c, 0)) with hi
    set m : P.Component → ℕ := fun a => if e a = i then 1 else 0 with hm
    have hc := (inCable_componentCode_iff e hu i c).2 hi.symm
    exact ⟨⟨i, (P.cableCode m).symm ⟨c, ⟨0, hc.2⟩, ⟨0, hc.1⟩⟩⟩,
      congrArg Sigma.fst ((P.cableCode m).apply_symm_apply _)⟩
  · obtain ⟨h1, h2⟩ := cableTriple_edge_of_le_one (hle i) x
    set d : P.Dart := (componentCrossing e i x.1, x.2) with hd
    have hin : P.InCable (fun a => if e a = i then 1 else 0) (P.edge d).1 := by
      rw [inCable_componentCode_iff e hu, ← componentOf_eq_of_unmixed hu _ (P.edge d).2,
        Prod.mk.eta, P.componentOf_edge, componentOf_eq_of_unmixed hu]
      exact hkeep i x.1
    have hn := P.nextInCable_eq_edge _ d hin
    have h1 : componentCrossing e i ((componentCode e i).edge x).1 = (P.edge d).1 :=
      h1.trans (congrArg Prod.fst hn)
    have h2 : ((componentCode e i).edge x).2 = (P.edge d).2 := h2.trans (congrArg Prod.snd hn)
    exact Prod.ext h1.symm h2.symm

/-- **The component codes are diagrams of the components.**  Let the code be read off the vertical
projection of a link so that every dart lies on the curve of its number. -/
theorem exists_isDiagramOf_componentCode {o : P.Orientation}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {D : PlaneDiagram n} {comp : P.Dart → Fin n} {par : P.Dart → ℝ}
    (hproj : D.IsProjectionOf L) (hm : P.IsMarking o D comp par)
    (he : ∀ d, e (P.componentOf d) = comp d) (i : Fin n) :
    ∃ oE : (componentCode e i).Orientation, (componentCode e i).IsDiagramOf oE (L.component i) := by
  obtain ⟨oE, hoE⟩ := exists_orientation_cable_of_le_one (P := P)
    (m := fun a => if e a = i then 1 else 0) (fun a => by split_ifs <;> simp) o
  let f : Fin 1 ↪ Fin n := ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩
  refine ⟨oE, D.subdiagram f, hm.presents_cable_subdiagram he (fun a => ⟨fun h => ?_, fun h => ?_⟩)
    oE hoE, L.component i, Knot.Link.IsotopicB.refl _, hproj.subdiagram f⟩
  · obtain ⟨_, h⟩ := h
    exact if_pos h.symm
  · exact if_neg fun h' => h ⟨0, h'.symm⟩

end PD

end Diagram
