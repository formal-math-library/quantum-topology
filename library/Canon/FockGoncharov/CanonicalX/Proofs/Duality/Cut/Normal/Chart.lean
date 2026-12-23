import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Nonneg
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Rigidity
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Bands

/-!
# Band charts without cuts

In a band chart some edges pair up into bands, and the other edges that are not loops, the free
edges (`IsTreeEdge`), form trees whose leaves are band sides and loops.

## Main definitions

* `ConjectureProofs.FGDuality.Cut.IsBandChart`: a chart of bands and trees.
* `ConjectureProofs.FGDuality.Cut.IsNormal`: every loop is the only other leaf next to a band
  side or a loop, and next to a band its degree is at most that of the outer face.

## Main results

* `IsBandChart.head_cases`: the vertex at the head of a free edge.
* `CutsToTree.exists_isBandChart`: a chart of bands from successive cuts.
-/

namespace ConjectureProofs.FGDuality.Cut

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

variable {E : Type*}

/-- The edges of `B` pair up into bands; the free edges have heights that drop along every turn
from one of them to another. -/
structure IsBandChart (Γ : TrivalentRibbonGraph E) (B : Finset E) : Prop where
  /-- Every edge of `B` lies on a band of two edges of `B`. -/
  band : ∀ e ∈ B, ∃ e' ∈ B, IsBand Γ e e' ∨ IsBand Γ e' e
  /-- No vertex has three ends on bands. -/
  free_leg : ∀ x : E × Bool, x.1 ∈ B → (Γ.rot x).1 ∈ B → (Γ.rot (Γ.rot x)).1 ∉ B
  /-- The free edges form trees. -/
  exists_height : ∃ h : E × Bool → ℕ, ∀ d d' : E × Bool, IsTreeEdge Γ B d.1 → IsTreeEdge Γ B d'.1 →
    (d' = Γ.left d ∨ d' = Γ.right d) → h d' < h d

/-- For every loop, with the stem leading from it to a vertex whose next end is `q`: either `q`
belongs to a loop, or it belongs to a band and the degree inside the loop is at most the one
outside. -/
def IsNormal (Γ : TrivalentRibbonGraph E) (B : Finset E) (D : Γ.Hole → ℤ) : Prop :=
  ∀ y : E × Bool, Γ.rot y = otherEnd y →
    Γ.IsLoop (Γ.rot (otherEnd (Γ.rot (otherEnd y)))).1 ∨
      ((Γ.rot (otherEnd (Γ.rot (otherEnd y)))).1 ∈ B ∧ D (Γ.hole y) ≤ D (Γ.hole (otherEnd y)))

/-- Three ends make up a vertex, in this cyclic order. -/
def IsVertex (Γ : TrivalentRibbonGraph E) (x y z : E × Bool) : Prop :=
  Γ.rot x = y ∧ Γ.rot y = z

variable {Γ Γ' : TrivalentRibbonGraph E} {B B' : Finset E}

/-- The turn after the last end of a vertex gives the first. -/
theorem IsVertex.rot_last {x y z : E × Bool} (h : IsVertex Γ x y z) : Γ.rot z = x := by
  obtain ⟨rfl, rfl⟩ := h
  exact Γ.rot_rot_rot x

/-- A vertex may be listed from its second end. -/
theorem IsVertex.rotate {x y z : E × Bool} (h : IsVertex Γ x y z) : IsVertex Γ y z x :=
  ⟨h.2, h.rot_last⟩

/-- An end at a vertex is one of the three listed ends. -/
theorem IsVertex.of_sameVertex {x y z w : E × Bool} (h : IsVertex Γ x y z)
    (hw : SameVertex Γ x w) : w = x ∨ w = y ∨ w = z := by
  obtain ⟨rfl, rfl⟩ := h
  exact hw

/-- The three ends at a vertex are different. -/
theorem IsVertex.ne {x y z : E × Bool} (h : IsVertex Γ x y z) : x ≠ y ∧ y ≠ z ∧ z ≠ x := by
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨(Γ.rot_ne x).symm, (Γ.rot_ne _).symm, rot_rot_ne Γ x⟩

/-- The first edge of a band is no loop. -/
theorem not_isLoop_fst [DecidableEq E] {z₀ z₁ : E} (hb : IsBand Γ z₀ z₁) : ¬ Γ.IsLoop z₀ := by
  intro hl
  obtain ⟨j, hj⟩ := hb.exists_rot_eq false
  have hs : SameVertex Γ (z₁, j) (z₀, true) :=
    (show SameVertex Γ (z₁, j) (z₀, false) from Or.inr (Or.inl hj.symm)).trans
      (sameVertex_otherEnd (z := (z₀, false)) hl)
  rcases hs with e | e | e
  · exact hb.ne (congrArg Prod.fst e)
  · exact Bool.noConfusion (congrArg Prod.snd (hj.symm.trans e.symm))
  · exact (hb.leg_ne j).1 (congrArg Prod.fst e).symm

variable [DecidableEq E]

/-- The edges of bands are no loops. -/
theorem IsBandChart.not_isLoop (hc : IsBandChart Γ B) {e : E} (he : e ∈ B) : ¬ Γ.IsLoop e := by
  obtain ⟨e', -, hb | hb⟩ := hc.band e he
  · exact not_isLoop_fst hb
  · exact hb.not_isLoop

/-- At the vertex of an end on a band a further end is free. -/
theorem IsBandChart.exists_free (hc : IsBandChart Γ B) {x : E × Bool} (hx : x.1 ∈ B) :
    ∃ f, SameVertex Γ x f ∧ IsTreeEdge Γ B f.1 := by
  obtain ⟨e', he', hb⟩ := hc.band _ hx
  have key : ∀ a : E × Bool, SameVertex Γ x a → a.1 ∈ B → (Γ.rot a).1 ∈ B →
      ∃ f, SameVertex Γ x f ∧ IsTreeEdge Γ B f.1 := fun a hxa h0 h1 =>
    ⟨Γ.rot (Γ.rot a), hxa.rot.rot, not_isLoop_of_sameVertex (Or.inr (Or.inl rfl))
      (Γ.rot_ne a).symm (hc.not_isLoop h0) (hc.not_isLoop h1) (Or.inr (Or.inr rfl)),
      hc.free_leg a h0 h1⟩
  rcases hb with hb | hb
  · obtain ⟨j, hj⟩ := hb.exists_rot_eq x.2
    exact key (e', j) (SameVertex.symm (Or.inr (Or.inl hj.symm))) he' (by rw [hj]; exact hx)
  · exact key x (SameVertex.refl Γ x) hx (by rw [hb.rot_fst x.2]; exact he')

/-- **The vertex at the head of a free edge**: two free edges, a loop, or a band. -/
theorem IsBandChart.head_cases (hc : IsBandChart Γ B) {d : E × Bool} (hd : IsTreeEdge Γ B d.1) :
    (IsTreeEdge Γ B (Γ.right d).1 ∧ IsTreeEdge Γ B (Γ.left d).1) ∨
      (Γ.IsLoop (Γ.right d).1 ∧ Γ.rot (Γ.right d) = otherEnd (Γ.right d)) ∨
      ((Γ.right d).1 ∈ B ∧ (Γ.left d).1 ∈ B ∧ IsBand Γ (Γ.left d).1 (Γ.right d).1) := by
  set r := Γ.right d with hr
  set l := Γ.left d with hl
  have h1 : Γ.rot (otherEnd d) = r := (right_apply Γ d).symm
  have h3 : Γ.rot l = otherEnd d := rot_left Γ d
  have h2 : Γ.rot r = l := Γ.rot.injective (by rw [h3, ← h1, Γ.rot_rot_rot])
  have loopr : Γ.IsLoop r.1 → Γ.rot r = otherEnd r := fun h => by
    rcases (Reversal.isLoop_iff_rot Γ r).1 h with e | e
    · exact e
    · exact absurd (show Γ.IsLoop d.1 by
        rw [← otherEnd.injective (Γ.rot.injective (e.trans h1.symm))]; exact h) hd.1
  have loopl : Γ.IsLoop l.1 → Γ.IsLoop r.1 := fun h => by
    rcases (Reversal.isLoop_iff_rot Γ l).1 h with e | e
    · exact absurd (show Γ.IsLoop d.1 by
        rw [otherEnd.injective (h3.symm.trans e)]; exact h) hd.1
    · rw [← Γ.rot.injective (e.trans h2.symm)]
      exact h
  have bandr : r.1 ∈ B → l.1 ∈ B ∧ IsBand Γ l.1 r.1 := fun h => by
    obtain ⟨e', he', hb | hb⟩ := hc.band _ h
    · obtain ⟨j, hj⟩ := hb.exists_rot_eq r.2
      have e : ((e', j) : E × Bool) = otherEnd d := Γ.rot.injective (hj.trans h1.symm)
      exact absurd ((congrArg Prod.fst e : e' = d.1) ▸ he') hd.2
    · have e : l.1 = e' := by rw [← h2]; exact hb.rot_fst r.2
      exact e ▸ ⟨he', hb⟩
  have bandl : l.1 ∈ B → r.1 ∈ B := fun h => by
    obtain ⟨e', he', hb | hb⟩ := hc.band _ h
    · obtain ⟨j, hj⟩ := hb.exists_rot_eq l.2
      have e : ((e', j) : E × Bool) = r := Γ.rot.injective (hj.trans h2.symm)
      exact (congrArg Prod.fst e : e' = r.1) ▸ he'
    · have e : d.1 = e' := (congrArg Prod.fst h3).symm.trans (hb.rot_fst l.2)
      exact absurd (e ▸ he') hd.2
  by_cases hlr : Γ.IsLoop r.1
  · exact Or.inr (Or.inl ⟨hlr, loopr hlr⟩)
  by_cases hbr : r.1 ∈ B
  · exact Or.inr (Or.inr ⟨hbr, bandr hbr⟩)
  exact Or.inl ⟨⟨hlr, hbr⟩, fun h => hlr (loopl h), fun h => hbr (bandl h)⟩

section Cuts

variable {z₀ z₁ : E} {leg : Bool → E × Bool}

omit [DecidableEq E] in
/-- A loop of the cut graph is one of the two new loops or a loop of the graph. -/
theorem isLoop_of_cut (hc : IsCut Γ Γ' z₀ z₁ leg) {l : E} (hl : Γ'.IsLoop l) (h0 : l ≠ z₀)
    (h1 : l ≠ z₁) : Γ.IsLoop l := by
  have hz : ∀ i, (cond i z₁ z₀) ≠ l := fun i => by
    cases i
    · exact h0.symm
    · exact h1.symm
  have nl : ∀ b i, (l, b) ≠ leg i := by
    intro b i e
    rcases (Reversal.isLoop_iff_rot Γ' (leg i)).1 (e ▸ hl) with h | h
    · rw [hc.cut_rot_leg, ← e] at h
      exact hz i (congrArg Prod.fst h)
    · have h' := Γ'.rot.injective (h.trans (hc.cut_rot_loop' i).symm)
      rw [← e] at h'
      exact hz i (congrArg Prod.fst h').symm
  have same : ∀ b, Γ'.rot (l, b) = Γ.rot (l, b) := fun b => hc.rot_eq _ h0 h1 (nl b)
  unfold TrivalentRibbonGraph.IsLoop at hl ⊢
  rwa [← same, ← same]

omit [DecidableEq E] in
/-- The edges of a cut cycle are not loops. -/
theorem not_isLoop_cycle (hc : IsCut Γ Γ' z₀ z₁ leg) : ¬ Γ.IsLoop z₀ ∧ ¬ Γ.IsLoop z₁ := by
  constructor <;> rintro (e | e)
  · exact (hc.leg_fst_ne false).1 (congrArg Prod.fst ((hc.rot_first false).symm.trans e))
  · exact (hc.leg_fst_ne true).1 (congrArg Prod.fst ((hc.rot_first true).symm.trans e))
  · exact hc.ne (congrArg Prod.fst ((hc.rot_second false).symm.trans e))
  · exact hc.ne (congrArg Prod.fst ((hc.rot_second true).symm.trans e))

omit [DecidableEq E] in
/-- A vertex without loops of the cut graph is a vertex of the graph. -/
theorem rot_eq_of_isCut (hc : IsCut Γ Γ' z₀ z₁ leg) {y : E × Bool} (hy : ¬ Γ'.IsLoop y.1)
    (hr : ¬ Γ'.IsLoop (Γ'.rot y).1) : Γ.rot y = Γ'.rot y := by
  obtain ⟨l0, l1⟩ := isLoop_cut hc
  refine (hc.rot_eq y (fun e => hy (e ▸ l0)) (fun e => hy (e ▸ l1)) fun i e => hr ?_).symm
  rw [e, hc.cut_rot_leg]
  cases i
  · exact l0
  · exact l1

variable [Fintype E]

omit [Fintype E] in
/-- **A chart of bands from successive cuts.** -/
theorem CutsToTree.exists_isBandChart (h : CutsToTree Γ) : ∃ B, IsBandChart Γ B := by
  induction h with
  | @tree Γ ht =>
    obtain ⟨h, hh⟩ := ht
    exact ⟨∅, fun e he => absurd he (Finset.notMem_empty e),
      fun x hx => absurd hx (Finset.notMem_empty _),
      h, fun d d' hd hd' => hh d d' hd.1 hd'.1⟩
  | @cut Γ Γ' z₀ z₁ leg hc _ ih =>
    obtain ⟨B, hB⟩ := ih
    obtain ⟨l0, l1⟩ := isLoop_cut hc
    -- a vertex with an end on a band of the cut graph has no loop
    have clear : ∀ x y : E × Bool, x.1 ∈ B → SameVertex Γ' x y → ¬ Γ'.IsLoop y.1 := by
      intro x y hx hy
      obtain ⟨f, hxf, hf⟩ := hB.exists_free hx
      exact not_isLoop_of_sameVertex hxf (fun e => hf.2 (e ▸ hx)) (hB.not_isLoop hx) hf.1 hy
    have hleg : ∀ i, (leg i).1 ∉ B := fun i h => by
      refine clear (leg i) _ h (Or.inr (Or.inl rfl)) ?_
      rw [hc.cut_rot_leg]
      cases i
      · exact l0
      · exact l1
    have hrot : ∀ x : E × Bool, x.1 ∈ B → Γ.rot x = Γ'.rot x ∧
        Γ.rot (Γ.rot x) = Γ'.rot (Γ'.rot x) := fun x hx => by
      have e := rot_eq_of_isCut hc (hB.not_isLoop hx) (clear x _ hx (Or.inr (Or.inl rfl)))
      refine ⟨e, ?_⟩
      rw [e]
      exact rot_eq_of_isCut hc (clear x _ hx (Or.inr (Or.inl rfl)))
        (clear x _ hx (Or.inr (Or.inr rfl)))
    have hband : IsBand Γ z₀ z₁ :=
      ⟨fun e => (not_isLoop_cycle hc).2 e, fun i => by rw [hc.rot_second]⟩
    have mem : ∀ {x : E}, x ∈ insert z₀ (insert z₁ B) ↔ x = z₀ ∨ x = z₁ ∨ x ∈ B := fun {x} => by
      simp
    refine ⟨insert z₀ (insert z₁ B), fun e he => ?_, fun x hx hrx hrrx => ?_, ?_⟩
    · rcases mem.1 he with rfl | rfl | he
      · exact ⟨z₁, by simp, Or.inl hband⟩
      · exact ⟨z₀, by simp, Or.inr hband⟩
      obtain ⟨e', he', hb⟩ := hB.band e he
      have carry : ∀ a b, b ∈ B → IsBand Γ' a b → IsBand Γ a b := fun a b hb' hab =>
        ⟨fun hl => hab.not_isLoop (isLoop_of_isCut hc hl),
          fun i => by rw [(hrot (b, i) hb').1]; exact hab.rot_fst i⟩
      exact ⟨e', mem.2 (Or.inr (Or.inr he')), hb.imp (carry _ _ he') (carry _ _ he)⟩
    · obtain ⟨x, i⟩ := x
      rcases mem.1 hx with rfl | rfl | hx
      · rw [hc.rot_first] at hrx
        rcases mem.1 hrx with e | e | e
        · exact (hc.leg_fst_ne i).1 e
        · exact (hc.leg_fst_ne i).2 e
        · exact hleg i e
      · rw [hc.rot_second, hc.rot_first] at hrrx
        rcases mem.1 hrrx with e | e | e
        · exact (hc.leg_fst_ne i).1 e
        · exact (hc.leg_fst_ne i).2 e
        · exact hleg i e
      · obtain ⟨e1, e2⟩ := hrot (x, i) hx
        rw [e1] at hrx
        rw [e2] at hrrx
        have n : ∀ y, SameVertex Γ' (x, i) y → y.1 ≠ z₀ ∧ y.1 ≠ z₁ := fun y hy =>
          ⟨fun e => clear _ y hx hy (e ▸ l0), fun e => clear _ y hx hy (e ▸ l1)⟩
        obtain ⟨a0, a1⟩ := n _ (Or.inr (Or.inl rfl))
        obtain ⟨b0, b1⟩ := n _ (Or.inr (Or.inr rfl))
        exact hB.free_leg (x, i) hx ((mem.1 hrx).resolve_left a0 |>.resolve_left a1)
          ((mem.1 hrrx).resolve_left b0 |>.resolve_left b1)
    · obtain ⟨h, hh⟩ := hB.exists_height
      have free : ∀ {e : E}, IsTreeEdge Γ ↑(insert z₀ (insert z₁ B)) e →
          e ≠ z₀ ∧ e ≠ z₁ ∧ IsTreeEdge Γ' B e := fun {e} ⟨he, hm⟩ => by
        simp only [Finset.mem_coe, mem, not_or] at hm
        exact ⟨hm.1, hm.2.1, fun hl => he (isLoop_of_cut hc hl hm.1 hm.2.1), hm.2.2⟩
      refine ⟨h, fun d d' hd hd' ht => hh d d' (free hd).2.2 (free hd').2.2 ?_⟩
      obtain ⟨d0, d1, -⟩ := free hd
      obtain ⟨e0, e1, -⟩ := free hd'
      rcases ht with ht | ht
      · refine Or.inl ((left_eq_iff Γ' d d').2 ?_).symm
        have h3 : Γ.rot d' = otherEnd d := by rw [ht, rot_left]
        rw [hc.rot_eq d' e0 e1 fun i e => d1 ?_, h3]
        rw [e, hc.rot_leg] at h3
        exact (congrArg Prod.fst h3).symm
      · refine Or.inr ?_
        rw [right_apply, hc.rot_eq (otherEnd d) d0 d1 fun i e => e1 ?_, ht, right_apply]
        rw [ht, right_apply, e, hc.rot_leg]

end Cuts

end ConjectureProofs.FGDuality.Cut
