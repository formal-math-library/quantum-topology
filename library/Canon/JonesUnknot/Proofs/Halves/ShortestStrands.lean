/-
Strands of a knot diagram with the least number of crossings have no shorter way.
-/
import Canon.Bridge.Proofs.Diagram.CodeInvariants
import Canon.Diagram.Isthmus
import Canon.JonesUnknot.Proofs.FewCrossings.PassMove.ShorterRun
import Canon.JonesUnknot.Proofs.Halves.Virtual
import Canon.Lemmas.Knot.SphereDiagramReverse
import Canon.Lemmas.LinkPoly.MortonCromwell.MirrorDiagram

/-!
# Strands and their shortest ways

A strand of a knot diagram that passes above some crossings in a row may be laid along any other way
from the arc before them to the arc behind them, where it passes above the arcs that it meets.  So
in a diagram with the least number of crossings no such way meets fewer arcs.

The length of a way is measured by functions of the regions that change by at most one when an arc
is crossed.

## Main definitions and results

* `RefinedNotions.JonesUnknot.Passes`: a strand passes above some crossings in a row, or below them.
* `RefinedNotions.JonesUnknot.IsHeight`: the functions of the regions.
* `RefinedNotions.JonesUnknot.Passes.le`: the other ways are not shorter.
-/

open Canon Diagram RefinedNotions.PassMove
open scoped Manifold

namespace RefinedNotions.JonesUnknot

/-- From the dart `x` on, a strand passes `l` crossings in a row, above all of them if `b` holds and
below all of them otherwise, and leaves the last one at the dart `y`. -/
inductive Passes (P : PD) (b : Bool) (x : P.Dart) : ℕ → P.Dart → Prop
  | nil : Passes P b x 0 x
  | concat {l : ℕ} {y : P.Dart} (h : Passes P b x l y) (hb : P.isOver (P.edge y) = b) :
    Passes P b x (l + 1) (P.opp (P.edge y))

/-- A function of the regions of a diagram, given by its values at the corners, that changes by at
most one when an arc is crossed. -/
structure IsHeight (P : PD) (f : P.Dart → ℤ) : Prop where
  /-- The corners of a region have the same value. -/
  nextCorner : ∀ x, f (P.nextCorner x) = f x
  /-- The values on both sides of an arc differ by at most one. -/
  edge_le : ∀ x, f (P.edge x) ≤ f x + 1

section Run

variable {D : LinkDiagram} {run : List (Fin D.numCrossings)}

/-- A strand that passes above all crossings in a row meets none of them twice. -/
theorem nodup_of_isChain (hD : D.gaussDiagram.numCircles = 1)
    (hc : run.IsChain fun c c' => D.edge (upperOut D c) = upperIn D c') : run.Nodup := by
  induction run using List.reverseRecOn with
  | nil => exact List.nodup_nil
  | append_singleton run c ih =>
    rcases List.eq_nil_or_concat' run with rfl | ⟨run, b, rfl⟩
    · simp
    have hn := ih (List.isChain_append.1 hc).1
    obtain ⟨rest, h⟩ := IsRun.exists_of_isChain hD (by simp) hn (List.isChain_append.1 hc).1
    have hb : D.edge (upperOut D b) = upperIn D c :=
      (List.isChain_append.1 hc).2.2 b (by simp) c (by simp)
    have hv : D.gaussDiagram.next (b, true) = (c, true) := by
      have := next_visitOfSlot (D := D) (D.isOutgoing_outSlot b true)
      rwa [D.visitOfSlot_outSlot, show D.edge (b, D.outSlot b true) = _ from hb,
        D.visitOfSlot_inSlot] at this
    have hm : (b, false) ∈ rest := (List.mem_append.1 (h.mem (b, false))).resolve_left (by simp)
    obtain ⟨p, rfl⟩ := h.exists_cons (List.ne_nil_of_mem hm) (by simp) hv
    have h1 := h.nodup
    rw [List.nodup_middle, List.nodup_cons] at h1
    refine List.nodup_append.2 ⟨hn, by simp, fun a ha d hd e => h1.1 ?_⟩
    obtain rfl := List.mem_singleton.1 hd
    subst e
    exact List.mem_append_left _ (List.mem_map.2 ⟨a, ha, rfl⟩)

/-- A way to a region is as short as the functions of the regions allow. -/
theorem exists_isWay {D : UnorientedDiagram} {s t : Fin D.numCrossings × Fin 4} {n : ℕ}
    (h : ∀ f : Fin D.numCrossings × Fin 4 → ℤ, (∀ x, f (D.turn (D.edge x)) = f x) →
      (∀ x, f (D.edge x) ≤ f x + 1) → f t ≤ f s + n) :
    ∃ F, IsWay D s F t ∧ F.length ≤ n := by
  classical
  by_contra! hn
  let d (x : Fin D.numCrossings × Fin 4) : ℕ :=
    sInf {k | k = n + 1 ∨ ∃ F, IsWay D s F x ∧ F.length = k}
  have hd : ∀ x, d x = n + 1 ∨ ∃ F, IsWay D s F x ∧ F.length = d x := fun x =>
    Nat.sInf_mem (s := {k | k = n + 1 ∨ ∃ F, IsWay D s F x ∧ F.length = k}) ⟨_, Or.inl rfl⟩
  have hle : ∀ x F, IsWay D s F x → d x ≤ F.length := fun x F h => Nat.sInf_le (Or.inr ⟨F, h, rfl⟩)
  have h1 := h (fun x => d x) (fun x => ?_) fun x => ?_
  · have h2 : d s ≤ 0 := hle s [] fun _ _ => rfl
    rcases hd t with h3 | ⟨F, hF, h3⟩
    · omega
    · have := hn F hF
      omega
  · have : ∀ F, IsWay D s F (D.turn (D.edge x)) ↔ IsWay D s F x := fun F =>
      ⟨fun h => by simpa using h.trans (F' := []) fun ψ hψ => hψ x,
        fun h => by simpa using h.trans (F' := []) fun ψ hψ => (hψ x).symm⟩
    have e : d (D.turn (D.edge x)) = d x := by simp only [d, this]
    rw [e]
  · have h2 : d (D.edge x) ≤ n + 1 := Nat.sInf_le (Or.inl rfl)
    rcases hd x with h3 | ⟨F, hF, h3⟩
    · omega
    · have := hle (D.edge x) (F ++ [x]) (isWay_append.2 ⟨hF, fun _ _ => rfl⟩)
      simp only [List.length_append, List.length_singleton] at this ⊢
      omega

variable {P : PD} {σ : Fin D.numCrossings × Fin 4 ≃ P.Dart} {x y s t : Fin D.numCrossings × Fin 4}
  {z : P.Dart} {l n : ℕ} (he : ∀ x, σ (D.edge x) = P.edge (σ x))
  (hb : ∀ x : Fin D.numCrossings × Fin 4, P.isOver (σ x) = decide (x.2 = 1 ∨ x.2 = 3))
  (hr : ∀ x, σ (D.turn x) = P.rot (σ x))
include he hb hr

/-- The crossings that a strand passes from above, in an oriented diagram. -/
theorem Passes.exists_run (h : Passes P true (σ x) l z) (hx : D.isOutgoing x = true) :
    ∃ y, σ y = z ∧ D.isOutgoing y = true ∧ ∃ run : List (Fin D.numCrossings), run.length = l ∧
      run.IsChain (fun c c' => D.edge (upperOut D c) = upperIn D c') ∧
      (∀ a ∈ run.head?, upperIn D a = D.edge x) ∧ ∀ b ∈ run.getLast?, upperOut D b = y := by
  have ho : ∀ x, σ (D.opposite x) = P.opp (σ x) := fun x => by
    have e : D.opposite x = D.turn (D.turn x) := Prod.ext rfl (add_assoc x.2 1 1).symm
    rw [e, hr, hr]
    exact Prod.ext rfl (add_assoc (σ x).2 1 1)
  induction h with
  | nil => exact ⟨x, rfl, hx, [], rfl, .nil, nofun, nofun⟩
  | @concat l z h hz ih =>
    obtain ⟨y, rfl, hy, run, rfl, hc, ha, hb'⟩ := ih
    rw [← he, hb] at hz
    have h1 : D.isOutgoing (D.edge y) = false := by rw [D.isOutgoing_edge, hy]; rfl
    obtain ⟨c, hin, hout⟩ : ∃ c, upperIn D c = D.edge y ∧
        upperOut D c = D.opposite (D.edge y) := by
      generalize D.edge y = z at hz h1
      obtain ⟨c, s⟩ := z
      have key : ∀ (q : Bool) (s : Fin 4), decide (s = 1 ∨ s = 3) = true →
        ![false, q, true, !q] s = false →
          (if q then 3 else 1) = s ∧ (if q then 1 else 3) = s + 2 := by decide
      have := key _ s hz h1
      exact ⟨c, Prod.ext rfl this.1, Prod.ext rfl this.2⟩
    refine ⟨_, by rw [ho, he], ?_, run ++ [c], by simp, List.isChain_append.2
      ⟨hc, .singleton c, fun b hb d hd => ?_⟩, fun a ha' => ?_, fun b hb => ?_⟩
    · rw [D.isOutgoing_opposite, h1]
      rfl
    · obtain rfl : c = d := by simpa using hd
      rw [hin, hb' b hb]
    · rcases run with _ | ⟨a', run⟩
      · obtain rfl : c = a := by simpa using ha'
        generalize hx' : σ x = x' at h
        generalize hy' : σ y = y' at h
        cases h
        exact σ.injective (hx'.trans hy'.symm) ▸ hin
      · exact ha a ha'
    · obtain rfl : c = b := by simpa using hb
      exact hout

/-- A strand with a shorter way, in an oriented diagram. -/
theorem Passes.exists_isPlanar_lt (h : Passes P true (σ x) l (σ y)) (hx : D.isOutgoing x = true)
    (hD : D.IsPlanar) (h1 : D.gaussDiagram.numCircles = 1) (hs : σ s = σ x ∨ σ s = P.edge (σ x))
    (ht : σ t = σ y ∨ σ t = P.edge (σ y)) (hn : ∀ f, IsHeight P f → f (σ t) ≤ f (σ s) + n)
    (hlt : n < l) : ∃ D' : LinkDiagram, D'.IsPlanar ∧ D'.numCrossings < D.numCrossings ∧
      D.ReidemeisterEquiv D' := by
  rw [← he, σ.apply_eq_iff_eq, σ.apply_eq_iff_eq] at hs ht
  obtain ⟨y', hy, -, run, rfl, hc, ha, hb'⟩ := h.exists_run he hb hr hx
  obtain rfl := σ.injective hy
  have hne : run ≠ [] := List.length_pos_iff.1 (by omega)
  obtain ⟨rest, hrun⟩ := IsRun.exists_of_isChain h1 hne (nodup_of_isChain h1 hc) hc
  obtain ⟨F, hF, hFn⟩ := exists_isWay (D := D.toUnorientedDiagram) (s := s) (t := t) (n := n)
    fun f hf hf' => by
      have key := hn (fun z => f (σ.symm z)) ⟨σ.surjective.forall.2 fun z => ?_,
        σ.surjective.forall.2 fun z => ?_⟩
      · simpa using key
      · change f (σ.symm (P.rot (P.edge (σ z)))) = _
        rw [← he, ← hr, σ.symm_apply_apply, σ.symm_apply_apply, hf]
      · rw [← he, σ.symm_apply_apply, σ.symm_apply_apply]
        exact hf' z
  refine PassMove.exists_isPlanar_lt hD hrun (List.head?_eq_some_head hne)
    (List.getLast?_eq_some_getLast hne) ?_ ?_ hF (by omega)
  · rw [ha _ (List.head?_eq_some_head hne), D.edge_edge]
    exact hs.symm
  · rw [hb' _ (List.getLast?_eq_some_getLast hne)]
    exact ht

end Run

section Least

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {P : PD}
  {o : P.Orientation} {b : Bool} {x y s t : P.Dart} {l n : ℕ}

/-- A strand that passes above or below some crossings passes them in the mirror image, too. -/
theorem Passes.mirror (h : Passes P b x l y) : Passes P.mirror (!b) x l y := by
  induction h with
  | nil => exact .nil
  | concat _ hb ih => exact ih.concat (congrArg not hb)

/-- **In a diagram with the least number of crossings no strand has a shorter way.**  If a strand
passes above `l` crossings in a row, or below all of them, then each way from one side of the arc
before them to one side of the arc behind them crosses at least `l` arcs. -/
theorem Passes.le (h : Passes P b x l y) (hK : P.IsDiagramOfSphere o K)
    (hmin : ∀ (Q : PD) (q : Q.Orientation), Q.IsDiagramOfSphere q K →
      P.numCrossings ≤ Q.numCrossings)
    (hs : s = x ∨ s = P.edge x) (ht : t = y ∨ t = P.edge y)
    (hn : ∀ f, IsHeight P f → f t ≤ f s + n) : l ≤ n := by
  -- the strand may be taken to be above the others, and to be run through in its direction
  wlog hb : b = true generalizing P K b
  · refine this (P := P.mirror) h.mirror (LinkPoly.MortonCromwell.isDiagramOfSphere_mirror hK)
      (fun Q q hQ => ?_) hs ht (fun f hf => hn f ⟨hf.nextCorner, hf.edge_le⟩) (by simpa using hb)
    have hQ' := LinkPoly.MortonCromwell.isDiagramOfSphere_mirror hQ
    rw [LinkPoly.MortonCromwell.sphereMirror_sphereMirror_eq] at hQ'
    exact hmin Q.mirror _ hQ'
  subst hb
  wlog hx : o.out x = true generalizing o K
  · obtain ⟨o', ho'⟩ := o.exists_reverse
    refine this (hK.reverse ho') (fun Q q hQ => ?_) (by rw [ho']; simpa using hx)
    obtain ⟨q', hq'⟩ := q.exists_reverse
    exact hmin Q q' (K.reverse_reverse ▸ hQ.reverse hq')
  by_contra! hlt
  obtain ⟨L, -, hL⟩ := id hK
  obtain ⟨x, rfl⟩ := (P.slotDart o).surjective x
  obtain ⟨y, rfl⟩ := (P.slotDart o).surjective y
  obtain ⟨s, rfl⟩ := (P.slotDart o).surjective s
  obtain ⟨t, rfl⟩ := (P.slotDart o).surjective t
  obtain ⟨D, hD, hlt', e⟩ := h.exists_isPlanar_lt (D := P.toLinkDiagram o)
    (P.slotDart_toLinkDiagram_edge o) (P.isOver_slotDart o) (P.slotDart_turn o)
    ((P.out_slotDart o x).symm.trans hx) (P.toLinkDiagram_isPlanar o)
    ((LinkDiagram.numCircles_gaussDiagram _).trans
      (PD.isDiagramOf_iff_represents.1 hL).numComponents_eq) hs ht hn hlt
  exact (hmin _ _ (isDiagramOfSphere_ofUnoriented hK hD e)).not_gt hlt'

end Least

end RefinedNotions.JonesUnknot
