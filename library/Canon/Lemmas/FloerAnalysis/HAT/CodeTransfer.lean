/-
A code with a reading by darts: its combinatorics and the pair it is read off.
-/
import Canon.Lemmas.FloerAnalysis.HAT.CodeCells
import Canon.Lemmas.FloerAnalysis.NICE.CellsNiceDomain

/-!
# From a reading to a nice pair

The next corner, the next crossing along a circle and the faces of a code are those of the pair it
is read off.  So a code with bigons and squares comes from a nice pair, and functions on its
corners without jumps along one family vanish.

## Main results

* `FloerAnalysis.CodeCells.IsReading.isDartCode`: the code is a dart code.
* `FloerAnalysis.CodeCells.IsReading.isNice`: the pair is nice.
* `FloerAnalysis.CodeCells.IsReading.eq_zero_of_no_jump`: no jump along one family forces zero.
-/

noncomputable section

open Set Metric Topology Function HeegaardFloer HeegaardFloer.CurveFamily

namespace FloerAnalysis.CodeCells.IsReading

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g m : ℕ}
  {P : Cells.CurvePair S g} {w : S} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {circ : Fin m × Bool → Fin g} {B : Finset (Fin m × ZMod 4)}
  {σ : Fin m × ZMod 4 ≃ P.Dart}

/-- The ends at a crossing go to the darts there, turned as far. -/
theorem apply_eq_add (h : IsReading P w edge circ B σ) (p : Fin m) (j : ZMod 4) :
    σ (p, j) = ((σ (p, 0)).1, (σ (p, 0)).2 + j) := by
  have key : ∀ n : ℕ, σ (p, (n : ZMod 4)) = ((σ (p, 0)).1, (σ (p, 0)).2 + n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, h.rot, ih, add_assoc]
  simpa using key j.val

/-- Two ends go to darts at one crossing only if they are at one crossing. -/
theorem fst_eq (h : IsReading P w edge circ B σ) {a b : Fin m × ZMod 4}
    (e : (σ a).1 = (σ b).1) : a.1 = b.1 := by
  obtain ⟨p, j⟩ := a
  obtain ⟨q, k⟩ := b
  rw [h.apply_eq_add p j, h.apply_eq_add q k] at e
  obtain ⟨i, hi⟩ : ∃ i, σ (q, i) = σ (p, 0) :=
    ⟨(σ (p, 0)).2 - (σ (q, 0)).2, by
      rw [h.apply_eq_add q]
      exact Prod.ext e.symm (add_sub_cancel _ _)⟩
  exact (congrArg Prod.fst (σ.injective hi)).symm

/-- A quarter turn goes to a quarter turn. -/
theorem apply_rot (h : IsReading P w edge circ B σ) (d : Fin m × ZMod 4) :
    σ (d.1, d.2 + 1) = P.dartMap.rot (σ d) :=
  h.rot d.1 d.2

/-- The next corner goes to the next corner. -/
theorem apply_next (h : IsReading P w edge circ B σ) (d : Fin m × ZMod 4) :
    σ (faceNext edge d) = P.dartMap.next (σ d) := by
  rw [P.dartMap_next, ← h.flip, show faceNext edge d = ((edge d).1, (edge d).2 - 1) from rfl]
  have e := h.rot (edge d).1 ((edge d).2 - 1)
  rw [sub_add_cancel, Prod.mk.eta] at e
  rw [e, add_sub_cancel_right]

/-- Going straight on goes to going straight on. -/
theorem apply_straight (h : IsReading P w edge circ B σ) (d : Fin m × ZMod 4) :
    σ ((edge d).1, (edge d).2 + 2) = P.dartMap.east (σ d) := by
  show _ = ((P.flipDart (σ d)).1, (P.flipDart (σ d)).2 + 1 + 1)
  rw [← h.flip, show (edge d).2 + 2 = (edge d).2 + 1 + 1 by ring, h.rot, h.rot]

/-- **A code with a reading is a dart code.** -/
theorem isDartCode (h : IsReading P w edge circ B σ) : CodeDarts.IsDartCode edge circ where
  edge_edge d := σ.injective (by rw [h.flip, h.flip, P.flipDart_flipDart])
  edge_ne d e := P.dartMap.flip_ne (σ d) (by rw [Cells.CurvePair.dartMap_flip, ← h.flip, e])
  colour_edge d := by rw [← h.family, h.flip, (P.flipDart_spec _).1, h.family]
  circ_edge d := by
    have hcol : CodeDarts.endColour (edge d) = CodeDarts.endColour d := by
      rw [← h.family, h.flip, (P.flipDart_spec _).1, h.family]
    rw [← hcol, ← h.curve, h.flip, (P.flipDart_spec _).2.2.1, h.curve, hcol]
  exists_iterate d q hq := by
    obtain ⟨j, hj⟩ : ∃ j : ZMod 4, CodeDarts.endColour (q, j) = CodeDarts.endColour d :=
      ⟨d.2, rfl⟩
    have hfam : P.family (σ (q, j)) = P.family (σ d) := by rw [h.family, hj, h.family]
    have hcur : P.curveIndex (σ (q, j)) = P.curveIndex (σ d) := by
      rw [h.curve, hj, hq, ← h.curve]
    have hpt := P.path_angleOf (σ (q, j))
    rw [hfam, hcur] at hpt
    obtain ⟨k, hk⟩ := P.exists_east_iterate (σ d) (φ := P.angleOf (σ (q, j)))
      (hpt ▸ (σ (q, j)).1.2)
    refine ⟨k, h.fst_eq (b := (q, j)) ?_⟩
    rw [(show Semiconj σ (fun e => ((edge e).1, (edge e).2 + 2)) P.dartMap.east from
      h.apply_straight).iterate_right k d]
    exact Subtype.ext (hk.trans hpt)

variable [CompactSpace S]

/-- The corners in the region of an unmarked corner are the corners of its circuit. -/
theorem image_faceOf (h : IsReading P w edge circ B σ) {d : Fin m × ZMod 4} (hd : d ∉ B) :
    σ '' ↑(faceOf edge d) = {a : P.Dart | P.cornerRegion a = P.cornerRegion (σ d)} := by
  have hedge := h.isDartCode.edge_edge
  have hit : ∀ k : ℕ, σ ((faceNext edge)^[k] d) = P.dartMap.next^[k] (σ d) := fun k =>
    (show Semiconj σ (faceNext edge) P.dartMap.next from h.apply_next).iterate_right k d
  ext a
  constructor
  · rintro ⟨e, he, rfl⟩
    obtain ⟨k, rfl⟩ := (mem_faceOf_iff hedge).1 he
    rw [hit]
    clear he
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iterate_succ_apply', Set.mem_ofPred_eq, P.cornerRegion_next]
      exact ih
  · intro ha
    obtain ⟨k, -, hk⟩ := (P.sameCycle_of_isDisc (x := P.cornerPoint (σ d))
      (h.isDisc _ fun hm => hd ((h.base d).2 hm)) rfl ha).exists_pow_eq'
    rw [Equiv.Perm.coe_pow, ← hit] at hk
    exact ⟨_, (mem_faceOf_iff hedge).2 ⟨k, rfl⟩, hk⟩

/-- **A code with bigons and squares comes from a nice pair.** -/
theorem isNice (h : IsReading P w edge circ B σ) (hbs : HasBigonSquareFaces edge B) :
    P.IsNice {w} := by
  intro y hy hdis
  have heq : connectedComponentIn
      (univ \ (Manifold3.circleSet (P.curve false) ∪ Manifold3.circleSet (P.curve true))) y =
      P.regionOf y := by
    rw [← Set.compl_eq_univ_sdiff]; rfl
  simp only [heq] at hdis ⊢
  have hwy : w ∉ P.regionOf y := disjoint_singleton_right.1 hdis
  obtain ⟨e, he⟩ := h.exists_corner y hy.2 hwy
  obtain ⟨d, rfl⟩ := σ.surjective e
  have hunm : ¬ P.IsMarked {w} (σ d) := not_not.2 (disjoint_singleton_right.2 (he ▸ hwy))
  have hdB : d ∉ B := fun hB => hunm ((h.base d).1 hB)
  have hdisc := he ▸ h.isDisc _ hunm
  have hn : ∀ n, (faceOf edge d).card = n → Manifold3.IsPolygonRegion univ (P.union false)
      (P.union true) n (P.regionOf y) := by
    intro n hn
    refine ⟨⟨y, hy, heq.symm⟩, hdisc, fun p => CornerChart.onUniv (P.frame p).chart,
      fun p => P.isCrossingChart_frame p, ?_⟩
    rw [← hn, ← encard_coe_eq_coe_finsetCard, ← σ.injective.encard_image, h.image_faceOf hdB, he]
    refine congrArg Set.encard (Set.ext fun a : P.Dart => ?_)
    show cornerSet (CornerChart.onUniv (P.frame a.1).chart) a.2 ⊆ P.regionOf y ↔
      P.cornerRegion a = P.regionOf y
    rw [show cornerSet (CornerChart.onUniv (P.frame a.1).chart) a.2 = P.quarter a by
      rw [cornerSet, Cells.CurvePair.quarter]; rfl, ← P.cornerPoint_mem_regionOf_iff]
    refine ⟨fun hq => hq (P.cornerPoint_mem_quarter a), fun hq r hr => ?_⟩
    rw [Cells.CurvePair.regionOf, connectedComponentIn_eq hq]
    exact P.quarter_subset_cornerRegion a hr
  exact (hbs d hdB).imp (hn 2) (hn 4)

/-- **No jump along one family forces zero** on the corners of a nice code, when the complement
of each family has only components that contain the basepoint. -/
theorem eq_zero_of_no_jump (h : IsReading P w edge circ B σ) (hbs : HasBigonSquareFaces edge B)
    (hoff : w ∈ P.off) (hcomp : ∀ c, ∀ q ∉ P.union c, w ∈ connectedComponentIn (P.union c)ᶜ q)
    (c : Bool) (f : Fin m × ZMod 4 → ℤ) (hf : ∀ d, f (faceNext edge d) = f d)
    (hB : ∀ d ∈ B, f d = 0) (he : ∀ d, CodeDarts.endColour d = c → f (edge d) = f d) : f = 0 := by
  have key : (f ∘ σ.symm) = 0 := by
    refine (h.isNice hbs).eq_zero_of_no_jump (c := c) (singleton_subset_iff.2 hoff)
      (fun q hq => ⟨w, rfl, hcomp (!c) q hq⟩) (fun a => ?_) (fun a ha => ?_) fun a ha => ?_ <;>
    obtain ⟨d, rfl⟩ := σ.surjective a
    · simp [← h.apply_next, hf]
    · simpa using hB d ((h.base d).2 ha)
    · rw [h.family] at ha
      simp [← h.flip, he d ha]
  funext d
  simpa using congrFun key (σ d)

end FloerAnalysis.CodeCells.IsReading
