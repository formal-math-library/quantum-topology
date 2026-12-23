/-
Two frames that differ by a kink, as a record cut at a disk crossed by one strand.
-/
import Canon.Bridge.Proofs.BarNatan.Exist.RelabelledFrame
import Canon.Lemmas.BarNatan.CurlRelations
import Canon.Lemmas.Diagram.CurlSum
import Canon.Lemmas.Diagram.PlaneArcCrossings
import Canon.Lemmas.Diagram.PlaneReindex
import Canon.Lemmas.Diagram.PresentsCurls
import Canon.Lemmas.Diagram.PresentsMoves
import Canon.Lemmas.Diagram.Raw.Drawing.FreeSides
import Canon.Lemmas.Diagram.Raw.Drawing.RegionAgree
import Canon.Lemmas.Jordan.Eilenberg

/-!
# A kink between two frames

When the diagram of one frame is that of another with a kink added in a round disc, the records
of the two frames are the composites with a curl and with a strand in one disk crossed by one
strand, up to relabellings that follow the darts and the curves outside the disc.

## Main results

* `BarNatan.OrientedTangleDiagram.exists_curlCut`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function
open ComplexCurve (cross cross_neg_right cross_real_mul_left cross_mul_self_left)
open CombinatorialMapB (cutRot)

namespace Diagram

/-- A code placed on a diagram is placed on the diagram with its components renumbered. -/
theorem PD.IsMarking.of_equiv {k n : ℕ} {P : PD} {o : P.Orientation} {E : PlaneDiagram k}
    {comp : P.Dart → Fin k} {par : P.Dart → ℝ} (h : P.IsMarking o E comp par)
    (α : Fin n ≃ Fin k) (D : PlaneDiagram n) (hD : ∀ i t, D i t = E (α i) t)
    (ho : ∀ i t, D.IsOver i t ↔ E.IsOver (α i) t) :
    P.IsMarking o D (fun d => α.symm (comp d)) par := by
  obtain rfl : n = k := by simpa using Fintype.card_congr α
  rw [show D = E.reindex α from PlaneDiagram.ext hD ho]
  exact h.reindex α

/-- Diagrams that differ by the numbering of their components have the same crossings. -/
theorem PlaneDiagram.crossings_eq_of_equiv {k n : ℕ} (α : Fin n ≃ Fin k) {D : PlaneDiagram n}
    {E : PlaneDiagram k} (h : ∀ i t, D i t = E (α i) t) : D.crossings = E.crossings := by
  have hsame : ∀ i j s t, SameParam i j s t ↔ SameParam (α i) (α j) s t := fun i j s t =>
    and_congr_left' α.injective.eq_iff.symm
  ext p
  constructor
  · rintro ⟨i, j, s, t, h1, h2, hne⟩
    exact ⟨α i, α j, s, t, (h i s).symm.trans h1, (h j t).symm.trans h2,
      fun h' => hne ((hsame i j s t).2 h')⟩
  · rintro ⟨i, j, s, t, h1, h2, hne⟩
    refine ⟨α.symm i, α.symm j, s, t, ?_, ?_, fun h' => hne ?_⟩
    · rw [h, α.apply_symm_apply, h1]
    · rw [h, α.apply_symm_apply, h2]
    · simpa using (hsame _ _ s t).1 h'

/-- The outside of a closed disc of the plane is connected in the complex plane. -/
theorem isPreconnected_compl_image_closedBall (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    IsPreconnected (planeToComplex '' Metric.closedBall c r)ᶜ := by
  have himg : planeToComplex '' Metric.closedBall c r =
      Metric.closedBall (planeToComplex c) r := by
    ext z
    simp only [mem_image, Metric.mem_closedBall, dist_eq_norm]
    constructor
    · rintro ⟨v, hv, rfl⟩
      rwa [← map_sub, norm_planeToComplex]
    · intro hz
      refine ⟨!₂[z.re, z.im], ?_, ?_⟩
      · rw [← norm_planeToComplex, map_sub]
        rwa [show planeToComplex !₂[z.re, z.im] = z from Complex.ext
          (by rw [planeToComplex_re]; simp) (by rw [planeToComplex_im]; simp)]
      · exact Complex.ext (by rw [planeToComplex_re]; simp) (by rw [planeToComplex_im]; simp)
  rw [himg]
  exact Jordan.isPreconnected_compl_closedBall _ r

/-- At a curl, the arc that comes in at one end leaves at the other when the crossing is pulled
straight. -/
theorem PD.straightened_curl (P : PD) {c : P.Crossing} {q : ZMod 4} {z : P.Dart}
    (hz : z.1 ≠ c) (hcurl : P.edge (c, q + 1) = (c, q + 2)) (hzq : P.edge z = (c, q))
    (hne : (P.edge (c, q + 3)).1 ≠ c) : P.straightened [c] z = P.edge (c, q + 3) := by
  show detach (detach P.edge (c, 0) (c, 2)) (c, 1) (c, 3) z = _
  have ne : ∀ {i j : ZMod 4}, i ≠ j → ((c, i) : P.Dart) ≠ (c, j) := fun h => mk_ne_mk_of_ne c h
  have hz' : ∀ i : ZMod 4, z ≠ (c, i) := fun i h => hz (congrArg Prod.fst h)
  have hb : P.edge (c, q + 2) = (c, q + 1) := by rw [← hcurl, P.edge_edge]
  have h3 : ∀ i : ZMod 4, P.edge (c, q + 3) ≠ (c, i) := fun i h => hne (congrArg Prod.fst h)
  -- the two orders in which the pairs are cut out
  have key1 : detach (detach P.edge (c, q) (c, q + 2)) (c, q + 1) (c, q + 3) z =
      P.edge (c, q + 3) := by
    have n1 : ∀ q : ZMod 4, q ≠ q + 2 ∧ q + 1 ≠ q + 3 ∧ q + 3 ≠ q ∧ q + 3 ≠ q + 2 := by decide
    obtain ⟨m1, m2, m3, m4⟩ := n1 q
    have e1 : detach P.edge (c, q) (c, q + 2) z = (c, q + 1) := by
      rw [detach_apply_of_eq_left P.edge_edge P.edge_ne (ne m1) hzq, hb]
    rw [detach_apply_of_eq_left (detach_detach P.edge_edge _ _) (detach_ne P.edge_ne _ _)
      (ne m2) e1]
    exact detach_apply_of_ne_of_ne P.edge_edge (ne m3) (ne m4) (h3 _) (h3 _)
  have key2 : detach (detach P.edge (c, q + 1) (c, q + 3)) (c, q) (c, q + 2) z =
      P.edge (c, q + 3) := by
    have n1 : ∀ q : ZMod 4, q ≠ q + 2 ∧ q + 1 ≠ q + 3 ∧ q ≠ q + 1 ∧ q ≠ q + 3 ∧
        q + 2 ≠ q + 1 ∧ q + 2 ≠ q + 3 := by decide
    obtain ⟨m1, m2, m3, m4, m5, m6⟩ := n1 q
    have e1 : detach P.edge (c, q + 1) (c, q + 3) z = (c, q) := by
      rw [detach_apply_of_ne_of_ne P.edge_edge (hz' _) (hz' _) (hzq ▸ ne m3) (hzq ▸ ne m4), hzq]
    rw [detach_apply_of_eq_left (detach_detach P.edge_edge _ _) (detach_ne P.edge_ne _ _)
      (ne m1) e1]
    exact detach_apply_of_eq_left P.edge_edge P.edge_ne (ne m2) hb
  rcases (by decide : ∀ q : ZMod 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) q with rfl | rfl | rfl | rfl
  · exact key1
  · rw [show ((1 : ZMod 4) + 1) = 2 from rfl, show ((1 : ZMod 4) + 3) = 0 from rfl,
      detach_comm P.edge_edge P.edge_ne (ne (by decide : (2 : ZMod 4) ≠ 0))] at key2
    exact key2
  · rw [show ((2 : ZMod 4) + 1) = 3 from rfl, show ((2 : ZMod 4) + 2) = 0 from rfl,
      show ((2 : ZMod 4) + 3) = 1 from rfl,
      detach_comm P.edge_edge P.edge_ne (ne (by decide : (2 : ZMod 4) ≠ 0)),
      detach_comm (detach_detach P.edge_edge _ _) (detach_ne P.edge_ne _ _)
        (ne (by decide : (3 : ZMod 4) ≠ 1))] at key1
    exact key1
  · rw [show ((3 : ZMod 4) + 1) = 0 from rfl, show ((3 : ZMod 4) + 2) = 1 from rfl,
      show ((3 : ZMod 4) + 3) = 2 from rfl,
      detach_comm (detach_detach P.edge_edge _ _) (detach_ne P.edge_ne _ _)
        (ne (by decide : (3 : ZMod 4) ≠ 1))] at key2
    exact key2

end Diagram

namespace Knot.Frame

variable {X : Σ P : Diagram.PD, P.Orientation}

/-- Every component of a frame carries a dart or is free. -/
theorem exists_dart_or_loop (F : Frame X) (i : Fin F.n) :
    (∃ d, F.comp d = i) ∨ ∃ j, (F.loop j).1 = i := by
  by_cases h : ∀ θ, F.diagram i θ ∉ F.diagram.crossings
  · exact .inr ⟨F.loop.symm ⟨i, h⟩, congrArg Subtype.val (F.loop.apply_symm_apply _)⟩
  · push Not at h
    obtain ⟨θ, hθ⟩ := h
    obtain ⟨d, hd, -⟩ := F.isMarking.exists_dart hθ true
    exact .inl ⟨d, hd.1⟩

end Knot.Frame

namespace BarNatan.OrientedTangleDiagram

open Diagram Diagram.RawPD.ComplexDrawing
open TangleDiagram (relabel)

/-- **A kink between two frames.**  The record of the frame without the kink is the composite
with a strand in a disk crossed by one strand, that of the frame with the kink the composite with
a curl there; darts and curves outside correspond as in the plane, and the curve through the
disk, if it is free, is the component of the darts of the kink. -/
theorem exists_curlCut {T U : OrientedTangleDiagram []} (A : Knot.Frame T.toCode)
    (B : Knot.Frame U.toCode) {n : ℕ} {DA DB : PlaneDiagram n} (α : Fin n ≃ Fin A.n)
    (β : Fin n ≃ Fin B.n) (hA : ∀ i t, DA i t = A.diagram (α i) t)
    (hAo : ∀ i t, DA.IsOver i t ↔ A.diagram.IsOver (α i) t)
    (hB : ∀ i t, DB i t = B.diagram (β i) t)
    (hBo : ∀ i t, DB.IsOver i t ↔ B.diagram.IsOver (β i) t)
    {c₀ : EuclideanSpace ℝ (Fin 2)} {r₀ : ℝ} {i₀ : Fin n} {a₀ b₀ s t : ℝ}
    (hk : DA.AddsKink DB c₀ r₀ i₀ a₀ b₀ s t) :
    ∃ (a b : Bool)
      (D : OrientedPlanarArcCode (Fin ((T.ofFrame A).numCrossings + 1))
        ((T.ofFrame A).cutStrings a) [])
      (e : Fin ((T.ofFrame A).numCrossings + 1) ≃ Fin (U.ofFrame B).numCrossings)
      (r : Fin ((T.ofFrame A).numCrossings + 1) → ZMod 4)
      (πA : Fin D.toPlanarArcCode.toArcDiagram.loops ⊕
        D.SeamLoop ((T.ofFrame A).lineFill (a := a)) ≃ Fin (T.ofFrame A).arcs.loops)
      (π : Fin D.toPlanarArcCode.toArcDiagram.loops ≃ Fin (U.ofFrame B).arcs.loops),
      ((T.ofFrame A).lineRecord D).IsRelabelling (T.ofFrame A)
          ((T.ofFrame A).lineCrossing D).symm (fun _ => 0)
          (((T.ofFrame A).lineLoop D).symm.trans πA) ∧
      ((T.ofFrame A).curlRecord D b).IsRelabelling (U.ofFrame B)
          (((T.ofFrame A).curlCrossing D b).symm.trans e)
          (fun x => r (((T.ofFrame A).curlCrossing D b).symm x))
          (((T.ofFrame A).curlLoop D b).symm.trans π) ∧
      (∀ (j : Fin T.numCrossings) (p : ZMod 4),
        B.diagram (B.comp (e j.succ, p + r j.succ))
            (B.par (e j.succ, p + r j.succ)) = A.diagram (A.comp (j, p)) (A.par (j, p)) ∧
          U.toCode.2.out (e j.succ, p + r j.succ) = T.toCode.2.out (j, p) ∧
          U.toCode.1.isOver (e j.succ, p + r j.succ) = T.toCode.1.isOver (j, p)) ∧
      (∀ l, (B.loop (π l)).1 = β (α.symm (A.loop (πA (Sum.inl l))).1)) ∧
      ∀ (z : Fin D.toPlanarArcCode.toArcDiagram.loops ⊕
          D.SeamLoop ((T.ofFrame A).lineFill (a := a)))
        (i : Fin ((T.ofFrame A).numCrossings + 1)) (p : ZMod 4),
        D.toPlanarArcCode.toArcDiagram.LoopOnStrand
            (pieces (OrientedTangleDiagram.strand a) (T.ofFrame A).holePieces)
            (pieces (OrientedTangleDiagram.kink b a) (T.ofFrame A).holePieces)
            ((T.ofFrame A).lineOrder D) true ((T.ofFrame A).lineLoop D z)
            ((T.ofFrame A).curlCrossing D b i, p) ↔
          B.comp (e i, p + r i) = β (α.symm (A.loop (πA z)).1) := by
  classical
  let ρ : Fin A.n ≃ Fin B.n := α.symm.trans β
  have hm := A.isMarking.of_equiv α DA hA hAo
  have hm' := B.isMarking.of_equiv β DB hB hBo
  obtain ⟨d', -, -, -, f, rf, hE, hdir, hsame⟩ := hk.exists_curl_of_isMarking hm hm'
    (ccw := decide (planeDet (deriv (DB i₀) s) (deriv (DB i₀) t) < 0))
    (firstOver := decide (DB.IsOver i₀ s)) (by simp) (by simp)
  -- the curl
  have hab := hk.lt_add_two_pi
  have hs := hk.mem_Ioo.1
  have ht := hk.mem_Ioo.2
  have hne : ¬ SameParam i₀ i₀ s t := fun hsame' =>
    hk.lt.ne (PlaneDiagram.eq_of_sameParam_of_mem_Icc hab (Ioo_subset_Icc_self hs)
      (Ioo_subset_Icc_self ht) hsame')
  have hcr : DB i₀ s ∈ DB.crossings := hk.apply_mem_crossings
  obtain ⟨ds, hds, hdso⟩ := hm'.exists_dart hcr true
  obtain ⟨dt, hdt, hdto⟩ := hm'.exists_dart (hk.apply_eq ▸ hcr) false
  have hfreeI : ∀ u ∈ Ioo s t, DB i₀ u ∉ DB.crossings := by
    intro u hu hucr
    have hu' : u ∈ Ioo a₀ b₀ := ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩
    have hball : DB i₀ u ∈ Metric.ball c₀ r₀ := (hk.1.2.2.2 i₀ u).2 (PlaneDiagram.inArc_of_mem hu')
    rw [hk.crossings_eq] at hucr
    rcases hucr with hus | hucr
    · rcases DB.sameParam_or_sameParam hk.apply_eq hus hne with h1 | h1
      · exact hu.1.ne' (PlaneDiagram.eq_of_sameParam_of_mem_Icc hab (Ioo_subset_Icc_self hu')
          (Ioo_subset_Icc_self hs) h1)
      · exact hu.2.ne (PlaneDiagram.eq_of_sameParam_of_mem_Icc hab (Ioo_subset_Icc_self hu')
          (Ioo_subset_Icc_self ht) h1)
    · exact hk.notMem_crossings_of_mem_closedBall (Metric.ball_subset_closedBall hball) hucr
  have hedgeI : U.toCode.1.edge ds = dt :=
    hm'.edge_eq_of_forall_notMem hdso hds hdt hdto hk.lt hfreeI
  have hptd : DB (β.symm (B.comp ds)) (B.par ds) = DB i₀ s := DB.apply_eq_of_sameParam hds
  have hptdt : DB (β.symm (B.comp dt)) (B.par dt) = DB i₀ s :=
    (DB.apply_eq_of_sameParam hdt).trans hk.apply_eq.symm
  obtain ⟨⟨k₀, p₁⟩, hd₁, hd₁'⟩ : ∃ d₁ : U.toCode.1.Dart, U.toCode.1.edge d₁ = U.toCode.1.rot d₁ ∧
      (d₁ = ds ∧ U.toCode.1.rot d₁ = dt ∨ d₁ = dt ∧ U.toCode.1.rot d₁ = ds) := by
    rcases hm'.eq_rot_or_eq_rot (hptd.trans hptdt.symm)
      (fun hsame' => hne ((hds.symm.trans hsame').trans hdt)) with hrot | hrot
    · exact ⟨ds, hedgeI.trans hrot, .inl ⟨rfl, hrot.symm⟩⟩
    · exact ⟨dt, by rw [← hedgeI, U.toCode.1.edge_edge, hedgeI]; exact hrot, .inr ⟨rfl, hrot.symm⟩⟩
  set q : ZMod 4 := p₁ - 1
  have hq1 : q + 1 = p₁ := by simp [q]
  have hq2 : q + 2 = p₁ + 1 := by rw [← hq1]; ring
  have hcurl : U.toCode.1.edge (k₀, q + 1) = (k₀, q + 2) := by
    rw [hq1, hq2]
    exact hd₁
  -- the other crossings
  let K : T.toCode.1.Dart → U.toCode.1.Dart := fun x => (f x.1, x.2 + rf x.1)
  have hKs : ∀ x, SameParam (α.symm (A.comp x)) (β.symm (B.comp (K x))) (A.par x) (B.par (K x)) :=
    fun x => hsame x.1 x.2
  have hout : ∀ x, U.toCode.2.out (K x) = T.toCode.2.out x := fun x => hdir x.1 x.2
  have hover : ∀ x, U.toCode.1.isOver (K x) = T.toCode.1.isOver x := fun x => hE.2.2.2.2 x.1 x.2
  have hptA : ∀ x, DA (α.symm (A.comp x)) (A.par x) ∉ Metric.closedBall c₀ r₀ := fun x hx =>
    hk.notMem_crossings_of_mem_closedBall hx (hm.mem_crossings x)
  have hKpt : ∀ x, DB (β.symm (B.comp (K x))) (B.par (K x)) =
      DA (α.symm (A.comp x)) (A.par x) := fun x => by
    rw [← DB.apply_eq_of_sameParam (hKs x)]
    exact (hk.1.1 _ _ fun hin => hptA x
      (Metric.ball_subset_closedBall ((hk.1.2.1.2 _ _).2 hin))).1
  have hk₀pt : ∀ p : ZMod 4, DB (β.symm (B.comp (k₀, p))) (B.par (k₀, p)) = DB i₀ s := fun p => by
    have h1 : DB (β.symm (B.comp (k₀, p₁))) (B.par (k₀, p₁)) = DB i₀ s := by
      rcases hd₁' with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> assumption
    rw [← h1]
    exact hm'.apply_eq_of_fst_eq rfl
  have hball₀ : DB i₀ s ∈ Metric.closedBall c₀ r₀ :=
    Metric.ball_subset_closedBall hk.apply_mem_ball
  have hfk : ∀ j, f j ≠ k₀ := fun j h => hptA (j, 0) (by
    rw [← hKpt]
    show DB (β.symm (B.comp (f j, _))) (B.par (f j, _)) ∈ _
    rw [h, hk₀pt]
    exact hball₀)
  have hrange : ∀ z : U.toCode.1.Dart, z.1 ≠ k₀ → ∃ x, K x = z := by
    intro z hz
    have hk' : k₀ = d'.1 := by
      by_contra hne'
      obtain ⟨j, hj⟩ : ∃ j, f j = k₀ := by
        by_contra hno
        exact hne' (List.mem_singleton.1 ((hE.2.2.1 k₀).2 fun j hj => hno ⟨j, hj⟩))
      exact hfk j hj
    obtain ⟨j, hj⟩ : ∃ j, f j = z.1 := by
      by_contra hno
      exact hz (hk' ▸ List.mem_singleton.1 ((hE.2.2.1 z.1).2 fun j hj => hno ⟨j, hj⟩))
    exact ⟨(j, z.2 - rf j), Prod.ext hj (sub_add_cancel _ _)⟩
  have hKinj : Function.Injective K := fun x y hxy => by
    have h1 : x.1 = y.1 := hE.2.1 (congrArg Prod.fst hxy)
    refine Prod.ext h1 ?_
    have h2 : x.2 + rf x.1 = y.2 + rf y.1 := congrArg Prod.snd hxy
    rw [h1] at h2
    exact add_right_cancel h2
  have hstr : ∀ x, U.toCode.1.straightened [d'.1] (K x) = K (T.toCode.1.edge x) := fun x =>
    hE.2.2.2.1 x.1 x.2
  have hk' : k₀ = d'.1 := by
    by_contra hne'
    obtain ⟨j, hj⟩ : ∃ j, f j = k₀ := by
      by_contra hno
      exact hne' (List.mem_singleton.1 ((hE.2.2.1 k₀).2 fun j hj => hno ⟨j, hj⟩))
    exact hfk j hj
  rw [← hk'] at hstr
  let e : Fin (T.numCrossings + 1) ≃ Fin U.numCrossings := Equiv.ofBijective (Fin.cases k₀ f)
    ⟨fun i i' h => by
      cases i using Fin.cases <;> cases i' using Fin.cases
      · rfl
      · exact absurd h.symm (hfk _)
      · exact absurd h (hfk _)
      · exact congrArg Fin.succ (hE.2.1 h),
    fun z => by
      by_cases hz : z = k₀
      · exact ⟨0, hz.symm⟩
      · obtain ⟨x, hx⟩ := hrange (z, 0) hz
        exact ⟨x.1.succ, congrArg Prod.fst hx⟩⟩
  let rot : Fin (T.numCrossings + 1) → Fin 4 :=
    Fin.cases (q : Fin 4) fun j => (rf j : Fin 4)
  let u : Fin (T.numCrossings + 1) → Fin 4 → ArcEnd (Fin U.numCrossings) (fun _ => 4) 0 :=
    fun i p => Sum.inr ⟨e i, p + rot i⟩
  have hedge : ∀ (z z' : U.toCode.1.Dart), U.toCode.1.edge z = z' →
      U.arcs.pair (Sum.inr ⟨z.1, z.2⟩) = Sum.inr ⟨z'.1, z'.2⟩ := fun z z' h => by
    rw [← h]
    exact (inr_dartOf _).symm
  have hu₁ : U.arcs.pair (u 0 1) = u 0 2 :=
    hedge (k₀, (1 : ZMod 4) + q) (k₀, (2 : ZMod 4) + q)
      (by rw [add_comm, add_comm 2 q]; exact hcurl)
  set a : Bool := !U.toCode.2.out (k₀, p₁)
  have hstart₀ : ∀ p : Fin 4, U.start (u 0 p) = ![!a, !a, a, a] p := by
    intro p
    show U.toCode.2.out (k₀, (show Fin 4 from p + rot 0)) = _
    have hrot : U.toCode.2.out (k₀, p₁ + 1) = !U.toCode.2.out (k₀, p₁) := by
      rw [show ((k₀, p₁ + 1) : U.toCode.1.Dart) = U.toCode.1.edge (k₀, p₁) from hd₁.symm]
      exact U.toCode.2.out_edge _
    have h0 : U.toCode.2.out (k₀, q) = U.toCode.2.out (k₀, p₁) := by
      have h := U.toCode.2.out_opp (k₀, p₁ + 1)
      rw [hrot, Bool.not_not] at h
      rw [← h]
      refine congrArg (fun x : ZMod 4 => U.toCode.2.out (k₀, x)) ?_
      show p₁ - 1 = p₁ + 1 + 2
      have key : ∀ x : ZMod 4, x - 1 = x + 1 + 2 := by decide
      exact key p₁
    have h3 : U.toCode.2.out (k₀, q + 3) = a := by
      have h := U.toCode.2.out_opp (k₀, p₁)
      refine Eq.trans ?_ h
      refine congrArg (fun x : ZMod 4 => U.toCode.2.out (k₀, x)) ?_
      show p₁ - 1 + 3 = p₁ + 2
      ring
    rcases (by decide : ∀ p : Fin 4, p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) p with rfl | rfl | rfl | rfl
    · show U.toCode.2.out (k₀, (0 : ZMod 4) + q) = !a
      rw [zero_add, h0]
      simp [a]
    · show U.toCode.2.out (k₀, (1 : ZMod 4) + q) = !a
      rw [add_comm, hq1]
      simp [a]
    · show U.toCode.2.out (k₀, (2 : ZMod 4) + q) = a
      rw [add_comm, hq2, hrot]
    · show U.toCode.2.out (k₀, (3 : ZMod 4) + q) = a
      rw [add_comm, h3]
  let b : Bool := U.oddOver k₀ != decide (rot 0 = 1 ∨ rot 0 = 3)
  have hover₀ : U.oddOver (e 0) = (b != decide (rot 0 = 1 ∨ rot 0 = 3)) := by
    show U.oddOver k₀ = _
    simp [b]
  have hoverS : ∀ j, U.oddOver (e j.succ) =
      (T.oddOver j != decide (rot j.succ = 1 ∨ rot j.succ = 3)) := fun j => by
    have h : U.toCode.1.isOver (f j, (0 : ZMod 4) + rf j) = T.toCode.1.isOver (j, 0) := hover (j, 0)
    change Diagram.PD.overOfOdd U.oddOver (f j, (0 : ZMod 4) + rf j) =
      Diagram.PD.overOfOdd T.oddOver (j, (0 : ZMod 4)) at h
    have key : ∀ (x y : Bool) (v : ZMod 4),
        (decide ((0 : ZMod 4) + v = 1 ∨ (0 : ZMod 4) + v = 3) == y) =
          (decide ((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 3) == x) →
        y = (x != decide (v = 1 ∨ v = 3)) := by decide
    exact (key _ _ (rf j) h).trans (congrArg _ (decide_eq_decide.2 Iff.rfl))
  -- the regions
  let Kc : Set ℂ := Diagram.planeToComplex '' Metric.closedBall c₀ r₀
  have hKc : IsCompact Kc :=
    (isCompact_closedBall c₀ r₀).image Diagram.planeToComplex.continuous
  have hmemK : ∀ v, Diagram.planeToComplex v ∈ Kc ↔ v ∈ Metric.closedBall c₀ r₀ := fun v =>
    Diagram.planeToComplex_injective.mem_set_image
  let MA := A.partData
  let MB := B.partData
  have hcA : ∀ i u, A.complexDrawing.curve i u = Diagram.planeToComplex (DA (α.symm i) u) :=
    fun i u => by rw [A.complexDrawing_curve, hA, Equiv.apply_symm_apply]
  have hcB : ∀ i u, B.complexDrawing.curve (ρ i) u = Diagram.planeToComplex (DB (α.symm i) u) :=
    fun i u => by rw [B.complexDrawing_curve, hB]; rfl
  have hcov : ∀ i, (∃ d, A.complexDrawing.comp d = i) ∨ ∃ j, MA.free j = i := fun i => by
    rw [A.complexDrawing_comp]
    exact A.exists_dart_or_loop i
  have hag' : ∀ i v, A.complexDrawing.curve i v ∉ Kc ∨ B.complexDrawing.curve (ρ i) v ∉ Kc →
      B.complexDrawing.curve (ρ i) v = A.complexDrawing.curve i v := fun i v h => by
    rw [hcA, hcB, hmemK, hmemK] at h
    rw [hcA, hcB]
    refine congrArg _ (hk.1.1 _ _ fun hin => ?_).1
    rcases h with h | h
    · exact h (Metric.ball_subset_closedBall ((hk.1.2.1.2 _ _).2 hin))
    · exact h (Metric.ball_subset_closedBall ((hk.1.2.2.2 _ _).2 hin))
  obtain ⟨g, hg0, hgspec, hgd, hgl⟩ := MA.exists_regionMap_of_agree MB hKc
    (isPreconnected_compl_image_closedBall c₀ r₀)
    (by
      have himg : (⋃ p, MA.partSet p) ∩ Kc =
          (fun v => A.complexDrawing.curve (α i₀) v) '' Icc a₀ b₀ := by
        ext x
        constructor
        · rintro ⟨hx, hxK⟩
          obtain ⟨p, hp⟩ := mem_iUnion.1 hx
          obtain ⟨i, v, rfl⟩ := MA.partSet_subset_support p hp
          rw [hcA, hmemK, hk.1.2.1.1] at hxK
          obtain ⟨w, hw, hw'⟩ := hxK.exists_sameParam
          refine ⟨w, hw, ?_⟩
          show A.complexDrawing.curve (α i₀) w = A.complexDrawing.curve i v
          rw [hcA, hcA, Equiv.symm_apply_apply, ← DA.apply_eq_of_sameParam hw']
        · rintro ⟨v, hv, rfl⟩
          refine ⟨?_, ?_⟩
          · obtain ⟨p, hp⟩ := MA.curve_mem_partSet hcov (α i₀) v
            exact mem_iUnion.2 ⟨p, hp⟩
          · show A.complexDrawing.curve (α i₀) v ∈ Kc
            rw [hcA, hmemK, Equiv.symm_apply_apply]
            exact (hk.1.2.1.1 i₀ v).2 (PlaneDiagram.onArc_of_mem hv)
      rw [himg]
      exact isPreconnected_Icc.image _ (A.complexDrawing.continuous_curve _).continuousOn)
    hcov ρ hag'
  let gR : Fin (T.ofFrame A).regions → Fin (U.ofFrame B).regions := fun x =>
    if h : g ((T.frameRegionEquiv A).symm x).1 ∈ B.partData.values then U.frameRegion B h
    else U.frameRegion B (Set.mem_insert _ _)
  have hgR : ∀ {v} (hv : v ∈ A.partData.values) {v'} (hv' : v' ∈ B.partData.values),
      g v = v' → gR (T.frameRegion A hv) = U.frameRegion B hv' := by
    intro v hv v' hv' he
    have h1 : ((T.frameRegionEquiv A).symm (T.frameRegion A hv)).1 = v :=
      congrArg Subtype.val ((T.frameRegionEquiv A).symm_apply_apply _)
    have key : ∀ {v₁ v₂} (h₁ : v₁ ∈ B.partData.values) (h₂ : v₂ ∈ B.partData.values),
        v₁ = v₂ → U.frameRegion B h₁ = U.frameRegion B h₂ := fun _ _ e' => by subst e'; rfl
    subst he
    exact (dif_pos (h1.symm ▸ hv')).trans (key _ hv' (congrArg g h1))
  have hregion : ∀ (j : Fin T.numCrossings) (p : Fin 4), (U.ofFrame B).region (u j.succ p) =
      gR ((T.ofFrame A).region (Sum.inr ⟨j, p⟩)) := fun j p => by
    refine (hgR _ _ ?_).symm
    refine hgd (j, p) (K (j, p)) ?_ ?_ (hout _)
    · show A.complexDrawing.curve (A.complexDrawing.comp _) (A.complexDrawing.par _) ∉ Kc
      rw [A.complexDrawing_comp, A.complexDrawing_par, hcA, hmemK]
      exact hptA _
    · rw [A.complexDrawing_comp, A.complexDrawing_par, B.complexDrawing_comp,
        B.complexDrawing_par]
      have h := (hKs (j, p)).symm
      exact ⟨(β.symm_apply_eq.1 h.1).trans rfl, h.2⟩
  have hbase : (U.ofFrame B).base none = gR ((T.ofFrame A).base none) := (hgR _ _ hg0).symm
  -- the free components
  have hcomp₀ : ∀ p : ZMod 4, B.comp (k₀, p) = β i₀ := fun p => by
    have h1 : β.symm (B.comp (k₀, p₁)) = i₀ ∧ β.symm (B.comp (k₀, p₁ + 1)) = i₀ := by
      rcases hd₁' with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
        exact ⟨by rw [h]; first | exact hds.1 | exact hdt.1,
          by rw [show ((k₀, p₁ + 1) : U.toCode.1.Dart) = U.toCode.1.rot (k₀, p₁) from rfl, h'];
             first | exact hds.1 | exact hdt.1⟩
    have h2 := (β.symm_apply_eq).1 h1.1
    have h3 := (β.symm_apply_eq).1 h1.2
    have h4 := (B.isMarking.1 (k₀, p₁)).1
    have h5 := (B.isMarking.1 (k₀, p₁ + 1)).1
    rcases (by decide : ∀ p p₁ : ZMod 4, p = p₁ ∨ p = p₁ + 1 ∨ p = p₁ + 2 ∨ p = p₁ + 1 + 2)
      p p₁ with rfl | rfl | rfl | rfl
    · exact h2
    · exact h3
    · exact h4.trans h2
    · exact h5.trans h3
  have hfree : ∀ k, (∀ θ, DB k θ ∉ DB.crossings) ↔ k ≠ i₀ ∧ ∀ θ, DA k θ ∉ DA.crossings := by
    intro k
    have hoff : k ≠ i₀ → ∀ θ, DB k θ = DA k θ ∧ DA k θ ∉ Metric.closedBall c₀ r₀ :=
      fun hk' θ => ⟨(hk.1.1 k θ fun h => hk' h.1).1, fun h => hk' ((hk.1.2.1.1 k θ).1 h).1⟩
    constructor
    · intro h
      have hk' : k ≠ i₀ := fun e' => h s (e' ▸ hcr)
      exact ⟨hk', fun θ hθ => h θ (by rw [(hoff hk' θ).1, hk.crossings_eq]; exact .inr hθ)⟩
    · rintro ⟨hk', h⟩ θ hθ
      rw [(hoff hk' θ).1, hk.crossings_eq] at hθ
      rcases hθ with hθ | hθ
      · exact (hoff hk' θ).2 (hθ ▸ hball₀)
      · exact h θ hθ
  have hfreeA : ∀ k, (∀ θ, A.diagram k θ ∉ A.diagram.crossings) ↔
      ∀ θ, DA (α.symm k) θ ∉ DA.crossings := fun k => by
    rw [← PlaneDiagram.crossings_eq_of_equiv α hA]
    simp only [hA, Equiv.apply_symm_apply]
  have hfreeB : ∀ k, (∀ θ, B.diagram k θ ∉ B.diagram.crossings) ↔
      ∀ θ, DB (β.symm k) θ ∉ DB.crossings := fun k => by
    rw [← PlaneDiagram.crossings_eq_of_equiv β hB]
    simp only [hB, Equiv.apply_symm_apply]
  have hkeep : ∀ (l : Fin T.arcs.loops), (A.loop l).1 ≠ α i₀ →
      ∀ θ, B.diagram (ρ (A.loop l).1) θ ∉ B.diagram.crossings := fun l hl => by
    refine (hfreeB _).2 ?_
    show ∀ θ, DB (β.symm (β (α.symm (A.loop l).1))) θ ∉ _
    rw [Equiv.symm_apply_apply]
    exact (hfree _).2 ⟨fun h => hl (α.symm_apply_eq.1 h), (hfreeA _).1 (A.loop l).2⟩
  have hkeepv : ∀ (l : Fin T.arcs.loops) (hl : (A.loop l).1 ≠ α i₀)
      (l' : Fin U.arcs.loops), (B.loop l').1 = ρ (A.loop l).1 →
      (U.ofFrame B).sides l' = Sym2.map gR ((T.ofFrame A).sides l) ∧
        (U.ofFrame B).left l' = gR ((T.ofFrame A).left l) := by
    intro l hl l' hl'
    obtain ⟨hin, hout', hset, hpt, hvel⟩ := hgl l l' hl' fun v => by
      show A.complexDrawing.curve (A.loop l).1 v ∉ Kc
      rw [hcA, hmemK]
      exact fun h => hl (α.symm_apply_eq.1 ((hk.1.2.1.1 _ v).1 h).1)
    refine ⟨?_, ?_⟩
    · show _ = s(gR _, gR _)
      exact congrArg₂ (fun x y => s(x, y)) (hgR _ _ hin).symm (hgR _ _ hout').symm
    · simp only [ofFrame]
      rw [hset, hpt, hvel]
      split_ifs
      · exact (hgR _ _ hin).symm
      · exact (hgR _ _ hout').symm
  have hcompA : ∀ (x : T.toCode.1.Dart) (l : Fin T.arcs.loops), A.comp x ≠ (A.loop l).1 :=
    fun x l h =>
    (A.loop l).2 (A.par x) (h ▸ A.isMarking.mem_crossings x)
  have hKcomp : ∀ x, B.comp (K x) = ρ (A.comp x) := fun x =>
    ((β.symm_apply_eq).1 (hKs x).1.symm).trans rfl
  have hedgecomp : ∀ z, B.comp (U.toCode.1.edge z) = B.comp z := fun z => B.isMarking.comp_edge z
  have hslot : ∀ p : Fin 4, u 0 p = Sum.inr ⟨k₀, p + rot 0⟩ := fun _ => rfl
  have hface : ∀ z, (U.ofFrame B).region (ArcDiagram.rotPerm _ _ _ (U.arcs.pair z)) =
      (U.ofFrame B).region z := (U.ofFrame B).isRegions.2.1
  have h13 : (U.ofFrame B).region (u 0 3) = (U.ofFrame B).region (u 0 1) := by
    rw [← hface (u 0 1), hu₁]
    refine congrArg _ ?_
    show (Sum.inr ⟨k₀, (3 : Fin 4) + rot 0⟩ : ArcEnd (Fin U.numCrossings) (fun _ => 4) 0) =
      Sum.inr ⟨k₀, finRotate 4 ((2 : Fin 4) + rot 0)⟩
    rw [finRotate_apply, add_right_comm]
    rfl
  have h00 : U.toCode.1.edge (k₀, q + 1) = (k₀, q + 2) := hcurl
  have hend : ∀ p : ZMod 4, (U.toCode.1.edge (k₀, p)).1 = k₀ → p = q + 1 ∨ p = q + 2 ∨
      U.toCode.1.edge (k₀, q) = (k₀, q + 3) := by
    intro p hp
    obtain ⟨p', hp'⟩ : ∃ p', U.toCode.1.edge (k₀, p) = (k₀, p') := ⟨_, Prod.ext hp rfl⟩
    have hback : U.toCode.1.edge (k₀, p') = (k₀, p) := by rw [← hp', U.toCode.1.edge_edge]
    have h21 : U.toCode.1.edge (k₀, q + 2) = (k₀, q + 1) := by rw [← hcurl, U.toCode.1.edge_edge]
    have hne' : p' ≠ p := fun h => U.toCode.1.edge_ne (k₀, p) (hp'.trans (by rw [h]))
    rcases (by decide : ∀ p q : ZMod 4, p = q ∨ p = q + 1 ∨ p = q + 2 ∨ p = q + 3) p q with
      rfl | rfl | rfl | rfl
    · refine .inr (.inr ?_)
      rcases (by decide : ∀ p' p : ZMod 4, p' = p ∨ p' = p + 1 ∨ p' = p + 2 ∨ p' = p + 3) p' q
        with rfl | rfl | rfl | rfl
      · exact absurd rfl hne'
      · rw [hcurl] at hback
        exact absurd (congrArg Prod.snd hback)
          ((by decide : ∀ q : ZMod 4, q + 2 ≠ q) q)
      · rw [h21] at hback
        exact absurd (congrArg Prod.snd hback)
          ((by decide : ∀ q : ZMod 4, q + 1 ≠ q) q)
      · exact hp'
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · refine .inr (.inr ?_)
      rcases (by decide : ∀ p' p : ZMod 4, p' = p ∨ p' = p + 1 ∨ p' = p + 2 ∨ p' = p + 3) p' q
        with rfl | rfl | rfl | rfl
      · rw [← hback]
      · rw [hcurl] at hback
        exact absurd (congrArg Prod.snd hback)
          ((by decide : ∀ q : ZMod 4, q + 2 ≠ q + 3) q)
      · rw [h21] at hback
        exact absurd (congrArg Prod.snd hback)
          ((by decide : ∀ q : ZMod 4, q + 1 ≠ q + 3) q)
      · exact absurd rfl hne'
  have hout_edge : ∀ x, (U.toCode.1.edge (K x)).1 ≠ k₀ →
      U.toCode.1.edge (K x) = K (T.toCode.1.edge x) :=
      fun x hx => by
    rw [← hstr x, U.toCode.1.straightened_singleton_of_fst_ne (hfk _) hx]
  by_cases hi₀ : ∀ θ, DA i₀ θ ∉ DA.crossings
  swap
  · -- the disk lies on an arc
    have hlast : ∀ l, (A.loop l).1 ≠ α i₀ := fun l h' => hi₀ fun θ => by
      have := (hfreeA _).1 (A.loop l).2 θ
      rwa [h', Equiv.symm_apply_apply] at this
    let toB : Fin T.arcs.loops → Fin U.arcs.loops := fun l =>
      B.loop.symm ⟨ρ (A.loop l).1, hkeep l (hlast l)⟩
    have hval : ∀ l, (B.loop (toB l)).1 = ρ (A.loop l).1 := fun l =>
      congrArg Subtype.val (B.loop.apply_symm_apply _)
    have hbij : Function.Bijective toB := by
      refine ⟨fun l l' h' => A.loop.injective (Subtype.ext (ρ.injective ?_)), fun l' => ?_⟩
      · rw [← hval, ← hval, h']
      · have h' := (hfree _).1 ((hfreeB _).1 (B.loop l').2)
        refine ⟨A.loop.symm ⟨α (β.symm (B.loop l').1), (hfreeA _).2 (by
          rw [Equiv.symm_apply_apply]; exact h'.2)⟩, B.loop.injective (Subtype.ext ?_)⟩
        refine (hval _).trans ((congrArg ρ (congrArg Subtype.val
          (A.loop.apply_symm_apply _))).trans ?_)
        simp [ρ]
    let π : Fin T.arcs.loops ≃ Fin U.arcs.loops := Equiv.ofBijective toB hbij
    have hclosed : U.toCode.1.edge (k₀, q) ≠ (k₀, q + 3) := by
      intro h
      have hcl := U.toCode.1.closedStrands_singleton_pos k₀ (q + 1)
        (by rw [hcurl, show q + 1 + 1 = q + 2 by ring])
        (by
          rw [show q + 1 + 2 = q + 3 by ring, show q + 1 + 3 = q by
            rw [add_assoc]; exact add_eq_left.2 rfl]
          rw [← h, U.toCode.1.edge_edge])
      have hcard : T.arcs.loops = U.arcs.loops := by simpa using Fintype.card_congr π
      have hlo : T.arcs.loops = U.arcs.loops + U.toCode.1.closedStrands [d'.1] := hE.1
      rw [← hk'] at hlo
      omega
    have hne0 : (U.toCode.1.edge (k₀, q)).1 ≠ k₀ := fun h => by
      rcases hend q h with h | h | h
      · exact (by decide : ∀ q : ZMod 4, q ≠ q + 1) q h
      · exact (by decide : ∀ q : ZMod 4, q ≠ q + 2) q h
      · exact hclosed h
    have hne3 : (U.toCode.1.edge (k₀, q + 3)).1 ≠ k₀ := fun h => by
      rcases hend (q + 3) h with h | h | h
      · exact (by decide : ∀ q : ZMod 4, q + 3 ≠ q + 1) q h
      · exact (by decide : ∀ q : ZMod 4, q + 3 ≠ q + 2) q h
      · exact hclosed h
    obtain ⟨x, hx⟩ := hrange _ hne0
    have hx' : U.toCode.1.edge (K x) = (k₀, q) := by rw [hx, U.toCode.1.edge_edge]
    have hy : K (T.toCode.1.edge x) = U.toCode.1.edge (k₀, q + 3) := by
      rw [← hstr x]
      exact U.toCode.1.straightened_curl (hfk _) hcurl hx' hne3
    let x₀ : ArcEnd (Fin (T.ofFrame A).numCrossings) (fun _ => 4) 0 := Sum.inr ⟨x.1, x.2⟩
    have ha : (T.ofFrame A).start x₀ = a := by
      show T.toCode.2.out x = _
      rw [← hout x, hx, U.toCode.2.out_edge]
      have h := hstart₀ 0
      change U.toCode.2.out (k₀, (0 : ZMod 4) + q) = !a at h
      rw [zero_add] at h
      rw [h, Bool.not_not]
    have hpairT : (T.ofFrame A).arcs.pair x₀ =
        Sum.inr ⟨(T.toCode.1.edge x).1, (T.toCode.1.edge x).2⟩ :=
      (inr_dartOf _).symm
    have huK : ∀ y : T.toCode.1.Dart, u y.1.succ y.2 =
        Sum.inr ⟨(K y).1, (K y).2⟩ := fun _ => rfl
    rw [← ha] at hstart₀
    have hu00 : u 0 0 = Sum.inr ⟨k₀, q⟩ := congrArg
      (fun v : Fin 4 => (Sum.inr ⟨k₀, v⟩ : ArcEnd (Fin U.numCrossings) (fun _ => 4) 0))
      (zero_add _)
    have hu03 : u 0 3 = Sum.inr ⟨k₀, (q + 3 : ZMod 4)⟩ := congrArg
      (fun v : Fin 4 => (Sum.inr ⟨k₀, v⟩ : ArcEnd (Fin U.numCrossings) (fun _ => 4) 0))
      (add_comm _ _)
    have e0 : U.arcs.pair (u x.1.succ x.2) = u 0 0 := (hedge (K x) _ hx').trans hu00.symm
    have e3 : U.arcs.pair (u (T.toCode.1.edge x).1.succ (T.toCode.1.edge x).2) = u 0 3 :=
      (hedge (K (T.toCode.1.edge x)) (k₀, q + 3) (by rw [hy, U.toCode.1.edge_edge])).trans hu03.symm
    refine ⟨_, b, (T.ofFrame A).arcCutCode x₀, e, rot, (T.ofFrame A).arcLineLoop x₀, π,
      (T.ofFrame A).isRelabelling_arcLine x₀, ?_, fun j p => ⟨?_, hout (j, p), hover (j, p)⟩,
      fun l => hval l, fun z i p => iff_of_false ((T.ofFrame A).not_loopOnStrand_arc b x₀ _ _ _)
        ?_⟩
    · refine (T.ofFrame A).isRelabelling_curlRecord ((T.ofFrame A).arcCutCode x₀) b
        (U := U.ofFrame B) e rot π u
        (fun _ _ => rfl) ?_ hu₁ hover₀
        hoverS hstart₀ (fun j p => (hout (j, p) : _)) gR ?_ ?_ ?_ ?_ hbase
        (fun l => (hkeepv l (hlast l) _ (hval l)).1) (fun l => (hkeepv l (hlast l) _ (hval l)).2)
      · intro i p i' p' hz
        have key : ∀ w v, (T.ofFrame A).arcCutPerm x₀ w = v →
            (U.ofFrame B).arcs.pair (Sum.elim (fun y => Sum.elim (fun z => Fin.elim0 z)
                (fun y => u y.1.succ y.2) y) (fun t => if t then u 0 3 else u 0 0) w) =
              Sum.elim (fun y => Sum.elim (fun z => Fin.elim0 z)
                (fun y => u y.1.succ y.2) y) (fun t => if t then u 0 3 else u 0 0) v := by
          obtain ⟨h1, h2, h3, h4, h5⟩ := (T.ofFrame A).arcCutPerm_apply x₀
          rintro ((w | ⟨j, p⟩) | t) v rfl
          · exact w.elim0
          · by_cases hw : (Sum.inr ⟨j, p⟩ : ArcEnd (Fin T.numCrossings) (fun _ => 4) 0) = x₀
            · erw [hw, h1]
              exact e0
            by_cases hw' : (Sum.inr ⟨j, p⟩ : ArcEnd (Fin T.numCrossings) (fun _ => 4) 0) =
                (T.ofFrame A).arcs.pair x₀
            · erw [hw', h3, hpairT]
              exact e3
            erw [h5 _ hw hw', show (T.ofFrame A).arcs.pair (Sum.inr ⟨j, p⟩) =
              Sum.inr ⟨(T.toCode.1.edge (j, p)).1, (T.toCode.1.edge (j, p)).2⟩ from
              (inr_dartOf _).symm]
            refine hedge (K (j, p)) (K (T.toCode.1.edge (j, p))) (hout_edge (j, p) fun h => ?_)
            obtain ⟨p'', hp''⟩ : ∃ p'', U.toCode.1.edge (K (j, p)) = (k₀, p'') :=
              ⟨_, Prod.ext h rfl⟩
            have hback : K (j, p) = U.toCode.1.edge (k₀, p'') := by
              rw [← hp'', U.toCode.1.edge_edge]
            have hKk : ∀ y, (K y).1 ≠ k₀ := fun y => hfk _
            rcases (by decide : ∀ p q : ZMod 4, p = q ∨ p = q + 1 ∨ p = q + 2 ∨ p = q + 3) p'' q
              with rfl | rfl | rfl | rfl
            · exact hw (congrArg (fun y : T.toCode.1.Dart => (Sum.inr ⟨y.1, y.2⟩ :
                ArcEnd (Fin T.numCrossings) (fun _ => 4) 0)) (hKinj (hback.trans hx.symm)))
            · exact hKk _ (by rw [hback, hcurl])
            · exact hKk _ (by rw [hback, ← hcurl, U.toCode.1.edge_edge])
            · exact hw' ((congrArg (fun y : T.toCode.1.Dart => (Sum.inr ⟨y.1, y.2⟩ :
                ArcEnd (Fin T.numCrossings) (fun _ => 4) 0))
                (hKinj (hback.trans hy.symm))).trans hpairT.symm)
          · cases t
            · erw [h2]
              show U.arcs.pair (u 0 0) = u x.1.succ x.2
              rw [← e0, U.arcs.pair_pair]
            · erw [h4, hpairT]
              show U.arcs.pair (u 0 3) = u (T.toCode.1.edge x).1.succ (T.toCode.1.edge x).2
              rw [← e3, U.arcs.pair_pair]
        obtain ⟨w, hw⟩ := ((T.ofFrame A).cutEnd ((T.ofFrame A).start x₀)).surjective
          (Sum.inr ⟨i, p⟩)
        obtain ⟨v, hv⟩ := ((T.ofFrame A).cutEnd ((T.ofFrame A).start x₀)).surjective
          (Sum.inr ⟨i', p'⟩)
        have hperm : (T.ofFrame A).arcCutPerm x₀ w = v := by
          refine ((T.ofFrame A).cutEnd ((T.ofFrame A).start x₀)).injective ?_
          rw [← arcCutCode_pair, hw, hz, hv]
        have hslot' : ∀ w i (p : Fin ((T.ofFrame A).cutStrings _ i).length),
            (T.ofFrame A).cutEnd ((T.ofFrame A).start x₀) w = Sum.inr ⟨i, p⟩ →
            u i ((T.ofFrame A).curlSlot i p) = Sum.elim (fun y => Sum.elim (fun z => Fin.elim0 z)
              (fun y => u y.1.succ y.2) y) (fun t => if t then u 0 3 else u 0 0) w := by
          rintro ((w | ⟨j, p⟩) | t) i p' h
          · exact w.elim0
          · cases h
            rfl
          · cases h
            cases t <;> rfl
        rw [hslot' w i p hw, hslot' v i' p' hv]
        exact key w v hperm
      · exact fun j p => (hregion j p).trans
          (congrArg gR ((T.ofFrame A).arcCutCode_region x₀ (Sum.inl (Sum.inr ⟨j, p⟩))).symm)
      · rw [holeSide, arcCutCode_region]
        refine Eq.trans ?_ ((hregion (T.toCode.1.edge x).1 (T.toCode.1.edge x).2).trans
          (congrArg gR (congrArg _ hpairT.symm)))
        refine Eq.trans ?_ (hface (u (T.toCode.1.edge x).1.succ (T.toCode.1.edge x).2))
        refine congrArg _ ?_
        show u 0 0 = ArcDiagram.rotPerm _ _ _
          (U.arcs.pair (u (T.toCode.1.edge x).1.succ (T.toCode.1.edge x).2))
        rw [e3]
        show (Sum.inr ⟨k₀, (0 : Fin 4) + rot 0⟩ : ArcEnd (Fin U.numCrossings) (fun _ => 4) 0) =
          Sum.inr ⟨k₀, finRotate 4 ((3 : Fin 4) + rot 0)⟩
        rw [finRotate_apply]
        refine congrArg (fun v : Fin 4 => (Sum.inr ⟨k₀, v⟩ :
          ArcEnd (Fin U.numCrossings) (fun _ => 4) 0)) ?_
        have key : ∀ v : Fin 4, (0 : Fin 4) + v = (3 : Fin 4) + v + 1 := by decide
        exact key _
      · rw [holeSide, arcCutCode_region]
        refine Eq.trans ?_ (hregion x.1 x.2)
        refine Eq.trans ?_ (hface (u x.1.succ x.2))
        refine congrArg _ ?_
        show u 0 1 = ArcDiagram.rotPerm _ _ _ (U.arcs.pair (u x.1.succ x.2))
        rw [e0]
        show (Sum.inr ⟨k₀, (1 : Fin 4) + rot 0⟩ : ArcEnd (Fin U.numCrossings) (fun _ => 4) 0) =
          Sum.inr ⟨k₀, finRotate 4 ((0 : Fin 4) + rot 0)⟩
        rw [finRotate_apply, zero_add, add_comm]
      · refine h13.trans ?_
        rw [holeSide, arcCutCode_region]
        refine Eq.trans ?_ (hregion x.1 x.2)
        refine Eq.trans ?_ (hface (u x.1.succ x.2))
        refine congrArg _ ?_
        show u 0 1 = ArcDiagram.rotPerm _ _ _ (U.arcs.pair (u x.1.succ x.2))
        rw [e0]
        show (Sum.inr ⟨k₀, (1 : Fin 4) + rot 0⟩ : ArcEnd (Fin U.numCrossings) (fun _ => 4) 0) =
          Sum.inr ⟨k₀, finRotate 4 ((0 : Fin 4) + rot 0)⟩
        rw [finRotate_apply, zero_add, add_comm]
    · have h := hKpt (j, p)
      rw [hB, hA, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
      exact h
    · intro h
      have key : ∀ x l, (B.loop l).1 = B.comp x → False := fun x l e' =>
        (B.loop l).2 (B.par x) (e'.symm ▸ B.isMarking.mem_crossings x)
      exact key _ _ ((hval ((T.ofFrame A).arcLineLoop x₀ z)).trans h.symm)
  · -- the disk lies on a free curve
    have hfree₀ : ∀ θ, A.diagram (α i₀) θ ∉ A.diagram.crossings :=
      (hfreeA (α i₀)).2 (by rw [Equiv.symm_apply_apply]; exact hi₀)
    let l₀ : Fin T.arcs.loops := A.loop.symm ⟨α i₀, hfree₀⟩
    have hl₀ : (A.loop l₀).1 = α i₀ := congrArg Subtype.val (A.loop.apply_symm_apply _)
    have hρl₀ : ρ (A.loop l₀).1 = β i₀ := by rw [hl₀]; simp [ρ]
    have hnoK : ∀ x, B.comp (K x) ≠ β i₀ := fun x h =>
      hcompA x l₀ (ρ.injective (((hKcomp x).symm.trans h).trans hρl₀.symm))
    have hclosed : U.toCode.1.edge (k₀, q) = (k₀, q + 3) := by
      by_cases h : (U.toCode.1.edge (k₀, q)).1 = k₀
      · rcases hend q h with h | h | h
        · exact absurd h ((by decide : ∀ q : ZMod 4, q ≠ q + 1) q)
        · exact absurd h ((by decide : ∀ q : ZMod 4, q ≠ q + 2) q)
        · exact h
      · obtain ⟨x, hx⟩ := hrange _ h
        exact absurd (by rw [hx, hedgecomp, hcomp₀]) (hnoK x)
    have hKedge : ∀ x, U.toCode.1.edge (K x) = K (T.toCode.1.edge x) := fun x => by
      refine hout_edge x fun h => ?_
      have hK' : B.comp (K x) = β i₀ := by
        rw [← hedgecomp (K x), ← hcomp₀ (U.toCode.1.edge (K x)).2]
        exact congrArg B.comp (Prod.ext h rfl)
      exact hnoK x hK'
    -- the closed curves that stay
    have hne₀ : ∀ l, l ≠ l₀ → (A.loop l).1 ≠ α i₀ := fun l hl h' =>
      hl (A.loop.injective (Subtype.ext (h'.trans hl₀.symm)))
    let toB : Fin (Fintype.card {l // l ≠ l₀}) → Fin U.arcs.loops := fun z =>
      B.loop.symm ⟨ρ (A.loop ((T.ofFrame A).keptLoop l₀ z).1).1,
        hkeep _ (hne₀ _ ((T.ofFrame A).keptLoop l₀ z).2)⟩
    have hval : ∀ z, (B.loop (toB z)).1 = ρ (A.loop ((T.ofFrame A).keptLoop l₀ z).1).1 :=
      fun z => congrArg Subtype.val (B.loop.apply_symm_apply _)
    have hbij : Function.Bijective toB := by
      refine ⟨fun z z' h' => ((T.ofFrame A).keptLoop l₀).injective (Subtype.ext
        (A.loop.injective (Subtype.ext (ρ.injective ?_)))), fun l' => ?_⟩
      · exact (hval z).symm.trans ((congrArg (fun l => (B.loop l).1) h').trans (hval z'))
      · have h' := (hfree _).1 ((hfreeB _).1 (B.loop l').2)
        let m : Fin T.arcs.loops := A.loop.symm ⟨α (β.symm (B.loop l').1), (hfreeA _).2 (by
          rw [Equiv.symm_apply_apply]; exact h'.2)⟩
        have hm : (A.loop m).1 = α (β.symm (B.loop l').1) :=
          congrArg Subtype.val (A.loop.apply_symm_apply _)
        have hml : m ≠ l₀ := fun e' => h'.1 (α.injective (hm.symm.trans (by rw [e', hl₀])))
        refine ⟨((T.ofFrame A).keptLoop l₀).symm ⟨m, hml⟩, B.loop.injective (Subtype.ext ?_)⟩
        refine (hval _).trans ?_
        rw [Equiv.apply_symm_apply]
        exact (congrArg ρ hm).trans (by simp [ρ])
    let π : Fin (Fintype.card {l // l ≠ l₀}) ≃ Fin U.arcs.loops := Equiv.ofBijective toB hbij
    -- the two sides of the cut curve
    let cond : Prop := ∀ᶠ ε : ℝ in 𝓝[>] 0, A.complexDrawing.curve (MA.free l₀) 0 +
      ε * (A.complexDrawing.velocity (MA.free l₀) 0 * Complex.I) ∈ Jordan.inside (MA.loopSet l₀)
    let inR : Fin (T.ofFrame A).regions := T.frameRegion A (MA.innerValue_mem l₀)
    let outR : Fin (T.ofFrame A).regions := T.frameRegion A (MA.outerValue_mem l₀)
    let right : Fin (T.ofFrame A).regions := if cond then outR else inR
    let left : Fin (T.ofFrame A).regions := if cond then inR else outR
    let uR : Fin (T.ofFrame A).regions := if a then left else right
    let vR : Fin (T.ofFrame A).regions := if a then right else left
    have huv : (T.ofFrame A).sides l₀ = s(uR, vR) := by
      show s(inR, outR) = _
      simp only [uR, vR, left, right]
      split_ifs <;> first | rfl | exact Sym2.eq_swap
    have hleft : (T.ofFrame A).left l₀ = if a then uR else vR := by
      show left = _
      simp only [uR, vR]
      cases a <;> rfl
    -- past the disk the curve is simple
    have hcross : ∀ v, DB i₀ v ∈ DB.crossings →
        SameParam i₀ i₀ v s ∨ SameParam i₀ i₀ v t := by
      intro v hv
      rw [hk.crossings_eq] at hv
      rcases hv with hv | hv
      · rcases DB.sameParam_or_sameParam hk.apply_eq hv hne with h1 | h1
        · exact .inl h1
        · exact .inr h1
      · by_cases hin : PlaneDiagram.InArc i₀ a₀ b₀ i₀ v
        · exact absurd hv (hk.notMem_crossings_of_mem_closedBall
            (Metric.ball_subset_closedBall ((hk.1.2.2.2 i₀ v).2 hin)))
        · rw [(hk.1.1 _ _ hin).1] at hv
          exact absurd hv (hi₀ v)
    have hno : ∀ (x : ℝ) (m : ℤ), x ∈ Ioo (-(2 * Real.pi)) (2 * Real.pi) → x ≠ 0 →
        x ≠ m * (2 * Real.pi) := by
      intro x m hx hx0 h
      have h1 : ((-1 : ℤ) : ℝ) < m := by
        push_cast; nlinarith [hx.1, Real.two_pi_pos]
      have h2 : (m : ℝ) < ((1 : ℤ) : ℝ) := by
        push_cast; nlinarith [hx.2, Real.two_pi_pos]
      have hm : m = 0 := by
        have := Int.cast_lt.1 h1
        have := Int.cast_lt.1 h2
        omega
      exact hx0 (by rw [h, hm]; simp)
    set us : ℝ := (b₀ + a₀ + 2 * Real.pi) / 2 with hus
    have hus₁ : b₀ < us := by rw [hus]; linarith
    have hus₂ : us < a₀ + 2 * Real.pi := by rw [hus]; linarith
    have hts : t - s ∈ Ioo 0 (2 * Real.pi) :=
      ⟨sub_pos.2 hk.lt, by linarith [hs.1, ht.2]⟩
    -- a dart of the kink on the outer stretch
    have hside : ∀ z : U.toCode.1.Dart, B.comp z = β i₀ →
        SameParam i₀ i₀ (B.par z) (if U.toCode.2.out z then t else s) →
        U.frameRegion B (MB.sideValue_mem z) =
          gR (if U.toCode.2.out z then right else left) := by
      intro z hz hpar
      let σ : ℝ := U.toCode.2.toRaw.sgn z
      have hσ : σ = if U.toCode.2.out z then 1 else -1 := by
        show U.toCode.2.toRaw.sgn z = _
        cases h : U.toCode.2.out z
        · exact U.toCode.2.toRaw.sgn_of_not_out fun h' => Bool.false_ne_true (h.symm.trans h')
        · exact U.toCode.2.toRaw.sgn_of_out h
      let θ : ℝ := if U.toCode.2.out z then us - t else s - (us - 2 * Real.pi)
      let Θ : ℝ := s + 2 * Real.pi - t
      have hθ : θ ∈ Ioo 0 Θ := by
        simp only [θ, Θ]
        split_ifs <;> exact ⟨by linarith [hs.1, ht.2], by linarith [hs.1, ht.2]⟩
      obtain ⟨-, n₀, hn₀⟩ := hpar
      set v : ℝ := B.par z + σ * θ with hv
      have hvus : ∃ m : ℤ, v = us + m * (2 * Real.pi) := by
        cases h : U.toCode.2.out z
        · rw [h, if_neg (by simp)] at hn₀
          refine ⟨n₀ - 1, ?_⟩
          simp only [hv, hσ, θ, h, Bool.false_eq_true, if_false]
          push_cast
          linarith
        · rw [h, if_pos rfl] at hn₀
          refine ⟨n₀, ?_⟩
          simp only [hv, hσ, θ, h, if_true]
          linarith
      have hvout : ∀ w, ¬ PlaneDiagram.OnArc i₀ a₀ b₀ w v := by
        rintro w ⟨-, m, hm₁, hm₂⟩
        obtain ⟨m₀, hm₀⟩ := hvus
        rcases le_or_gt 0 (m₀ + m) with hm | hm
        · have : (0 : ℝ) ≤ (m₀ : ℝ) + m := by exact_mod_cast hm
          nlinarith [Real.two_pi_pos]
        · have : (m₀ : ℝ) + m ≤ -1 := by exact_mod_cast (show m₀ + m ≤ -1 by omega)
          nlinarith [Real.two_pi_pos]
      have hfreeEq : MA.free l₀ = α i₀ := hl₀
      have hvK : A.complexDrawing.curve (MA.free l₀) v ∉ Kc := by
        rw [hfreeEq, hcA, hmemK, Equiv.symm_apply_apply]
        exact fun h => hvout _ ((hk.1.2.1.1 i₀ v).1 h)
      have hBc : B.complexDrawing.comp z = ρ (MA.free l₀) := by
        rw [B.complexDrawing_comp, hz, hfreeEq]
        exact (congrArg β (α.symm_apply_apply i₀)).symm
      have hpt : B.complexDrawing.curve (ρ (MA.free l₀)) v =
          A.complexDrawing.curve (MA.free l₀) v := hag' _ _ (.inl hvK)
      have hvel : B.complexDrawing.velocity (ρ (MA.free l₀)) v =
          A.complexDrawing.velocity (MA.free l₀) v :=
        velocity_eq_of_agree hKc.isClosed (fun u h => hag' _ u (.inl h)) hvK
      have hsimple : ∀ w ∈ Ioo 0 Θ, B.complexDrawing.IsSimple (B.complexDrawing.comp z)
          (B.complexDrawing.par z + U.toCode.2.toRaw.sgn z * w) := by
        intro w hw j w' hjw
        rw [B.complexDrawing_comp, B.complexDrawing_par, B.complexDrawing_curve,
          B.complexDrawing_curve] at hjw
        rw [B.complexDrawing_comp, B.complexDrawing_par]
        have hjw' := Diagram.planeToComplex_injective hjw
        by_contra hno'
        have hcr' := B.diagram.mem_crossings hjw' hno'
        rw [← PlaneDiagram.crossings_eq_of_equiv β hB, hjw', hz, ← hB] at hcr'
        have hw2 : w < 2 * Real.pi - (t - s) := by
          have := hw.2
          simp only [Θ] at this
          linarith
        cases h : U.toCode.2.out z
        · rw [h, if_neg (by simp)] at hn₀
          have hsg : σ = -1 := by rw [hσ, h]; simp
          rcases hcross _ hcr' with ⟨-, m, hm⟩ | ⟨-, m, hm⟩
          · refine hno (-w) (m - n₀) ⟨by linarith [hts.1], by linarith [hw.1, Real.two_pi_pos]⟩
              (by linarith [hw.1]) ?_
            have : B.par z + σ * w - s = m * (2 * Real.pi) := hm
            rw [hsg] at this
            push_cast
            linarith
          · refine hno (-w - (t - s)) (m - n₀)
              ⟨by linarith [hts.1], by linarith [hw.1, hts.1, Real.two_pi_pos]⟩
              (by linarith [hw.1, hts.1]) ?_
            have : B.par z + σ * w - t = m * (2 * Real.pi) := hm
            rw [hsg] at this
            push_cast
            linarith
        · rw [h, if_pos rfl] at hn₀
          have hsg : σ = 1 := by rw [hσ, h]; simp
          rcases hcross _ hcr' with ⟨-, m, hm⟩ | ⟨-, m, hm⟩
          · refine hno (w + (t - s)) (m - n₀)
              ⟨by linarith [hw.1, hts.1, Real.two_pi_pos], by linarith⟩
              (by linarith [hw.1, hts.1]) ?_
            have : B.par z + σ * w - s = m * (2 * Real.pi) := hm
            rw [hsg] at this
            push_cast
            linarith
          · refine hno w (m - n₀) ⟨by linarith [hw.1, Real.two_pi_pos], by linarith [hts.1]⟩
              hw.1.ne' ?_
            have : B.par z + σ * w - t = m * (2 * Real.pi) := hm
            rw [hsg] at this
            push_cast
            linarith
      set x₁ : ℂ := (σ : ℂ) * A.complexDrawing.velocity (MA.free l₀) v
      have hx₁ : x₁ ≠ 0 := mul_ne_zero
        (Complex.ofReal_ne_zero.2 (by rw [hσ]; split_ifs <;> norm_num))
        (A.complexDrawing.velocity_ne_zero _ _)
      have hdir : cross x₁ (-(x₁ * Complex.I)) < 0 := by
        rw [cross_neg_right, cross_mul_self_left, Complex.I_im, mul_one, neg_lt_zero]
        exact Complex.normSq_pos.2 hx₁
      have hdir' : σ * cross (A.complexDrawing.velocity (MA.free l₀) v)
          (-(x₁ * Complex.I)) < 0 := by
        rwa [← cross_real_mul_left]
      have h1 := MB.eventually_eq_sideValue_of_isSimple z hθ hsimple
        (w := -(x₁ * Complex.I)) (by
          rw [B.complexDrawing_par, hBc]
          show cross ((σ : ℂ) * B.complexDrawing.velocity _ v) _ < 0
          rwa [hvel])
      rw [B.complexDrawing_par, hBc, show B.par z + U.toCode.2.toRaw.sgn z * θ = v from rfl,
        hpt] at h1
      have h2 := MA.eventually_partWinding_eq_ite l₀ v (w := -(x₁ * Complex.I))
        (fun h0 => by rw [h0, mul_zero] at hdir'; exact lt_irrefl _ hdir')
      have h3 : ∀ᶠ ε : ℝ in 𝓝[>] 0,
          A.complexDrawing.curve (MA.free l₀) v + ε * -(x₁ * Complex.I) ∉ Kc := by
        refine (Continuous.tendsto' (f := fun ε : ℝ =>
          A.complexDrawing.curve (MA.free l₀) v + ε * -(x₁ * Complex.I)) (by fun_prop) 0 _
          (by simp)).eventually (hKc.isClosed.isOpen_compl.mem_nhds hvK) |>.filter_mono
          nhdsWithin_le_nhds
      obtain ⟨ε, ⟨hA1, hA2⟩, ⟨hB1, hB2⟩, hε3⟩ := (h2.and (h1.and h3)).exists
      have hg := (hgspec _ hA1 hε3).2
      rw [hA2, hB2] at hg
      -- the side
      let vA : ℂ := A.complexDrawing.velocity (MA.free l₀) v
      have hvA : 0 < cross vA (vA * Complex.I) := by
        rw [cross_mul_self_left, Complex.I_im, mul_one]
        exact Complex.normSq_pos.2 (A.complexDrawing.velocity_ne_zero _ _)
      have hR := MA.eventually_partWinding_eq_ite l₀ v (w := -(vA * Complex.I))
        (by rw [cross_neg_right]; exact neg_ne_zero.2 hvA.ne')
      have hL := MA.eventually_partWinding_eq_ite l₀ v (w := vA * Complex.I) hvA.ne'
      obtain ⟨hboth, hvL⟩ := MA.eq_sides_of_free hcov l₀ hvA hR hL
      have hneIO := MA.innerValue_ne_outerValue l₀
      rw [hvL] at hboth
      cases h : U.toCode.2.out z
      · have hsg : σ = -1 := by rw [hσ, h]; simp
        have hx₁w : -(x₁ * Complex.I) = vA * Complex.I := by simp [x₁, hsg, vA]
        rw [hx₁w, hvL] at hg
        simp only [Bool.false_eq_true, if_false, left]
        by_cases hc : cond
        · rw [if_pos hc] at hg ⊢; exact (hgR _ _ hg).symm
        · rw [if_neg hc] at hg ⊢; exact (hgR _ _ hg).symm
      · have hsg : σ = 1 := by rw [hσ, h]; simp
        have hx₁w : -(x₁ * Complex.I) = -(vA * Complex.I) := by simp [x₁, hsg, vA]
        rw [hx₁w] at hg
        simp only [if_true, right]
        by_cases hc : cond
        · rw [if_pos hc] at hboth ⊢
          rcases Sym2.eq_iff.1 hboth with ⟨-, he⟩ | ⟨he, -⟩
          · exact absurd he hneIO
          · rw [he] at hg; exact (hgR _ _ hg).symm
        · rw [if_neg hc] at hboth ⊢
          rcases Sym2.eq_iff.1 hboth with ⟨he, -⟩ | ⟨-, he⟩
          · rw [he] at hg; exact (hgR _ _ hg).symm
          · exact absurd he.symm hneIO
    have hpar₀ : ∀ z, z = (k₀, q) ∨ z = (k₀, q + 3) →
        SameParam i₀ i₀ (B.par z) (if U.toCode.2.out z then t else s) := by
      have hopp : ∀ y, y = ds ∨ y = dt → SameParam i₀ i₀ (B.par (U.toCode.1.opp y))
          (if U.toCode.2.out (U.toCode.1.opp y) then t else s) := by
        intro y hy
        rw [U.toCode.2.out_opp, (B.isMarking.1 y).2]
        rcases hy with rfl | rfl
        · rw [hdso]; exact ⟨rfl, hds.2⟩
        · rw [hdto]; exact ⟨rfl, hdt.2⟩
      rintro z (rfl | rfl)
      · have : ((k₀, q) : U.toCode.1.Dart) = U.toCode.1.opp (U.toCode.1.rot (k₀, p₁)) := by
          show _ = (k₀, p₁ + 1 + 2)
          exact congrArg _ ((by decide : ∀ x : ZMod 4, x - 1 = x + 1 + 2) p₁)
        rw [this]
        refine hopp _ ?_
        rcases hd₁' with ⟨-, h⟩ | ⟨-, h⟩
        · exact .inr h
        · exact .inl h
      · have : ((k₀, q + 3) : U.toCode.1.Dart) = U.toCode.1.opp (k₀, p₁) := by
          show _ = (k₀, p₁ + 2)
          exact congrArg _ ((by decide : ∀ x : ZMod 4, x - 1 + 3 = x + 2) p₁)
        rw [this]
        refine hopp _ ?_
        rcases hd₁' with ⟨h, -⟩ | ⟨h, -⟩
        · exact .inl h
        · exact .inr h
    have hout₀ : U.toCode.2.out (k₀, q) = !a ∧ U.toCode.2.out (k₀, q + 3) = a := by
      refine ⟨(congrArg _ (congrArg (Prod.mk k₀) ?_)).trans (hstart₀ 0),
        (congrArg _ (congrArg (Prod.mk k₀) ?_)).trans (hstart₀ 3)⟩
      · exact (by decide : ∀ v : Fin 4, v = (0 : Fin 4) + v) _
      · exact (by decide : ∀ v : Fin 4, v + (3 : Fin 4) = (3 : Fin 4) + v) _
    have hu00 : u 0 0 = Sum.inr ⟨k₀, q⟩ := congrArg
      (fun v : Fin 4 => (Sum.inr ⟨k₀, v⟩ : ArcEnd (Fin U.numCrossings) (fun _ => 4) 0))
      (zero_add _)
    have hu03 : u 0 3 = Sum.inr ⟨k₀, (q + 3 : ZMod 4)⟩ := congrArg
      (fun v : Fin 4 => (Sum.inr ⟨k₀, v⟩ : ArcEnd (Fin U.numCrossings) (fun _ => 4) 0))
      (add_comm _ _)
    have e03 : U.arcs.pair (u 0 0) = u 0 3 := by
      rw [hu00, hu03]
      exact hedge (k₀, q) (k₀, q + 3) hclosed
    have hr0 : (U.ofFrame B).region (u 0 0) = gR uR := by
      rw [hu00]
      refine (hside (k₀, q) (hcomp₀ q) (hpar₀ _ (.inl rfl))).trans ?_
      rw [hout₀.1]
      simp only [uR]
      cases a <;> rfl
    have hr3 : (U.ofFrame B).region (u 0 3) = gR vR := by
      rw [hu03]
      refine (hside (k₀, q + 3) (hcomp₀ _) (hpar₀ _ (.inr rfl))).trans ?_
      rw [hout₀.2]
    let D := (T.ofFrame A).loopCutCode a l₀ uR vR huv
    have hDreg : ∀ w, D.toPlanarArcCode.region ((T.ofFrame A).cutEnd a w) =
        Sum.elim (T.ofFrame A).region (fun t => if t then vR else uR) w := fun w =>
      congrArg (Sum.elim (T.ofFrame A).region fun t : Bool => if t then vR else uR)
        (((T.ofFrame A).cutEnd a).symm_apply_apply w)
    refine ⟨a, b, D, e, rot, (T.ofFrame A).loopLineLoop a l₀ huv, π,
      (T.ofFrame A).isRelabelling_loopLine a l₀ huv hleft, ?_,
      fun j p => ⟨?_, hout (j, p), hover (j, p)⟩, fun l => hval l, fun z i p => ?_⟩
    · refine (T.ofFrame A).isRelabelling_curlRecord D b (U := U.ofFrame B) e rot π u
        (fun _ _ => rfl) ?_ hu₁ hover₀ hoverS hstart₀ (fun j p => (hout (j, p) : _)) gR
        (fun j p => (hregion j p).trans (congrArg gR (hDreg (Sum.inl (Sum.inr ⟨j, p⟩))).symm))
        ?_ ?_ ?_ hbase
        (fun l => (hkeepv _ (hne₀ _ ((T.ofFrame A).keptLoop l₀ l).2) _ (hval l)).1)
        (fun l => (hkeepv _ (hne₀ _ ((T.ofFrame A).keptLoop l₀ l).2) _ (hval l)).2)
      · intro i p i' p' hz
        obtain ⟨w, hw⟩ := ((T.ofFrame A).cutEnd a).surjective (Sum.inr ⟨i, p⟩)
        obtain ⟨v, hv⟩ := ((T.ofFrame A).cutEnd a).surjective (Sum.inr ⟨i', p'⟩)
        have hperm : cutRot (T.ofFrame A).arcs.pairPerm w = v := by
          refine ((T.ofFrame A).cutEnd a).injective ?_
          rw [← (T.ofFrame A).loopCutCode_pair a l₀ huv, hw, hv]
          exact hz
        have hslot' : ∀ w i (p : Fin ((T.ofFrame A).cutStrings a i).length),
            (T.ofFrame A).cutEnd a w = Sum.inr ⟨i, p⟩ →
            u i ((T.ofFrame A).curlSlot i p) = Sum.elim (fun y => Sum.elim (fun z => Fin.elim0 z)
              (fun y => u y.1.succ y.2) y) (fun t => if t then u 0 3 else u 0 0) w := by
          rintro ((w | ⟨j, p⟩) | t) i p' h
          · exact w.elim0
          · cases h
            rfl
          · cases h
            cases t <;> rfl
        rw [hslot' w i p hw, hslot' v i' p' hv, ← hperm]
        rcases w with (w | ⟨j, p⟩) | t
        · exact w.elim0
        · rw [show cutRot (T.ofFrame A).arcs.pairPerm (Sum.inl (Sum.inr ⟨j, p⟩)) =
            Sum.inl (Sum.inr ⟨(T.toCode.1.edge (j, p)).1, (T.toCode.1.edge (j, p)).2⟩) from
            congrArg Sum.inl (inr_dartOf _).symm]
          exact hedge (K (j, p)) (K (T.toCode.1.edge (j, p))) (hKedge _)
        · cases t
          · exact e03
          · show U.arcs.pair (u 0 3) = u 0 0
            rw [← e03, U.arcs.pair_pair]
      · exact hr0.trans (congrArg gR (hDreg (Sum.inr false))).symm
      · exact h13.symm.trans (hr3.trans (congrArg gR (hDreg (Sum.inr true))).symm)
      · exact hr3.trans (congrArg gR (hDreg (Sum.inr true))).symm
    · have h := hKpt (j, p)
      rw [hB, hA, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
      exact h
    · rcases z with l | γ
      · refine iff_of_false ((T.ofFrame A).not_loopOnStrand_lineLoop_inl D b true l _) fun h => ?_
        have key : ∀ x l', (B.loop l').1 = B.comp x → False := fun x l' e' =>
          (B.loop l').2 (B.par x) (e'.symm ▸ B.isMarking.mem_crossings x)
        exact key _ _ ((hval l).trans h.symm)
      · refine ((T.ofFrame A).loopOnStrand_loop_line a b l₀ huv γ i p).trans ?_
        show i = 0 ↔ B.comp _ = β (α.symm (A.loop l₀).1)
        rw [hl₀, Equiv.symm_apply_apply]
        constructor
        · rintro rfl
          exact hcomp₀ _
        · intro h
          cases i using Fin.cases with
          | zero => rfl
          | succ j => exact absurd h (hnoK (j, p))

end BarNatan.OrientedTangleDiagram

end
