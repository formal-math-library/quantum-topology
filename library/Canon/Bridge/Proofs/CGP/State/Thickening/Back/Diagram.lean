/-
The diagram of a cobordism read in space.
-/
import Canon.Bridge.Proofs.CGP.State.Thickening.Back.FaceReading

/-!
# The diagram of a cobordism read in space

A reading of a cobordism of the other part of the library with its ends on two faces, the collars being
adapted, is a ribbon diagram in the cube between the points of the two faces: its ribbons are
the strands, run with their parameters, and its squares are the coupons.

## Main definitions

* `CGP.FaceReading.diagram`: the diagram.

## Main results

* `CGP.FaceReading.exists_sortedLT_forall₂`: the legs along the sides of the squares.
-/

open CategoryTheory MonoidalCategory Set Filter Function
open scoped Manifold ContDiff Topology
open Canon.EmbeddedRibbonGraph (readVec)
open RibbonGraphB (level unitSquare)
open RibbonSkein.OtherBridge (level_decide)
open QuantumGroup.UnrolledSl2

noncomputable section

namespace CGP.FaceReading

open Canon (collarModel differential)

attribute [local instance] Bridge.weightRibbon

variable {r : ℕ} [r.AtLeastTwo] {S S' : DecoratedSurface r}
  {W : Canon.DecoratedCobordism S.toOther S'.toOther} (F : FaceReading W)

omit F in
/-- The ends along one side of a coupon, at increasing places inside it. -/
theorem exists_sortedLT_forall₂ {c : Fin W.graph.numCoupons} {top : Bool}
    {P : Fin (W.graph.numLoops + W.graph.numEdges) × Bool → ℝ → Prop}
    (h : ∀ p : (W.graph.label c).Port, p.isRight = top →
      P (W.graph.portBase ⟨c, p⟩) ((W.graph.label c).portPoint p).1) :
    ∃ xs : List ℝ, xs.SortedLT ∧ (∀ x ∈ xs, x ∈ Ioo (0 : ℝ) 1) ∧
      List.Forall₂ P (W.graph.portBases c top) xs := by
  have key : ∀ (n : ℕ) (g : Fin n → (W.graph.label c).Port), (∀ j, (g j).isRight = top) →
      (∀ j : Fin n, ((W.graph.label c).portPoint (g j)).1 = ((j : ℕ) + 1 : ℝ) / (n + 1)) →
      ∃ xs : List ℝ, xs.SortedLT ∧ (∀ x ∈ xs, x ∈ Ioo (0 : ℝ) 1) ∧
        List.Forall₂ P (List.ofFn fun j => W.graph.portBase ⟨c, g j⟩) xs := by
    intro n g hg hx
    refine ⟨List.ofFn fun j => ((W.graph.label c).portPoint (g j)).1, ?_, ?_, ?_⟩
    · refine List.sortedLT_ofFn_iff.2 fun i j hij => ?_
      simp only [hx]
      gcongr
      exact hij
    · intro x hxm
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hxm
      rw [hx]
      have hj : ((j : ℕ) + 1 : ℝ) < n + 1 := by exact_mod_cast Nat.succ_lt_succ j.2
      exact ⟨by positivity, (div_lt_one (by positivity)).2 hj⟩
    · refine List.forall₂_iff_get.2 ⟨by simp, fun i h₁ h₂ => ?_⟩
      simp only [List.get_eq_getElem, List.getElem_ofFn]
      exact h _ (hg _)
  cases top
  · exact key _ Sum.inl (fun _ => rfl) fun _ => rfl
  · exact key _ Sum.inr (fun _ => rfl) fun _ => rfl

omit F in
/-- A place of a coupon is on the side of the square that it belongs to. -/
theorem portPoint_snd (c : Fin W.graph.numCoupons) (p : (W.graph.label c).Port) :
    (W.graph.label c).portPoint p ∈ unitSquare ∧
      ((W.graph.label c).portPoint p).2 = level p.isRight :=
  RibbonSkein.OtherBridge.portPoint_mem p

variable (hI : W.HasAdaptedInCollar) (hO : W.HasAdaptedCollar)
  (K : W.graph.openGraph.Colouring (WeightModuleB r))
  (hK : ∀ e, K.ribbon (W.graph.ribbonEquiv e) = Bridge.ofOtherObj (W.graph.strandColour e))

include hI hO hK in
/-- **A free end is a vertical end** at its point of a face. -/
theorem exists_free_end {i : Fin W.graph.numEdges} {b : Fin 2} {k : Fin W.graph.numEnds}
    (hk : W.graph.endpoint (i, b) = Sum.inr k) :
    ∃ top, ∃ a ∈ (if top then F.topBoundary else F.bottomBoundary).pts,
      K.ribbon (W.graph.ribbonEquiv (Sum.inr i)) = a.2.2.1 ∧
      a.2.2.2 = W.graph.openGraph.upward (W.graph.ribbonEquiv (Sum.inr i), decide (b = 1)) top ∧
      RibbonGraphB.IsVerticalEnd (F.isReading.strand (Sum.inr i))
        (F.isReading.framing (Sum.inr i)) (decide (b = 1)) top a.1 a.2.1 := by
  have hb : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := Canon.arcEnd_mem_Icc b
  have hfr : ∀ {v : ℝ × ℝ} {p : ℝ × ℝ},
      (∀ᶠ t in 𝓝[Icc 0 1] ((b : ℕ) : ℝ), (F.map (W.graph.edge i t).proj).1 = p.1 ∧
        (F.map (W.graph.edge i t).proj).2.1 = p.2 ∧
        readVec F.map (collarModel 2) (W.graph.edge i t).proj (W.graph.edge i t).2 =
          (v.1, v.2, 0)) →
      F.isReading.framing (Sum.inr i) ((b : ℕ) : ℝ) = (v.1, v.2, 0) ∧
        ∀ᶠ t in 𝓝[Icc 0 1] ((b : ℕ) : ℝ), (F.isReading.strand (Sum.inr i) t).1 = p.1 ∧
          (F.isReading.strand (Sum.inr i) t).2.1 = p.2 ∧
          F.isReading.framing (Sum.inr i) t =
            F.isReading.framing (Sum.inr i) ((b : ℕ) : ℝ) := by
    intro v p hev
    have h1 := (hev.and (nhdsWithin_le_nhds (Canon.EmbeddedRibbonGraph.IsReading.eventually_share
      (T := W.graph) hk))).and self_mem_nhdsWithin
    have h2 : ∀ᶠ t in 𝓝[Icc 0 1] ((b : ℕ) : ℝ), (F.isReading.strand (Sum.inr i) t).1 = p.1 ∧
        (F.isReading.strand (Sum.inr i) t).2.1 = p.2 ∧
        F.isReading.framing (Sum.inr i) t = (v.1, v.2, 0) := by
      filter_upwards [h1] with t ⟨⟨⟨hx, hy, hv⟩, hs⟩, ht⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [F.isReading.strand_eq (Sum.inr i) ht]
        exact hx
      · rw [F.isReading.strand_eq (Sum.inr i) ht]
        exact hy
      · rw [show F.isReading.framing (Sum.inr i) t = F.isReading.vectors (Sum.inr i) t by
          simp [Canon.EmbeddedRibbonGraph.IsReading.framing, hs],
          F.isReading.vectors_eq (Sum.inr i) ht]
        exact hv
    have h3 := (h2.self_of_nhdsWithin hb).2.2
    exact ⟨h3, h2.mono fun t ht => ⟨ht.1, ht.2.1, ht.2.2.trans h3.symm⟩⟩
  have hm := W.isMarkedEnd i b k hk
  rcases hj : W.endEquiv k with j | j <;> rw [hj] at hm <;>
    simp only [Sum.elim_inl, Sum.elim_inr] at hm
  · refine ⟨false, _, mem_range_self j, ?_, ?_, ?_⟩
    · rw [hK]
      show Bridge.ofOtherObj (W.graph.edgeColour i) = (S.mark j).colour
      rw [hm.1.1]
      exact Bridge.ofOtherObj_toOtherObj _
    · show (S.mark j).positive = ((decide (b = 1) == true) == false)
      rw [hm.2]
      show (S.mark j).positive = (((!(S.mark j).positive) == true) == false)
      cases (S.mark j).positive <;> rfl
    · obtain ⟨hv, hev⟩ := hfr (F.eventually_bottom hI hk hj)
      rw [RibbonGraphB.IsVerticalEnd, level_decide]
      refine ⟨?_, hv, hev⟩
      rw [F.isReading.strand_eq (Sum.inr i) hb,
        show W.graph.curve (Sum.inr i) ((b : ℕ) : ℝ) = _ from hm.1.2.1]
      exact F.map_inFace j
  · refine ⟨true, _, mem_range_self j, ?_, ?_, ?_⟩
    · rw [hK]
      show Bridge.ofOtherObj (W.graph.edgeColour i) = (S'.mark j).colour
      rw [hm.1.1]
      exact Bridge.ofOtherObj_toOtherObj _
    · show (S'.mark j).positive = ((decide (b = 1) == true) == true)
      have h := hm.2
      revert h
      change decide (b = 0) = (!(S'.mark j).positive) → _
      fin_cases b <;> cases (S'.mark j).positive <;> simp
    · obtain ⟨hv, hev⟩ := hfr (F.eventually_top hO hk hj)
      rw [RibbonGraphB.IsVerticalEnd, level_decide]
      refine ⟨?_, hv, hev⟩
      rw [F.isReading.strand_eq (Sum.inr i) hb,
        show W.graph.curve (Sum.inr i) ((b : ℕ) : ℝ) = _ from hm.1.2.1]
      exact F.map_outFace j

/-- A point of a strand that is no free end is read in the open cube. -/
theorem map_mem_openCube (e : W.graph.Strand) {s : ℝ} (hs : s ∈ W.graph.domain e)
    (h : ∀ b, W.graph.openGraph.IsFree (W.graph.ribbonEquiv e, b) → s ≠ level b) :
    F.isReading.strand e s ∈ RibbonGraphB.openCube := by
  rw [F.isReading.strand_eq e hs]
  refine F.mem_openCube _ (W.graph.curve_mem e hs) ?_
  by_contra hb
  obtain ⟨i, b, k, rfl, rfl, hk⟩ := exists_free_of_boundary hs hb
  exact h _ (W.graph.isFree_openGraph hk) (level_decide b).symm

omit F in
/-- The core of the graph passes an inner point of an arc only once, and its coupons only at
its ends. -/
theorem exists_end_of_curve_eq_coupon {e : W.graph.Strand} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {c : Fin W.graph.numCoupons} {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (h : W.graph.curve e s = W.graph.coupon c q) :
    ∃ (i : Fin W.graph.numEdges) (b : Fin 2) (p : (W.graph.label c).Port),
      e = Sum.inr i ∧ s = ((b : ℕ) : ℝ) ∧ W.graph.endpoint (i, b) = Sum.inl ⟨c, p⟩ ∧
        q = (W.graph.label c).portPoint p := by
  have hq' : q ∈ Icc (0 : ℝ × ℝ) 1 := RibbonSkein.OtherBridge.unitSquare_eq ▸ hq
  rcases e with i | i
  · exact absurd ⟨q, hq', h.symm⟩ (W.graph.loop_notMem_coupon i s c)
  obtain ⟨b, rfl⟩ : ∃ b : Fin 2, s = ((b : ℕ) : ℝ) := by
    by_contra hne
    push Not at hne
    have h0 : s ≠ 0 := fun h0 => hne 0 (by simp [h0])
    have h1 : s ≠ 1 := fun h1 => hne 1 (by simp [h1])
    exact W.graph.edge_notMem_coupon i s
      ⟨lt_of_le_of_ne hs.1 h0.symm, lt_of_le_of_ne hs.2 h1⟩ c ⟨q, hq', h.symm⟩
  cases hx : W.graph.endpoint (i, b) with
  | inr k => exact absurd ⟨q, hq', h.symm⟩ (W.graph.end_notMem_coupon i b _ hx c)
  | inl x =>
    obtain ⟨c', p⟩ := x
    obtain ⟨-, -, hproj, -⟩ := W.graph.attached i b c' p hx
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (@W.graph.injOn_coupon (c, q) hq'
      (c', (W.graph.label c').portPoint p)
      (RibbonSkein.OtherBridge.unitSquare_eq ▸ (portPoint_snd c' p).1) (h.symm.trans hproj))
    exact ⟨i, b, p, rfl, rfl, hx, rfl⟩

/-- **The diagram of the reading.** -/
def diagram : RibbonGraphB.Diagram F.bottomBoundary F.topBoundary where
  graph := W.graph.openGraph
  colouring := K
  strand ρ := F.isReading.strand (W.graph.ribbonEquiv.symm ρ)
  framing ρ := F.isReading.framing (W.graph.ribbonEquiv.symm ρ)
  plaque := F.isReading.plaque
  boundary_covered top a ha := by
    have key : ∀ k, ∃ b : Fin (W.graph.numLoops + W.graph.numEdges) × Bool,
        W.graph.openGraph.IsFree b ∧ ∃ i b', W.graph.endpoint (i, b') = Sum.inr k ∧
          W.graph.ribbonEquiv.symm b.1 = Sum.inr i ∧ level b.2 = ((b' : ℕ) : ℝ) := fun k => by
      obtain ⟨⟨i, b'⟩, hk⟩ := W.graph.endpoint.surjective (Sum.inr k)
      exact ⟨_, W.graph.isFree_openGraph hk, i, b', hk, Equiv.symm_apply_apply _ _,
        level_decide b'⟩
    cases top
    · obtain ⟨j, rfl⟩ := ha
      obtain ⟨b, hb, i, b', hk, hbi, hlev⟩ := key (W.endEquiv.symm (Sum.inl j))
      have hm := W.isMarkedEnd i b' _ hk
      rw [Equiv.apply_symm_apply, Sum.elim_inl] at hm
      refine ⟨b, hb, ?_⟩
      show F.isReading.strand (W.graph.ribbonEquiv.symm b.1) (level b.2) = _
      rw [hbi, hlev, F.isReading.strand_eq (Sum.inr i) (Canon.arcEnd_mem_Icc b'),
        show W.graph.curve (Sum.inr i) ((b' : ℕ) : ℝ) = _ from hm.1.2.1]
      exact F.map_inFace j
    · obtain ⟨j, rfl⟩ := ha
      obtain ⟨b, hb, i, b', hk, hbi, hlev⟩ := key (W.endEquiv.symm (Sum.inr j))
      have hm := W.isMarkedEnd i b' _ hk
      rw [Equiv.apply_symm_apply, Sum.elim_inr] at hm
      refine ⟨b, hb, ?_⟩
      show F.isReading.strand (W.graph.ribbonEquiv.symm b.1) (level b.2) = _
      rw [hbi, hlev, F.isReading.strand_eq (Sum.inr i) (Canon.arcEnd_mem_Icc b'),
        show W.graph.curve (Sum.inr i) ((b' : ℕ) : ℝ) = _ from hm.1.2.1]
      exact F.map_outFace j
  plaque_upward c q hq := by
    rw [F.isReading.fderiv_plaque c hq]
    exact F.upward c q hq
  strand_contDiff ρ := F.isReading.contDiff_strand _
  framing_contDiff ρ := F.isReading.contDiff_framing _
  plaque_contDiff := F.isReading.contDiff_plaque
  framing_independent ρ s hs :=
    F.isReading.linearIndependent_framing _ (W.graph.Icc_subset_domain' _ hs)
  plaque_immersion c q hq := by
    intro w w' h
    rw [F.isReading.fderiv_plaque c hq, F.isReading.fderiv_plaque c hq] at h
    exact W.graph.immersed_coupon c q (RibbonSkein.OtherBridge.unitSquare_eq ▸ hq)
      (F.isReading.injective_mfderiv _ (F.isReading.image_subset (W.graph.coupon_mem c hq)) h)
  annular_periodic ρ hρ := by
    obtain ⟨e, rfl⟩ := W.graph.ribbonEquiv.surjective ρ
    rw [W.graph.annular_openGraph] at hρ
    rcases e with i | i
    · simp only [Equiv.symm_apply_apply]
      exact ⟨(F.isReading.periodic i).1, F.isReading.periodic_framing i⟩
    · simp at hρ
  strand_injective ρ ρ' s s' hs hs' h := by
    obtain ⟨e, rfl⟩ := W.graph.ribbonEquiv.surjective ρ
    obtain ⟨e', rfl⟩ := W.graph.ribbonEquiv.surjective ρ'
    simp only [Equiv.symm_apply_apply] at h
    have hd := W.graph.Icc_subset_domain' e hs
    have hd' := W.graph.Icc_subset_domain' e' hs'
    rw [F.isReading.strand_eq e hd, F.isReading.strand_eq e' hd'] at h
    have hc : W.graph.curve e s = W.graph.curve e' s' :=
      F.isReading.injOn (F.isReading.image_subset (W.graph.curve_mem e hd))
        (F.isReading.image_subset (W.graph.curve_mem e' hd')) h
    rcases e with i | i <;> rcases e' with j | j
    · obtain ⟨rfl, k, hk⟩ := W.graph.isFramedLinkBand.injective i j s s' hc
      refine ⟨rfl, ?_⟩
      have h1 : (k : ℝ) ≤ 1 := by linarith [hs.1, hs'.2]
      have h2 : (-1 : ℝ) ≤ k := by linarith [hs.2, hs'.1]
      rcases eq_or_ne k 0 with rfl | hk0
      · left
        simp [hk]
      · right
        refine ⟨W.graph.annular_openGraph _, ?_⟩
        have h1' : k ≤ 1 := by exact_mod_cast h1
        have h2' : -1 ≤ k := by exact_mod_cast h2
        obtain rfl | rfl : k = 1 ∨ k = -1 := by omega
        all_goals subst hk
        all_goals simp
    · exact absurd hc (W.graph.loop_ne_edge i j s s' hs')
    · exact absurd hc.symm (W.graph.loop_ne_edge j i s' s hs)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (@W.graph.injOn_edge (i, s) hs (j, s') hs' hc)
      exact ⟨rfl, Or.inl rfl⟩
  plaque_injective c c' q q' hq hq' h := by
    rw [F.isReading.plaque_eq c hq, F.isReading.plaque_eq c' hq'] at h
    have hc := F.isReading.injOn (F.isReading.image_subset (W.graph.coupon_mem c hq))
      (F.isReading.image_subset (W.graph.coupon_mem c' hq')) h
    exact Prod.mk.inj (@W.graph.injOn_coupon (c, q) (RibbonSkein.OtherBridge.unitSquare_eq ▸ hq)
      (c', q') (RibbonSkein.OtherBridge.unitSquare_eq ▸ hq') hc)
  strand_plaque ρ c s q hs hq h := by
    obtain ⟨e, rfl⟩ := W.graph.ribbonEquiv.surjective ρ
    simp only [Equiv.symm_apply_apply] at h
    have hd := W.graph.Icc_subset_domain' e hs
    rw [F.isReading.strand_eq e hd, F.isReading.plaque_eq c hq] at h
    have hc := F.isReading.injOn (F.isReading.image_subset (W.graph.curve_mem e hd))
      (F.isReading.image_subset (W.graph.coupon_mem c hq)) h
    obtain ⟨i, b, p, rfl, rfl, hp, rfl⟩ := exists_end_of_curve_eq_coupon hs hq hc
    exact ⟨decide (b = 1), p.isRight,
      W.graph.mem_portBases.2 ⟨p, rfl, W.graph.portBase_of_endpoint hp⟩,
      (level_decide b).symm, (portPoint_snd c p).2⟩
  legs_attached c top := exists_sortedLT_forall₂ fun p hp => by
    subst hp
    simp only [Canon.EmbeddedRibbonGraph.portBase, Equiv.symm_apply_apply]
    exact F.isReading.isLegAt (i := (W.graph.endpoint.symm (Sum.inl ⟨c, p⟩)).1)
      (b := (W.graph.endpoint.symm (Sum.inl ⟨c, p⟩)).2) (W.graph.endpoint.apply_symm_apply _)
  strand_mem_openCube ρ s hs h := by
    obtain ⟨e, rfl⟩ := W.graph.ribbonEquiv.surjective ρ
    simp only [Equiv.symm_apply_apply]
    exact F.map_mem_openCube e (W.graph.Icc_subset_domain' e hs) h
  plaque_mem_openCube c q hq := by
    rw [F.isReading.plaque_eq c hq]
    exact F.mem_openCube _ (W.graph.coupon_mem c hq) (isInteriorPoint_coupon c hq)
  free_end b hb := by
    obtain ⟨i, b', k, rfl, hk⟩ := W.graph.exists_end_of_isFree hb
    simp only [Equiv.symm_apply_apply]
    exact F.exists_free_end hI hO K hK hk

end CGP.FaceReading

end
