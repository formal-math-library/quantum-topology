import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Figure.Fits
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Figure.Separation

/-!
# The cyclic order passes along a linking cycle

Let two nodes lie on a cycle of nodes and bands and their remaining bands be joined away from the
cycle.  If the order of the ends at the one node is the same in two figures in the plane, so is
that at the other: map the cycles onto each other by a homeomorphism of the sphere; it puts the
remaining bands in the same component of the complement, which reaches only one gap.

Route: the sources draw circle, theta and tetrahedral figures with their embedding fixed; here
linking cycles carry the cyclic order from node to node.

## Main results

* `Canon.ShadowRow.RibbonFigure.Linked`: two nodes linked by a cycle;
* `Canon.ShadowRow.RibbonFigure.sameOrder_of_linked`: the order passes along.
-/

open Set Metric Function Relation Filter
open scoped Topology
open OnePoint Jordan MarkedSurface

noncomputable section

namespace Canon.ShadowRow

/-- A connected set of the sphere off a compact plane set has its finite points in one component
of the complement. -/
theorem mem_connectedComponentIn_of_sphere {K : Set ℂ} (hK : IsCompact K)
    {W : Set (OnePoint ℂ)} (hW : IsPreconnected W) (hd : Disjoint W ((↑) '' K)) {a b : ℂ}
    (ha : (a : OnePoint ℂ) ∈ W) (hb : (b : OnePoint ℂ) ∈ W) :
    b ∈ connectedComponentIn Kᶜ a := by
  have hKc : ∀ {c : ℂ}, (c : OnePoint ℂ) ∈ W → c ∉ K := fun hc h =>
    disjoint_left.1 hd hc ⟨_, h, rfl⟩
  have key : ∀ {c d : ℂ}, (c : OnePoint ℂ) ∈ W → (d : OnePoint ℂ) ∈ W → c ∈ inside K →
      d ∈ connectedComponentIn Kᶜ c := by
    intro c d hc hd' hin
    set C := connectedComponentIn Kᶜ c
    have hCo : IsOpen C := isOpen_connectedComponentIn_compl hK.isClosed c
    have hcl : IsClosed ((↑) '' closure C : Set (OnePoint ℂ)) :=
      (hin.2.isCompact_closure.image continuous_coe).isClosed
    have hcover : W ⊆ ((↑) '' C) ∪ ((↑) '' closure C)ᶜ := by
      intro w hw
      by_cases h : w ∈ ((↑) '' closure C : Set (OnePoint ℂ))
      · obtain ⟨z, hz, rfl⟩ := h
        refine .inl ⟨z, ?_, rfl⟩
        by_contra hzC
        exact hKc hw (frontier_connectedComponentIn_compl_subset hK.isClosed c
          ⟨hz, fun hi => hzC (interior_subset hi)⟩)
      · exact .inr h
    rcases isPreconnected_iff_subset_of_disjoint.1 hW _ _ (isOpen_image_coe.2 hCo)
      hcl.isOpen_compl hcover (by
        rw [eq_empty_iff_forall_notMem]
        rintro _ ⟨-, ⟨z, hz, rfl⟩, h⟩
        exact h ⟨z, subset_closure hz, rfl⟩) with h | h
    · obtain ⟨z, hz, he⟩ := h hd'
      rwa [← coe_injective he]
    · exact absurd ⟨c, subset_closure (mem_connectedComponentIn (hKc hc)), rfl⟩ (h hc)
  rcases mem_inside_or_mem_outside (hKc ha) with hin | hout
  · exact key ha hb hin
  · rcases mem_inside_or_mem_outside (hKc hb) with hin' | hout'
    · exact absurd (connectedComponentIn_subset_inside hin' (key hb ha hin'))
        fun h => h.2 |> hout.2
    · exact outside_eq_connectedComponentIn hK hout ▸ hout'

theorem turn_neg_of_keeps_pos {g : ℂ → ℂ}
    (hg : ∀ x ∈ sphere (0 : ℂ) 1, ∀ y ∈ sphere (0 : ℂ) 1, ∀ z ∈ sphere (0 : ℂ) 1,
      0 < turn x y z → 0 < turn (g x) (g y) (g z)) {x y z : ℂ} (hx : x ∈ sphere (0 : ℂ) 1)
    (hy : y ∈ sphere (0 : ℂ) 1) (hz : z ∈ sphere (0 : ℂ) 1) (h : turn x y z < 0) :
    turn (g x) (g y) (g z) < 0 := by
  rw [turn_swap] at h ⊢
  linarith [hg x hx z hz y hy (by linarith)]

namespace RibbonFigure

variable {N B : Type*}

section Abstract

variable {X : Type*} [TopologicalSpace X] (F : RibbonFigure X N B)

/-- The ends of bands at a node. -/
def endsAt (n : N) : Set (B × Bool) := {p | F.ends p.1 p.2 = n}

/-- A cycle of nodes and bands through two nodes, whose remaining bands are joined off it. -/
def Linked (u v : N) : Prop :=
  u ≠ v ∧ ∃ (Q : Set N) (Z : Set B) (pu pv : B × Bool),
    u ∈ Q ∧ v ∈ Q ∧ (∀ e ∈ Z, ∀ b, F.ends e b ∈ Q) ∧
    (∀ n ∈ Q, (F.endsAt n ∩ {p | p.1 ∈ Z}).ncard = 2) ∧
    (∀ e ∈ Z, ∃ b, F.ends e b ≠ v) ∧
    (∀ n ∈ Q, n ≠ v → ∀ m ∈ Q, m ≠ v → ReflTransGen (F.AdjAvoiding Z v) n m) ∧
    F.ends pu.1 pu.2 = u ∧ F.ends pv.1 pv.2 = v ∧ pu.1 ∉ Z ∧ pv.1 ∉ Z ∧
    (pu.1 = pv.1 ∨ F.ends pu.1 (!pu.2) ∉ Q ∧ F.ends pv.1 (!pv.2) ∉ Q ∧
      ReflTransGen (F.AdjWithin Qᶜ univ) (F.ends pu.1 (!pu.2)) (F.ends pv.1 (!pv.2)))

/-- The inside of a band. -/
def inner (e : B) : Set X := F.band e '' (Ioo 0 1 ×ˢ Ioo (-1) 1)

variable {F}

theorem turn_eq_zero_of_not_distinct {x y z : ℂ} (h : x = y ∨ x = z ∨ y = z) :
    turn x y z = 0 := by
  rcases h with rfl | rfl | rfl <;> simp

end Abstract

variable {F G : RibbonFigure ℂ N B}

/-- With at most two ends there is only one cyclic order. -/
theorem sameOrder_of_le_two [Finite B] {n : N} (h : (F.endsAt n).ncard ≤ 2) :
    F.SameOrder G n := by
  intro p q r hp hq hr
  have : p = q ∨ p = r ∨ q = r := by
    by_contra hne
    push Not at hne
    have hsub : ({p, q, r} : Set (B × Bool)) ⊆ F.endsAt n := by
      rintro x (rfl | rfl | rfl)
      exacts [hp, hq, hr]
    have := (ncard_le_ncard hsub (Set.toFinite _)).trans h
    rw [ncard_eq_three.2 ⟨p, q, r, hne.1, hne.2.1, hne.2.2, rfl⟩] at this
    omega
  rw [turn_eq_zero_of_not_distinct (this.imp (congrArg _) (Or.imp (congrArg _) (congrArg _))),
    turn_eq_zero_of_not_distinct (this.imp (congrArg _) (Or.imp (congrArg _) (congrArg _)))]

/-- With three ends one triple gives the cyclic order. -/
theorem sameOrder_of_three {n : N} {p q r : B × Bool} (hall : F.endsAt n ⊆ {p, q, r})
    (hpos : 0 < turn (F.endMid p) (F.endMid q) (F.endMid r) ↔
      0 < turn (G.endMid p) (G.endMid q) (G.endMid r))
    (hneg : turn (F.endMid p) (F.endMid q) (F.endMid r) < 0 ↔
      turn (G.endMid p) (G.endMid q) (G.endMid r) < 0) : F.SameOrder G n := by
  set tF := fun a b c => turn (F.endMid a) (F.endMid b) (F.endMid c)
  intro a b c ha hb hc
  have hperm : ∀ H : RibbonFigure ℂ N B,
      turn (H.endMid q) (H.endMid r) (H.endMid p) = turn (H.endMid p) (H.endMid q) (H.endMid r) ∧
      turn (H.endMid r) (H.endMid p) (H.endMid q) = turn (H.endMid p) (H.endMid q) (H.endMid r) ∧
      turn (H.endMid p) (H.endMid r) (H.endMid q) = -turn (H.endMid p) (H.endMid q) (H.endMid r) ∧
      turn (H.endMid r) (H.endMid q) (H.endMid p) = -turn (H.endMid p) (H.endMid q) (H.endMid r) ∧
      turn (H.endMid q) (H.endMid p) (H.endMid r) = -turn (H.endMid p) (H.endMid q) (H.endMid r) :=
    fun H => ⟨turn_rotate _ _ _, by rw [turn_rotate, turn_rotate], turn_swap _ _ _,
      by linarith [turn_swap (H.endMid r) (H.endMid p) (H.endMid q),
        turn_rotate (H.endMid q) (H.endMid r) (H.endMid p),
        turn_rotate (H.endMid p) (H.endMid q) (H.endMid r)],
      by linarith [turn_swap (H.endMid q) (H.endMid r) (H.endMid p),
        turn_rotate (H.endMid p) (H.endMid q) (H.endMid r)]⟩
  obtain ⟨f1, f2, f3, f4, f5⟩ := hperm F
  obtain ⟨g1, g2, g3, g4, g5⟩ := hperm G
  rcases hall ha with rfl | rfl | rfl <;> rcases hall hb with rfl | rfl | rfl <;>
    rcases hall hc with rfl | rfl | rfl <;>
    simp [f1, f2, f3, f4, f5, g1, g2, g3, g4, g5, hpos, hneg]

theorem turn_endMid_ne_zero (H : RibbonFigure ℂ N B) {n : N} {p q r : B × Bool}
    (hp : H.ends p.1 p.2 = n) (hq : H.ends q.1 q.2 = n) (hr : H.ends r.1 r.2 = n)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    turn (H.endMid p) (H.endMid q) (H.endMid r) ≠ 0 :=
  turn_ne_zero (H.endMid_mem p) (H.endMid_mem q) (H.endMid_mem r)
    (fun e => hpq (endMid_inj (hp.trans hq.symm) e))
    (fun e => hpr (endMid_inj (hp.trans hr.symm) e))
    fun e => hqr (endMid_inj (hq.trans hr.symm) e)

/-- Bands joined off a part lie in a connected set off it, with the insides of both. -/
theorem exists_isPreconnected_between (F : RibbonFigure ℂ N B) {Q : Set N} {Z : Set B}
    (hZQ : ∀ e ∈ Z, ∀ b, F.ends e b ∈ Q) {pu pv : B × Bool} (hu : pu.1 ∉ Z) (hv : pv.1 ∉ Z)
    (hfar : pu.1 = pv.1 ∨ F.ends pu.1 (!pu.2) ∉ Q ∧ F.ends pv.1 (!pv.2) ∉ Q ∧
      ReflTransGen (F.AdjWithin Qᶜ univ) (F.ends pu.1 (!pu.2)) (F.ends pv.1 (!pv.2))) :
    ∃ W : Set ℂ, IsPreconnected W ∧ Disjoint W (F.partSupport Q Z) ∧ F.inner pu.1 ⊆ W ∧
      F.inner pv.1 ⊆ W := by
  have hinner : ∀ e ∉ Z, Disjoint (F.inner e) (F.partSupport Q Z) := by
    intro e he
    refine disjoint_left.2 ?_
    rintro _ ⟨x, ⟨hx1, hx2⟩, rfl⟩ hm
    obtain ⟨b, hb, -⟩ := F.band_mem_partSupport he
      ⟨Ioo_subset_Icc_self hx1, Ioo_subset_Icc_self hx2⟩ hm
    rcases b <;> simp [endTime] at hb <;> linarith [hx1.1, hx1.2]
  rcases hfar with he | ⟨hu', hv', hchain⟩
  · exact ⟨F.inner pu.1, (isPreconnected_Ioo.prod isPreconnected_Ioo).image _
      ((F.continuousOn_band _).mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)),
      hinner _ hu, Subset.rfl, by rw [he]⟩
  set r := F.AdjWithin Qᶜ univ
  set S : Set N := {n | ReflTransGen r (F.ends pu.1 (!pu.2)) n}
  set P : Set B := {e | ∀ b, F.ends e b ∈ S}
  have hS : ∀ n ∈ S, n ∉ Q := fun n hn => by
    rcases hn.cases_tail with rfl | ⟨k, -, e, -, b, -, -, -, h⟩
    exacts [hu', h]
  have hK : IsPreconnected (F.partSupport S P) := by
    refine F.isPreconnected_partSupport (fun e he => ⟨true, he true⟩) ?_
    have hstep : ∀ {k l : N}, k ∈ S → r k l → F.AdjWithin S P k l ∧ F.AdjWithin S P l k := by
      rintro k l hk ⟨e, -, b, hb, hb', hkQ, hlQ⟩
      have hl : l ∈ S := hk.tail ⟨e, trivial, b, hb, hb', hkQ, hlQ⟩
      have heP : e ∈ P := fun c => by
        cases b <;> cases c <;> simp_all
      exact ⟨⟨e, heP, b, hb, hb', hk, hl⟩, ⟨e, heP, !b, hb', by rwa [Bool.not_not], hl, hk⟩⟩
    have hto : ∀ n, ReflTransGen r (F.ends pu.1 (!pu.2)) n →
        ReflTransGen (F.AdjWithin S P) (F.ends pu.1 (!pu.2)) n ∧
          ReflTransGen (F.AdjWithin S P) n (F.ends pu.1 (!pu.2)) := fun n hn => by
      induction hn with
      | refl => exact ⟨.refl, .refl⟩
      | tail hk hkl ih =>
        exact ⟨ih.1.tail (hstep hk hkl).1, ReflTransGen.head (hstep hk hkl).2 ih.2⟩
    exact fun n hn m hm => (hto n hn).2.trans (hto m hm).1
  set T : B × Bool → Set ℂ := fun p =>
    F.band p.1 '' ((Icc 0 1 \ {endTime p.2}) ×ˢ Ioo (-1) 1)
  have hT : ∀ p : B × Bool, p.1 ∉ Z → F.ends p.1 (!p.2) ∉ Q → F.ends p.1 (!p.2) ∈ S →
      IsPreconnected (T p) ∧ Disjoint (T p) (F.partSupport Q Z) ∧ F.inner p.1 ⊆ T p ∧
        (T p ∩ F.partSupport S P).Nonempty := by
    intro p hp hQ hpS
    have hI : IsPreconnected (Icc (0 : ℝ) 1 \ {endTime p.2}) := by
      cases p.2
      · simp only [endTime, cond, Icc_sdiff_left]; exact isPreconnected_Ioc
      · simp only [endTime, cond, Icc_sdiff_right]; exact isPreconnected_Ico
    refine ⟨(hI.prod isPreconnected_Ioo).image _ ((F.continuousOn_band _).mono
      (prod_mono sdiff_subset Ioo_subset_Icc_self)), disjoint_left.2 ?_, image_mono ?_,
      ⟨F.band p.1 (endTime (!p.2), 0), ⟨_, ⟨⟨endTime_mem _, ?_⟩, by norm_num⟩, rfl⟩, ?_⟩⟩
    · rintro _ ⟨x, ⟨⟨hx1, hx1'⟩, hx2⟩, rfl⟩ hm
      obtain ⟨b, hb, hbQ⟩ := F.band_mem_partSupport hp ⟨hx1, Ioo_subset_Icc_self hx2⟩ hm
      rcases Bool.eq_or_eq_not b p.2 with rfl | rfl
      exacts [hx1' hb, hQ hbQ]
    · refine prod_mono (fun t ht => ⟨Ioo_subset_Icc_self ht, ?_⟩) Subset.rfl
      rintro rfl
      rcases hb : p.2 with _ | _ <;> simp [endTime, hb] at ht
    · cases p.2 <;> simp [endTime]
    · refine .inl (mem_iUnion₂.2 ⟨_, hpS, ?_⟩)
      exact ⟨_, sphere_subset_closedBall (F.endPoint_mem p.1 (!p.2) (by norm_num)),
        F.node_endPoint p.1 (!p.2) (by norm_num)⟩
  obtain ⟨tu, tu', tu'', tu3⟩ := hT pu hu hu' ReflTransGen.refl
  obtain ⟨tv, tv', tv'', tv3⟩ := hT pv hv hv' hchain
  refine ⟨T pu ∪ F.partSupport S P ∪ T pv, IsPreconnected.union' ?_
      (IsPreconnected.union' tu3 tu hK) tv, ?_, fun z hz => .inl (.inl (tu'' hz)),
    fun z hz => .inr (tv'' hz)⟩
  · obtain ⟨z, hz1, hz2⟩ := tv3
    exact ⟨z, .inr hz2, hz1⟩
  · refine (tu'.union_left ?_).union_left tv'
    refine disjoint_left.2 fun z hz hz' => ?_
    rcases hz with hz | hz <;> simp only [mem_iUnion] at hz
    · obtain ⟨n, hn, hzn⟩ := hz
      rcases hz' with hz' | hz' <;> simp only [mem_iUnion] at hz'
      · obtain ⟨m, hm, hzm⟩ := hz'
        exact disjoint_left.1 (F.disjoint_node fun e : n = m => hS n hn (e ▸ hm)) hzn hzm
      · obtain ⟨e, he, x, hx, rfl⟩ := hz'
        obtain ⟨b, -, hb⟩ := F.band_node e n x hx hzn
        exact hS n hn (hb ▸ hZQ e he b)
    · obtain ⟨e, he, x, hx, rfl⟩ := hz
      have heZ : e ∉ Z := fun h => hS _ (he true) (hZQ e h true)
      obtain ⟨b, -, hb⟩ := F.band_mem_partSupport heZ hx hz'
      exact hS _ (he b) hb

/-- **The order passes along a linking cycle.** -/
theorem sameOrder_of_linked [Finite N] [Finite B] (hF : F.Positive) (hG : G.Positive)
    (he : G.ends = F.ends) {u v : N} (hval : (F.endsAt v).ncard ≤ 3) (hlink : F.Linked u v)
    (hord : F.SameOrder G u) : F.SameOrder G v := by
  classical
  obtain ⟨huv, Q, Z, pu, pv, hu, hv, hZQ, hcard, hZv, hconn, hpu, hpv, hpuZ, hpvZ, hfar⟩ := hlink
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hZQ' : ∀ e ∈ Z, ∀ b, G.ends e b ∈ Q := by rw [he]; exact hZQ
  obtain ⟨p, q, hpq, hpqs⟩ := ncard_eq_two.1 (hcard v hv)
  have hpm : p ∈ F.endsAt v ∩ {p | p.1 ∈ Z} := hpqs ▸ mem_insert _ _
  have hqm : q ∈ F.endsAt v ∩ {p | p.1 ∈ Z} := hpqs ▸ mem_insert_of_mem _ rfl
  have hppv : p ≠ pv := fun e => hpvZ (e ▸ hpm.2)
  have hqpv : q ≠ pv := fun e => hpvZ (e ▸ hqm.2)
  have hall : F.endsAt v ⊆ {p, pv, q} := by
    refine (eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)).symm.subset
    · rintro x (rfl | rfl | rfl)
      exacts [hpm.1, hpv, hqm.1]
    · rw [ncard_eq_three.2 ⟨p, pv, q, hppv, hpq, hqpv.symm, rfl⟩]
      exact hval
  -- the parts and their fits
  set F₁ := F.part Q Z hZQ
  set G₁ := G.part Q Z hZQ'
  have he₁ : G₁.ends = F₁.ends := by
    funext e b; exact Subtype.ext (congrFun (congrFun he e) b)
  have hF₁ : F₁.Positive := ⟨fun n => hF.1 n, fun e => hF.2 e⟩
  have hG₁ : G₁.Positive := ⟨fun n => hG.1 n, fun e => hG.2 e⟩
  have htwo : ∀ n : Q, F₁.SameOrder G₁ n := by
    intro n
    refine sameOrder_of_le_two ?_
    rw [← hcard n n.2]
    refine ncard_le_ncard_of_injOn (fun p : Z × Bool => ((p.1 : B), p.2)) (fun p hp => ?_) ?_
      (Set.toFinite _)
    · exact ⟨congrArg Subtype.val hp, p.1.2⟩
    · rintro ⟨a, c⟩ - ⟨a', c'⟩ - h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Subtype.ext h.1) h.2
  obtain ⟨gu, hgu⟩ := exists_fit hF hG he hord
  have hex : ∀ n : Q, ∃ g, F₁.IsFit G₁ n g ∧ ((n : N) = u → g = gu) := by
    intro n
    by_cases h : (n : N) = u
    · refine ⟨gu, ⟨hgu.continuousOn, hgu.injOn, hgu.image, fun e b hn a ha => ?_, hgu.turn_pos,
        hgu.mapsTo_sphere⟩, fun _ => rfl⟩
      exact hgu.apply_end (e : B) b ((congrArg Subtype.val hn).trans h) a ha
    · obtain ⟨g, hg⟩ := exists_fit hF₁ hG₁ he₁ (htwo n)
      exact ⟨g, hg, fun h' => absurd h' h⟩
  choose g hg hgeq using hex
  have hpfar : F.ends p.1 (!p.2) ∈ Q ∧ F.ends p.1 (!p.2) ≠ v := by
    refine ⟨hZQ _ hpm.2 _, fun h => ?_⟩
    obtain ⟨b, hb⟩ := hZv _ hpm.2
    rcases Bool.eq_or_eq_not b p.2 with rfl | rfl
    exacts [hb hpm.1, hb h]
  have hconn₁ : F₁.Connected := by
    intro S hS hne
    by_contra hclosed
    push Not at hclosed
    have hiff : ∀ (e : B) (he' : e ∈ Z) (b : Bool), (⟨F.ends e b, hZQ e he' b⟩ : Q) ∈ S →
        (⟨F.ends e (!b), hZQ e he' _⟩ : Q) ∈ S := fun e h b => hclosed ⟨e, h⟩ b
    set far : Q := ⟨_, hpfar.1⟩
    have hprop : ∀ (n : N) (hn : n ∈ Q) (hnv : n ≠ v) (m : N) (hm : m ∈ Q) (hmv : m ≠ v),
        (⟨n, hn⟩ : Q) ∈ S → (⟨m, hm⟩ : Q) ∈ S := by
      intro n hn hnv m hm hmv hnS
      suffices ∀ k, ReflTransGen (F.AdjAvoiding Z v) n k → ∃ hk : k ∈ Q, (⟨k, hk⟩ : Q) ∈ S from
        (this m (hconn n hn hnv m hm hmv)).elim fun _ h => h
      intro k hk
      induction hk with
      | refl => exact ⟨hn, hnS⟩
      | tail _ hkl ih =>
        obtain ⟨-, -, e, he', b, hb, hb'⟩ := hkl
        obtain ⟨hk, hkS⟩ := ih
        have := hiff e he' b (by
          convert hkS using 1
          exact Subtype.ext hb)
        exact ⟨hb' ▸ hZQ e he' _, by convert this using 1; exact Subtype.ext hb'.symm⟩
    have hfv : far ∈ S ↔ (⟨v, hv⟩ : Q) ∈ S := by
      constructor <;> intro h
      · have := hiff p.1 hpm.2 (!p.2) h
        convert this using 1
        exact Subtype.ext (by rw [Bool.not_not]; exact hpm.1.symm)
      · refine hiff p.1 hpm.2 p.2 ?_
        convert h using 1
        exact Subtype.ext hpm.1
    obtain ⟨⟨s, hs⟩, hsS⟩ := hS
    have hfarS : far ∈ S := by
      by_cases hsv : s = v
      · subst hsv; exact hfv.2 hsS
      · exact hprop s hs hsv _ hpfar.1 hpfar.2 hsS
    refine hne (eq_univ_of_forall fun ⟨n, hn⟩ => ?_)
    by_cases hnv : n = v
    · subst hnv; exact hfv.1 hfarS
    · exact hprop _ hpfar.1 hpfar.2 n hn hnv hfarS
  obtain ⟨H, hHn, hHb⟩ := exists_sphereHomeomorph_of_fits hconn₁ (⟨v, hv⟩ : Q) he₁ hg
  replace hHn : ∀ n (hn : n ∈ Q), ∀ z ∈ closedBall (0 : ℂ) 1,
      H (F.node n z) = (G.node n (g ⟨n, hn⟩ z) : OnePoint ℂ) := fun n hn => hHn ⟨n, hn⟩
  -- the connected sets outside
  obtain ⟨WF, hWF, hWFd, hWFu, hWFv⟩ := F.exists_isPreconnected_between hZQ hpuZ hpvZ hfar
  obtain ⟨WG, hWG, hWGd, hWGu, hWGv⟩ :=
    G.exists_isPreconnected_between (Z := Z) (pu := pu) (pv := pv) hZQ' hpuZ hpvZ (by
      rw [he, show G.AdjWithin Qᶜ univ = F.AdjWithin Qᶜ univ by funext a b; simp [AdjWithin, he]]
      exact hfar)
  set K := G.partSupport Q Z
  have hKc : IsCompact K := ((Set.toFinite Q).isCompact_biUnion fun n _ =>
    (isCompact_closedBall _ _).image_of_continuousOn (G.continuousOn_node n)).union
      ((Set.toFinite Z).isCompact_biUnion fun e _ =>
        isCompact_bandDomain.image_of_continuousOn (G.continuousOn_band e))
  have hKH : ∀ z ∈ K, ∃ w ∈ F.partSupport Q Z, H w = (z : OnePoint ℂ) := by
    rintro z (hz | hz) <;> simp only [mem_iUnion] at hz
    · obtain ⟨n, hn, w, hw, rfl⟩ := hz
      obtain ⟨w', hw', rfl⟩ := (hg ⟨n, hn⟩).image.symm ▸ hw
      exact ⟨_, .inl (mem_iUnion₂.2 ⟨n, hn, w', hw', rfl⟩), hHn n hn w' hw'⟩
    · obtain ⟨e, he', x, hx, rfl⟩ := hz
      exact ⟨_, .inr (mem_iUnion₂.2 ⟨e, he', x, hx, rfl⟩), hHb ⟨e, he'⟩ x hx⟩
  set W : Set (OnePoint ℂ) := H '' ((↑) '' WF) ∪ (↑) '' WG
  have hdisj : Disjoint W ((↑) '' K) := by
    refine disjoint_left.2 ?_
    rintro w (⟨_, ⟨a, ha, rfl⟩, rfl⟩ | ⟨a, ha, rfl⟩) ⟨z, hz, hzw⟩
    · obtain ⟨a', ha', hza⟩ := hKH z hz
      exact disjoint_left.1 hWFd ha (coe_injective (H.injective (hza.trans hzw)) ▸ ha')
    · exact disjoint_left.1 hWGd ha (coe_injective hzw ▸ hz)
  -- near the end at u the two meet
  have hcore : ∀ (R : RibbonFigure ℂ N B) (r : B × Bool), ∀ t ∈ Ioc (0 : ℝ) (1 / 2),
      R.band r.1 (endTime r.2 + endSign r.2 t, 0) ∈ R.inner r.1 := by
    intro R r t ht
    refine ⟨_, ⟨?_, by norm_num⟩, rfl⟩
    cases r.2 <;> simp [endTime, endSign] <;> constructor <;> linarith [ht.1, ht.2]
  have hcoredom : ∀ (r : B × Bool), ∀ t ∈ Icc (0 : ℝ) (1 / 2),
      ((endTime r.2 + endSign r.2 t, 0) : ℝ × ℝ) ∈ bandDomain := by
    intro r t ht
    refine ⟨?_, h0⟩
    cases r.2 <;> simp [endTime, endSign] <;> constructor <;> linarith [ht.1, ht.2]
  have hcorec : ∀ (R : RibbonFigure ℂ N B) (r : B × Bool),
      ContinuousOn (fun t => R.band r.1 (endTime r.2 + endSign r.2 t, 0)) (Icc 0 (1 / 2)) :=
    fun R r => (R.continuousOn_band _).comp
      ((continuous_const.add (continuous_endSign _)).prodMk continuous_const).continuousOn
      (hcoredom r)
  have hend : ∀ (R : RibbonFigure ℂ N B) (r : B × Bool),
      R.band r.1 (endTime r.2 + endSign r.2 0, 0) = R.node (R.ends r.1 r.2) (R.endMid r) := by
    intro R r
    rw [endSign_zero, add_zero]
    exact (R.node_endPoint r.1 r.2 h0).symm
  have hmeet : (H '' ((↑) '' WF) ∩ (↑) '' WG).Nonempty := by
    have hxu : H (F.band pu.1 (endTime pu.2 + endSign pu.2 0, 0)) =
        (G.band pu.1 (endTime pu.2, 0) : OnePoint ℂ) := by
      rw [hend, hpu, hHn u hu _ (sphere_subset_closedBall (F.endMid_mem pu)), hgeq ⟨u, hu⟩ rfl,
        show gu (F.endMid pu) = G.endMid pu from hgu.apply_end pu.1 pu.2 hpu 0 h0,
        ← G.node_endPoint pu.1 pu.2 h0, show G.ends pu.1 pu.2 = u by rw [he]; exact hpu]
      rfl
    have hnh : ((↑) : ℂ → OnePoint ℂ) '' (G.node u '' closedBall 0 1 ∪ G.inner pu.1) ∈
        𝓝 ((G.band pu.1 (endTime pu.2, 0) : ℂ) : OnePoint ℂ) := by
      refine isOpenMap_coe.image_mem_nhds ?_
      have := G.exists_nhds_end pu.1 pu.2 (a := 0) (by norm_num)
      rwa [show G.ends pu.1 pu.2 = u by rw [he]; exact hpu] at this
    have hcont : ContinuousWithinAt
        (fun t : ℝ => H (F.band pu.1 (endTime pu.2 + endSign pu.2 t, 0)))
        (Icc 0 (1 / 2)) 0 :=
      (H.continuous.comp continuous_coe).continuousAt.comp_continuousWithinAt
        (hcorec F pu 0 ⟨le_rfl, by norm_num⟩)
    have hev := hcont.preimage_mem_nhdsWithin (by rw [hxu]; exact hnh)
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hev
    set t := min (ε / 2) (1 / 2)
    have ht : t ∈ Ioc (0 : ℝ) (1 / 2) := ⟨lt_min (half_pos hε) (by norm_num), min_le_right _ _⟩
    obtain ⟨w, hw, hwt⟩ := hsub ⟨by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact (min_le_left _ _).trans_lt (half_lt_self hε), ht.1.le, ht.2⟩
    refine ⟨_, ⟨_, ⟨_, hWFu (hcore F pu t ht), rfl⟩, rfl⟩, ?_⟩
    rcases hw with hw | hw
    · exfalso
      obtain ⟨z, hz, rfl⟩ := hw
      obtain ⟨z', hz', rfl⟩ := hgu.image.symm ▸ hz
      have h1 := hHn u hu z' hz'
      rw [hgeq ⟨u, hu⟩ rfl, hwt] at h1
      have h2 := coe_injective (H.injective h1)
      obtain ⟨b, hb, -⟩ := F.band_node pu.1 u _ (hcoredom pu t ⟨ht.1.le, ht.2⟩) ⟨z', hz', h2⟩
      rcases hp2 : pu.2 with _ | _ <;> cases b <;> simp [endTime, endSign, hp2] at hb <;>
        linarith [ht.1, ht.2]
    · exact ⟨w, hWGu hw, hwt⟩
  have hWc : IsPreconnected W := IsPreconnected.union' hmeet
    ((hWF.image _ continuous_coe.continuousOn).image _ H.continuous.continuousOn)
    (hWG.image _ continuous_coe.continuousOn)
  -- at v the two gaps
  set gv := g ⟨v, hv⟩
  set x := gv (F.endMid pv)
  set y := G.endMid pv
  have hxs : x ∈ sphere (0 : ℂ) 1 := (hg ⟨v, hv⟩).mapsTo_sphere (F.endMid_mem pv)
  have hgp : ∀ r ∈ F.endsAt v ∩ {p | p.1 ∈ Z}, gv (F.endMid r) = G.endMid r := fun r hr =>
    (hg ⟨v, hv⟩).apply_end ⟨r.1, hr.2⟩ r.2 (Subtype.ext hr.1) 0 h0
  have hxev : H (F.band pv.1 (endTime pv.2 + endSign pv.2 0, 0)) = (G.node v x : OnePoint ℂ) := by
    rw [hend, hpv, hHn v hv _ (sphere_subset_closedBall (F.endMid_mem pv))]
  have hxZ : ∀ e ∈ Z, G.node v x ∉ G.band e '' bandDomain := by
    rintro e he' ⟨w, hw, hwe⟩
    have h1 : H (F.band e w) = (G.node v x : OnePoint ℂ) := by
      rw [← hwe]; exact hHb ⟨e, he'⟩ w hw
    have h2 := coe_injective (H.injective (h1.trans hxev.symm))
    exact disjoint_left.1 (F.disjoint_band fun h : e = pv.1 => hpvZ (h ▸ he')) ⟨w, hw, rfl⟩
      ⟨_, hcoredom pv 0 ⟨le_rfl, by norm_num⟩, h2.symm⟩
  have hyev : G.band pv.1 (endTime pv.2 + endSign pv.2 0, 0) = G.node v y := by
    rw [hend, show G.ends pv.1 pv.2 = v by rw [he]; exact hpv]
  have hyZ : ∀ e ∈ Z, G.node v y ∉ G.band e '' bandDomain := by
    rintro e he' ⟨w, hw, hwe⟩
    exact disjoint_left.1 (G.disjoint_band fun h : e = pv.1 => hpvZ (h ▸ he')) ⟨w, hw, rfl⟩
      ⟨_, hcoredom pv 0 ⟨le_rfl, by norm_num⟩, hyev.trans hwe.symm⟩
  -- arcs into the component
  obtain ⟨δ, hδ, hfin⟩ : ∃ δ ∈ Ioc (0 : ℝ) (1 / 2), ∀ t ∈ Icc (0 : ℝ) δ,
      H (F.band pv.1 (endTime pv.2 + endSign pv.2 t, 0)) ∈ finiteChart.source := by
    have hcont : ContinuousWithinAt
        (fun t : ℝ => H (F.band pv.1 (endTime pv.2 + endSign pv.2 t, 0))) (Icc 0 (1 / 2)) 0 :=
      (H.continuous.comp continuous_coe).continuousAt.comp_continuousWithinAt
        (hcorec F pv 0 ⟨le_rfl, by norm_num⟩)
    have hev := hcont.preimage_mem_nhdsWithin (finiteChart.open_source.mem_nhds (by
      rw [hxev, finiteChart_source]
      exact ⟨_, rfl⟩))
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hev
    refine ⟨min (ε / 2) (1 / 2), ⟨lt_min (half_pos hε) (by norm_num), min_le_right _ _⟩,
      fun t ht => hsub ⟨?_, ht.1, ht.2.trans (min_le_right _ _)⟩⟩
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact (ht.2.trans (min_le_left _ _)).trans_lt (half_lt_self hε)
  set γ : ℝ → ℂ := fun t =>
    finiteChart (H (F.band pv.1 (endTime pv.2 + endSign pv.2 t, 0)))
  have hγ : ∀ t ∈ Icc (0 : ℝ) δ,
      (γ t : OnePoint ℂ) = H (F.band pv.1 (endTime pv.2 + endSign pv.2 t, 0)) := fun t ht => by
    obtain ⟨z, hz⟩ := exists_coe_of_mem_finiteChart_source (hfin t ht)
    simp only [γ, ← hz, finiteChart_coe]
  have hinjcore : ∀ (R : RibbonFigure ℂ N B) (r : B × Bool),
      InjOn (fun t => R.band r.1 (endTime r.2 + endSign r.2 t, 0)) (Icc 0 (1 / 2)) := by
    intro R r s hs t ht h
    have := congrArg Prod.fst (R.injOn_band _ (hcoredom r s hs) (hcoredom r t ht) h)
    simp only [add_right_inj] at this
    simpa using congrArg (endSign r.2) this
  have hA : IsArc (γ '' Icc 0 δ) (G.node v x) (γ δ) := by
    have hsub : Icc (0 : ℝ) δ ⊆ Icc 0 (1 / 2) := Icc_subset_Icc_right hδ.2
    have h : IsArc (γ '' Icc 0 δ) (γ 0) (γ δ) := by
      refine IsArc.of_Icc hδ.1 (finiteChart.continuousOn.comp
        ((H.continuous.comp continuous_coe).comp_continuousOn ((hcorec F pv).mono hsub)) hfin)
        fun s hs t ht h => hinjcore F pv (hsub hs) (hsub ht)
          (coe_injective (H.injective ((hγ s hs).symm.trans ((congrArg _ h).trans (hγ t ht)))))
    rwa [show γ 0 = G.node v x from coe_injective ((hγ 0 ⟨le_rfl, hδ.1.le⟩).trans hxev)] at h
  set γ' : ℝ → ℂ := fun t => G.band pv.1 (endTime pv.2 + endSign pv.2 t, 0)
  have hA' : IsArc (γ' '' Icc 0 (1 / 2)) (γ' (1 / 2)) (G.node v y) := by
    have h := (IsArc.of_Icc (by norm_num) (hcorec G pv) (hinjcore G pv)).symm
    rwa [hyev] at h
  have hfinW : ∀ t ∈ Ioc (0 : ℝ) δ, (γ t : OnePoint ℂ) ∈ W := fun t ht => by
    rw [hγ t ⟨ht.1.le, ht.2⟩]
    exact .inl ⟨_, ⟨_, hWFv (hcore F pv t ⟨ht.1, ht.2.trans hδ.2⟩), rfl⟩, rfl⟩
  have hGW : ∀ t ∈ Ioc (0 : ℝ) (1 / 2), (γ' t : OnePoint ℂ) ∈ W := fun t ht =>
    .inr ⟨_, hWGv (hcore G pv t ht), rfl⟩
  set O := connectedComponentIn Kᶜ (γ δ)
  have hmemO : ∀ {a : ℂ}, (a : OnePoint ℂ) ∈ W → a ∈ O := fun ha =>
    mem_connectedComponentIn_of_sphere hKc hWc hdisj (hfinW δ ⟨hδ.1, le_rfl⟩) ha
  have hOK : ∀ z ∈ O, z ∉ K := fun z hz => connectedComponentIn_subset _ _ hz
  have hAO : γ '' Icc 0 δ ⊆ insert (G.node v x) O := by
    rintro _ ⟨t, ht, rfl⟩
    rcases ht.1.eq_or_lt with rfl | h
    · exact .inl (coe_injective ((hγ 0 ⟨le_rfl, hδ.1.le⟩).trans hxev))
    · exact .inr (hmemO (hfinW t ⟨h, ht.2⟩))
  have hA'O : γ' '' Icc 0 (1 / 2) ⊆ insert (G.node v y) O := by
    rintro _ ⟨t, ht, rfl⟩
    rcases ht.1.eq_or_lt with rfl | h
    · exact .inl hyev
    · exact .inr (hmemO (hGW t ⟨h, ht.2⟩))
  have hgaps : x ≠ y → ∃ C ⊆ insert (G.node v x) (insert (G.node v y) O),
      IsArc C (G.node v x) (G.node v y) := by
    intro hne
    have hne' : G.node v x ≠ G.node v y := fun h => hne
      (G.injOn_node v (sphere_subset_closedBall hxs) (sphere_subset_closedBall (G.endMid_mem pv)) h)
    have hin : ∀ {S : Set ℂ}, S ⊆ O → S ⊆ insert (G.node v x) (insert (G.node v y) O) :=
      fun h => h.trans ((subset_insert _ _).trans (subset_insert _ _))
    have hA2 : γ '' Icc 0 δ ⊆ insert (G.node v x) (insert (G.node v y) O) :=
      hAO.trans (insert_subset_insert (subset_insert _ _))
    have hA'2 : γ' '' Icc 0 (1 / 2) ⊆ insert (G.node v x) (insert (G.node v y) O) :=
      hA'O.trans (subset_insert _ _)
    by_cases hmid : γ δ = γ' (1 / 2)
    · obtain ⟨C, hC, hCarc⟩ := (hmid ▸ hA).exists_subset_union hA' hne'
      exact ⟨C, hC.trans (union_subset hA2 hA'2), hCarc⟩
    · have hOopen : IsOpen O := isOpen_connectedComponentIn_compl hKc.isClosed _
      obtain ⟨M, hM, hMarc⟩ := exists_isArc_subset_of_isOpen hOopen
        isPreconnected_connectedComponentIn (hmemO (hfinW δ ⟨hδ.1, le_rfl⟩))
        (hmemO (hGW (1 / 2) ⟨by norm_num, le_rfl⟩)) hmid
      have hne2 : G.node v x ≠ γ' (1 / 2) := fun h => hOK _
        (hmemO (hGW (1 / 2) ⟨by norm_num, le_rfl⟩))
        (h ▸ .inl (mem_iUnion₂.2 ⟨v, hv, _, sphere_subset_closedBall hxs, rfl⟩))
      obtain ⟨C₁, hC₁, hC₁arc⟩ := hA.exists_subset_union hMarc hne2
      obtain ⟨C, hC, hCarc⟩ := hC₁arc.exists_subset_union hA' hne'
      exact ⟨C, hC.trans (union_subset (hC₁.trans (union_subset hA2 (hin hM))) hA'2), hCarc⟩
  -- the signs agree
  have hne1 := F.turn_endMid_ne_zero hpm.1 hpv hqm.1 hppv hpq hqpv.symm
  have hne2 := G.turn_endMid_ne_zero (n := v) (by rw [he]; exact hpm.1) (by rw [he]; exact hpv)
    (by rw [he]; exact hqm.1) hppv hpq hqpv.symm
  have hgpos := (hg ⟨v, hv⟩).turn_pos _ (F.endMid_mem p) _ (F.endMid_mem pv) _ (F.endMid_mem q)
  have hgneg := turn_neg_of_keeps_pos (hg ⟨v, hv⟩).turn_pos (F.endMid_mem p) (F.endMid_mem pv)
    (F.endMid_mem q)
  rw [show g ⟨v, hv⟩ (F.endMid p) = G.endMid p from hgp p hpm,
    show g ⟨v, hv⟩ (F.endMid q) = G.endMid q from hgp q hqm] at hgpos hgneg
  have hconnG : ∀ n ∈ Q, n ≠ v → ∀ m ∈ Q, m ≠ v → ReflTransGen (G.AdjAvoiding Z v) n m := by
    rwa [show G.AdjAvoiding Z v = F.AdjAvoiding Z v by funext a b; simp [AdjAvoiding, he]]
  have hZvG : ∀ e ∈ Z, ∃ b, G.ends e b ≠ v := by rw [he]; exact hZv
  have hCout : ∀ {C : Set ℂ}, C ⊆ insert (G.node v x) (insert (G.node v y) O) → ∀ z ∈ C,
      z ≠ G.node v x → z ≠ G.node v y → z ∉ K := fun hC z hz h1 h2 =>
    hOK z (((hC hz).resolve_left h1).resolve_left h2)
  rcases lt_or_gt_of_ne hne1 with hFs | hFs <;> rcases lt_or_gt_of_ne hne2 with hGs | hGs
  · exact sameOrder_of_three hall (iff_of_false (by linarith) (by linarith))
      (iff_of_true hFs hGs)
  · exfalso
    have hx' : turn (G.endMid p) x (G.endMid q) < 0 := hgneg hFs
    obtain ⟨C, hC, hCarc⟩ := hgaps fun h => by rw [h] at hx'; linarith
    exact G.not_reaches_both_gaps hv hZQ' hZvG hconnG hpm.2 hqm.2 (by rw [he]; exact hpm.1)
      (by rw [he]; exact hqm.1) (G.endMid_mem pv) hxs hGs hx' hyZ hxZ hCarc (hCout hC)
  · exfalso
    have hx' : 0 < turn (G.endMid p) x (G.endMid q) := hgpos hFs
    obtain ⟨C, hC, hCarc⟩ := hgaps fun h => by rw [h] at hx'; linarith
    exact G.not_reaches_both_gaps hv hZQ' hZvG hconnG hpm.2 hqm.2 (by rw [he]; exact hpm.1)
      (by rw [he]; exact hqm.1) hxs (G.endMid_mem pv) hx' hGs hxZ hyZ hCarc.symm
      fun z hz h1 h2 => hCout hC z hz h2 h1
  · exact sameOrder_of_three hall (iff_of_true hFs hGs)
      (iff_of_false (by linarith) (by linarith))

end RibbonFigure

end Canon.ShadowRow

end
